import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.ParamsEntrySound
import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.SourceForward
import IxCCAiur.BigNatChainBridge
import IxCCAiur.LinkPasses
import IxCCAiur.InlineFuseDriverBridge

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

/-! ## Section 3: Exact-Depth `HeapValRel` + `ShadowHeap` World Transport & Return-Safety Gate -/

section WorldTransportAndRetSafety

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 3.1 Exact-Depth `HeapValRel` + `ShadowHeap` Transport (`evalFnN_rel_shadow`) -/

mutual

/-- Structural predicate stating that every `.call` inside `e` (instantiated under `types`)
targets a symbol satisfying `pred` (structurally recursive so it unfolds definitionally). -/
def ExprPredClosed (pred : String → Prop) (types : Types) : Aiur.Generic.Expr F → Prop
  | .literal _ | .var _ | .global _ _ => True
  | .tuple xs | .array xs | .builtin _ xs | .update _ xs
  | .record _ xs | .construct _ _ _ xs | .constructAs _ _ _ xs =>
      ExprPredClosedList pred types xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x =>
      ExprPredClosed pred types x
  | .binary _ l r => ExprPredClosed pred types l ∧ ExprPredClosed pred types r
  | .letValue _ x b => ExprPredClosed pred types x ∧ ExprPredClosed pred types b
  | .call name targs xs =>
      pred (instanceName types name targs) ∧ ExprPredClosedList pred types xs
  | .matchValue scrut arms =>
      ExprPredClosed pred types scrut ∧ ExprPredClosedArms pred types arms

def ExprPredClosedList (pred : String → Prop) (types : Types) : List (Aiur.Generic.Expr F) → Prop
  | [] => True
  | x :: xs => ExprPredClosed pred types x ∧ ExprPredClosedList pred types xs

def ExprPredClosedArms (pred : String → Prop) (types : Types) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → Prop
  | [] => True
  | (_, b) :: rest => ExprPredClosed pred types b ∧ ExprPredClosedArms pred types rest

end

omit [Field F] [DecidableEq F] in
theorem ExprPredClosedArms.of_mem {pred : String → Prop} {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {p : Aiur.Generic.Pattern F} {b : Aiur.Generic.Expr F},
      ExprPredClosedArms pred types arms → (p, b) ∈ arms → ExprPredClosed pred types b
  | [], _, _, _, h => nomatch h
  | (_, _) :: _, _, _, hcl, hmem => by
    rcases List.mem_cons.mp hmem with h0 | h1
    · cases h0; exact hcl.1
    · exact ExprPredClosedArms.of_mem hcl.2 h1

omit [Field F] [DecidableEq F] in
private theorem mapM_constsToExpr_closed {pred : String → Prop} {types : Types} :
    ∀ {l : List (Aiur.Generic.Pattern F)} {es : List (Aiur.Generic.Expr F)},
      (∀ p ∈ l, ∀ e', Consts.toExpr p = .ok e' → ExprPredClosed pred types e') →
      l.mapM Consts.toExpr = .ok es → ExprPredClosedList pred types es := by
  intro l es ih hmap
  induction l generalizing es with
  | nil => simp [List.mapM_nil, pure, Except.pure] at hmap; subst hmap; trivial
  | cons a rest ihr =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hmap
    cases ha : Consts.toExpr a with
    | error _ => rw [ha] at hmap; cases hmap
    | ok e0 =>
      rw [ha] at hmap
      cases hr : rest.mapM Consts.toExpr with
      | error _ => rw [hr] at hmap; cases hmap
      | ok er =>
        rw [hr] at hmap; simp only [Except.ok.injEq] at hmap; subst hmap
        exact ⟨ih a List.mem_cons_self e0 ha,
          ihr (fun q hq => ih q (List.mem_cons_of_mem _ hq)) hr⟩

omit [Field F] [DecidableEq F] in
theorem exprPredClosed_of_constsToExpr {pred : String → Prop} {types : Types} :
    ∀ {p : Aiur.Generic.Pattern F} {e : Aiur.Generic.Expr F},
      Consts.toExpr p = .ok e → ExprPredClosed pred types e
  | .literal _, _, h => by simp [Consts.toExpr, pure, Except.pure] at h; subst h; trivial
  | .global _ _, _, h => by simp [Consts.toExpr, pure, Except.pure] at h; subst h; trivial
  | .orElse _ _ _, _, h | .wildcard, _, h | .bind _, _, h => by simp [Consts.toExpr] at h
  | .load p, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hp : Consts.toExpr p with
    | error _ => rw [hp] at h; cases h
    | ok e' =>
      rw [hp] at h; simp only [Except.ok.injEq] at h; subst h
      simp only [ExprPredClosed]
      exact exprPredClosed_of_constsToExpr hp
  | .repeat p _, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hp : Consts.toExpr p with
    | error _ => rw [hp] at h; cases h
    | ok e' =>
      rw [hp] at h; simp only [Except.ok.injEq] at h; subst h
      simp only [ExprPredClosed]
      exact exprPredClosed_of_constsToExpr hp
  | .tuple ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .array ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .record _ ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .construct (.named _ _) _ ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .construct .field _ _, _, h | .construct (.param _) _ _, _, h
  | .construct (.ptr _) _ _, _, h | .construct (.tuple _) _ _, _, h
  | .construct (.array _ _) _ _, _, h => by simp [Consts.toExpr] at h
  | .constructAs _ _ _ ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem map_constantExpr_closed {pred : String → Prop} {types : Types} :
    ∀ {cs : List (Constant F)},
      (∀ c ∈ cs, ExprPredClosed pred types (constantExpr c)) →
      ExprPredClosedList pred types (cs.map constantExpr)
  | [], _ => trivial
  | a :: _, ih =>
    ⟨ih a List.mem_cons_self, map_constantExpr_closed (fun c hc => ih c (List.mem_cons_of_mem _ hc))⟩

omit [Field F] [DecidableEq F] in
theorem exprPredClosed_constantExpr {pred : String → Prop} {types : Types} :
    ∀ c : Constant F, ExprPredClosed pred types (constantExpr c)
  | .field _ => by rw [constantExpr]; trivial
  | .ptr _ a => Empty.elim a
  | .tuple cs => by
    rw [constantExpr]
    exact map_constantExpr_closed fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      exprPredClosed_constantExpr c
  | .construct _ _ cs => by
    rw [constantExpr]
    exact map_constantExpr_closed fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      exprPredClosed_constantExpr c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hc
  all_goals omega

/-- Agreement between two worlds `w1` and `w2` on a callee-closed predicate `pred : String → Prop`:
for every symbol `nm` satisfying `pred nm`, `w1.prepare` and `w2.prepare` agree up to `HeapValRel`,
and every callee mentioned in the prepared body also satisfies `pred`. -/
structure WorldRelAgreeOn (w1 w2 : World F) (pred : String → Prop) : Prop where
  typed_mono : ∀ t c, w1.typed t c = true → w2.typed t c = true
  constant_mono : ∀ nm t pat, w1.constant nm t = .ok pat → w2.constant nm t = .ok pat
  constDepth_le : w1.constDepth ≤ w2.constDepth
  prepare_rel : ∀ nm h1 h2 args1 args2 types locals1 body,
    pred nm →
    List.Forall₂ (HeapValRel h1 h2) args1 args2 →
    w1.prepare nm args1 = .ok (types, locals1, body) →
    ExprPredClosed pred types body ∧
    ∃ locals2, EnvRel h1 h2 locals1 locals2 ∧ w2.prepare nm args2 = .ok (types, locals2, body)

omit [Field F] [DecidableEq F] in
private theorem loadValue_rel_se {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    (hvr : HeapValRel h1 h2 v1 v2) (hl : loadValue h1 v1 = .ok r1) :
    ∃ r2, loadValue h2 v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
  | field _ | tuple _ | construct _ => simp [loadValue] at hl
  | ptr h1At h2At ht1 ht2 hv =>
    simp [loadValue, h1At, ht1] at hl
    subst hl
    exact ⟨_, by simp [loadValue, h2At, ht2], hv⟩

omit [Field F] [DecidableEq F] in
private theorem reorderBindings_rel_se {h1 h2 : Heap F}
    {b1 b2 : Environment F Nat} (hb : EnvRel h1 h2 b1 b2) :
    ∀ {names : List String} {positions : List Nat} {out1 : Environment F Nat},
      reorderBindings names positions b1 = some out1 →
      ∃ out2, reorderBindings names positions b2 = some out2 ∧ EnvRel h1 h2 out1 out2
  | [], [], _, h => by
    simp only [reorderBindings, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | [], _ :: _, _, h => by simp [reorderBindings] at h
  | _ :: _, [], _, h => by simp [reorderBindings] at h
  | nm :: nms, idx :: idxs, out1, h => by
    simp only [reorderBindings, bind, Option.bind, pure] at h ⊢
    cases hget1 : b1[idx]? with
    | none => rw [hget1] at h; cases h
    | some p1 =>
      rw [hget1] at h; dsimp only at h
      have hlenEq : b1.length = b2.length := hb.length_eq
      have hlt : idx < b1.length := (List.getElem?_eq_some_iff.mp hget1).1
      have hlt2 : idx < b2.length := hlenEq ▸ hlt
      have hget2 : b2[idx]? = some b2[idx] := List.getElem?_eq_getElem hlt2
      have hpair := (List.forall₂_iff_get.mp hb).2 idx hlt hlt2
      simp only [List.get_eq_getElem] at hpair
      have hp1Eq : b1[idx] = p1 := (List.getElem?_eq_some_iff.mp hget1).2
      rw [hp1Eq] at hpair
      rw [hget2]; dsimp only
      cases hrec : reorderBindings nms idxs b1 with
      | none => rw [hrec] at h; cases h
      | some rest1 =>
        rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨rest2, hrec2, hrelRest⟩ := reorderBindings_rel_se hb hrec
        rw [hrec2]
        exact ⟨(nm, b2[idx].2) :: rest2, rfl, .cons ⟨rfl, hpair.2⟩ hrelRest⟩

omit [Field F] [DecidableEq F] in
private theorem recordHead_order_rel_se {α : Type} {R : α → α → Prop}
    (head : RecordHead) {xs ys : List α} {d1 d2 : α}
    (hxy : List.Forall₂ R xs ys) (hd : R d1 d2) :
    List.Forall₂ R (head.order xs d1) (head.order ys d2) := by
  unfold RecordHead.order
  rw [hxy.length_eq]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi1 hi2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  cases hslot : (head.positions ys.length)[i]'(by simpa using hi1) with
  | none => exact hd
  | some idx =>
    by_cases hlt : idx < xs.length
    · have hltY : idx < ys.length := hxy.length_eq ▸ hlt
      have h1 : xs[idx]? = some xs[idx] := List.getElem?_eq_getElem hlt
      have h2 : ys[idx]? = some ys[idx] := List.getElem?_eq_getElem hltY
      simpa [h1, h2] using (List.forall₂_iff_get.mp hxy).2 idx hlt hltY
    · have hltY : ¬ idx < ys.length := by rw [← hxy.length_eq]; exact hlt
      have h1 : xs[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      have h2 : ys[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hltY)
      simpa [h1, h2] using hd

omit [Field F] [DecidableEq F] in
private theorem matchListWith_rel_se {α : Type} {h1 h2 : Heap F}
    {f1 f2 : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a v1 v2 o1, HeapValRel h1 h2 v1 v2 → f1 a v1 = .ok o1 →
      match o1 with
      | none => f2 a v2 = .ok none
      | some b1 => ∃ b2, f2 a v2 = .ok (some b2) ∧ EnvRel h1 h2 b1 b2) :
    ∀ {ps : List α} {vs1 vs2 : List (SourceValue F)} {o1 : Option (Environment F Nat)},
      List.Forall₂ (HeapValRel h1 h2) vs1 vs2 →
      matchListWith f1 ps vs1 = .ok o1 →
      match o1 with
      | none => matchListWith f2 ps vs2 = .ok none
      | some b1 => ∃ b2, matchListWith f2 ps vs2 = .ok (some b2) ∧ EnvRel h1 h2 b1 b2
  | [], [], [], o1, .nil, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨[], rfl, .nil⟩
  | [], _ :: _, _ :: _, o1, .cons _ _, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | _ :: _, [], [], o1, .nil, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | p :: ps, v1 :: vs1, v2 :: vs2, o1, .cons hhd htl, h => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hm1 : f1 p v1 with
    | error _ => rw [hm1] at h; cases h
    | ok om1 =>
      rw [hm1] at h
      have h1' := hf p v1 v2 om1 hhd hm1
      cases om1 with
      | none =>
        simp only [Except.ok.injEq] at h; subst h
        simp [h1']
      | some b1 =>
        obtain ⟨b2, hm2, hb12⟩ := h1'
        simp only [hm2]
        dsimp only at h
        cases hr1 : matchListWith f1 ps vs1 with
        | error _ => rw [hr1] at h; cases h
        | ok or1 =>
          rw [hr1] at h
          have hr' := matchListWith_rel_se hf htl hr1
          cases or1 with
          | none =>
            simp only [Except.ok.injEq] at h; subst h
            simp [hr']
          | some r1 =>
            obtain ⟨r2, hr2, hr12⟩ := hr'
            simp only [Except.ok.injEq] at h; subst h
            exact ⟨b2 ++ r2, by simp [hr2], EnvRel.append hb12 hr12⟩

omit [Field F] in
private theorem matchPatternWith_rel_se {h1 h2 : Heap F}
    {c1 c2 : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    (hc : ∀ nm t p, c1 nm t = .ok p → c2 nm t = .ok p) :
    ∀ {d1 d2 : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v1 v2 : SourceValue F} {o1 : Option (Environment F Nat)},
      d1 ≤ d2 →
      HeapValRel h1 h2 v1 v2 →
      matchPatternWith c1 d1 types h1 pat v1 = .ok o1 →
      match o1 with
      | none => matchPatternWith c2 d2 types h2 pat v2 = .ok none
      | some b1 => ∃ b2, matchPatternWith c2 d2 types h2 pat v2 = .ok (some b2) ∧ EnvRel h1 h2 b1 b2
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
          | error _ => rw [hlu] at h; cases h
          | ok body =>
            rw [hlu] at h; dsimp only at h
            rw [hc nm (ty.subst types) body hlu]; dsimp only
            exact matchPatternWith_rel_se hc (Nat.le_of_succ_le_succ hd) hvr h
  | d1, d2, types, .orElse left right layout, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind, pure, Except.pure, Except.map] at h ⊢
    cases hl1 : matchPatternWith c1 d1 types h1 left v1 with
    | error _ => rw [hl1] at h; cases h
    | ok ol1 =>
      rw [hl1] at h; dsimp only at h
      have hl' := matchPatternWith_rel_se hc hd hvr hl1
      cases ol1 with
      | some bl1 =>
        obtain ⟨bl2, hl2, hbl⟩ := hl'
        rw [hl2]; dsimp only at h ⊢
        cases hre1 : reorderBindings layout.names (List.range layout.names.length) bl1 with
        | none => rw [hre1] at h; cases h
        | some ord1 =>
          rw [hre1] at h; simp only [Except.ok.injEq] at h; subst h
          obtain ⟨ord2, hre2, hord⟩ := reorderBindings_rel_se hbl hre1
          exact ⟨ord2, by simp [hre2], hord⟩
      | none =>
        rw [hl']; dsimp only at h ⊢
        cases hr1 : matchPatternWith c1 d1 types h1 right v1 with
        | error _ => rw [hr1] at h; cases h
        | ok or1 =>
          rw [hr1] at h; dsimp only at h
          have hr' := matchPatternWith_rel_se hc hd hvr hr1
          cases or1 with
          | none =>
            rw [hr']; simp only [Except.ok.injEq] at h; subst h; rfl
          | some br1 =>
            obtain ⟨br2, hr2, hbr⟩ := hr'
            rw [hr2]; dsimp only at h ⊢
            cases hre1 : reorderBindings layout.names layout.rightOrder br1 with
            | none => rw [hre1] at h; cases h
            | some ord1 =>
              rw [hre1] at h; simp only [Except.ok.injEq] at h; subst h
              obtain ⟨ord2, hre2, hord⟩ := reorderBindings_rel_se hbr hre1
              exact ⟨ord2, by simp [hre2], hord⟩
  | d1, d2, types, .load pat, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind] at h ⊢
    cases hl1 : loadValue h1 v1 with
    | error _ => rw [hl1] at h; cases h
    | ok u1 =>
      rw [hl1] at h; dsimp only at h
      obtain ⟨u2, hl2, hur⟩ := loadValue_rel_se hvr hl1
      rw [hl2]; dsimp only
      exact matchPatternWith_rel_se hc hd hur h
  | d1, d2, types, .tuple ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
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
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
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
        exact matchListWith_rel_se (fun _ u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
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
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at h
          subst h; rw [← hlen]; simp only [h2, ↓reduceIte]
        · rw [← hlen]; simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          refine matchListWith_rel_se ?_ items h
          intro child u1 u2 o' hu ha
          cases child with
          | none => simp only [Except.ok.injEq] at ha; subst ha; exact ⟨[], rfl, .nil⟩
          | some sub => exact matchPatternWith_rel_se hc hd hu ha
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
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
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
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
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
private theorem selectArm_rel_se {w1 w2 : World F} {h1 h2 : Heap F}
    (hc : ∀ nm t p, w1.constant nm t = .ok p → w2.constant nm t = .ok p)
    (hd : w1.constDepth ≤ w2.constDepth)
    {types : Types} {v1 v2 : SourceValue F} (hvr : HeapValRel h1 h2 v1 v2) :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {b1 : Environment F Nat} {body : Aiur.Generic.Expr F},
      SourceSemantics.selectArm w1 types h1 v1 arms = .ok (some (b1, body)) →
      ∃ b2, SourceSemantics.selectArm w2 types h2 v2 arms = .ok (some (b2, body)) ∧
        EnvRel h1 h2 b1 b2 ∧ (∃ p, (p, body) ∈ arms)
  | [], _, _, h => by simp [SourceSemantics.selectArm, pure, Except.pure] at h
  | (pat, body0) :: rest, b1, body, h => by
    simp only [SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hm1 : w1.matchPattern types h1 pat v1 with
    | error _ => rw [hm1] at h; cases h
    | ok om1 =>
      rw [hm1] at h; dsimp only at h
      have hm' := matchPatternWith_rel_se hc hd hvr hm1
      cases om1 with
      | some bs1 =>
        obtain ⟨bs2, hm2, hbs⟩ := hm'
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hm2' : w2.matchPattern types h2 pat v2 = .ok (some bs2) := hm2
        rw [hm2']
        exact ⟨bs2, rfl, hbs, pat, List.mem_cons_self⟩
      | none =>
        have hm2' : w2.matchPattern types h2 pat v2 = .ok none := hm'
        rw [hm2']; dsimp only
        obtain ⟨bs2, hs2, hbs, p, hp⟩ := selectArm_rel_se hc hd hvr h
        exact ⟨bs2, hs2, hbs, p, List.mem_cons_of_mem _ hp⟩

omit [Field F] [DecidableEq F] in
private theorem projectValue_rel_se {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F} {idx : Nat}
    (hvr : HeapValRel h1 h2 v1 v2) (hp : projectValue v1 idx = .ok r1) :
    ∃ r2, projectValue v2 idx = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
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
private theorem sliceValue_rel_se {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    {start : Nat} {stop : Option Nat}
    (hvr : HeapValRel h1 h2 v1 v2) (hs : sliceValue v1 start stop = .ok r1) :
    ∃ r2, sliceValue v2 start stop = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
  | @tuple xs ys items =>
    simp only [sliceValue, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hs ⊢
    have hlen := items.length_eq
    by_cases hbad : (decide (start > stop.getD xs.length) || decide (stop.getD xs.length > xs.length)) = true
    · simp only [hbad, ↓reduceIte] at hs; cases hs
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hs
      subst hs; rw [← hlen]; simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, .tuple ?_⟩
      have hdrop : ∀ (n : Nat) {l1 l2 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          List.Forall₂ (HeapValRel h1 h2) (l1.drop n) (l2.drop n) := by
        intro n; induction n with
        | zero => intro _ _ h; exact h
        | succ k ih => intro _ _ h; cases h with | nil => exact .nil | cons _ tl => exact ih tl
      have htake : ∀ (n : Nat) {l1 l2 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          List.Forall₂ (HeapValRel h1 h2) (l1.take n) (l2.take n) := by
        intro n; induction n with
        | zero => intro _ _ _; exact .nil
        | succ k ih => intro _ _ h; cases h with | nil => exact .nil | cons hd tl => exact .cons hd (ih tl)
      exact htake _ (hdrop _ items)
  | field _ | construct _ | ptr _ _ _ _ _ =>
    simp [sliceValue, throw, throwThe, MonadExceptOf.throw] at hs

omit [Field F] [DecidableEq F] in
private theorem memberValue_rel_se {h1 h2 : Heap F} {types : Types} {field : FieldRef}
    {v1 v2 r1 : SourceValue F}
    (hvr : HeapValRel h1 h2 v1 v2) (hm : memberValue types field v1 = .ok r1) :
    ∃ r2, memberValue types field v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
  | @construct nm ct xs ys items =>
    simp only [memberValue, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hm ⊢
    have hlen := items.length_eq
    by_cases hbad : (nm != constructorName types (field.owner.getD (.named "$invalid" [])) ||
        ct != structConstructor || xs.length != field.arity) = true
    · simp only [hbad, ↓reduceIte] at hm; cases hm
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hm
      rw [← hlen]; simp only [hbad, Bool.false_eq_true, ↓reduceIte]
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
private theorem updateReplace_rel_se {h1 h2 : Heap F} {types : Types} :
    ∀ (path : UpdatePath) {b1 b2 rep1 rep2 r1 : SourceValue F},
      HeapValRel h1 h2 b1 b2 → HeapValRel h1 h2 rep1 rep2 →
      Update.replace types path b1 rep1 = some r1 →
      ∃ r2, Update.replace types path b2 rep2 = some r2 ∧ HeapValRel h1 h2 r1 r2
  | [], _, _, _, _, _, _, hrep, h => by
    simp only [Update.replace, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hrep⟩
  | step :: rest, b1, b2, rep1, rep2, r1, hb, hrep, h => by
    simp only [Update.replace, bind, Option.bind, pure] at h ⊢
    have hunpack : ∀ {v1 v2 : SourceValue F} {xs1 : List (SourceValue F)},
        HeapValRel h1 h2 v1 v2 → Update.unpack types step v1 = some xs1 →
        ∃ xs2, Update.unpack types step v2 = some xs2 ∧ List.Forall₂ (HeapValRel h1 h2) xs1 xs2 := by
      intro v1 v2 xs1 hv hu
      cases hown : step.owner with
      | none =>
        cases hv with
        | field _ | construct _ | ptr _ _ _ _ _ => simp [Update.unpack, hown] at hu
        | tuple hxs =>
          simp only [Update.unpack, hown] at hu ⊢
          rw [← hxs.length_eq]
          split at hu
          · simp only [Option.some.injEq] at hu; subst hu; exact ⟨_, by simp [*], hxs⟩
          · cases hu
      | some ty =>
        cases hv with
        | field _ | tuple _ | ptr _ _ _ _ _ => simp [Update.unpack, hown] at hu
        | construct hxs =>
          simp only [Update.unpack, hown] at hu ⊢
          rw [← hxs.length_eq]
          split at hu
          · simp only [Option.some.injEq] at hu; subst hu; exact ⟨_, by simp [*], hxs⟩
          · cases hu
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
              obtain ⟨v2', hr2, hrelV⟩ := updateReplace_rel_se rest hhd hrep hr1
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
private theorem updateValue_rel_se {h1 h2 : Heap F} {types : Types}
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
        | nil => simp only [Update.apply, Option.some.injEq] at hap; subst hap; exact ⟨b2, rfl, hbr⟩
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
            obtain ⟨b2', hrep2, hbr'⟩ := updateReplace_rel_se p hbr hr1 hrep1
            rw [hrep2]; dsimp only
            exact ih hbr' hrt hap
    cases hap1 : Update.apply types paths b1 r1s with
    | none => rw [hap1] at hu; cases hu
    | some res1 =>
      rw [hap1] at hu; simp only [Except.ok.injEq] at hu; subst hu
      obtain ⟨res2, hap2, hres⟩ := happly paths hb hreps hap1
      exact ⟨res2, by simp [hap2], hres⟩

private theorem builtin_rel_se {h1 h2 : Heap F} {op : Aiur.Generic.Builtin}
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
              refine ⟨rfl, (List.getElem?_eq_some_iff.mp h2a).1,
                (List.getElem?_eq_some_iff.mp h2b).1, eq, rfl, fun heq => ?_⟩
              exact HeapValRel.heapValueEq (hveq heq)
                (.ptr h1a h2a hta1 hta2 hva) (.ptr h1b h2b htb1 htb2 hvb)

mutual

private theorem evalExprN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 r1},
      ExprPredClosed pred types e →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      EvalExprN w1 depth types loc1 e h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalExprN w2 depth types loc2 e h2 r2 h2'
  | _, _, _, _, _, _, _, _, _, _, hsh, .literal =>
    ⟨.field _, _, Heap.Extends.refl _, Heap.Extends.refl _, .field _, hsh, .literal⟩
  | _, _, _, _, _, _, _, _, _, hEnv, hsh, .var hf => by
    obtain ⟨v2, hf2, hvr⟩ := hEnv.find? hf
    exact ⟨v2, _, Heap.Extends.refl _, Heap.Extends.refl _, hvr, hsh, .var hf2⟩
  | _, _, _, _, _, _, _, _, _, _, hsh, .global hlu hi hv => by
    obtain ⟨r2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn
        (exprPredClosed_of_constsToExpr hi) .nil hsh hv
    exact ⟨r2, h2', ext1, ext2, hvr, hsh', .global (hAgree.constant_mono _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .tuple xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨.tuple vs2, h2', ext1, ext2, .tuple hvs, hsh', .tuple ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .array xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨.tuple vs2, h2', ext1, ext2, .tuple hvs, hsh', .array ev2⟩
  | _, _, _, .repeat _ len, _, h1', _, _, hcl, hEnv, hsh, .repeat (value := v1) x => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    have hrep : List.Forall₂ (HeapValRel h1' h2') (List.replicate len v1) (List.replicate len v2) := by
      induction len with
      | zero => exact .nil
      | succ k ih => exact .cons hvr ih
    exact ⟨.tuple (List.replicate len v2), h2', ext1, ext2, .tuple hrep, hsh', .repeat ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .index x hp => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_se hvr hp
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .index ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .slice x hs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hs2, hrr⟩ := sliceValue_rel_se hvr hs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .slice ev2 hs2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .builtin xs ha => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    obtain ⟨r2, ha2, hrr⟩ := builtin_rel_se hvs ha
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .builtin ev2 ha2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .update xs hu => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    obtain ⟨r2, hu2, hrr⟩ := updateValue_rel_se hvs hu
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .update ev2 hu2⟩
  | _, _, _, .record head _, _, _, _, _, hcl, hEnv, hsh, .record xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨_, h2', ext1, ext2, .construct (recordHead_order_rel_se head hvs (.tuple .nil)), hsh',
      .record ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .member x hm => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hm2, hrr⟩ := memberValue_rel_se hvr hm
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .member ev2 hm2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .construct xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨_, h2', ext1, ext2, .construct hvs, hsh', .construct ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .constructAs xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨_, h2', ext1, ext2, .construct hvs, hsh', .constructAs ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .project x hp => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_se hvr hp
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .project ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .letValue hv hm hb => by
    obtain ⟨inp2, hm2, ext1a, ext2a, hvr, hshM, evV2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    obtain ⟨bs2, hm2', hbsRel⟩ :=
      matchPatternWith_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .letValue evV2 hm2' evB2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .store (input := inp1) (middle := hm1) hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨inp2, hm2, ext1, ext2, hvr, hshM, evV2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    have hsh' : ShadowHeap dDesc (hm1 ++ [inp1]) (hm2 ++ [inp2]) :=
      hshM.snoc_both (ShadowValRel.ofHeapValRel hvr)
    have hteq : inp1.type = inp2.type := hvr.type_eq
    have hvr' : HeapValRel (hm1 ++ [inp1]) (hm2 ++ [inp2])
        (.ptr inp1.type hm1.length) (.ptr inp2.type hm2.length) := by
      rw [← hteq]
      exact .ptr (by simp) (by simp) rfl hteq.symm
        (hvr.mono (Heap.Extends.snoc _ _) (Heap.Extends.snoc _ _))
    exact ⟨.ptr inp2.type hm2.length, hm2 ++ [inp2],
      ext1.trans (Heap.Extends.snoc _ _), ext2.trans (Heap.Extends.snoc _ _),
      hvr', hsh', .store evV2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .load hp hload => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨p2, h2', ext1, ext2, hvr, hsh', evP2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hp
    obtain ⟨r2, hload2, hrr⟩ := loadValue_rel_se hvr hload
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .load evP2 hload2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .hint (witness := w) hk ht => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨_, h2', ext1, ext2, _, hsh', evK2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hk
    exact ⟨w.toValue, h2', ext1, ext2, HeapValRel.ofConstant w, hsh',
      .hint evK2 (hAgree.typed_mono _ _ ht)⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .neg hx hop => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', evX2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hx
    cases hvr with
    | field _ => exact ⟨_, h2', ext1, ext2, by
        simp only [evalNeg, Except.ok.injEq] at hop; subst hop; exact .field _, hsh', .neg evX2 hop⟩
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalNeg] at hop
  | _, _, _, .binary op _ _, _, _, _, r1, hcl, hEnv, hsh, .binary hl hr hop => by
    obtain ⟨x2, hm2, ext1a, ext2a, hrx, hshM, evL2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hl
    obtain ⟨y2, h2', ext1b, ext2b, hry, hsh', evR2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM hr
    cases hrx with
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
    | field _ =>
      cases hry with
      | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
      | field _ =>
        have hres : ∃ f : F, r1 = Value.field f := by
          cases op <;> simp only [evalBinOp] at hop
          · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
          · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
          · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
          · split at hop
            · cases hop
            · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
        obtain ⟨f, hf⟩ := hres
        rw [hf] at hop ⊢
        exact ⟨.field f, h2', ext1a.trans ext1b, ext2a.trans ext2b, .field f, hsh',
          .binary evL2 evR2 hop⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .call hlt hargs hcal => by
    obtain ⟨vs2, hm2, ext1a, ext2a, hvs, hshM, evArgs2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnv hsh hargs
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evCal2⟩ :=
      ihFn _ hlt hcl.1 hvs hshM hcal
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .call hlt evArgs2 evCal2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .matchValue hs hsel hb => by
    obtain ⟨v2, hm2, ext1a, ext2a, hvr, hshM, evS2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hs
    obtain ⟨bs2, hsel2, hbsRel, p, hp⟩ :=
      selectArm_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hsel
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn (ExprPredClosedArms.of_mem hcl.2 hp) hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .matchValue evS2 hsel2 evB2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .block hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', evB2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hb
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .block evB2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .blockExit hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', evB2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hb
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .blockExit evB2⟩

private theorem evalArgsN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 vs1},
      ExprPredClosedList pred types es →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      EvalArgsN w1 depth types loc1 es h1 vs1 h1' →
      ∃ vs2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        List.Forall₂ (HeapValRel h1' h2') vs1 vs2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalArgsN w2 depth types loc2 es h2 vs2 h2'
  | _, _, _, _, _, _, _, _, _, _, hsh, .nil =>
    ⟨[], _, Heap.Extends.refl _, Heap.Extends.refl _, .nil, hsh, .nil⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .cons hh ht => by
    obtain ⟨v2, hm2, ext1a, ext2a, hrv, hshM, evH2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hh
    obtain ⟨vs2, h2', ext1b, ext2b, hrvs, hsh', evT2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM ht
    exact ⟨v2 :: vs2, h2', ext1a.trans ext1b, ext2a.trans ext2b,
      .cons (hrv.mono ext1b ext2b) hrvs, hsh', .cons evH2 evT2⟩

private theorem evalExitN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 target r1},
      ExprPredClosed pred types e →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      Backward.EvalExitN w1 depth types loc1 e h1 target r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        Backward.EvalExitN w2 depth types loc2 e h2 target r2 h2'
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .exit hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .exit ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .exitPayload hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .exitPayload ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromBlock hne hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hb
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromBlock hne ev2⟩
  | _, _, _, _, _, _, _, _, _, _, _, hsh, .fromGlobal hlu hi hv => by
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn
        (exprPredClosed_of_constsToExpr hi) .nil hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromGlobal (hAgree.constant_mono _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromTuple xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromTuple ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromArray xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromArray ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromRepeat hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromRepeat ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromIndex hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromIndex ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromSlice hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromSlice ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromBuiltin xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromBuiltin ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromUpdate xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromUpdate ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromRecord xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromRecord ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromMember hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromMember ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromConstruct xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromConstruct ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromConstructAs xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromConstructAs ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromProject hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromProject ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromLetValue hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromLetValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .letBody hv hm hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨inp2, hm2, ext1a, ext2a, hvr, hshM, evV2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    obtain ⟨bs2, hm2', hbsRel⟩ :=
      matchPatternWith_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .letBody evV2 hm2' evB2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromStore hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromStore ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromLoad hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromLoad ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromHint hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromHint ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromNeg hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromNeg ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .binaryLeft hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .binaryLeft ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .binaryRight hl hr => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨_, hm2, ext1a, ext2a, _, hshM, evL2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hl
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evR2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM hr
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .binaryRight evL2 evR2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromCall xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromCall ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromMatchValue hs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromMatchValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .matchBody hs hsel hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, hm2, ext1a, ext2a, hvr, hshM, evS2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hs
    obtain ⟨bs2, hsel2, hbsRel, p, hp⟩ :=
      selectArm_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hsel
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn (ExprPredClosedArms.of_mem hcl.2 hp) hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .matchBody evS2 hsel2 evB2⟩

private theorem evalArgsExitN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 target r1},
      ExprPredClosedList pred types es →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      Backward.EvalArgsExitN w1 depth types loc1 es h1 target r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        Backward.EvalArgsExitN w2 depth types loc2 es h2 target r2 h2'
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .head hh => by
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hh
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .head ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .tail hh ht => by
    obtain ⟨_, hm2, ext1a, ext2a, _, hshM, evH2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hh
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evT2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM ht
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .tail evH2 evT2⟩

end

/-- **Exact-Depth `HeapValRel` + `ShadowHeap` World Transport (`evalFnN_rel_shadow`):**
Whenever `w1` and `w2` agree on a callee-closed predicate `pred`, every `EvalFnN w1 depth`
evaluation on a symbol satisfying `pred` transports to `EvalFnN w2 depth` at the **exact same**
call depth `depth` (`+0` slack), preserving `HeapValRel` and `ShadowHeap`. -/
theorem evalFnN_rel_shadow {dDesc : DataByteListDesc} {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) :
    ∀ (depth : Nat) {nm : String} {args1 args2 : List (SourceValue F)}
      {h1 h1' h2 : Heap F} {r1 : SourceValue F},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 depth nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 depth nm args2 h2 r2 h2' := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro nm args1 args2 h1 h1' h2 r1 hpred hArgs hsh ev
    cases ev with
    | intro hprep hbody =>
      obtain ⟨hcl, loc2, hEnv, hprep2⟩ := hAgree.prepare_rel _ _ _ _ _ _ _ _ hpred hArgs hprep
      obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
        evalExprN_rel_shadow_aux hAgree depth (fun d' hd => ih d' hd) hcl hEnv hsh hbody
      exact ⟨r2, h2', ext1, ext2, hrr, hsh', .intro hprep2 ev2⟩
    | returned hprep hex =>
      obtain ⟨hcl, loc2, hEnv, hprep2⟩ := hAgree.prepare_rel _ _ _ _ _ _ _ _ hpred hArgs hprep
      obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
        evalExitN_rel_shadow_aux hAgree depth (fun d' hd => ih d' hd) hcl hEnv hsh hex
      exact ⟨r2, h2', ext1, ext2, hrr, hsh', .returned hprep2 ev2⟩

/-! ### 3.2 Decidable 2-Level Return-Safety Certificate (`RetShape`, `RetSafety`, `checkRetSafetyMap`) -/

/-- Decidable check that a core Aiur type contains only `.field` and `.tuple`
(zero `.ptr`, zero `.enum`). Any value of such a type is pointer-free and stream/D-free. -/
def coreTyFieldOnly : Aiur.Ty → Bool
  | .field => true
  | .tuple ts => coreTyFieldOnlyList ts
  | .ptr _ | .enum _ => false
where
  coreTyFieldOnlyList : List Aiur.Ty → Bool
    | [] => true
    | t :: ts => coreTyFieldOnly t && coreTyFieldOnlyList ts

omit [Field F] [DecidableEq F] in
theorem coreTyFieldOnlyList_iff (ts : List Aiur.Ty) :
    coreTyFieldOnly.coreTyFieldOnlyList ts = true ↔ ∀ t ∈ ts, coreTyFieldOnly t = true := by
  induction ts with
  | nil => simp [coreTyFieldOnly.coreTyFieldOnlyList]
  | cons a rest ih =>
    simp [coreTyFieldOnly.coreTyFieldOnlyList, ih]

omit [Field F] [DecidableEq F] in
theorem valNoStreamOrD_of_type_fieldOnly {d : DataByteListDesc} {h : Heap F} :
    ∀ {v : SourceValue F}, coreTyFieldOnly v.type = true → ValNoStreamOrD d h v
  | .field x, _ => .field x
  | .tuple vs, hty => by
    simp only [Value.type, coreTyFieldOnly, coreTyFieldOnlyList_iff] at hty
    refine .tuple ?_
    have aux : ∀ {l : List (SourceValue F)},
        (∀ x ∈ l, coreTyFieldOnly x.type = true → ValNoStreamOrD d h x) →
        (∀ t ∈ l.map Value.type, coreTyFieldOnly t = true) →
        ∀ x ∈ l, ValNoStreamOrD d h x := by
      intro l ih ht x hx
      exact ih x hx (ht x.type (List.mem_map.mpr ⟨x, hx, rfl⟩))
    exact aux (fun x hx htx =>
      have _ := List.sizeOf_lt_of_mem hx
      valNoStreamOrD_of_type_fieldOnly htx) hty
  | .ptr _ _, hty => by simp [Value.type, coreTyFieldOnly] at hty
  | .construct _ _ _, hty => by simp [coreTyFieldOnly] at hty
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hx
  all_goals omega

omit [Field F] [DecidableEq F] in
theorem valNoStreamOrD_of_constant_fieldOnly {d : DataByteListDesc} {h : Heap F}
    {enums : List Aiur.EnumDecl} {t : Aiur.Ty} {c : Constant F}
    (hfo : coreTyFieldOnly t = true) (ht : c.hasType enums t = true) :
    ValNoStreamOrD d h (c.toValue : SourceValue F) := by
  have hty : (c.toValue : SourceValue F).type = t := by
    simp only [Value.hasType, Bool.and_eq_true, decide_eq_true_eq] at ht
    simpa [Constant.toValue, Value.type_mapAddress] using ht.1
  exact valNoStreamOrD_of_type_fieldOnly (hty ▸ hfo)

/-- Decidable check that a nominal enum name is neither `Bytes::Stream` (`Lists::Node<UInt8::U8>`)
nor the eliminated byte-list enum `d.enumName` / `Prog::<d.enumName>`. -/
def enumNameSafeForNoD (d : DataByteListDesc) (nm : String) : Bool :=
  nm != Blake3Spec.byteStreamEnum && nm != d.enumName && nm != qualified d.enumName

omit [Field F] [DecidableEq F] in
theorem enumNameSafeForNoD_iff {d : DataByteListDesc} {nm : String} :
    enumNameSafeForNoD d nm = true ↔
      nm ≠ Blake3Spec.byteStreamEnum ∧ nm ≠ d.enumName ∧ nm ≠ qualified d.enumName := by
  simp [enumNameSafeForNoD, and_assoc]

/-- Pure field-only constant expression (no calls, loads, stores, constructors, or globals). -/
def exprFieldOnly : Aiur.Generic.Expr F → Bool
  | .literal _ => true
  | .tuple xs | .array xs => exprFieldOnlyList xs
  | .repeat x _ => exprFieldOnly x
  | _ => false
where
  exprFieldOnlyList : List (Aiur.Generic.Expr F) → Bool
    | [] => true
    | x :: xs => exprFieldOnly x && exprFieldOnlyList xs

mutual

theorem evalExprN_exprFieldOnly_safe {d : DataByteListDesc} {world : World F} {depth : Nat} :
    ∀ {types locals e h r h'},
      exprFieldOnly e = true →
      EvalExprN world depth types locals e h r h' →
      ValNoStreamOrD d h' r
  | _, _, _, _, _, _, _, .literal => .field _
  | _, _, _, _, _, _, hfo, .repeat hv => by
    simp only [exprFieldOnly] at hfo
    have h1 := evalExprN_exprFieldOnly_safe (d := d) hfo hv
    refine .tuple fun u hu => ?_
    rw [List.mem_replicate] at hu
    exact hu.2 ▸ h1
  | _, _, _, _, _, _, hfo, .tuple hargs => by
    simp only [exprFieldOnly] at hfo
    exact .tuple (evalArgsN_exprFieldOnly_safe hfo hargs)
  | _, _, _, _, _, _, hfo, .array hargs => by
    simp only [exprFieldOnly] at hfo
    exact .tuple (evalArgsN_exprFieldOnly_safe hfo hargs)
  | _, _, _, _, _, _, hfo, .var _ | _, _, _, _, _, _, hfo, .global _ _ _
  | _, _, _, _, _, _, hfo, .index _ _ | _, _, _, _, _, _, hfo, .slice _ _
  | _, _, _, _, _, _, hfo, .builtin _ _ | _, _, _, _, _, _, hfo, .update _ _
  | _, _, _, _, _, _, hfo, .record _ | _, _, _, _, _, _, hfo, .member _ _
  | _, _, _, _, _, _, hfo, .construct _ | _, _, _, _, _, _, hfo, .constructAs _
  | _, _, _, _, _, _, hfo, .project _ _ | _, _, _, _, _, _, hfo, .letValue _ _ _
  | _, _, _, _, _, _, hfo, .store _ | _, _, _, _, _, _, hfo, .load _ _
  | _, _, _, _, _, _, hfo, .hint _ _ | _, _, _, _, _, _, hfo, .neg _ _
  | _, _, _, _, _, _, hfo, .binary _ _ _ | _, _, _, _, _, _, hfo, .call _ _ _
  | _, _, _, _, _, _, hfo, .matchValue _ _ _ | _, _, _, _, _, _, hfo, .block _
  | _, _, _, _, _, _, hfo, .blockExit _ => by
    simp [exprFieldOnly] at hfo

theorem evalArgsN_exprFieldOnly_safe {d : DataByteListDesc} {world : World F} {depth : Nat} :
    ∀ {types locals es h vs h'},
      exprFieldOnly.exprFieldOnlyList es = true →
      EvalArgsN world depth types locals es h vs h' →
      ∀ u ∈ vs, ValNoStreamOrD d h' u
  | _, _, _, _, _, _, _, .nil => fun _ hu => nomatch hu
  | _, _, _, _, _, _, hfo, .cons hh ht => by
    simp only [exprFieldOnly.exprFieldOnlyList, Bool.and_eq_true] at hfo
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact (evalExprN_exprFieldOnly_safe hfo.1 hh).mono ht.heap_extends
    · exact evalArgsN_exprFieldOnly_safe hfo.2 ht u hu'

end

end WorldTransportAndRetSafety

section RetSafetyNoField

variable {F : Type}

/-- Tuple-aware abstract safety shape for return-safety checking (`RetShape`):
tracks `.safe` (`ValNoStreamOrD`), `.tuple` with component shapes (e.g., `IxVMIO::stream_step`
returning `(Field, Field, Bytes::Stream)` as `.tuple [.safe, .safe, .unknown]`), and `.unknown`. -/
inductive RetShape where
  | unknown : RetShape
  | safe : RetShape
  | tuple : List RetShape → RetShape
  deriving Repr

/-- Decidable check whether a `RetShape` guarantees `ValNoStreamOrD` as a whole. -/
def RetShape.isSafe : RetShape → Bool
  | .safe => true
  | .tuple shs => isSafeList shs
  | .unknown => false
where
  isSafeList : List RetShape → Bool
    | [] => true
    | s :: ss => s.isSafe && isSafeList ss

mutual

/-- Semantic interpretation of `RetShape` on a `SourceValue F` (structurally recursive). -/
def ValShapeSafe (d : DataByteListDesc) (h : Heap F) : RetShape → SourceValue F → Prop
  | .unknown, _ => True
  | .safe, v => ValNoStreamOrD d h v
  | .tuple shs, .tuple vs => ValShapeSafeList d h shs vs
  | .tuple _, _ => False

def ValShapeSafeList (d : DataByteListDesc) (h : Heap F) :
    List RetShape → List (SourceValue F) → Prop
  | [], [] => True
  | s :: ss, v :: vs => ValShapeSafe d h s v ∧ ValShapeSafeList d h ss vs
  | _, _ => False

end

theorem ValShapeSafeList_iff_forall₂ {d : DataByteListDesc} {h : Heap F} :
    ∀ {shs : List RetShape} {vs : List (SourceValue F)},
      ValShapeSafeList d h shs vs ↔ List.Forall₂ (ValShapeSafe d h) shs vs
  | [], [] => by simp [ValShapeSafeList]
  | [], _ :: _ => by simp [ValShapeSafeList]
  | _ :: _, [] => by simp [ValShapeSafeList]
  | s :: ss, v :: vs => by
    simp [ValShapeSafeList, ValShapeSafeList_iff_forall₂]

theorem ValShapeSafe_tuple_iff {d : DataByteListDesc} {h : Heap F}
    {shs : List RetShape} {v : SourceValue F} :
    ValShapeSafe d h (.tuple shs) v ↔ ∃ vs, v = .tuple vs ∧ List.Forall₂ (ValShapeSafe d h) shs vs := by
  cases v with
  | tuple vs => simp [ValShapeSafe, ValShapeSafeList_iff_forall₂]
  | field _ | ptr _ _ | construct _ _ _ => simp [ValShapeSafe]

mutual

theorem ValShapeSafe.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {sh : RetShape} {v : SourceValue F}, ValShapeSafe d h sh v → ValShapeSafe d h' sh v
  | .unknown, _, _ => trivial
  | .safe, _, hv => ValNoStreamOrD.mono ext hv
  | .tuple _, .tuple _, hv => ValShapeSafeList.mono ext hv
  | .tuple _, .field _, hv | .tuple _, .ptr _ _, hv | .tuple _, .construct _ _ _, hv => hv

theorem ValShapeSafeList.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {shs : List RetShape} {vs : List (SourceValue F)},
      ValShapeSafeList d h shs vs → ValShapeSafeList d h' shs vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨ValShapeSafe.mono ext h1, ValShapeSafeList.mono ext h2⟩
  | [], _ :: _, hv | _ :: _, [], hv => hv

end

theorem RetShape.isSafeList_iff (shs : List RetShape) :
    RetShape.isSafe.isSafeList shs = true ↔ ∀ s ∈ shs, s.isSafe = true := by
  induction shs with
  | nil => simp [RetShape.isSafe.isSafeList]
  | cons a rest ih => simp [RetShape.isSafe.isSafeList, ih]

mutual

theorem ValShapeSafe.toNoStreamOrD {d : DataByteListDesc} {h : Heap F} :
    ∀ {sh : RetShape} {v : SourceValue F},
      sh.isSafe = true → ValShapeSafe d h sh v → ValNoStreamOrD d h v
  | .unknown, _, hs, _ => by simp [RetShape.isSafe] at hs
  | .safe, _, _, hv => hv
  | .tuple _, .tuple _, hs, hv =>
    .tuple (ValShapeSafeList.toNoStreamOrD (by simpa [RetShape.isSafe] using hs) hv)
  | .tuple _, .field _, _, hv | .tuple _, .ptr _ _, _, hv | .tuple _, .construct _ _ _, _, hv =>
    False.elim hv

theorem ValShapeSafeList.toNoStreamOrD {d : DataByteListDesc} {h : Heap F} :
    ∀ {shs : List RetShape} {vs : List (SourceValue F)},
      RetShape.isSafe.isSafeList shs = true → ValShapeSafeList d h shs vs →
      ∀ u ∈ vs, ValNoStreamOrD d h u
  | [], [], _, _ => fun _ hu => nomatch hu
  | _ :: _, _ :: _, hs, ⟨h1, h2⟩ => by
    simp only [RetShape.isSafe.isSafeList, Bool.and_eq_true] at hs
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ValShapeSafe.toNoStreamOrD hs.1 h1
    · exact ValShapeSafeList.toNoStreamOrD hs.2 h2 u hu'
  | [], _ :: _, _, hv | _ :: _, [], _, hv => False.elim hv

end

/-- Subsumption check `a.le b = true` (`ValShapeSafe d h a v → ValShapeSafe d h b v`). -/
def RetShape.le : RetShape → RetShape → Bool
  | _, .unknown => true
  | a, .safe => a.isSafe
  | .tuple xs, .tuple ys => leList xs ys
  | _, _ => false
where
  leList : List RetShape → List RetShape → Bool
    | [], [] => true
    | x :: xs, y :: ys => x.le y && leList xs ys
    | _, _ => false

mutual

theorem ValShapeSafe.of_le {d : DataByteListDesc} {h : Heap F} :
    ∀ {a b : RetShape} {v : SourceValue F},
      a.le b = true → ValShapeSafe d h a v → ValShapeSafe d h b v
  | _, .unknown, _, _, _ => trivial
  | a, .safe, _, hle, hv => hv.toNoStreamOrD (by simpa [RetShape.le] using hle)
  | .tuple _, .tuple _, .tuple _, hle, hv =>
    ValShapeSafeList.of_le (by simpa [RetShape.le] using hle) hv
  | .tuple _, .tuple _, .field _, _, hv | .tuple _, .tuple _, .ptr _ _, _, hv
  | .tuple _, .tuple _, .construct _ _ _, _, hv => False.elim hv
  | .unknown, .tuple _, _, hle, _ | .safe, .tuple _, _, hle, _ => by simp [RetShape.le] at hle

theorem ValShapeSafeList.of_le {d : DataByteListDesc} {h : Heap F} :
    ∀ {xs ys : List RetShape} {vs : List (SourceValue F)},
      RetShape.le.leList xs ys = true → ValShapeSafeList d h xs vs → ValShapeSafeList d h ys vs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, hle, ⟨h1, h2⟩ => by
    simp only [RetShape.le.leList, Bool.and_eq_true] at hle
    exact ⟨ValShapeSafe.of_le hle.1 h1, ValShapeSafeList.of_le hle.2 h2⟩
  | [], _ :: _, _, hle, _ | _ :: _, [], _, hle, _ => by simp [RetShape.le.leList] at hle
  | [], [], _ :: _, _, hv | _ :: _, _ :: _, [], _, hv => False.elim hv

end

end RetSafetyNoField

section RetSafetyProof

variable {F : Type} [Field F] [DecidableEq F]

/-- Greatest lower bound (join of branch guarantees) of two `RetShape`s. -/
def RetShape.meet : RetShape → RetShape → RetShape
  | .safe, .safe => .safe
  | .safe, .tuple ys => if (RetShape.tuple ys).isSafe then .safe else .unknown
  | .tuple xs, .safe => if (RetShape.tuple xs).isSafe then .safe else .unknown
  | .tuple xs, .tuple ys =>
    if xs.length == ys.length then .tuple (meetList xs ys)
    else if (RetShape.tuple xs).isSafe && (RetShape.tuple ys).isSafe then .safe
    else .unknown
  | _, _ => .unknown
where
  meetList : List RetShape → List RetShape → List RetShape
    | x :: xs, y :: ys => x.meet y :: meetList xs ys
    | _, _ => []

omit [Field F] [DecidableEq F] in
theorem RetShape.le_meet_left : ∀ a b : RetShape, a.le (a.meet b) = true
  | .unknown, _ => by simp [RetShape.meet, RetShape.le]
  | .safe, .unknown => by simp [RetShape.meet, RetShape.le]
  | .safe, .safe => by simp [RetShape.meet, RetShape.le, RetShape.isSafe]
  | .safe, .tuple ys => by
    simp only [RetShape.meet]
    split <;> simp [RetShape.le, RetShape.isSafe]
  | .tuple xs, .unknown => by simp [RetShape.meet, RetShape.le]
  | .tuple xs, .safe => by
    simp only [RetShape.meet]
    split
    · next hs => simpa [RetShape.le] using hs
    · simp [RetShape.le]
  | .tuple xs, .tuple ys => by
    simp only [RetShape.meet]
    split
    · next hlen =>
      simp only [beq_iff_eq] at hlen
      simp only [RetShape.le]
      have aux : ∀ {l1 l2 : List RetShape},
          (∀ x ∈ l1, ∀ y : RetShape, x.le (x.meet y) = true) →
          l1.length = l2.length →
          RetShape.le.leList l1 (RetShape.meet.meetList l1 l2) = true := by
        intro l1 l2 ih hl
        induction l1 generalizing l2 with
        | nil => cases l2 <;> simp [RetShape.meet.meetList, RetShape.le.leList] at hl ⊢
        | cons x xs ihr =>
          cases l2 with
          | nil => simp at hl
          | cons y ys =>
            simp only [RetShape.meet.meetList, RetShape.le.leList, Bool.and_eq_true]
            exact ⟨ih x List.mem_cons_self y,
              ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha)) (by simpa using hl)⟩
      exact aux (fun x hx y =>
        have _ := List.sizeOf_lt_of_mem hx
        RetShape.le_meet_left x y) hlen
    · split
      · next hs =>
        simp only [Bool.and_eq_true] at hs
        simpa [RetShape.le] using hs.1
      · simp [RetShape.le]
termination_by a => sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] [DecidableEq F] in
theorem RetShape.le_meet_right : ∀ a b : RetShape, b.le (a.meet b) = true
  | .unknown, _ => by simp [RetShape.meet, RetShape.le]
  | .safe, .unknown => by simp [RetShape.meet, RetShape.le]
  | .safe, .safe => by simp [RetShape.meet, RetShape.le, RetShape.isSafe]
  | .safe, .tuple ys => by
    simp only [RetShape.meet]
    split
    · next hs => simpa [RetShape.le] using hs
    · simp [RetShape.le]
  | .tuple xs, .unknown => by simp [RetShape.meet, RetShape.le]
  | .tuple xs, .safe => by
    simp only [RetShape.meet]
    split <;> simp [RetShape.le, RetShape.isSafe]
  | .tuple xs, .tuple ys => by
    simp only [RetShape.meet]
    split
    · next hlen =>
      simp only [beq_iff_eq] at hlen
      simp only [RetShape.le]
      have aux : ∀ {l1 l2 : List RetShape},
          (∀ x ∈ l1, ∀ y : RetShape, y.le (x.meet y) = true) →
          l1.length = l2.length →
          RetShape.le.leList l2 (RetShape.meet.meetList l1 l2) = true := by
        intro l1 l2 ih hl
        induction l1 generalizing l2 with
        | nil =>
          cases l2 with
          | nil => simp [RetShape.meet.meetList, RetShape.le.leList]
          | cons _ _ => simp at hl
        | cons x xs ihr =>
          cases l2 with
          | nil => simp at hl
          | cons y ys =>
            simp only [RetShape.meet.meetList, RetShape.le.leList, Bool.and_eq_true]
            exact ⟨ih x List.mem_cons_self y,
              ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha)) (by simpa using hl)⟩
      exact aux (fun x hx y =>
        have _ := List.sizeOf_lt_of_mem hx
        RetShape.le_meet_right x y) hlen
    · split
      · next hs =>
        simp only [Bool.and_eq_true] at hs
        simpa [RetShape.le] using hs.2
      · simp [RetShape.le]
termination_by a => sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Return-safety specification for a callable symbol:
- `none`: no guarantee
- `cond`: if all arguments satisfy `ValNoStreamOrD`, the return value satisfies `ValNoStreamOrD`
- `uncond sh`: unconditionally returns a value satisfying `ValShapeSafe d h' sh`
- `both sh`: satisfies BOTH `uncond sh` AND `cond`. -/
inductive RetSafety where
  | none : RetSafety
  | cond : RetSafety
  | uncond : RetShape → RetSafety
  | both : RetShape → RetSafety
  deriving Repr

/-- Variables guaranteed to be bound whenever `matchPatternWith` succeeds on `p`. -/
def patGuaranteedBinds : Aiur.Generic.Pattern F → List String
  | .bind x => [x]
  | .load p => patGuaranteedBinds p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps =>
      patGuaranteedBindsList ps
  | _ => []
where
  patGuaranteedBindsList : List (Aiur.Generic.Pattern F) → List String
    | [] => []
    | p :: ps => patGuaranteedBinds p ++ patGuaranteedBindsList ps

/-- Simple pattern with no `.global`, `.orElse`, or `.record`, whose every emitted binding
name is in `patSimpleNames p`. -/
def patSimple : Aiur.Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .load p | .repeat p _ => patSimple p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps => patSimpleList ps
  | .global _ _ | .orElse _ _ _ | .record _ _ => false
where
  patSimpleList : List (Aiur.Generic.Pattern F) → Bool
    | [] => true
    | p :: ps => patSimple p && patSimpleList ps

def patSimpleNames : Aiur.Generic.Pattern F → List String
  | .bind x => [x]
  | .load p | .repeat p _ => patSimpleNames p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps => patSimpleNamesList ps
  | _ => []
where
  patSimpleNamesList : List (Aiur.Generic.Pattern F) → List String
    | [] => []
    | p :: ps => patSimpleNames p ++ patSimpleNamesList ps

/-- Environment safety invariant: every `(x, sh)` entry looked up in `env` is respected by
`locals.find? (·.1 == x)`. -/
def EnvShapeSafe (d : DataByteListDesc) (h : Heap F)
    (env : List (String × RetShape)) (locals : Environment F Nat) : Prop :=
  ∀ x sh v, env.lookup x = some sh →
    locals.find? (·.1 == x) = some (x, v) →
    ValShapeSafe d h sh v

omit [Field F] [DecidableEq F] in
theorem EnvShapeSafe.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h')
    {env : List (String × RetShape)} {locals : Environment F Nat}
    (hEnv : EnvShapeSafe d h env locals) : EnvShapeSafe d h' env locals :=
  fun x sh v hl hf => (hEnv x sh v hl hf).mono ext

omit [Field F] [DecidableEq F] in
private theorem lookup_append_se {α : Type} {l1 l2 : List (String × α)} {x : String} :
    (l1 ++ l2).lookup x = match l1.lookup x with | some v => some v | none => l2.lookup x := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, List.lookup]
    by_cases hkx : (x == k) = true
    · simp [hkx]
    · simp [hkx, ih]

omit [Field F] [DecidableEq F] in
private theorem find?_append_se {l1 l2 : Environment F Nat} {x : String} :
    (l1 ++ l2).find? (·.1 == x) =
      match l1.find? (·.1 == x) with | some v => some v | none => l2.find? (·.1 == x) := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, List.find?]
    cases p.1 == x <;> simp [ih]

omit [Field F] [DecidableEq F] in
private theorem lookup_map_const_se {α : Type} (c : α) (xs : List String) (x : String) :
    (xs.map fun k => (k, c)).lookup x = if x ∈ xs then some c else none := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbf : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
      simp [hbf, hxa, ih]

omit [Field F] [DecidableEq F] in
private theorem lookup_map_snd_se {α β : Type} (f : α → β) (l : List (String × α)) (x : String) :
    (l.map fun (k, v) => (k, f v)).lookup x = (l.lookup x).map f := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, List.lookup]
    by_cases hxk : (x == k) = true
    · simp [hxk]
    · simp [hxk, ih]

omit [Field F] [DecidableEq F] in
private theorem loadValue_valNoStreamOrD {d : DataByteListDesc} {h : Heap F}
    {v u : SourceValue F} (hv : ValNoStreamOrD d h v) (hl : loadValue h v = .ok u) :
    ValNoStreamOrD d h u := by
  cases hv with
  | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hl
  | ptr _ hget hty hu =>
    simp [loadValue, hget, hty] at hl
    subst hl; exact hu

omit [Field F] [DecidableEq F] in
private theorem matchListWith_valNoStreamOrD {α : Type} {d : DataByteListDesc} {h : Heap F}
    {f : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a v bs, ValNoStreamOrD d h v → f a v = .ok (some bs) →
      ∀ p ∈ bs, ValNoStreamOrD d h p.2) :
    ∀ {ps : List α} {vs : List (SourceValue F)} {bs : Environment F Nat},
      (∀ v ∈ vs, ValNoStreamOrD d h v) →
      matchListWith f ps vs = .ok (some bs) →
      ∀ p ∈ bs, ValNoStreamOrD d h p.2
  | [], [], bs, _, hm => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hp; cases hp
  | [], _ :: _, _, _, hm | _ :: _, [], _, _, hm => by
    simp [matchListWith, pure, Except.pure] at hm
  | a :: as, v :: vs, bs, hvs, hm => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm
    cases h1 : f a v with
    | error _ => rw [h1] at hm; cases hm
    | ok o1 =>
      rw [h1] at hm
      cases o1 with
      | none => simp at hm
      | some b1 =>
        dsimp only at hm
        cases h2 : matchListWith f as vs with
        | error _ => rw [h2] at hm; cases hm
        | ok o2 =>
          rw [h2] at hm
          cases o2 with
          | none => simp at hm
          | some b2 =>
            simp only [Except.ok.injEq, Option.some.injEq] at hm; subst hm
            intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hf a v b1 (hvs v List.mem_cons_self) h1 p hp1
            · exact matchListWith_valNoStreamOrD hf
                (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) h2 p hp2

omit [Field F] in
private theorem matchPatternWith_valNoStreamOrD {d : DataByteListDesc} {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)} :
    ∀ {depth : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v : SourceValue F} {bs : Environment F Nat},
      ValNoStreamOrD d h v →
      matchPatternWith c depth types h pat v = .ok (some bs) →
      ∀ p ∈ bs, ValNoStreamOrD d h p.2
  | _, _, .literal x, v, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field y =>
      by_cases hxy : x = y
      · simp [Aiur.Pattern.bindings, hxy] at hm; subst hm; intro _ hp; cases hp
      · simp [Aiur.Pattern.bindings, hxy] at hm
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
  | _, _, .wildcard, _, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hp; cases hp
  | _, _, .bind nm, _, _, hv, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro p hp; simp at hp; rcases hp with rfl; exact hv
  | depth, types, .global nm ann, v, bs, hv, hm => by
    cases ann with
    | none => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at hm
    | some ty =>
      cases depth with
      | zero => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at hm
      | succ d' =>
        simp only [matchPatternWith, bind, Except.bind] at hm
        cases hlu : c nm (ty.subst types) with
        | error _ => rw [hlu] at hm; cases hm
        | ok body =>
          rw [hlu] at hm; dsimp only at hm
          exact matchPatternWith_valNoStreamOrD hv hm
  | depth, types, .orElse left right layout, v, bs, hv, hm => by
    simp only [matchPatternWith, bind, Except.bind, pure, Except.pure, Except.map] at hm
    have hre : ∀ (names : List String) (positions : List Nat) {b0 out : Environment F Nat},
        (∀ p ∈ b0, ValNoStreamOrD d h p.2) →
        reorderBindings names positions b0 = some out →
        ∀ p ∈ out, ValNoStreamOrD d h p.2 := by
      intro names
      induction names with
      | nil =>
        intro pos b0 out _ hro
        cases pos with
        | nil => simp only [reorderBindings, Option.some.injEq] at hro; subst hro; intro _ hp; cases hp
        | cons _ _ => simp [reorderBindings] at hro
      | cons nm nms ih =>
        intro pos b0 out hb0 hro
        cases pos with
        | nil => simp [reorderBindings] at hro
        | cons idx idxs =>
          simp only [reorderBindings, bind, Option.bind, pure] at hro
          cases hg : b0[idx]? with
          | none => rw [hg] at hro; cases hro
          | some e =>
            rw [hg] at hro; dsimp only at hro
            cases hr : reorderBindings nms idxs b0 with
            | none => rw [hr] at hro; cases hro
            | some rs =>
              rw [hr] at hro; simp only [Option.some.injEq] at hro; subst hro
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hb0 e (List.mem_of_getElem? hg)
              · exact ih idxs hb0 hr p hp'
    cases hl : matchPatternWith c depth types h left v with
    | error _ => rw [hl] at hm; cases hm
    | ok ol =>
      rw [hl] at hm; dsimp only at hm
      cases ol with
      | some bl =>
        simp only at hm
        cases hro : reorderBindings layout.names (List.range layout.names.length) bl with
        | none => rw [hro] at hm; cases hm
        | some ord =>
          rw [hro] at hm; simp only [Except.ok.injEq, Option.some.injEq] at hm; subst hm
          exact hre _ _ (matchPatternWith_valNoStreamOrD hv hl) hro
      | none =>
        cases hr : matchPatternWith c depth types h right v with
        | error _ => rw [hr] at hm; cases hm
        | ok or_ =>
          rw [hr] at hm
          cases or_ with
          | none => simp at hm
          | some br =>
            dsimp only [Except.map, Functor.map] at hm
            cases hro : reorderBindings layout.names layout.rightOrder br with
            | none => rw [hro] at hm; cases hm
            | some ord =>
              rw [hro] at hm; simp only [Except.ok.injEq, Option.some.injEq] at hm; subst hm
              exact hre _ _ (matchPatternWith_valNoStreamOrD hv hr) hro
  | depth, types, .load pat, v, bs, hv, hm => by
    simp only [matchPatternWith, bind, Except.bind] at hm
    cases hl : loadValue h v with
    | error _ => rw [hl] at hm; cases hm
    | ok u =>
      rw [hl] at hm; dsimp only at hm
      exact matchPatternWith_valNoStreamOrD (loadValue_valNoStreamOrD hv hl) hm
  | depth, types, .tuple ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.tuple_inv hm
  | depth, types, .array ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.tuple_inv hm
  | depth, types, .repeat pat n, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun _ u b hu hmu => matchPatternWith_valNoStreamOrD hu hmu)
          hv.tuple_inv hm
  | depth, types, .record head ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · split at hm
        · simp at hm
        · refine matchListWith_valNoStreamOrD (fun child u b hu hmu => ?_) hv.construct_inv.2.2 hm
          cases child with
          | none =>
            simp only [Except.ok.injEq, Option.some.injEq] at hmu
            subst hmu; intro _ hp; cases hp
          | some pat =>
            have _ := List.sizeOf_lt_of_mem pat.property
            exact matchPatternWith_valNoStreamOrD hu hmu
  | depth, types, .construct t c0 ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.construct_inv.2.2 hm
  | depth, types, .constructAs params t c0 ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.construct_inv.2.2 hm
termination_by depth _ pat => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] in
private theorem patGuaranteedBinds_list_aux {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    {depth : Nat} {types : Types}
    {l : List (Aiur.Generic.Pattern F)} {us : List (SourceValue F)} {b : Environment F Nat}
    (ih : ∀ p ∈ l, ∀ u b0, matchPatternWith c depth types h p u = .ok (some b0) →
      ∀ x ∈ patGuaranteedBinds p, (b0.find? (·.1 == x)).isSome)
    (hml : matchListWith (fun p u => matchPatternWith c depth types h p u) l us = .ok (some b)) :
    ∀ x ∈ patGuaranteedBinds.patGuaranteedBindsList l, (b.find? (·.1 == x)).isSome := by
  induction l generalizing us b with
  | nil => intro _ hx; cases hx
  | cons a rest ihr =>
    cases us with
    | nil => simp [matchListWith, pure, Except.pure] at hml
    | cons u us' =>
      simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
      cases h1 : matchPatternWith c depth types h a u with
      | error _ => rw [h1] at hml; cases hml
      | ok o1 =>
        rw [h1] at hml
        cases o1 with
        | none => simp at hml
        | some b1 =>
          dsimp only at hml
          cases h2 : matchListWith (fun p u => matchPatternWith c depth types h p u) rest us' with
          | error _ => rw [h2] at hml; cases hml
          | ok o2 =>
            rw [h2] at hml
            cases o2 with
            | none => simp at hml
            | some b2 =>
              simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
              intro x hx
              rw [find?_append_se]
              rcases List.mem_append.mp hx with hx1 | hx2
              · have hs1 := ih a List.mem_cons_self u b1 h1 x hx1
                cases hf1 : b1.find? (·.1 == x) with
                | none => simp [hf1] at hs1
                | some _ => simp
              · have hs2 := ihr (fun q hq => ih q (List.mem_cons_of_mem _ hq)) h2 x hx2
                cases hf1 : b1.find? (·.1 == x) with
                | some _ => simp
                | none => exact hs2

omit [Field F] in
private theorem patGuaranteedBinds_bound {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)} :
    ∀ {depth : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v : SourceValue F} {bs : Environment F Nat},
      matchPatternWith c depth types h pat v = .ok (some bs) →
      ∀ x ∈ patGuaranteedBinds pat, (bs.find? (·.1 == x)).isSome
  | _, _, .bind nm, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro x hx; simp [patGuaranteedBinds] at hx; subst hx; simp
  | _, _, .load pat, v, _, hm => by
    simp only [matchPatternWith, bind, Except.bind] at hm
    cases hl : loadValue h v with
    | error _ => rw [hl] at hm; cases hm
    | ok u =>
      rw [hl] at hm; dsimp only at hm
      simpa [patGuaranteedBinds] using patGuaranteedBinds_bound hm
  | depth, types, .tuple ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | depth, types, .array ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | depth, types, .construct t c0 ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | depth, types, .constructAs params t c0 ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | _, _, .literal _, _, _, _ | _, _, .wildcard, _, _, _ | _, _, .global _ _, _, _, _
  | _, _, .orElse _ _ _, _, _, _ | _, _, .repeat _ _, _, _, _ | _, _, .record _ _, _, _, _ => by
    intro _ hx; cases hx
termination_by depth _ pat => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] in
private theorem patSimple_list_aux {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    {depth : Nat} {types : Types}
    {l : List (Aiur.Generic.Pattern F)} {us : List (SourceValue F)} {b : Environment F Nat}
    (ih : ∀ q ∈ l, ∀ u b0, patSimple q = true →
      matchPatternWith c depth types h q u = .ok (some b0) →
      ∀ p ∈ b0, p.1 ∈ patSimpleNames q)
    (hsl : patSimple.patSimpleList l = true)
    (hml : matchListWith (fun q u => matchPatternWith c depth types h q u) l us = .ok (some b)) :
    ∀ p ∈ b, p.1 ∈ patSimpleNames.patSimpleNamesList l := by
  induction l generalizing us b with
  | nil =>
    cases us with
    | nil =>
      simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
      subst hml; intro _ hp; cases hp
    | cons _ _ => simp [matchListWith, pure, Except.pure] at hml
  | cons a rest ihr =>
    simp only [patSimple.patSimpleList, Bool.and_eq_true] at hsl
    cases us with
    | nil => simp [matchListWith, pure, Except.pure] at hml
    | cons u us' =>
      simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
      cases h1 : matchPatternWith c depth types h a u with
      | error _ => rw [h1] at hml; cases hml
      | ok o1 =>
        rw [h1] at hml
        cases o1 with
        | none => simp at hml
        | some b1 =>
          dsimp only at hml
          cases h2 : matchListWith (fun q u => matchPatternWith c depth types h q u) rest us' with
          | error _ => rw [h2] at hml; cases hml
          | ok o2 =>
            rw [h2] at hml
            cases o2 with
            | none => simp at hml
            | some b2 =>
              simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact List.mem_append_left _ (ih a List.mem_cons_self u b1 hsl.1 h1 p hp1)
              · exact List.mem_append_right _
                  (ihr (fun q hq => ih q (List.mem_cons_of_mem _ hq)) hsl.2 h2 p hp2)

omit [Field F] in
private theorem patSimple_mem_names {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)} :
    ∀ {depth : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v : SourceValue F} {bs : Environment F Nat},
      patSimple pat = true →
      matchPatternWith c depth types h pat v = .ok (some bs) →
      ∀ p ∈ bs, p.1 ∈ patSimpleNames pat
  | _, _, .literal x, v, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field y =>
      by_cases hxy : x = y
      · simp [Aiur.Pattern.bindings, hxy] at hm; subst hm; intro _ hp; cases hp
      · simp [Aiur.Pattern.bindings, hxy] at hm
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
  | _, _, .wildcard, _, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hp; cases hp
  | _, _, .bind nm, _, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro p hp; simp at hp; subst hp; simp [patSimpleNames]
  | _, _, .load pat, v, _, hs, hm => by
    simp only [matchPatternWith, bind, Except.bind] at hm
    simp only [patSimple] at hs
    cases hl : loadValue h v with
    | error _ => rw [hl] at hm; cases hm
    | ok u =>
      rw [hl] at hm; dsimp only at hm
      simpa [patSimpleNames] using patSimple_mem_names hs hm
  | depth, types, .repeat pat n, v, bs, hs, hm => by
    simp only [patSimple] at hs
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · have aux : ∀ {m : List Unit} {us : List (SourceValue F)} {b : Environment F Nat},
            matchListWith (fun _ u => matchPatternWith c depth types h pat u) m us = .ok (some b) →
            ∀ p ∈ b, p.1 ∈ patSimpleNames pat := by
          intro m us b hml
          induction m generalizing us b with
          | nil =>
            cases us with
            | nil =>
              simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
              subst hml; intro _ hp; cases hp
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hml
          | cons _ rest ih =>
            cases us with
            | nil => simp [matchListWith, pure, Except.pure] at hml
            | cons u us' =>
              simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
              cases h1 : matchPatternWith c depth types h pat u with
              | error _ => rw [h1] at hml; cases hml
              | ok o1 =>
                rw [h1] at hml
                cases o1 with
                | none => simp at hml
                | some b1 =>
                  dsimp only at hml
                  cases h2 : matchListWith (fun _ u => matchPatternWith c depth types h pat u) rest us' with
                  | error _ => rw [h2] at hml; cases hml
                  | ok o2 =>
                    rw [h2] at hml
                    cases o2 with
                    | none => simp at hml
                    | some b2 =>
                      simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
                      intro p hp
                      rcases List.mem_append.mp hp with hp1 | hp2
                      · exact patSimple_mem_names hs h1 p hp1
                      · exact ih h2 p hp2
        exact aux hm
  | depth, types, .tuple ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | depth, types, .array ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | depth, types, .construct t c0 ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | depth, types, .constructAs params t c0 ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | _, _, .global _ _, _, _, hs, _ | _, _, .orElse _ _ _, _, _, hs, _
  | _, _, .record _ _, _, _, hs, _ => by simp [patSimple] at hs
termination_by depth _ pat => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals omega

mutual

/-- Extend a shape environment with pattern bindings from a scrutinee of shape `sh`. -/
def bindPatShape (p : Aiur.Generic.Pattern F) (sh : RetShape)
    (env : List (String × RetShape)) : List (String × RetShape) :=
  if sh.isSafe then
    ((patGuaranteedBinds p).map fun nm => (nm, .safe)) ++
    env.map fun (k, s) => (k, if s.isSafe then .safe else .unknown)
  else
    match p, sh with
    | .wildcard, _ | .literal _, _ => env
    | .bind x, s => (x, s) :: env
    | .tuple ps, .tuple shs | .array ps, .tuple shs =>
      if ps.length == shs.length then bindPatShapeList ps shs env
      else if patSimple p then ((patSimpleNames p).map fun nm => (nm, .unknown)) ++ env
      else []
    | _, _ =>
      if patSimple p then ((patSimpleNames p).map fun nm => (nm, .unknown)) ++ env
      else []

def bindPatShapeList : List (Aiur.Generic.Pattern F) → List RetShape →
    List (String × RetShape) → List (String × RetShape)
  | [], [], env => env
  | p :: ps, s :: shs, env => bindPatShape p s (bindPatShapeList ps shs env)
  | _, _, _ => []

end

omit [Field F] in
private theorem bindPatShape_safe_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} {p : Aiur.Generic.Pattern F} {sh : RetShape}
    {env : List (String × RetShape)} {locals bs : Environment F Nat} {v : SourceValue F}
    (hsf : sh.isSafe = true) (hEnv : EnvShapeSafe d h env locals)
    (hv : ValShapeSafe d h sh v) (hm : world.matchPattern types h p v = .ok (some bs)) :
    EnvShapeSafe d h
      (((patGuaranteedBinds p).map fun nm => (nm, .safe)) ++
        env.map fun (k, s) => (k, if s.isSafe then .safe else .unknown))
      (bs ++ locals) := by
  have hvNo := hv.toNoStreamOrD hsf
  intro x s u hlu hf
  rw [lookup_append_se, lookup_map_const_se] at hlu
  rw [find?_append_se] at hf
  cases hf1 : bs.find? (·.1 == x) with
  | some e =>
    rcases e with ⟨ex, eu⟩
    rw [hf1] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    have huNo := matchPatternWith_valNoStreamOrD hvNo hm (ex, eu) (List.mem_of_find?_eq_some hf1)
    by_cases hmem : ex ∈ patGuaranteedBinds p
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hlu; subst hlu; exact huNo
    · simp only [hmem, ↓reduceIte] at hlu
      rw [lookup_map_snd_se (fun s : RetShape => if s.isSafe then RetShape.safe else RetShape.unknown) env ex] at hlu
      cases h0 : env.lookup ex with
      | none => rw [h0] at hlu; cases hlu
      | some s0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        split
        · exact huNo
        · trivial
  | none =>
    rw [hf1] at hf
    by_cases hmem : x ∈ patGuaranteedBinds p
    · have hsome := patGuaranteedBinds_bound hm x hmem
      simp [hf1] at hsome
    · simp only [hmem, ↓reduceIte] at hlu
      rw [lookup_map_snd_se (fun s : RetShape => if s.isSafe then RetShape.safe else RetShape.unknown) env x] at hlu
      cases h0 : env.lookup x with
      | none => rw [h0] at hlu; cases hlu
      | some s0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        split
        · next hs0 => exact (hEnv x s0 u h0 hf).toNoStreamOrD hs0
        · trivial

omit [Field F] in
private theorem bindPatShape_fallback_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} {p : Aiur.Generic.Pattern F}
    {env : List (String × RetShape)} {locals bs : Environment F Nat} {v : SourceValue F}
    (hEnv : EnvShapeSafe d h env locals)
    (hm : world.matchPattern types h p v = .ok (some bs)) :
    EnvShapeSafe d h
      (if patSimple p then ((patSimpleNames p).map fun nm => (nm, .unknown)) ++ env else [])
      (bs ++ locals) := by
  split
  · next hsp =>
    intro x s u hlu hf
    rw [lookup_append_se, lookup_map_const_se] at hlu
    by_cases hmem : x ∈ patSimpleNames p
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hlu; subst hlu; trivial
    · simp only [hmem, ↓reduceIte] at hlu
      rw [find?_append_se] at hf
      cases hf1 : bs.find? (·.1 == x) with
      | some e =>
        have hme := List.mem_of_find?_eq_some hf1
        have hxe : e.1 = x := by simpa using List.find?_some hf1
        have hin := patSimple_mem_names hsp hm e hme
        rw [hxe] at hin
        exact False.elim (hmem hin)
      | none => rw [hf1] at hf; exact hEnv x s u hlu hf
  · intro _ _ _ hlu; simp [List.lookup] at hlu

end RetSafetyProof

section BindPatSound

variable {F : Type} [DecidableEq F]

mutual

private theorem bindPatShape_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} :
    ∀ {p : Aiur.Generic.Pattern F} {sh : RetShape} {env : List (String × RetShape)}
      {locals bs : Environment F Nat} {v : SourceValue F},
      EnvShapeSafe d h env locals →
      ValShapeSafe d h sh v →
      world.matchPattern types h p v = .ok (some bs) →
      EnvShapeSafe d h (bindPatShape p sh env) (bs ++ locals)
  | .literal x, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · have hbsNil : bs = [] := by
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        cases v with
        | field y =>
          by_cases hxy : x = y
          · simp [Aiur.Pattern.bindings, hxy] at hm; exact hm
          · simp [Aiur.Pattern.bindings, hxy] at hm
        | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
      subst hbsNil; exact hEnv
  | .wildcard, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · have hbsNil : bs = [] := by
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at hm
        exact hm.symm
      subst hbsNil; exact hEnv
  | .bind nm, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · have hbs : bs = [(nm, v)] := by
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at hm
        exact hm.symm
      subst hbs
      intro x s u hlu hf
      simp only [List.lookup] at hlu
      simp only [List.cons_append, List.nil_append, List.find?] at hf
      by_cases hxn : x = nm
      · subst hxn
        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hlu hf
        subst hlu hf; exact hv
      · have hbf1 : (x == nm) = false := beq_eq_false_iff_ne.mpr hxn
        have hbf2 : (nm == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxn)
        rw [hbf1] at hlu; rw [hbf2] at hf
        exact hEnv x s u hlu hf
  | .tuple ps, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · cases sh with
      | unknown | safe => exact bindPatShape_fallback_sound hEnv hm
      | tuple shs =>
        dsimp only
        split
        · obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp hv
          simp only [World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
          split at hm
          · simp at hm
          · rw [matchListWith_attach_se] at hm
            exact bindPatShapeList_sound hEnv hvs hm
        · exact bindPatShape_fallback_sound hEnv hm
  | .array ps, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · cases sh with
      | unknown | safe => exact bindPatShape_fallback_sound hEnv hm
      | tuple shs =>
        dsimp only
        split
        · obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp hv
          simp only [World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
          split at hm
          · simp at hm
          · rw [matchListWith_attach_se] at hm
            exact bindPatShapeList_sound hEnv hvs hm
        · exact bindPatShape_fallback_sound hEnv hm
  | .global _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .orElse _ _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .load _, sh, env, locals, bs, v, hEnv, hv, hm
  | .repeat _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .record _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .construct _ _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .constructAs _ _ _ _, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · exact bindPatShape_fallback_sound hEnv hm

private theorem bindPatShapeList_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} :
    ∀ {ps : List (Aiur.Generic.Pattern F)} {shs : List RetShape}
      {env : List (String × RetShape)} {locals bs : Environment F Nat}
      {vs : List (SourceValue F)},
      EnvShapeSafe d h env locals →
      List.Forall₂ (ValShapeSafe d h) shs vs →
      matchListWith (fun q u => world.matchPattern types h q u) ps vs = .ok (some bs) →
      EnvShapeSafe d h (bindPatShapeList ps shs env) (bs ++ locals)
  | [], [], _, _, _, [], hEnv, .nil, hml => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
    subst hml; exact hEnv
  | [], _ :: _, _, _, _, _ :: _, _, .cons _ _, hml => by
    simp [matchListWith, pure, Except.pure] at hml
  | _ :: _, [], _, _, _, [], _, .nil, hml => by
    simp [matchListWith, pure, Except.pure] at hml
  | p :: ps, s :: shs, env, locals, bs, v :: vs, hEnv, .cons hhd htl, hml => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
    cases h1 : world.matchPattern types h p v with
    | error _ => rw [h1] at hml; cases hml
    | ok o1 =>
      rw [h1] at hml; dsimp only at hml
      cases o1 with
      | none => simp at hml
      | some b1 =>
        cases h2 : matchListWith (fun q u => world.matchPattern types h q u) ps vs with
        | error _ => rw [h2] at hml; cases hml
        | ok o2 =>
          rw [h2] at hml; dsimp only at hml
          cases o2 with
          | none => simp at hml
          | some b2 =>
            simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
            have hRest := bindPatShapeList_sound hEnv htl h2
            have hAll := bindPatShape_sound hRest hhd h1
            simpa [bindPatShapeList, List.append_assoc] using hAll

end

end BindPatSound

section RetSafetyEval

variable {F : Type} [Field F] [DecidableEq F]

mutual

/-- Abstract return-shape evaluator over `Aiur.Generic.Expr F` under certificate `cert`. -/
def exprRetShape (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (types : Types)
    (env : List (String × RetShape)) : Aiur.Generic.Expr F → RetShape
  | .literal _ | .neg _ | .binary _ _ _ => .safe
  | .var x => (env.lookup x).getD .unknown
  | .global name (some t) =>
    match s.world.constant name (t.subst types) with
    | .ok pat =>
      match Consts.toExpr pat with
      | .ok body => if exprFieldOnly body then .safe else .unknown
      | .error _ => .unknown
    | .error _ => .unknown
  | .global _ none => .unknown
  | .tuple xs | .array xs => .tuple (exprRetShapeList s d cert types env xs)
  | .repeat x _ => if (exprRetShape s d cert types env x).isSafe then .safe else .unknown
  | .index x i | .project x i =>
    match exprRetShape s d cert types env x with
    | .safe => .safe
    | .tuple shs => shs.getD i .unknown
    | .unknown => .unknown
  | .slice x _ _ | .member x _ | .load x | .store x =>
    if (exprRetShape s d cert types env x).isSafe then .safe else .unknown
  | .builtin op xs =>
    match op, xs with
    | .ascribe _, [x] => exprRetShape s d cert types env x
    | .debug _, _ | .assertEq _, _ | .ptrEq, _ => .safe
    | _, _ => .unknown
  | .update _ xs =>
    if (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe else .unknown
  | .record head xs =>
    if enumNameSafeForNoD d (constructorName types head.type) &&
        (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe
    else .unknown
  | .construct nm targs _ xs =>
    if enumNameSafeForNoD d (instanceName types nm targs) &&
        (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe
    else .unknown
  | .constructAs _ t _ xs =>
    if enumNameSafeForNoD d (constructorName types t) &&
        (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe
    else .unknown
  | .hint t _ _ => if coreTyFieldOnly (t.subst types).toCore then .safe else .unknown
  | .letValue pat rhs body =>
    let rSh := exprRetShape s d cert types env rhs
    exprRetShape s d cert types (bindPatShape pat rSh env) body
  | .matchValue scrut arms =>
    let sSh := exprRetShape s d cert types env scrut
    exprRetShapeArms s d cert types env sSh arms
  | .call nm targs xs =>
    let callee := instanceName types nm targs
    match cert.lookup callee with
    | some (.uncond sh) => sh
    | some .cond =>
      if (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe else .unknown
    | some (.both sh) =>
      if (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe else sh
    | some .none => .unknown
    | none =>
      if !InlineFuseProof.isProgQName callee && (s.program.sourceFunction? callee).isNone then
        match s.tables.findMap? callee with
        | some m => if coreTyFieldOnly m.result then .safe else .unknown
        | none => .unknown
      else .unknown
  | .control _ _ => .unknown

def exprRetShapeList (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (types : Types)
    (env : List (String × RetShape)) : List (Aiur.Generic.Expr F) → List RetShape
  | [] => []
  | x :: xs => exprRetShape s d cert types env x :: exprRetShapeList s d cert types env xs

def exprRetShapeArms (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (types : Types)
    (env : List (String × RetShape)) (sSh : RetShape) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → RetShape
  | [] => .safe
  | (pat, body) :: rest =>
    let bSh := exprRetShape s d cert types (bindPatShape pat sSh env) body
    match rest with
    | [] => bSh
    | _ :: _ => bSh.meet (exprRetShapeArms s d cert types env sSh rest)

end

def checkRetSafetyUncond (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (sh : RetShape) : Bool :=
  match s.program.sourceFunction? nm with
  | some sfn =>
    Blake3Spec.hasNoControl sfn.body &&
    let initEnv := sfn.params.map fun (p, t) =>
      (p, if coreTyFieldOnly t then .safe else .unknown)
    (exprRetShape s d cert sfn.types initEnv sfn.body).le sh
  | none =>
    match s.tables.findMap? nm with
    | some m => coreTyFieldOnly m.result && RetShape.safe.le sh
    | none => false

def checkRetSafetyCond (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) : Bool :=
  match s.program.sourceFunction? nm with
  | some sfn =>
    Blake3Spec.hasNoControl sfn.body &&
    let initEnv := sfn.params.map fun (p, _) => (p, .safe)
    (exprRetShape s d cert sfn.types initEnv sfn.body).isSafe
  | none =>
    match s.tables.findMap? nm with
    | some m => coreTyFieldOnly m.result
    | none => false

/-- Decidable return-safety certificate checker: verifies that every `(nm, rs) ∈ cert` is
soundly justified by either its source function body or a field-only precommitted map. -/
def checkRetSafetyEntry (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (rs : RetSafety) : Bool :=
  match rs with
  | .none => false
  | .uncond sh => checkRetSafetyUncond s d cert nm sh
  | .cond => checkRetSafetyCond s d cert nm
  | .both sh => checkRetSafetyUncond s d cert nm sh && checkRetSafetyCond s d cert nm

def checkRetSafetyMap (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) : Bool :=
  cert.all fun (nm, rs) => checkRetSafetyEntry s d cert nm rs

omit [Field F] [DecidableEq F] in
private theorem lookup_mem_se {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases hka : k = a
    · subst hka; simp at h; subst h; exact List.mem_cons_self
    · have hbf : (k == a) = false := beq_eq_false_iff_ne.mpr hka
      rw [hbf] at h
      exact List.mem_cons_of_mem _ (ih h)

omit [Field F] [DecidableEq F] in
private theorem valNoStreamOrD_updateReplace {d : DataByteListDesc} {h : Heap F} {types : Types} :
    ∀ (path : UpdatePath) {b rep r : SourceValue F},
      ValNoStreamOrD d h b → ValNoStreamOrD d h rep →
      Update.replace types path b rep = some r → ValNoStreamOrD d h r
  | [], _, _, _, _, hrep, hu => by
    simp only [Update.replace, Option.some.injEq] at hu; subst hu; exact hrep
  | step :: rest, b, rep, r, hb, hrep, hu => by
    simp only [Update.replace, bind, Option.bind, pure] at hu
    cases hup : Update.unpack types step b with
    | none => rw [hup] at hu; cases hu
    | some xs =>
      rw [hup] at hu; dsimp only at hu
      cases hm : (xs.zipIdx 0).mapM (fun (val, idx) =>
          if idx == step.position then Update.replace types rest val rep else some val) with
      | none => rw [hm] at hu; cases hu
      | some out =>
        rw [hm] at hu; simp only [Option.some.injEq] at hu; subst hu
        have hxsSafe : ∀ x ∈ xs, ValNoStreamOrD d h x := by
          cases hown : step.owner with
          | none =>
            cases b with
            | tuple vs =>
              simp only [Update.unpack, hown] at hup
              split at hup
              · simp only [Option.some.injEq] at hup; subst hup; exact hb.tuple_inv
              · cases hup
            | field _ | ptr _ _ | construct _ _ _ => simp [Update.unpack, hown] at hup
          | some ty =>
            cases b with
            | construct _ _ vs =>
              simp only [Update.unpack, hown] at hup
              split at hup
              · simp only [Option.some.injEq] at hup; subst hup; exact hb.construct_inv.2.2
              · cases hup
            | field _ | ptr _ _ | tuple _ => simp [Update.unpack, hown] at hup
        have houtSafe : ∀ (off : Nat) {l ys : List (SourceValue F)},
            (∀ x ∈ l, ValNoStreamOrD d h x) →
            (l.zipIdx off).mapM (fun (val, idx) =>
              if idx == step.position then Update.replace types rest val rep else some val) = some ys →
            ∀ y ∈ ys, ValNoStreamOrD d h y := by
          intro off l
          induction l generalizing off with
          | nil =>
            intro ys _ h0; simp [List.zipIdx_nil, List.mapM_nil, pure] at h0; subst h0
            intro _ hy; cases hy
          | cons a tl ih =>
            intro ys hl h0
            simp only [List.zipIdx_cons, List.mapM_cons, bind, Option.bind, pure] at h0
            have ha := hl a List.mem_cons_self
            have htl := fun x hx => hl x (List.mem_cons_of_mem _ hx)
            by_cases hpos : off == step.position
            · simp only [hpos, ↓reduceIte] at h0
              cases hr1 : Update.replace types rest a rep with
              | none => rw [hr1] at h0; cases h0
              | some v' =>
                rw [hr1] at h0; dsimp only at h0
                cases hr2 : (tl.zipIdx (off + 1)).mapM (fun (val, idx) =>
                    if idx == step.position then Update.replace types rest val rep else some val) with
                | none => rw [hr2] at h0; cases h0
                | some rs =>
                  rw [hr2] at h0; simp only [Option.some.injEq] at h0; subst h0
                  intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact valNoStreamOrD_updateReplace rest ha hrep hr1
                  · exact ih (off + 1) htl hr2 y hy'
            · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h0
              cases hr2 : (tl.zipIdx (off + 1)).mapM (fun (val, idx) =>
                  if idx == step.position then Update.replace types rest val rep else some val) with
              | none => rw [hr2] at h0; cases h0
              | some rs =>
                rw [hr2] at h0; simp only [Option.some.injEq] at h0; subst h0
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ha
                · exact ih (off + 1) htl hr2 y hy'
        have hout := houtSafe 0 hxsSafe hm
        cases hown : step.owner with
        | none =>
          simpa [Update.pack, hown] using ValNoStreamOrD.tuple hout
        | some ty =>
          cases b with
          | construct en ctor vs =>
            simp only [Update.unpack, hown] at hup
            split at hup
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              have hbn := hb.construct_inv
              rw [hcond.1.1] at hbn
              simpa [Update.pack, hown] using
                ValNoStreamOrD.construct hbn.1 hbn.2.1 hout
            · cases hup
          | field _ | ptr _ _ | tuple _ => simp [Update.unpack, hown] at hup

omit [Field F] [DecidableEq F] in
private theorem valNoStreamOrD_updateValue {d : DataByteListDesc} {h : Heap F} {types : Types}
    {paths : List UpdatePath} {vs : List (SourceValue F)} {r : SourceValue F}
    (hvs : ∀ v ∈ vs, ValNoStreamOrD d h v) (hu : Update.value types paths vs = .ok r) :
    ValNoStreamOrD d h r := by
  cases vs with
  | nil => simp [Update.value] at hu
  | cons b reps =>
    simp only [Update.value] at hu
    cases hap : Update.apply types paths b reps with
    | none => rw [hap] at hu; cases hu
    | some res =>
      rw [hap] at hu; simp only [Except.ok.injEq] at hu; subst hu
      have aux : ∀ (ps : List UpdatePath) {b0 : SourceValue F} {rs : List (SourceValue F)}
          {out : SourceValue F},
          ValNoStreamOrD d h b0 → (∀ x ∈ rs, ValNoStreamOrD d h x) →
          Update.apply types ps b0 rs = some out → ValNoStreamOrD d h out := by
        intro ps; induction ps with
        | nil =>
          intro b0 rs out hb0 _ h0
          cases rs with
          | nil => simp only [Update.apply, Option.some.injEq] at h0; subst h0; exact hb0
          | cons _ _ => simp [Update.apply] at h0
        | cons p rest ih =>
          intro b0 rs out hb0 hrs h0
          cases rs with
          | nil => simp [Update.apply] at h0
          | cons u us =>
            simp only [Update.apply, bind, Option.bind] at h0
            cases hr1 : Update.replace types p b0 u with
            | none => rw [hr1] at h0; cases h0
            | some b1 =>
              rw [hr1] at h0; dsimp only at h0
              exact ih (valNoStreamOrD_updateReplace p hb0 (hrs u List.mem_cons_self) hr1)
                (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) h0
      exact aux paths (hvs b List.mem_cons_self) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) hap

private theorem evalExprN_constantExpr_eq {world : World F} {d0 : Nat} :
    ∀ (c0 : Constant F) {h0 h1 : Heap F} {r0 : SourceValue F},
      EvalExprN world d0 [] [] (constantExpr c0) h0 r0 h1 →
      r0 = c0.toValue ∧ h1 = h0
  | .field x, _, _, _, he => by
    rw [constantExpr] at he; cases he; exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .ptr _ a, _, _, _, _ => Empty.elim a
  | .tuple cs, h0, h1, r0, he => by
    rw [constantExpr] at he
    cases he with | tuple ha =>
    have aux : ∀ {l : List (Constant F)} {h0 h1 : Heap F} {vs : List (SourceValue F)},
        (∀ c ∈ l, ∀ h0 h1 r0, EvalExprN world d0 [] [] (constantExpr c) h0 r0 h1 →
          r0 = c.toValue ∧ h1 = h0) →
        EvalArgsN world d0 [] [] (l.map constantExpr) h0 vs h1 →
        vs = l.map Constant.toValue ∧ h1 = h0 := by
      intro l h0 h1 vs ih ha
      induction l generalizing h0 h1 vs with
      | nil => cases ha; exact ⟨rfl, rfl⟩
      | cons a rest ihr =>
        cases ha with | cons hh ht =>
        obtain ⟨rfl, rfl⟩ := ih a List.mem_cons_self _ _ _ hh
        obtain ⟨rfl, rfl⟩ := ihr (fun c hc => ih c (List.mem_cons_of_mem _ hc)) ht
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := aux (fun c hc _ _ _ hce =>
      have _ := List.sizeOf_lt_of_mem hc
      evalExprN_constantExpr_eq c hce) ha
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .construct n c' cs, h0, h1, r0, he => by
    rw [constantExpr] at he
    cases he with | construct ha =>
    have aux : ∀ {l : List (Constant F)} {h0 h1 : Heap F} {vs : List (SourceValue F)},
        (∀ c ∈ l, ∀ h0 h1 r0, EvalExprN world d0 [] [] (constantExpr c) h0 r0 h1 →
          r0 = c.toValue ∧ h1 = h0) →
        EvalArgsN world d0 [] [] (l.map constantExpr) h0 vs h1 →
        vs = l.map Constant.toValue ∧ h1 = h0 := by
      intro l h0 h1 vs ih ha
      induction l generalizing h0 h1 vs with
      | nil => cases ha; exact ⟨rfl, rfl⟩
      | cons a rest ihr =>
        cases ha with | cons hh ht =>
        obtain ⟨rfl, rfl⟩ := ih a List.mem_cons_self _ _ _ hh
        obtain ⟨rfl, rfl⟩ := ihr (fun c hc => ih c (List.mem_cons_of_mem _ hc)) ht
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := aux (fun c hc _ _ _ hce =>
      have _ := List.sizeOf_lt_of_mem hc
      evalExprN_constantExpr_eq c hce) ha
    exact ⟨by simp [Constant.toValue, Value.mapAddress, instanceName, Instance.symbol], rfl⟩
termination_by c0 => sizeOf c0
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hc
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_constantExpr :
    ∀ c0 : Constant F, Blake3Spec.hasNoControl (constantExpr c0) = true
  | .field _ => by rw [constantExpr]; rfl
  | .ptr _ a => Empty.elim a
  | .tuple cs => by
    rw [constantExpr]; simp only [Blake3Spec.hasNoControl]
    have aux : ∀ {l : List (Constant F)},
        (∀ c ∈ l, Blake3Spec.hasNoControl (constantExpr c) = true) →
        Blake3Spec.hasNoControlList (l.map constantExpr) = true := by
      intro l ih
      induction l with
      | nil => rfl
      | cons a _ ihr =>
        simp [Blake3Spec.hasNoControlList, ih a List.mem_cons_self,
          ihr fun c hc => ih c (List.mem_cons_of_mem _ hc)]
    exact aux fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      hasNoControl_constantExpr c
  | .construct _ _ cs => by
    rw [constantExpr]; simp only [Blake3Spec.hasNoControl]
    have aux : ∀ {l : List (Constant F)},
        (∀ c ∈ l, Blake3Spec.hasNoControl (constantExpr c) = true) →
        Blake3Spec.hasNoControlList (l.map constantExpr) = true := by
      intro l ih
      induction l with
      | nil => rfl
      | cons a _ ihr =>
        simp [Blake3Spec.hasNoControlList, ih a List.mem_cons_self,
          ihr fun c hc => ih c (List.mem_cons_of_mem _ hc)]
    exact aux fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      hasNoControl_constantExpr c
termination_by c0 => sizeOf c0
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hc
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem all_isSafe_valNoStreamOrD {d : DataByteListDesc} {h : Heap F}
    {ls : List RetShape} {us : List (SourceValue F)}
    (ha : ls.all RetShape.isSafe = true) (hfl : List.Forall₂ (ValShapeSafe d h) ls us) :
    ∀ u ∈ us, ValNoStreamOrD d h u := by
  induction hfl with
  | nil => intro _ hu; cases hu
  | cons hhd htl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hhd.toNoStreamOrD ha.1
    · exact ih ha.2 u hu'

omit [Field F] [DecidableEq F] in
private theorem forall₂_valShapeSafe_getD {d : DataByteListDesc} {h : Heap F}
    {ls : List RetShape} {us : List (SourceValue F)} {i : Nat} {u0 : SourceValue F}
    (hfl : List.Forall₂ (ValShapeSafe d h) ls us) (hi : us[i]? = some u0) :
    ValShapeSafe d h (ls.getD i .unknown) u0 := by
  induction hfl generalizing i with
  | nil => simp at hi
  | cons hhd htl ih =>
    cases i with
    | zero => simp at hi; subst hi; simpa [List.getD] using hhd
    | succ k => simpa [List.getD] using ih hi

omit [Field F] in
private theorem selectArm_retShape_of {s : Generic.Source F} {world : World F}
    {d : DataByteListDesc} {cert : List (String × RetSafety)} {types : Types}
    {env : List (String × RetShape)} {sSh : RetShape} {hmid : Heap F} {inp : SourceValue F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world types hmid inp arms = .ok (some (bs, body))) :
    ∃ p, world.matchPattern types hmid p inp = .ok (some bs) ∧
      ∀ {h' : Heap F} {r : SourceValue F},
        ValShapeSafe d h' (exprRetShape s d cert types (bindPatShape p sSh env) body) r →
        ValShapeSafe d h' (exprRetShapeArms s d cert types env sSh arms) r := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | cons arm rest ih =>
    rcases arm with ⟨p0, b0⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure] at hsel
    cases hm0 : world.matchPattern types hmid p0 inp with
    | error _ => rw [hm0] at hsel; cases hsel
    | ok o0 =>
      rw [hm0] at hsel
      cases o0 with
      | some bs0 =>
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        refine ⟨p0, hm0, fun hcur => ?_⟩
        cases rest with
        | nil => exact hcur
        | cons _ _ => exact hcur.of_le (RetShape.le_meet_left _ _)
      | none =>
        cases rest with
        | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
        | cons a1 rest1 =>
          obtain ⟨p, hmp, hof⟩ := ih hsel
          exact ⟨p, hmp, fun hcur => (hof hcur).of_le (RetShape.le_meet_right _ _)⟩

mutual

private theorem evalExprN_ret_shape_aux {s : Generic.Source F} {world : World F}
    {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (haux : InlineFuseProof.SameAuxWorld world s.world)
    (hMapSub : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      world.prepare nm args = .ok res → s.world.prepare nm args = .ok res)
    (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args h r h'},
      EvalFnN world d' nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r)) :
    ∀ {types env locals e h r h'},
      EnvShapeSafe d h env locals →
      EvalExprN world depth types locals e h r h' →
      ValShapeSafe d h' (exprRetShape s d cert types env e) r
  | _, _, _, _, _, _, _, _, .literal => ValNoStreamOrD.field _
  | _, env, _, .var x, _, _, _, hEnv, .var hfind => by
    simp only [exprRetShape]
    cases hlu : env.lookup x with
    | none => trivial
    | some sh => exact hEnv x sh _ hlu hfind
  | _, _, _, _, _, _, _, _, .global hlu hint hev => by
    rw [haux.constant_eq] at hlu
    simp only [exprRetShape, hlu, hint]
    split
    · next hfo => exact evalExprN_exprFieldOnly_safe (d := d) hfo hev
    · trivial
  | _, _, _, _, _, _, _, hEnv, .tuple hargs => by
    simp only [exprRetShape]
    exact ValShapeSafeList_iff_forall₂.mpr (evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs)
  | _, _, _, _, _, _, _, hEnv, .array hargs => by
    simp only [exprRetShape]
    exact ValShapeSafeList_iff_forall₂.mpr (evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs)
  | _, _, _, .repeat _ len, _, _, _, hEnv, .repeat hv => by
    simp only [exprRetShape]
    split
    · next hsf =>
      have h1 := (evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv).toNoStreamOrD hsf
      refine ValNoStreamOrD.tuple fun u hu => ?_
      rw [List.mem_replicate] at hu; exact hu.2 ▸ h1
    · trivial
  | types, env, _, .index e0 idx, _, _, _, hEnv, .index hv hproj => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    cases hsh : exprRetShape s d cert types env e0 with
    | unknown => trivial
    | safe =>
      rw [hsh] at h1
      cases h1 with
      | @tuple vs hvs =>
        simp only [projectValue, pure, Except.pure] at hproj
        cases hg : vs[idx]? with
        | none => rw [hg] at hproj; cases hproj
        | some u =>
          rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
          exact hvs u (List.mem_of_getElem? hg)
      | field _ | ptr _ _ _ _ | construct _ _ _ => simp [projectValue] at hproj
    | tuple shs =>
      rw [hsh] at h1
      obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp h1
      simp only [projectValue, pure, Except.pure] at hproj
      cases hg : vs[idx]? with
      | none => rw [hg] at hproj; cases hproj
      | some u =>
        rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
        exact forall₂_valShapeSafe_getD hvs hg
  | types, env, _, .project e0 idx, _, _, _, hEnv, .project hv hproj => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    cases hsh : exprRetShape s d cert types env e0 with
    | unknown => trivial
    | safe =>
      rw [hsh] at h1
      cases h1 with
      | @tuple vs hvs =>
        simp only [projectValue, pure, Except.pure] at hproj
        cases hg : vs[idx]? with
        | none => rw [hg] at hproj; cases hproj
        | some u =>
          rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
          exact hvs u (List.mem_of_getElem? hg)
      | field _ | ptr _ _ _ _ | construct _ _ _ => simp [projectValue] at hproj
    | tuple shs =>
      rw [hsh] at h1
      obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp h1
      simp only [projectValue, pure, Except.pure] at hproj
      cases hg : vs[idx]? with
      | none => rw [hg] at hproj; cases hproj
      | some u =>
        rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
        exact forall₂_valShapeSafe_getD hvs hg
  | _, _, _, _, _, _, _, hEnv, .slice hv hsl => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf =>
      have hno := h1.toNoStreamOrD hsf
      cases hno with
      | @tuple vs hvs =>
        simp only [sliceValue, pure, Except.pure] at hsl
        split at hsl
        · cases hsl
        · simp only [bind, Except.bind, Except.ok.injEq] at hsl; subst hsl
          exact ValNoStreamOrD.tuple fun u hu => hvs u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
      | field _ | ptr _ _ _ _ | construct _ _ _ => simp [sliceValue] at hsl
    · trivial
  | _, _, _, .member _ field, _, _, _, hEnv, .member hv hmem => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf =>
      have hno := h1.toNoStreamOrD hsf
      cases hno with
      | @construct _ _ vs _ _ hvs =>
        simp only [memberValue, pure, Except.pure] at hmem
        split at hmem
        · cases hmem
        · cases hg : vs[field.index]? with
          | none => rw [hg] at hmem; cases hmem
          | some u =>
            rw [hg] at hmem; simp only [bind, Except.bind, Except.ok.injEq] at hmem; subst hmem
            exact hvs u (List.mem_of_getElem? hg)
      | field _ | ptr _ _ _ _ | tuple _ => simp [memberValue] at hmem
    · trivial
  | _, _, _, _, _, _, _, hEnv, .load hv hload => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf => exact loadValue_valNoStreamOrD (h1.toNoStreamOrD hsf) hload
    · trivial
  | _, _, _, _, _, _, _, hEnv, .store hv => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf =>
      have hno := h1.toNoStreamOrD hsf
      exact ValNoStreamOrD.ptr hno.type_noStreamOrD (by simp) rfl (hno.mono (Heap.Extends.snoc _ _))
    · trivial
  | _, _, _, _, _, _, _, _, .neg (input := inp) _ hop => by
    simp only [exprRetShape]
    cases inp <;> simp [evalNeg] at hop
    subst hop; exact ValNoStreamOrD.field _
  | _, _, _, .binary op _ _, _, _, _, _, .binary (x := vx) (y := vy) _ _ hop => by
    simp only [exprRetShape]
    cases vx <;> simp [evalBinOp] at hop
    cases vy <;> simp at hop
    cases op <;> simp at hop
    · subst hop; exact ValNoStreamOrD.field _
    · subst hop; exact ValNoStreamOrD.field _
    · subst hop; exact ValNoStreamOrD.field _
    · split at hop
      · cases hop
      · simp only [Except.ok.injEq] at hop; subst hop; exact ValNoStreamOrD.field _
  | _, _, _, .builtin op es, _, _, _, hEnv, .builtin (values := vs) hargs happ => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    cases op with
    | ascribe t =>
      cases es with
      | nil => cases hvs; simp [Builtin.apply] at happ
      | cons e0 erest =>
        cases erest with
        | nil =>
          cases hvs with | cons h1 ht =>
          cases ht
          simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
          simpa [exprRetShape, exprRetShapeList] using h1
        | cons _ _ =>
          cases hvs with | cons _ ht =>
          cases ht with | cons _ _ =>
          simp [Builtin.apply] at happ
    | debug l =>
      simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
      exact ValNoStreamOrD.tuple fun _ hu => by cases hu
    | assertEq a =>
      simp only [Builtin.apply] at happ
      cases vs with
      | nil => simp at happ
      | cons v1 r1 =>
        cases r1 with
        | nil => simp at happ
        | cons v2 r2 =>
          cases r2 with
          | cons _ _ => simp at happ
          | nil =>
            obtain ⟨_, _, rfl⟩ := evalAssertEq_ok.mp happ
            exact ValNoStreamOrD.tuple fun _ hu => by cases hu
    | ptrEq =>
      dsimp only [Builtin.ptrEqEval] at happ
      cases vs with
      | nil => simp at happ
      | cons a rest =>
        cases rest with
        | nil => simp at happ
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => simp at happ
          | nil =>
            cases a <;> cases b <;> simp at happ
            obtain ⟨_, _, _, hdisj⟩ := happ
            rcases hdisj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ValNoStreamOrD.field _
  | _, _, _, _, _, _, _, hEnv, .update hargs hu => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hall => exact valNoStreamOrD_updateValue (all_isSafe_valNoStreamOrD hall hvs) hu
    · trivial
  | _, _, _, .record head _, _, _, _, hEnv, .record (values := vs) hargs => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hc =>
      simp only [Bool.and_eq_true, enumNameSafeForNoD_iff] at hc
      have hsafe := all_isSafe_valNoStreamOrD hc.2 hvs
      refine ValNoStreamOrD.construct hc.1.2.2 hc.1.1 fun u hu => ?_
      simp only [RecordHead.order, List.mem_map] at hu
      obtain ⟨p, _, rfl⟩ := hu
      cases p with
      | none => exact ValNoStreamOrD.tuple fun _ hx => by cases hx
      | some i =>
        simp only [Option.bind_some]
        cases hg : vs[i]? with
        | none => exact ValNoStreamOrD.tuple fun _ hx => by cases hx
        | some v => exact hsafe v (List.mem_of_getElem? hg)
    · trivial
  | _, _, _, _, _, _, _, hEnv, .construct hargs => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hc =>
      simp only [Bool.and_eq_true, enumNameSafeForNoD_iff] at hc
      exact ValNoStreamOrD.construct hc.1.2.2 hc.1.1 (all_isSafe_valNoStreamOrD hc.2 hvs)
    · trivial
  | _, _, _, _, _, _, _, hEnv, .constructAs hargs => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hc =>
      simp only [Bool.and_eq_true, enumNameSafeForNoD_iff] at hc
      exact ValNoStreamOrD.construct hc.1.2.2 hc.1.1 (all_isSafe_valNoStreamOrD hc.2 hvs)
    · trivial
  | types, _, _, .hint t _ _, _, _, _, _, .hint (witness := w) _ hty => by
    simp only [exprRetShape]
    split
    · next hfo =>
      rw [haux.typed_eq] at hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at hty
      have htyv : (Constant.toValue w : SourceValue F).type = (t.subst types).toCore := by
        simpa [Constant.toValue, Value.type_mapAddress] using hty.1
      exact valNoStreamOrD_of_type_fieldOnly (htyv ▸ hfo)
    · trivial
  | _, _, _, _, _, _, _, hEnv, .letValue hv hm hb => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    have hEnv' := bindPatShape_sound (hEnv.mono hv.heap_extends) h1 hm
    simp only [exprRetShape]
    exact evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv' hb
  | types, env, _, .matchValue scrut arms, _, _, _, hEnv, .matchValue hs hsel hb => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hs
    have hEnvM := hEnv.mono hs.heap_extends
    obtain ⟨p, hm, hof⟩ := selectArm_retShape_of (s := s) (world := world) (d := d) (cert := cert)
      (env := env) (sSh := exprRetShape s d cert types env scrut) hsel
    have hbSafe := evalExprN_ret_shape_aux haux hMapSub depth ihFn (bindPatShape_sound hEnvM h1 hm) hb
    simpa [exprRetShape] using hof hbSafe
  | types, _, _, .call nm targs _, _, _, _, hEnv, .call hlt hargs hcal => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    have ⟨hUncond, hCond⟩ := ihFn _ hlt hcal
    simp only [exprRetShape]
    cases hlu : cert.lookup (instanceName types nm targs) with
    | some rs =>
      cases rs with
      | none => trivial
      | uncond sh => exact hUncond sh (Or.inl hlu)
      | cond =>
        dsimp only
        split
        · next hall => exact hCond (Or.inl hlu) (all_isSafe_valNoStreamOrD hall hvs)
        · trivial
      | both sh =>
        dsimp only
        split
        · next hall => exact hCond (Or.inr ⟨sh, hlu⟩) (all_isSafe_valNoStreamOrD hall hvs)
        · exact hUncond sh (Or.inr hlu)
    | none =>
      dsimp only
      split
      · next hnoFn =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnoFn
        cases hmap : s.tables.findMap? (instanceName types nm targs) with
        | none => trivial
        | some m =>
          dsimp only
          split
          · next hfo =>
            cases hcal with
            | intro hprep hbody =>
              have hprepS := hMapSub _ _ _ hnoFn.1 hprep
              simp only [Source.world, sourceWorld, Option.isNone_iff_eq_none.mp hnoFn.2,
                bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables _ _ with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS
                simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
                rw [hmap, Option.some.injEq] at hm'; subst hm'
                obtain ⟨rfl, _⟩ := evalExprN_constantExpr_eq c hbody
                exact valNoStreamOrD_of_constant_fieldOnly hfo hcty
            | returned hprep hex =>
              have hprepS := hMapSub _ _ _ hnoFn.1 hprep
              simp only [Source.world, sourceWorld, Option.isNone_iff_eq_none.mp hnoFn.2,
                bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables _ _ with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS
                simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                exact False.elim (Blake3Spec.no_evalExit_of_noControl
                  (hasNoControl_constantExpr c) hex.toEvalExit)
          · trivial
      · trivial
  | _, _, _, _, _, _, _, _, .block _ => trivial
  | _, _, _, _, _, _, _, _, .blockExit _ => trivial

private theorem evalArgsN_ret_shape_aux {s : Generic.Source F} {world : World F}
    {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (haux : InlineFuseProof.SameAuxWorld world s.world)
    (hMapSub : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      world.prepare nm args = .ok res → s.world.prepare nm args = .ok res)
    (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args h r h'},
      EvalFnN world d' nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r)) :
    ∀ {types env locals es h vs h'},
      EnvShapeSafe d h env locals →
      EvalArgsN world depth types locals es h vs h' →
      List.Forall₂ (ValShapeSafe d h') (exprRetShapeList s d cert types env es) vs
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, hEnv, .cons hh ht => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hh
    have h2 := evalArgsN_ret_shape_aux haux hMapSub depth ihFn (hEnv.mono hh.heap_extends) ht
    exact .cons (h1.mono ht.heap_extends) h2

end

/-- **Soundness of `checkRetSafetyMap` (`evalFnN_ret_shape`):**
If `checkRetSafetyMap s d cert = true`, then every `EvalFnN s.world depth` call to a certified
symbol honors its `RetSafety` specification (`uncond sh` or `cond`). -/
theorem evalFnN_ret_shape {s : Generic.Source F} {d : DataByteListDesc}
    {cert : List (String × RetSafety)} (hchk : checkRetSafetyMap s d cert = true) :
    ∀ (depth : Nat) {nm : String} {args : List (SourceValue F)} {h r h'},
      EvalFnN s.world depth nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r) := by
  have hall := List.all_eq_true.mp hchk
  have hEvalC := @evalExprN_constantExpr_eq F _ _ s.world
  have hNoCtrlC := @hasNoControl_constantExpr F
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro nm args h r h' ev
    constructor
    · intro sh hlu
      have hent : checkRetSafetyUncond s d cert nm sh = true := by
        rcases hlu with hlu | hlu
        · simpa [checkRetSafetyEntry] using hall (nm, .uncond sh) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkRetSafetyEntry, Bool.and_eq_true] at h
          exact h.1
      simp only [checkRetSafetyUncond] at hent
      cases hsf : s.program.sourceFunction? nm with
      | some sfn =>
        rw [hsf] at hent
        simp only [Bool.and_eq_true] at hent
        cases ev with
        | returned hprep hex =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨_, _, rfl⟩ := hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          · cases hprep
        | intro hprep hbody =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · next htywf =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            have hEnvInit : EnvShapeSafe d h
                (sfn.params.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown))
                ((sfn.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 hf0
              have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                  ps.map Prod.snd = vs.map Value.type →
                  (ps.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown)).lookup x = some s0 →
                  ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                  ValShapeSafe d h s0 u := by
                intro ps vs hts h1 h2
                induction ps generalizing vs with
                | nil => simp at h1
                | cons p rest ihp =>
                  rcases p with ⟨pn, pt⟩
                  cases vs with
                  | nil => simp at hts
                  | cons v vs' =>
                    simp only [List.map_cons, List.cons.injEq] at hts
                    simp only [List.map_cons, List.lookup] at h1
                    simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                    by_cases hxp : x = pn
                    · subst hxp
                      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                      subst h1 h2
                      split
                      · next hfo => exact valNoStreamOrD_of_type_fieldOnly (hts.1 ▸ hfo)
                      · trivial
                    · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                      have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                      rw [hbf1] at h1; rw [hbf2] at h2
                      exact ihp hts.2 h1 h2
              exact aux htywf.1 hlu0 hf0
            exact (evalExprN_ret_shape_aux (InlineFuseProof.SameAuxWorld.refl _) (fun _ _ _ _ h => h)
              depth (fun d' hd => ih d' hd) hEnvInit hbody).of_le hent.2
          · cases hprep
      | none =>
        rw [hsf] at hent
        cases hmap : s.tables.findMap? nm with
        | none => rw [hmap] at hent; cases hent
        | some m =>
          rw [hmap] at hent
          simp only [Bool.and_eq_true] at hent
          cases ev with
          | returned hprep hex =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨_, _, rfl⟩ := hprep
              exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
          | intro hprep hbody =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨rfl, rfl, rfl⟩ := hprep
              obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
              rw [hmap, Option.some.injEq] at hm'; subst hm'
              obtain ⟨rfl, _⟩ := hEvalC c hbody
              exact ValShapeSafe.of_le (a := .safe) hent.2
                (valNoStreamOrD_of_constant_fieldOnly hent.1 hcty)
    · intro hlu hArgsNo
      have hent : checkRetSafetyCond s d cert nm = true := by
        rcases hlu with hlu | ⟨sh, hlu⟩
        · simpa [checkRetSafetyEntry] using hall (nm, .cond) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkRetSafetyEntry, Bool.and_eq_true] at h
          exact h.2
      simp only [checkRetSafetyCond] at hent
      cases hsf : s.program.sourceFunction? nm with
      | some sfn =>
        rw [hsf] at hent
        simp only [Bool.and_eq_true] at hent
        cases ev with
        | returned hprep hex =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨_, _, rfl⟩ := hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          · cases hprep
        | intro hprep hbody =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · next htywf =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            have hEnvInit : EnvShapeSafe d h
                (sfn.params.map fun (p, _) => (p, .safe))
                ((sfn.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 hf0
              have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                  (∀ a ∈ vs, ValNoStreamOrD d h a) →
                  (ps.map fun (p, _) => (p, RetShape.safe)).lookup x = some s0 →
                  ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                  ValShapeSafe d h s0 u := by
                intro ps vs hav h1 h2
                induction ps generalizing vs with
                | nil => simp at h1
                | cons p rest ihp =>
                  rcases p with ⟨pn, pt⟩
                  cases vs with
                  | nil => simp at h2
                  | cons v vs' =>
                    simp only [List.map_cons, List.lookup] at h1
                    simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                    by_cases hxp : x = pn
                    · subst hxp
                      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                      subst h1 h2
                      exact hav v List.mem_cons_self
                    · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                      have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                      rw [hbf1] at h1; rw [hbf2] at h2
                      exact ihp (fun a ha => hav a (List.mem_cons_of_mem _ ha)) h1 h2
              exact aux hArgsNo hlu0 hf0
            exact (evalExprN_ret_shape_aux (InlineFuseProof.SameAuxWorld.refl _) (fun _ _ _ _ h => h)
              depth (fun d' hd => ih d' hd) hEnvInit hbody).toNoStreamOrD hent.2
          · cases hprep
      | none =>
        rw [hsf] at hent
        cases hmap : s.tables.findMap? nm with
        | none => rw [hmap] at hent; cases hent
        | some m =>
          rw [hmap] at hent
          cases ev with
          | returned hprep hex =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨_, _, rfl⟩ := hprep
              exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
          | intro hprep hbody =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨rfl, rfl, rfl⟩ := hprep
              obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
              rw [hmap, Option.some.injEq] at hm'; subst hm'
              obtain ⟨rfl, _⟩ := hEvalC c hbody
              exact valNoStreamOrD_of_constant_fieldOnly hent hcty

/-- Convenience corollary: if `cert.lookup nm` is `.uncond sh` with `sh.isSafe = true` or `.cond`
(with `ValNoStreamOrD` args), then `ValNoStreamOrD d h' r`. -/
theorem evalFnN_ret_valNoStreamOrD {s : Generic.Source F} {d : DataByteListDesc}
    {cert : List (String × RetSafety)} (hchk : checkRetSafetyMap s d cert = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h r h'}
    (hArgsNo : ∀ a ∈ args, ValNoStreamOrD d h a)
    (hCert : match cert.lookup nm with
      | some (.uncond sh) => sh.isSafe = true
      | some .cond => True
      | some (.both _) => True
      | _ => False)
    (ev : EvalFnN s.world depth nm args h r h') :
    ValNoStreamOrD d h' r := by
  have ⟨hU, hC⟩ := evalFnN_ret_shape hchk depth ev
  cases hlu : cert.lookup nm with
  | none => rw [hlu] at hCert; exact False.elim hCert
  | some rs =>
    rw [hlu] at hCert
    cases rs with
    | none => exact False.elim hCert
    | uncond sh => exact (hU sh (Or.inl hlu)).toNoStreamOrD hCert
    | cond => exact hC (Or.inl hlu) hArgsNo
    | both sh => exact hC (Or.inr ⟨sh, hlu⟩) hArgsNo

/-- Total bounded-BFS discovery of reachable monomorphized symbols in `s.program` starting from
`seeds`, plus optimistic fixed-point computation of `RetSafety` (verified independently by
`checkRetSafetyMap`). -/
def collectReachableSymbols (s : Generic.Source F) (seeds : List String)
    (fuel : Nat := 256) : List String :=
  go fuel seeds []
where
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, nm :: rest, seen =>
      if seen.contains nm then go fuel rest seen
      else
        let seen' := nm :: seen
        let nexts := match s.program.sourceFunction? nm with
          | some sfn => (Generic.sourceCalls sfn.types sfn.body).map Instance.symbol
          | none => []
        go fuel (nexts ++ rest) seen'

mutual

def retShapeHasSafe : RetShape → Bool
  | .safe => true
  | .tuple shs => retShapeHasSafeList shs
  | .unknown => false

def retShapeHasSafeList : List RetShape → Bool
  | [] => false
  | s :: ss => retShapeHasSafe s || retShapeHasSafeList ss

end

def stepRetSafetyMap (s : Generic.Source F) (d : DataByteListDesc)
    (syms : List String) (cert : List (String × RetSafety)) : List (String × RetSafety) :=
  syms.filterMap fun nm =>
    match s.program.sourceFunction? nm with
    | some sfn =>
      if !Blake3Spec.hasNoControl sfn.body then none
      else
        let envU := sfn.params.map fun (p, t) =>
          (p, if coreTyFieldOnly t then .safe else .unknown)
        let shU := exprRetShape s d cert sfn.types envU sfn.body
        if shU.isSafe then some (nm, .uncond .safe)
        else
          let envC := sfn.params.map fun (p, _) => (p, .safe)
          let shC := exprRetShape s d cert sfn.types envC sfn.body
          if shC.isSafe && retShapeHasSafe shU then some (nm, .both shU)
          else if shC.isSafe then some (nm, .cond)
          else if retShapeHasSafe shU then some (nm, .uncond shU)
          else none
    | none =>
      match s.tables.findMap? nm with
      | some m => if coreTyFieldOnly m.result then some (nm, .uncond .safe) else none
      | none => none

def computeRetSafetyMap (s : Generic.Source F) (d : DataByteListDesc)
    (seeds : List String) (rounds : Nat := 16) : List (String × RetSafety) :=
  let syms := collectReachableSymbols s seeds
  let init := syms.map fun nm => (nm, RetSafety.uncond .safe)
  go rounds syms init
where
  go : Nat → List String → List (String × RetSafety) → List (String × RetSafety)
    | 0, _, cur => cur
    | n + 1, syms, cur => go n syms (stepRetSafetyMap s d syms cur)

def checkCombinedRetSafetyUncond (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (sh : RetShape) : Bool :=
  if InlineFuseProof.isProgQName nm then
    match fnsRun.find? (fun f => qualified f.name == nm) with
    | none => false
    | some f =>
      let bodyF := qualifyExprF F f.body
      Blake3Spec.hasNoControl bodyF &&
      let initEnv := f.params.map fun (p, _) => (p, RetShape.unknown)
      (exprRetShape s d cert [] initEnv bodyF).le sh
  else
    checkRetSafetyUncond s d cert nm sh

def checkCombinedRetSafetyCond (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) : Bool :=
  if InlineFuseProof.isProgQName nm then
    match fnsRun.find? (fun f => qualified f.name == nm) with
    | none => false
    | some f =>
      let bodyF := qualifyExprF F f.body
      Blake3Spec.hasNoControl bodyF &&
      let initEnv := f.params.map fun (p, _) => (p, RetShape.safe)
      (exprRetShape s d cert [] initEnv bodyF).isSafe
  else
    checkRetSafetyCond s d cert nm

/-- Combined return-safety certificate entry checker covering BOTH non-`Prog` library functions
in `s` AND `Prog::*` functions in `fnsRun` (e.g. the 21 non-`f13` bound functions and `_ixvm_*`
helpers such as `_ixvm_stream_to_D254`) under `unfusedWorldExcept skip s.world fnsRun`. -/
def checkCombinedRetSafetyEntry (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (rs : RetSafety) : Bool :=
  match rs with
  | .none => false
  | .uncond sh => checkCombinedRetSafetyUncond s fnsRun d cert nm sh
  | .cond => checkCombinedRetSafetyCond s fnsRun d cert nm
  | .both sh =>
    checkCombinedRetSafetyUncond s fnsRun d cert nm sh &&
    checkCombinedRetSafetyCond s fnsRun d cert nm

def checkCombinedRetSafetyMap (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) : Bool :=
  decide (fnsRun.map (·.name)).Nodup &&
  cert.all fun (nm, rs) => checkCombinedRetSafetyEntry s fnsRun d cert nm rs

private theorem unfusedWorldExcept_prepare_nonProg_sub {skip : List String}
    {s : Generic.Source F} {fnsRun : List Fn}
    {nm : String} {args : List (SourceValue F)}
    {res : Types × Environment F Nat × Aiur.Generic.Expr F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (hprep : (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun).prepare nm args = .ok res) :
    s.world.prepare nm args = .ok res := by
  rw [InlineFuseDriverBridge.unfusedWorldExcept,
      InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args] at hprep
  exact (InlineFuseDriverBridge.worldSub_stripProgAndSkipWorld skip s.world).prepare_sub _ _ _ hprep

/-- **Combined Soundness of `checkCombinedRetSafetyMap` on `unfusedWorldExcept`:**
if `checkCombinedRetSafetyMap s fnsRun d cert = true`, every `EvalFnN (unfusedWorldExcept skip
s.world fnsRun) depth` call to any certified library OR `Prog::*` symbol honors its `RetSafety`
specification (`uncond sh` or `cond`). -/
theorem evalFnN_ret_shape_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn} {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (hchk : checkCombinedRetSafetyMap s fnsRun d cert = true) :
    ∀ (depth : Nat) {nm : String} {args : List (SourceValue F)} {h r h'},
      EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) depth nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r) := by
  simp only [checkCombinedRetSafetyMap, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hnd, hallB⟩ := hchk
  have hall := List.all_eq_true.mp hallB
  set w := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  have haux : InlineFuseProof.SameAuxWorld w s.world :=
    InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
  have hMapSub : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      w.prepare nm args = .ok res → s.world.prepare nm args = .ok res :=
    fun _ _ _ hnp hprep => unfusedWorldExcept_prepare_nonProg_sub hnp hprep
  have hEvalC := @evalExprN_constantExpr_eq F _ _ w
  have hNoCtrlC := @hasNoControl_constantExpr F
  have hHasFns := InlineFuseProof.overlayWorld_hasFns
    (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world) hnd
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro nm args h r h' ev
    constructor
    · intro sh hlu
      have hent : checkCombinedRetSafetyUncond s fnsRun d cert nm sh = true := by
        rcases hlu with hlu | hlu
        · simpa [checkCombinedRetSafetyEntry] using hall (nm, .uncond sh) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkCombinedRetSafetyEntry, Bool.and_eq_true] at h
          exact h.1
      simp only [checkCombinedRetSafetyUncond] at hent
      cases hpr : InlineFuseProof.isProgQName nm with
      | true =>
        simp only [hpr, ↓reduceIte] at hent
        cases hf : fnsRun.find? (fun f => qualified f.name == nm) with
        | none => rw [hf] at hent; cases hent
        | some f =>
          rw [hf] at hent
          simp only [Bool.and_eq_true] at hent
          have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
          have hnmEq : qualified f.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
          have hwf : WorldHasFn w nm (f.params.map Prod.fst) (qualifyExprF F f.body) :=
            hnmEq ▸ hHasFns f hfMem
          cases ev with
          | returned hprep hex =>
            obtain ⟨_, _, _, rfl⟩ := hwf args _ _ _ hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          | intro hprep hbody =>
            obtain ⟨rfl, _, rfl, rfl⟩ := hwf args _ _ _ hprep
            have hEnvInit : EnvShapeSafe d h
                (f.params.map fun (p, _) => (p, RetShape.unknown))
                ((f.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 _
              have hs0 : s0 = .unknown := by
                have hmem := lookup_mem_se hlu0
                simp only [List.mem_map] at hmem
                obtain ⟨_, _, hp⟩ := hmem
                exact (Prod.mk.inj hp).2.symm
              subst hs0; trivial
            exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).of_le hent.2
      | false =>
        simp only [hpr, Bool.false_eq_true, ↓reduceIte, checkRetSafetyUncond] at hent
        cases hsf : s.program.sourceFunction? nm with
        | some sfn =>
          rw [hsf] at hent
          simp only [Bool.and_eq_true] at hent
          cases ev with
          | returned hprep hex =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨_, _, rfl⟩ := hprepS
              exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
            · cases hprepS
          | intro hprep hbody =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · next htywf =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨rfl, rfl, rfl⟩ := hprepS
              have hEnvInit : EnvShapeSafe d h
                  (sfn.params.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown))
                  ((sfn.params.map Prod.fst).zip args) := by
                intro x s0 u hlu0 hf0
                have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                    ps.map Prod.snd = vs.map Value.type →
                    (ps.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown)).lookup x = some s0 →
                    ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                    ValShapeSafe d h s0 u := by
                  intro ps vs hts h1 h2
                  induction ps generalizing vs with
                  | nil => simp at h1
                  | cons p rest ihp =>
                    rcases p with ⟨pn, pt⟩
                    cases vs with
                    | nil => simp at hts
                    | cons v vs' =>
                      simp only [List.map_cons, List.cons.injEq] at hts
                      simp only [List.map_cons, List.lookup] at h1
                      simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                      by_cases hxp : x = pn
                      · subst hxp
                        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                        subst h1 h2
                        split
                        · next hfo => exact valNoStreamOrD_of_type_fieldOnly (hts.1 ▸ hfo)
                        · trivial
                      · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                        have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                        rw [hbf1] at h1; rw [hbf2] at h2
                        exact ihp hts.2 h1 h2
                exact aux htywf.1 hlu0 hf0
              exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).of_le hent.2
            · cases hprepS
        | none =>
          rw [hsf] at hent
          cases hmap : s.tables.findMap? nm with
          | none => rw [hmap] at hent; cases hent
          | some m =>
            rw [hmap] at hent
            simp only [Bool.and_eq_true] at hent
            cases ev with
            | returned hprep hex =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨_, _, rfl⟩ := hprepS
                exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
            | intro hprep hbody =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
                rw [hmap, Option.some.injEq] at hm'; subst hm'
                obtain ⟨rfl, _⟩ := hEvalC c hbody
                exact ValShapeSafe.of_le (a := .safe) hent.2
                  (valNoStreamOrD_of_constant_fieldOnly hent.1 hcty)
    · intro hlu hArgsNo
      have hent : checkCombinedRetSafetyCond s fnsRun d cert nm = true := by
        rcases hlu with hlu | ⟨sh, hlu⟩
        · simpa [checkCombinedRetSafetyEntry] using hall (nm, .cond) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkCombinedRetSafetyEntry, Bool.and_eq_true] at h
          exact h.2
      simp only [checkCombinedRetSafetyCond] at hent
      cases hpr : InlineFuseProof.isProgQName nm with
      | true =>
        simp only [hpr, ↓reduceIte] at hent
        cases hf : fnsRun.find? (fun f => qualified f.name == nm) with
        | none => rw [hf] at hent; cases hent
        | some f =>
          rw [hf] at hent
          simp only [Bool.and_eq_true] at hent
          have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
          have hnmEq : qualified f.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
          have hwf : WorldHasFn w nm (f.params.map Prod.fst) (qualifyExprF F f.body) :=
            hnmEq ▸ hHasFns f hfMem
          cases ev with
          | returned hprep hex =>
            obtain ⟨_, _, _, rfl⟩ := hwf args _ _ _ hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          | intro hprep hbody =>
            obtain ⟨rfl, _, rfl, rfl⟩ := hwf args _ _ _ hprep
            have hEnvInit : EnvShapeSafe d h
                (f.params.map fun (p, _) => (p, RetShape.safe))
                ((f.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 hf0
              have aux : ∀ {ps : List (String × Lower.Ty)} {vs : List (SourceValue F)},
                  (∀ a ∈ vs, ValNoStreamOrD d h a) →
                  (ps.map fun (p, _) => (p, RetShape.safe)).lookup x = some s0 →
                  ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                  ValShapeSafe d h s0 u := by
                intro ps vs hav h1 h2
                induction ps generalizing vs with
                | nil => simp at h1
                | cons p rest ihp =>
                  rcases p with ⟨pn, pt⟩
                  cases vs with
                  | nil => simp at h2
                  | cons v vs' =>
                    simp only [List.map_cons, List.lookup] at h1
                    simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                    by_cases hxp : x = pn
                    · subst hxp
                      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                      subst h1 h2
                      exact hav v List.mem_cons_self
                    · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                      have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                      rw [hbf1] at h1; rw [hbf2] at h2
                      exact ihp (fun a ha => hav a (List.mem_cons_of_mem _ ha)) h1 h2
              exact aux hArgsNo hlu0 hf0
            exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).toNoStreamOrD hent.2
      | false =>
        simp only [hpr, Bool.false_eq_true, ↓reduceIte, checkRetSafetyCond] at hent
        cases hsf : s.program.sourceFunction? nm with
        | some sfn =>
          rw [hsf] at hent
          simp only [Bool.and_eq_true] at hent
          cases ev with
          | returned hprep hex =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨_, _, rfl⟩ := hprepS
              exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
            · cases hprepS
          | intro hprep hbody =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨rfl, rfl, rfl⟩ := hprepS
              have hEnvInit : EnvShapeSafe d h
                  (sfn.params.map fun (p, _) => (p, .safe))
                  ((sfn.params.map Prod.fst).zip args) := by
                intro x s0 u hlu0 hf0
                have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                    (∀ a ∈ vs, ValNoStreamOrD d h a) →
                    (ps.map fun (p, _) => (p, RetShape.safe)).lookup x = some s0 →
                    ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                    ValShapeSafe d h s0 u := by
                  intro ps vs hav h1 h2
                  induction ps generalizing vs with
                  | nil => simp at h1
                  | cons p rest ihp =>
                    rcases p with ⟨pn, pt⟩
                    cases vs with
                    | nil => simp at h2
                    | cons v vs' =>
                      simp only [List.map_cons, List.lookup] at h1
                      simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                      by_cases hxp : x = pn
                      · subst hxp
                        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                        subst h1 h2
                        exact hav v List.mem_cons_self
                      · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                        have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                        rw [hbf1] at h1; rw [hbf2] at h2
                        exact ihp (fun a ha => hav a (List.mem_cons_of_mem _ ha)) h1 h2
                exact aux hArgsNo hlu0 hf0
              exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).toNoStreamOrD hent.2
            · cases hprepS
        | none =>
          rw [hsf] at hent
          cases hmap : s.tables.findMap? nm with
          | none => rw [hmap] at hent; cases hent
          | some m =>
            rw [hmap] at hent
            cases ev with
            | returned hprep hex =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨_, _, rfl⟩ := hprepS
                exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
            | intro hprep hbody =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
                rw [hmap, Option.some.injEq] at hm'; subst hm'
                obtain ⟨rfl, _⟩ := hEvalC c hbody
                exact valNoStreamOrD_of_constant_fieldOnly hent hcty

/-- Decidable predicate that `cert.lookup nm` certifies `ValNoStreamOrD` (either unconditionally
safe or safe on safe args). -/
def retCertGuaranteesNoD (cert : List (String × RetSafety)) (nm : String) : Bool :=
  match cert.lookup nm with
  | some (.uncond sh) => sh.isSafe
  | some .cond | some (.both _) => true
  | _ => false

theorem evalFnN_ret_valNoStreamOrD_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn} {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (hchk : checkCombinedRetSafetyMap s fnsRun d cert = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h r h'}
    (hArgsNo : ∀ a ∈ args, ValNoStreamOrD d h a)
    (hCert : retCertGuaranteesNoD cert nm = true)
    (ev : EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) depth nm args h r h') :
    ValNoStreamOrD d h' r := by
  have ⟨hU, hC⟩ := evalFnN_ret_shape_unfusedWorldExcept hchk depth ev
  unfold retCertGuaranteesNoD at hCert
  cases hlu : cert.lookup nm with
  | none => rw [hlu] at hCert; cases hCert
  | some rs =>
    rw [hlu] at hCert
    cases rs with
    | none => cases hCert
    | uncond sh => exact (hU sh (Or.inl hlu)).toNoStreamOrD hCert
    | cond => exact hC (Or.inl hlu) hArgsNo
    | both sh => exact hC (Or.inr ⟨sh, hlu⟩) hArgsNo

/-- Total bounded-BFS discovery of reachable symbols across BOTH `fnsRun` (`Prog::*`) and
`s.program` (non-`Prog`), plus optimistic fixed-point computation of `RetSafety` verified
independently by `checkCombinedRetSafetyMap`. -/
def collectCombinedReachableSymbols (s : Generic.Source F) (fnsRun : List Fn)
    (seeds : List String) (fuel : Nat := 1024) : List String :=
  go fuel seeds []
where
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, nm :: rest, seen =>
      if seen.contains nm then go fuel rest seen
      else
        let seen' := nm :: seen
        let nexts :=
          if InlineFuseProof.isProgQName nm then
            match fnsRun.find? (fun f => qualified f.name == nm) with
            | some f => (Generic.sourceCalls [] (qualifyExprF F f.body)).map Instance.symbol
            | none => []
          else
            match s.program.sourceFunction? nm with
            | some sfn => (Generic.sourceCalls sfn.types sfn.body).map Instance.symbol
            | none => []
        go fuel (nexts ++ rest) seen'

def stepCombinedRetSafetyMap (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (syms : List String) (cert : List (String × RetSafety)) : List (String × RetSafety) :=
  syms.filterMap fun nm =>
    if InlineFuseProof.isProgQName nm then
      match fnsRun.find? (fun f => qualified f.name == nm) with
      | none => none
      | some f =>
        let bodyF := qualifyExprF F f.body
        if !Blake3Spec.hasNoControl bodyF then none
        else
          let envU := f.params.map fun (p, _) => (p, RetShape.unknown)
          let shU := exprRetShape s d cert [] envU bodyF
          if shU.isSafe then some (nm, .uncond .safe)
          else
            let envC := f.params.map fun (p, _) => (p, RetShape.safe)
            let shC := exprRetShape s d cert [] envC bodyF
            if shC.isSafe && retShapeHasSafe shU then some (nm, .both shU)
            else if shC.isSafe then some (nm, .cond)
            else if retShapeHasSafe shU then some (nm, .uncond shU)
            else none
    else
      match s.program.sourceFunction? nm with
      | some sfn =>
        if !Blake3Spec.hasNoControl sfn.body then none
        else
          let envU := sfn.params.map fun (p, t) =>
            (p, if coreTyFieldOnly t then .safe else .unknown)
          let shU := exprRetShape s d cert sfn.types envU sfn.body
          if shU.isSafe then some (nm, .uncond .safe)
          else
            let envC := sfn.params.map fun (p, _) => (p, .safe)
            let shC := exprRetShape s d cert sfn.types envC sfn.body
            if shC.isSafe && retShapeHasSafe shU then some (nm, .both shU)
            else if shC.isSafe then some (nm, .cond)
            else if retShapeHasSafe shU then some (nm, .uncond shU)
            else none
      | none =>
        match s.tables.findMap? nm with
        | some m => if coreTyFieldOnly m.result then some (nm, .uncond .safe) else none
        | none => none

def computeCombinedRetSafetyMap (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (seeds : List String) (rounds : Nat := 16) : List (String × RetSafety) :=
  let syms := collectCombinedReachableSymbols s fnsRun seeds
  let init := syms.map fun nm => (nm, RetSafety.uncond .safe)
  go rounds syms init
where
  go : Nat → List String → List (String × RetSafety) → List (String × RetSafety)
    | 0, _, cur => cur
    | n + 1, syms, cur => go n syms (stepCombinedRetSafetyMap s fnsRun d syms cur)

end RetSafetyEval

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

/-! ### 4.2 Proof-Only 64-Byte Unrolled `peelStep` & `_virtual_toStream64` -/

/-- Unqualified function name for the proof-only 64-byte-unrolled virtual byte-list converter. -/
def virtualToStream64Name (d : DataByteListDesc) : String :=
  "_virtual_toStream64_" ++ d.enumName

/-- `Lists::Node<UInt8::U8>::Nil` heap allocation expression (`Bytes::Stream` empty). -/
def streamNilExpr : Aiur.Generic.Expr F :=
  .store (.construct "Lists::Node" (some [.field]) "Nil" [])

/-- `Lists::Node<UInt8::U8>::Cons(UInt8::from_field(hdE), tlE)` heap allocation expression. -/
def streamConsExpr (hdE tlE : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .store (.construct "Lists::Node" (some [.field]) "Cons"
    [.call "UInt8::from_field" (some []) [hdE], tlE])

/-- Proof-only `n`-byte inline peeling expression with inline `.nil` check at `n = 0`:
- `peelStep d 0 xsE` checks `d.nilCtor` inline (returning `streamNilExpr` with 0 recursive calls)
  and only calls `Prog::_virtual_toStream64_<D>` on non-empty tails.
- `peelStep d (n + 1) xsE` peels one byte (checking `< 256` via depth-0 `UInt8::from_field`)
  and continues inline with `peelStep d n`. -/
def peelStep (d : DataByteListDesc) : Nat → Aiur.Generic.Expr F → Aiur.Generic.Expr F
  | 0, xsE =>
      .letValue (.bind "_vp_rem") xsE
        (.matchValue (.var "_vp_rem")
          [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
            (.wildcard, .call (qualified (virtualToStream64Name d)) (some []) [.var "_vp_rem"]) ])
  | n + 1, xsE =>
      let bNm := "_vp_b" ++ toString (n + 1)
      let tNm := "_vp_t" ++ toString (n + 1)
      .matchValue xsE
        [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
          (.construct (.named (qualified d.enumName) []) d.consCtor [.bind bNm, .load (.bind tNm)],
            streamConsExpr (.var bNm) (peelStep d n (.var tNm))) ]

/-- Body of the proof-only `Prog::_virtual_toStream64_<D>(xs)` helper in `virtualOrigWorld`. -/
def virtualToStream64Body (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  peelStep d 64 (.var "xs")

/-- Exact call depth needed by `Prog::_virtual_toStream64_<D>` on a byte list `bs`:
`0` for `[]`, `1` for `1..64` bytes, `2` for `65..128` bytes, in general `(bs.length + 63) / 64`. -/
def toStream64Depth (bs : List UInt8) : Nat :=
  (bs.length + 63) / 64

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_peelStep (d : DataByteListDesc) :
    ∀ (n : Nat) (xsE : Aiur.Generic.Expr F),
      isPlainExpr xsE = true → isPlainExpr (peelStep d n xsE) = true
  | 0, xsE, hxs => by
    simp [peelStep, streamNilExpr, isPlainExpr, isPlainList, isPlainArms, hxs]
  | n + 1, xsE, hxs => by
    simp only [peelStep, streamNilExpr, streamConsExpr, isPlainExpr, isPlainList, isPlainArms,
      hxs, Bool.true_and, Bool.and_true]
    exact isPlainExpr_peelStep d n (.var _) rfl

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_virtualToStream64Body (d : DataByteListDesc) :
    isPlainExpr (virtualToStream64Body (F := F) d) = true :=
  isPlainExpr_peelStep d 64 (.var "xs") rfl

/-! ### 4.3 Strict `Blake3::hash_blocks` & `Blake3::hash` Depth-to-Length Bounds -/

private abbrev b3GByteS (n : Nat) : Aiur.Generic.Expr F :=
  .global s!"UInt8::BYTE_{n}" (some .field)

private def b3NilPatS : Aiur.Generic.Pattern F :=
  .construct (.named "Lists::Node" [.field]) "Nil" []

private def b3HashBlocksBodyS : Aiur.Generic.Expr F :=
  .matchValue (.call "Blake3::take_block" (some []) [.var "input"])
    [(.construct (.named "Blake3::BlockRead" []) "Short" [],
       .call "Blake3::compress_chunks" (some [])
         [.var "input",
          .store (.construct "Lists::Node" (some [.field]) "Nil" []),
          .literal (0 : F),
          .binary .mul (.literal (64 : F)) (.var "block_no"),
          .var "chunk_count", .var "cv", .var "layer"]),
     (.construct (.named "Blake3::BlockRead" []) "Full" [.bind "block", .bind "rest"],
       .letValue (.bind "CHUNK_START") (.literal (1 : F)) <|
       .letValue (.bind "CHUNK_END") (.literal (2 : F)) <|
       .letValue (.bind "ROOT") (.literal (8 : F)) <|
       .letValue (.bind "empty")
         (.matchValue (.load (.var "rest"))
           [(b3NilPatS, .literal (1 : F)), (.wildcard, .literal (0 : F))]) <|
       .letValue (.bind "at15")
         (.call "Fields::is_zero" (some []) [.binary .sub (.var "block_no") (.literal (15 : F))]) <|
       .letValue (.bind "start_flag")
         (.call "Fields::is_zero" (some []) [.var "block_no"]) <|
       .letValue (.bind "end_flag")
         (.binary .sub (.binary .add (.var "empty") (.var "at15"))
                       (.binary .mul (.var "empty") (.var "at15"))) <|
       .letValue (.bind "root_flag")
         (.binary .mul (.var "empty")
           (.call "UInt64::is_zero" (some []) [.load (.var "chunk_count")])) <|
       .letValue (.bind "flags")
         (.binary .add
           (.binary .add (.binary .mul (.var "CHUNK_START") (.var "start_flag"))
                         (.binary .mul (.var "CHUNK_END") (.var "end_flag")))
           (.binary .mul (.var "ROOT") (.var "root_flag"))) <|
       .letValue (.bind "digest")
         (.call "Blake3::compress_init" (some [])
           [.load (.var "cv"), .var "block", .load (.var "chunk_count"),
            .literal (64 : F), .var "flags"]) <|
       .matchValue (.tuple [.var "empty", .var "at15"])
         [(.tuple [.literal (1 : F), .wildcard],
            .store (.construct "Blake3::LayerNode" (some []) "Push" [.var "layer", .var "digest"])),
          (.tuple [.wildcard, .literal (1 : F)],
            .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
            .call "Blake3::hash_blocks" (some [])
              [.var "rest", .literal (0 : F),
               .store (.call "UInt64::wrapping_succ" (some []) [.load (.var "chunk_count")]),
               .store (.var "IV"),
               .store (.construct "Blake3::LayerNode" (some []) "Push" [.var "layer", .var "digest"])]),
          (.tuple [.wildcard, .wildcard],
            .call "Blake3::hash_blocks" (some [])
              [.var "rest",
               .binary .add (.var "block_no") (.literal (1 : F)),
               .var "chunk_count",
               .store (.var "digest"),
               .var "layer"])])]

private def b3HashBodyS : Aiur.Generic.Expr F :=
  .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
  .call "Blake3::compress_layer" (some [])
    [.call "Blake3::hash_blocks" (some [])
      [.var "input", .literal (0 : F),
       .store (.repeat (b3GByteS 0) 8),
       .store (.var "IV"),
       .store (.construct "Blake3::LayerNode" (some []) "Nil" [])]]

omit [Field F] in
private theorem match_tuple2_lw_se (world : World F) (h : Heap F) (a x : F) (y : SourceValue F) :
    world.matchPattern [] h (.tuple [.literal a, .wildcard]) (.tuple [.field x, y]) =
      .ok (if a = x then some [] else none) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  simp only [Aiur.Pattern.bindings, pure, Except.pure]
  by_cases ha : a = x <;> simp [ha]

omit [Field F] in
private theorem match_tuple2_wl_val_se (world : World F) (h : Heap F) (b : F) (x y : SourceValue F)
    {bs : Environment F Nat}
    (hm : world.matchPattern [] h (.tuple [.wildcard, .literal b]) (.tuple [x, y]) = .ok (some bs)) :
    bs = [] := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _ at hm
  rw [matchPatternWith] at hm
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure] at hm
  rw [matchPatternWith, matchPatternWith] at hm
  cases y with
  | field y' =>
    simp only [Aiur.Pattern.bindings, pure, Except.pure] at hm
    by_cases hby : b = y'
    · simp only [hby, ↓reduceIte, List.nil_append, Except.ok.injEq, Option.some.injEq] at hm
      exact hm.symm
    · simp only [hby, ↓reduceIte] at hm; cases hm
  | tuple _ | ptr _ _ | construct _ _ _ =>
    simp only [Aiur.Pattern.bindings, pure, Except.pure] at hm; cases hm

omit [Field F] in
private theorem match_tuple2_ww_se (world : World F) (h : Heap F) (x y : SourceValue F) :
    world.matchPattern [] h (.tuple [.wildcard, .wildcard]) (.tuple [x, y]) = .ok (some []) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  rfl

private theorem evalFnN_noControl_inv_se {world : World F} {d : Nat} {name : String}
    {paramNames : List String} {body : Aiur.Generic.Expr F} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hfn : WorldHasFn world name paramNames body)
    (hnc : Blake3Spec.hasNoControl body = true)
    (ev : EvalFnN world d name args h r h') :
    args.length = paramNames.length ∧
    EvalExprN world d [] (paramNames.zip args) body h r h' := by
  cases ev with
  | intro hprep hev =>
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hfn _ _ _ _ hprep
    exact ⟨hlen, hev⟩
  | returned hprep hex =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn _ _ _ _ hprep
    exact False.elim (Blake3Spec.no_evalExit_of_noControl hnc hex.toEvalExit)

/-- **Strict depth-indexed input-size bound for `Blake3::hash_blocks`:**
every `EvalFnN world d` call to `Blake3::hash_blocks` on a byte stream `bytes` satisfies
`1 ≤ d ∧ bytes.length ≤ 64 * d` (tighter by 1 than `64 * (d + 1)` because `take_block` consumes
a call at `dTB < d`). -/
theorem eval_blake3_hash_blocks_N_bound_strict {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) :
    ∀ (d : Nat) {bytes : List UInt8} {inp vBlockNo vChunkCount vCV vLayer r : SourceValue F}
      {h h' : Heap F},
      ByteStreamRel h bytes inp →
      EvalFnN world d "Blake3::hash_blocks" [inp, vBlockNo, vChunkCount, vCV, vLayer] h r h' →
      1 ≤ d ∧ bytes.length ≤ 64 * d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro bytes inp vBlockNo vChunkCount vCV vLayer r h h' hs ev
    have hfn : WorldHasFn world "Blake3::hash_blocks"
        ["input", "block_no", "chunk_count", "cv", "layer"] b3HashBlocksBodyS :=
      lib.blake3_hash_blocks
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn rfl ev
    obtain ⟨vTB, hTB, bsTB, armTB, evTB, hselTB, dbTB⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨dTB, vinp', _, hltTB, evinp', calTB⟩ := KernelPrimSpec.evalExprN_call1_inv evTB
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evinp'
    obtain ⟨rfl, hTBRes⟩ := Blake3Spec.eval_take_block lib hs calTB.toEvalFn
    rcases hTBRes with ⟨hlt64, _⟩ | ⟨hle64, tailPtr, rfl, htail⟩
    · exact ⟨by omega, by omega⟩
    · rcases Blake3Spec.selectArm_cons_inv hselTB with ⟨hm1, _⟩ | ⟨_, hselTB2⟩
      · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
          Instance.symbol] at hm1
      · rcases Blake3Spec.selectArm_cons_inv hselTB2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
            Instance.symbol, matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨_, _, evCS, k1⟩ := evalExprN_let_bind_inv dbTB
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evCS
          obtain ⟨_, _, evCE, k2⟩ := evalExprN_let_bind_inv k1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evCE
          obtain ⟨_, _, evRT, k3⟩ := evalExprN_let_bind_inv k2
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evRT
          obtain ⟨vEm, _, evEm, k4⟩ := evalExprN_let_bind_inv k3
          rcases KernelPrimSpec.evalExprN_match_list_nil_wild_var_inv rfl htail evEm with
            ⟨hDropNil, _⟩ | ⟨_, evZero⟩
          · have hDropLen : (bytes.drop 64).length = 0 := by simp [hDropNil]
            rw [List.length_drop] at hDropLen
            exact ⟨by omega, by omega⟩
          · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
            obtain ⟨vAt, h5, ev5, k5⟩ := evalExprN_let_bind_inv k4
            obtain ⟨_, h6, ev6, k6⟩ := evalExprN_let_bind_inv k5
            obtain ⟨_, h7, ev7, k7⟩ := evalExprN_let_bind_inv k6
            obtain ⟨_, h8, ev8, k8⟩ := evalExprN_let_bind_inv k7
            obtain ⟨_, h9, ev9, k9⟩ := evalExprN_let_bind_inv k8
            obtain ⟨_, h10, ev10, k10⟩ := evalExprN_let_bind_inv k9
            have ext10 :=
              ((((ev5.heap_extends.trans ev6.heap_extends).trans ev7.heap_extends).trans
                ev8.heap_extends).trans ev9.heap_extends).trans ev10.heap_extends
            obtain ⟨vsc, _, bsSc, armSc, evSc, hselSc, dbSc⟩ := KernelPrimSpec.evalExprN_match_inv k10
            obtain ⟨vem', vat', _, evem', evat', rfl⟩ := KernelPrimSpec.evalExprN_tuple2_inv evSc
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evem'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evat'
            rcases Blake3Spec.selectArm_cons_inv hselSc with ⟨hmc1, _⟩ | ⟨_, hselSc2⟩
            · rw [match_tuple2_lw_se] at hmc1
              simp [one_ne_zero] at hmc1
            · rcases Blake3Spec.selectArm_cons_inv hselSc2 with ⟨hmc2, rfl⟩ | ⟨_, hselSc3⟩
              · have hbsNil : bsSc = [] := match_tuple2_wl_val_se _ _ _ _ _ hmc2
                subst hbsNil
                simp only [List.nil_append] at dbSc
                obtain ⟨_, _, evIV, k11⟩ := evalExprN_let_bind_inv dbSc
                obtain ⟨d', vs, hCall, hlt, hArgs, calRec⟩ := evalExprN_call_inv k11
                cases hArgs with | cons e0 r1 =>
                cases r1 with | cons e1 r2 =>
                cases r2 with | cons e2 r3 =>
                cases r3 with | cons e3 r4 =>
                cases r4 with | cons e4 r5 =>
                cases r5
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl e0
                have extAll :=
                  ((((ext10.trans evIV.heap_extends).trans e1.heap_extends).trans
                    e2.heap_extends).trans e3.heap_extends).trans e4.heap_extends
                have ⟨_, hrec⟩ := ih d' hlt (htail.mono extAll) calRec
                rw [List.length_drop] at hrec
                exact ⟨by omega, by omega⟩
              · rcases Blake3Spec.selectArm_cons_inv hselSc3 with ⟨hmc3, rfl⟩ | ⟨_, hselSc4⟩
                · rw [match_tuple2_ww_se] at hmc3
                  cases hmc3
                  simp only [List.nil_append] at dbSc
                  obtain ⟨d', vs, hCall, hlt, hArgs, calRec⟩ := evalExprN_call_inv dbSc
                  cases hArgs with | cons e0 r1 =>
                  cases r1 with | cons e1 r2 =>
                  cases r2 with | cons e2 r3 =>
                  cases r3 with | cons e3 r4 =>
                  cases r4 with | cons e4 r5 =>
                  cases r5
                  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl e0
                  have extAll :=
                    (((ext10.trans e1.heap_extends).trans e2.heap_extends).trans
                      e3.heap_extends).trans e4.heap_extends
                  have ⟨_, hrec⟩ := ih d' hlt (htail.mono extAll) calRec
                  rw [List.length_drop] at hrec
                  exact ⟨by omega, by omega⟩
                · exact False.elim (Blake3Spec.selectArm_nil_inv hselSc4)
        · exfalso
          simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
            Instance.symbol, matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Strict depth-indexed input-size bound for `Blake3::hash`:**
every `EvalFnN world dHash` call to `Blake3::hash` on a byte stream `bytes` satisfies
`2 ≤ dHash ∧ bytes.length ≤ 64 * (dHash - 1)`. -/
theorem eval_blake3_hash_N_bound_strict {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) {dHash : Nat}
    {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : ByteStreamRel h bytes inp)
    (ev : EvalFnN world dHash "Blake3::hash" [inp] h r h') :
    2 ≤ dHash ∧ bytes.length ≤ 64 * (dHash - 1) := by
  have hfn : WorldHasFn world "Blake3::hash" ["input"] b3HashBodyS := lib.blake3_hash
  obtain ⟨_, body⟩ := evalFnN_noControl_inv_se hfn rfl ev
  obtain ⟨_, _, evIV, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, evLay, _⟩ := KernelPrimSpec.evalExprN_call1_inv k1
  obtain ⟨d', vs, hCall, hlt, hArgs, calHB⟩ := evalExprN_call_inv evLay
  cases hArgs with | cons e0 r1 =>
  cases r1 with | cons e1 r2 =>
  cases r2 with | cons e2 r3 =>
  cases r3 with | cons e3 r4 =>
  cases r4 with | cons e4 r5 =>
  cases r5
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl e0
  have extAll :=
    (((evIV.heap_extends.trans e1.heap_extends).trans e2.heap_extends).trans
      e3.heap_extends).trans e4.heap_extends
  have ⟨hd1, hrec⟩ := eval_blake3_hash_blocks_N_bound_strict lib d' (hs.mono extAll) calHB
  exact ⟨by omega, by omega⟩

/-- Key depth inequality for zero-slack `f13` (`blake3.hash_words`) discharge:
`toStream64Depth bytes < dHash` whenever `Blake3::hash` evaluates at depth `dHash`. -/
theorem toStream64Depth_lt_of_blake3Hash {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) {dHash : Nat}
    {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : ByteStreamRel h bytes inp)
    (ev : EvalFnN world dHash "Blake3::hash" [inp] h r h') :
    toStream64Depth bytes < dHash := by
  have ⟨hd2, hlen⟩ := eval_blake3_hash_N_bound_strict lib hs ev
  unfold toStream64Depth
  omega

/-! ### 4.4 Forward Evaluation of `peelStep` & `_virtual_toStream64` with `ShadowHeap` + `HeapValRel` -/

private theorem constructorName_named_se (s : String) :
    constructorName [] (.named s []) = s := by
  simp [constructorName, Generic.Ty.toCore, Instance.symbol]

omit [Field F] in
private theorem matchPattern_dNil_hit {world : World F} {d : DataByteListDesc} {h : Heap F} :
    world.matchPattern [] h (.construct (.named (qualified d.enumName) []) d.nilCtor [])
      (.construct (qualified d.enumName) d.nilCtor []) = .ok (some []) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp [constructorName_named_se, matchListWith, bind, Except.bind, pure, Except.pure]

omit [Field F] in
private theorem matchPattern_dNil_miss_cons {world : World F} {d : DataByteListDesc} {h : Heap F}
    (hne : d.nilCtor ≠ d.consCtor) {vs : List (SourceValue F)} :
    world.matchPattern [] h (.construct (.named (qualified d.enumName) []) d.nilCtor [])
      (.construct (qualified d.enumName) d.consCtor vs) = .ok none := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  have hcb : (d.consCtor != d.nilCtor) = true := bne_iff_ne.mpr (Ne.symm hne)
  simp [constructorName_named_se, hcb, pure, Except.pure]

private theorem matchPattern_dCons_hit {world : World F} {d : DataByteListDesc} {h : Heap F}
    {bNm tNm : String} {b : UInt8} {aTail : Nat} {vTail : SourceValue F}
    (hget : h[aTail]? = some vTail) (hty : vTail.type = .enum (qualified d.enumName)) :
    world.matchPattern [] h
      (.construct (.named (qualified d.enumName) []) d.consCtor [.bind bNm, .load (.bind tNm)])
      (.construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) aTail]) =
      .ok (some [(bNm, .field (b.toNat : F)), (tNm, vTail)]) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [constructorName_named_se, bne_self_eq_false, List.length_cons, List.length_nil,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  simp only [loadValue, hget, hty, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind,
    pure, Except.pure]
  rw [matchPatternWith]
  simp [pure, Except.pure]

omit [DecidableEq F] in
private theorem dataByteListRel_type_eq {en nilC consC : String} {h : Heap F}
    {bs : List UInt8} {v : SourceValue F}
    (hd : DataByteListRel en nilC consC h bs v) : v.type = .enum en := by
  cases hd <;> simp

/-- Forward evaluation of `peelStep d n (.var xsNm)` in `worldOrig` at exact depth budget
`depth`, building a `ByteStreamRel` in `hOrig'` shadowed by the existing `ByteStreamRel`
in `hOpt` (`ShadowHeap` + `HeapValRel`). -/
private theorem eval_peelStep_forward {d : DataByteListDesc} {worldOrig : World F}
    (hne : d.nilCtor ≠ d.consCtor)
    (hprepFn : ∀ vOrig,
      worldOrig.prepare (qualified (virtualToStream64Name d)) [vOrig] =
        .ok ([], [("xs", vOrig)], virtualToStream64Body d))
    (hu8 : U8FromFieldSpec worldOrig) :
    ∀ (depth : Nat),
      ∀ (n : Nat) (locals : Environment F Nat) (xsNm : String)
        (bs : List UInt8) (sOpt vOrig : SourceValue F) (hOpt hOrig : Heap F),
        locals.find? (·.1 == xsNm) = some (xsNm, vOrig) →
        ByteStreamRel hOpt bs sOpt →
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig →
        ShadowHeap d hOpt hOrig →
        ((bs.length ≤ n ∧ (bs = [] ∨ 1 ≤ depth)) ∨
          (n < bs.length ∧ toStream64Depth (bs.drop n) < depth)) →
        ∃ sOrig hOrig',
          Heap.Extends hOrig hOrig' ∧
          ByteStreamRel hOrig' bs sOrig ∧
          HeapValRel hOpt hOrig' sOpt sOrig ∧
          ShadowHeap d hOpt hOrig' ∧
          EvalExprN worldOrig depth [] locals (peelStep d n (.var xsNm)) hOrig sOrig hOrig' := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ihDepth =>
    intro n
    induction n with
    | zero =>
      intro locals xsNm bs sOpt vOrig hOpt hOrig hfind hsOpt hdOrig hsh hBud
      cases hdOrig with
      | nil =>
        cases hsOpt with
        | nil hO =>
          let vNil : SourceValue F := .construct (qualified d.enumName) d.nilCtor []
          let uNil : SourceValue F := .construct Blake3Spec.byteStreamEnum "Nil" []
          let sOrig : SourceValue F := .ptr (.enum Blake3Spec.byteStreamEnum) hOrig.length
          let hOrig' : Heap F := hOrig ++ [uNil]
          have hsh' : ShadowHeap d hOpt hOrig' :=
            hsh.snoc_orig_shadow hO (.construct .nil)
          have hvr : HeapValRel hOpt hOrig' (.ptr (.enum Blake3Spec.byteStreamEnum) _) sOrig :=
            .ptr hO (by simp [hOrig', uNil]) (by simp) (by simp) (.construct .nil)
          have hbs' : ByteStreamRel hOrig' [] sOrig := .nil (by simp [hOrig', uNil])
          have hEvNil : EvalExprN worldOrig depth [] (("_vp_rem", vNil) :: locals)
              streamNilExpr hOrig sOrig hOrig' := by
            have hst : EvalExprN worldOrig depth [] (("_vp_rem", vNil) :: locals)
                (.construct "Lists::Node" (some [.field]) "Nil" []) hOrig uNil hOrig := by
              simpa [uNil, Blake3Spec.byteStreamEnum_inst] using
                (EvalExprN.construct .nil :
                  EvalExprN worldOrig depth [] (("_vp_rem", vNil) :: locals)
                    (.construct "Lists::Node" (some [.field]) "Nil" []) hOrig
                    (.construct (instanceName [] "Lists::Node" (some [.field])) "Nil" []) hOrig)
            simpa [streamNilExpr, sOrig, hOrig', uNil, Value.type] using EvalExprN.store hst
          have hsel : SourceSemantics.selectArm worldOrig [] hOrig vNil
              [(.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
               (.wildcard, .call (qualified (virtualToStream64Name d)) (some []) [.var "_vp_rem"])] =
              .ok (some ([], streamNilExpr)) := by
            simp [vNil, SourceSemantics.selectArm, matchPattern_dNil_hit, bind, Except.bind, pure, Except.pure]
          have hMatch : EvalExprN worldOrig depth [] (("_vp_rem", vNil) :: locals)
              (.matchValue (.var "_vp_rem")
                [(.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
                 (.wildcard, .call (qualified (virtualToStream64Name d)) (some []) [.var "_vp_rem"])])
              hOrig sOrig hOrig' :=
            .matchValue (.var (by simp)) hsel (by simpa using hEvNil)
          have hLet : EvalExprN worldOrig depth [] locals (peelStep d 0 (.var xsNm)) hOrig sOrig hOrig' :=
            .letValue (.var hfind)
              (by simp [World.matchPattern, matchPatternWith, pure, Except.pure] :
                worldOrig.matchPattern [] hOrig (.bind "_vp_rem") vNil = .ok (some [("_vp_rem", vNil)]))
              hMatch
          exact ⟨sOrig, hOrig', Heap.Extends.snoc _ _, hbs', hvr, hsh', hLet⟩
      | @cons b rest aTail vTail hget hdTail =>
        let vCons : SourceValue F :=
          .construct (qualified d.enumName) d.consCtor
            [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) aTail]
        have hdSub : toStream64Depth (b :: rest) < depth := by
          rcases hBud with ⟨hlen, _⟩ | ⟨_, hlt⟩
          · simp at hlen
          · simpa using hlt
        set d' := toStream64Depth (b :: rest)
        have hBud' : ((b :: rest).length ≤ 64 ∧ (b :: rest = [] ∨ 1 ≤ d')) ∨
            (64 < (b :: rest).length ∧ toStream64Depth ((b :: rest).drop 64) < d') := by
          by_cases hle : (b :: rest).length ≤ 64
          · left; refine ⟨hle, Or.inr ?_⟩; unfold d' toStream64Depth; simp; omega
          · right; refine ⟨by omega, ?_⟩
            unfold d' toStream64Depth; rw [List.length_drop]; omega
        obtain ⟨sOrig, hOrig', ext, hbs', hvr, hsh', evBody⟩ :=
          ihDepth d' hdSub 64 [("xs", vCons)] "xs" (b :: rest) sOpt vCons hOpt hOrig
            (by simp) hsOpt (.cons hget hdTail) hsh hBud'
        have hCal : EvalFnN worldOrig d' (qualified (virtualToStream64Name d))
            [vCons] hOrig sOrig hOrig' :=
          EvalFnN.intro (hprepFn vCons) evBody
        have hEvCal : EvalExprN worldOrig depth [] (("_vp_rem", vCons) :: locals)
            (.call (qualified (virtualToStream64Name d)) (some []) [.var "_vp_rem"])
            hOrig sOrig hOrig' := by
          have hinst : instanceName [] (qualified (virtualToStream64Name d)) (some []) =
              qualified (virtualToStream64Name d) := by
            simp [instanceName, Instance.symbol]
          have hVar : EvalExprN worldOrig depth [] (("_vp_rem", vCons) :: locals)
              (.var "_vp_rem") hOrig vCons hOrig := .var (by simp)
          exact .call hdSub (.cons hVar .nil) (by simpa [hinst] using hCal)
        have hsel : SourceSemantics.selectArm worldOrig [] hOrig vCons
            [(.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
             (.wildcard, .call (qualified (virtualToStream64Name d)) (some []) [.var "_vp_rem"])] =
            .ok (some ([], .call (qualified (virtualToStream64Name d)) (some []) [.var "_vp_rem"])) := by
          simp only [SourceSemantics.selectArm, vCons, matchPattern_dNil_miss_cons hne,
            bind, Except.bind]
          simp [World.matchPattern, matchPatternWith, pure, Except.pure]
        have hMatch : EvalExprN worldOrig depth [] (("_vp_rem", vCons) :: locals)
            (.matchValue (.var "_vp_rem")
              [(.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
               (.wildcard, .call (qualified (virtualToStream64Name d)) (some []) [.var "_vp_rem"])])
            hOrig sOrig hOrig' :=
          .matchValue (.var (by simp)) hsel (by simpa using hEvCal)
        have hLet : EvalExprN worldOrig depth [] locals (peelStep d 0 (.var xsNm)) hOrig sOrig hOrig' :=
          .letValue (.var hfind)
            (by simp [World.matchPattern, matchPatternWith, pure, Except.pure] :
              worldOrig.matchPattern [] hOrig (.bind "_vp_rem") vCons = .ok (some [("_vp_rem", vCons)]))
            hMatch
        exact ⟨sOrig, hOrig', ext, hbs', hvr, hsh', hLet⟩
    | succ n ihN =>
      intro locals xsNm bs sOpt vOrig hOpt hOrig hfind hsOpt hdOrig hsh hBud
      cases hdOrig with
      | nil =>
        cases hsOpt with
        | nil hO =>
          let uNil : SourceValue F := .construct Blake3Spec.byteStreamEnum "Nil" []
          let sOrig : SourceValue F := .ptr (.enum Blake3Spec.byteStreamEnum) hOrig.length
          let hOrig' : Heap F := hOrig ++ [uNil]
          have hsh' : ShadowHeap d hOpt hOrig' :=
            hsh.snoc_orig_shadow hO (.construct .nil)
          have hvr : HeapValRel hOpt hOrig' (.ptr (.enum Blake3Spec.byteStreamEnum) _) sOrig :=
            .ptr hO (by simp [hOrig', uNil]) (by simp) (by simp) (.construct .nil)
          have hbs' : ByteStreamRel hOrig' [] sOrig := .nil (by simp [hOrig', uNil])
          have hEvNil : EvalExprN worldOrig depth [] locals streamNilExpr hOrig sOrig hOrig' := by
            have hst : EvalExprN worldOrig depth [] locals
                (.construct "Lists::Node" (some [.field]) "Nil" []) hOrig uNil hOrig := by
              simpa [uNil, Blake3Spec.byteStreamEnum_inst] using
                (EvalExprN.construct .nil :
                  EvalExprN worldOrig depth [] locals
                    (.construct "Lists::Node" (some [.field]) "Nil" []) hOrig
                    (.construct (instanceName [] "Lists::Node" (some [.field])) "Nil" []) hOrig)
            simpa [streamNilExpr, sOrig, hOrig', uNil, Value.type] using EvalExprN.store hst
          have hsel : SourceSemantics.selectArm worldOrig [] hOrig
              (.construct (qualified d.enumName) d.nilCtor [])
              [(.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
               (.construct (.named (qualified d.enumName) []) d.consCtor
                 [.bind ("_vp_b" ++ toString (n + 1)), .load (.bind ("_vp_t" ++ toString (n + 1)))],
                 streamConsExpr (.var ("_vp_b" ++ toString (n + 1)))
                   (peelStep d n (.var ("_vp_t" ++ toString (n + 1)))))] =
              .ok (some ([], streamNilExpr)) := by
            simp [SourceSemantics.selectArm, matchPattern_dNil_hit, bind, Except.bind, pure, Except.pure]
          exact ⟨sOrig, hOrig', Heap.Extends.snoc _ _, hbs', hvr, hsh',
            .matchValue (.var hfind) hsel (by simpa using hEvNil)⟩
      | @cons b rest aTail vTail hget hdTail =>
        cases hsOpt with
        | @cons _ _ aOpt headVal sTailOpt hO hHead hsTailOpt =>
          cases hHead
          have hdPos : 0 < depth := by
            rcases hBud with ⟨_, hnil | h1⟩ | ⟨_, hlt⟩
            · cases hnil
            · omega
            · omega
          have hBudTail : (rest.length ≤ n ∧ (rest = [] ∨ 1 ≤ depth)) ∨
              (n < rest.length ∧ toStream64Depth (rest.drop n) < depth) := by
            rcases hBud with ⟨hlen, _⟩ | ⟨hgt, hlt⟩
            · left; exact ⟨by simp at hlen; omega, Or.inr (by omega)⟩
            · right; refine ⟨by simp at hgt; omega, ?_⟩
              simpa [List.drop_succ_cons] using hlt
          let bNm := "_vp_b" ++ toString (n + 1)
          let tNm := "_vp_t" ++ toString (n + 1)
          let loc' : Environment F Nat := (bNm, .field (b.toNat : F)) :: (tNm, vTail) :: locals
          have hneBT : (bNm == tNm) = false := by
            simp only [bNm, tNm, beq_eq_false_iff_ne, ne_eq]
            intro hEq
            have h := congrArg (fun s => s.toList[4]?) hEq
            simp at h
          have hFindT : loc'.find? (·.1 == tNm) = some (tNm, vTail) := by
            simp [loc', hneBT]
          obtain ⟨sTailOrig, hTl, extTl, hbsTl, hvrTl, hshTl, evTl⟩ :=
            ihN loc' tNm rest sTailOpt vTail hOpt hOrig hFindT hsTailOpt hdTail hsh hBudTail
          let uCons : SourceValue F :=
            .construct Blake3Spec.byteStreamEnum "Cons" [.field (b.toNat : F), sTailOrig]
          let sOrig : SourceValue F := .ptr (.enum Blake3Spec.byteStreamEnum) hTl.length
          let hOrig' : Heap F := hTl ++ [uCons]
          have hvrCell : HeapValRel hOpt hTl
              (.construct Blake3Spec.byteStreamEnum "Cons" [.field (b.toNat : F), sTailOpt]) uCons :=
            .construct (.cons (.field _) (.cons hvrTl .nil))
          have hsh' : ShadowHeap d hOpt hOrig' :=
            hshTl.snoc_orig_shadow hO (ShadowValRel.ofHeapValRel hvrCell)
          have hvr : HeapValRel hOpt hOrig' (.ptr (.enum Blake3Spec.byteStreamEnum) aOpt) sOrig :=
            .ptr hO (by simp [hOrig', uCons]) (by simp) (by simp [uCons])
              (hvrCell.mono (Heap.Extends.refl _) (Heap.Extends.snoc _ _))
          have hbs' : ByteStreamRel hOrig' (b :: rest) sOrig :=
            ByteStreamRel.allocCons (b := b) hbsTl
          have hEvU8 : EvalExprN worldOrig depth [] loc'
              (.call "UInt8::from_field" (some []) [.var bNm])
              hOrig (.field (b.toNat : F)) hOrig := by
            have hinst : instanceName [] "UInt8::from_field" (some []) = "UInt8::from_field" := by
              simp [instanceName, Instance.symbol]
            have hArgsU8 : EvalArgsN worldOrig depth [] loc' [.var bNm] hOrig [.field (b.toNat : F)] hOrig :=
              .cons (.var (by simp [loc'])) .nil
            exact .call hdPos hArgsU8 (by simpa [hinst] using hu8.eval_depth0 b hOrig)
          have hEvCtor : EvalExprN worldOrig depth [] loc'
              (.construct "Lists::Node" (some [.field]) "Cons"
                [.call "UInt8::from_field" (some []) [.var bNm], peelStep d n (.var tNm)])
              hOrig uCons hTl := by
            simpa [uCons, Blake3Spec.byteStreamEnum_inst] using
              (EvalExprN.construct (.cons hEvU8 (.cons evTl .nil)) :
                EvalExprN worldOrig depth [] loc'
                  (.construct "Lists::Node" (some [.field]) "Cons"
                    [.call "UInt8::from_field" (some []) [.var bNm], peelStep d n (.var tNm)])
                  hOrig
                  (.construct (instanceName [] "Lists::Node" (some [.field])) "Cons"
                    [.field (b.toNat : F), sTailOrig])
                  hTl)
          have hEvStore : EvalExprN worldOrig depth [] loc'
              (streamConsExpr (.var bNm) (peelStep d n (.var tNm))) hOrig sOrig hOrig' := by
            simpa [streamConsExpr, sOrig, hOrig', uCons, Value.type] using EvalExprN.store hEvCtor
          have hsel : SourceSemantics.selectArm worldOrig [] hOrig
              (.construct (qualified d.enumName) d.consCtor
                [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) aTail])
              [(.construct (.named (qualified d.enumName) []) d.nilCtor [], streamNilExpr),
               (.construct (.named (qualified d.enumName) []) d.consCtor [.bind bNm, .load (.bind tNm)],
                 streamConsExpr (.var bNm) (peelStep d n (.var tNm)))] =
              .ok (some ([(bNm, .field (b.toNat : F)), (tNm, vTail)],
                streamConsExpr (.var bNm) (peelStep d n (.var tNm)))) := by
            simp [SourceSemantics.selectArm, matchPattern_dNil_miss_cons hne,
              matchPattern_dCons_hit hget (dataByteListRel_type_eq hdTail),
              bind, Except.bind, pure, Except.pure]
          exact ⟨sOrig, hOrig', extTl.trans (Heap.Extends.snoc _ _), hbs', hvr, hsh',
            .matchValue (.var hfind) hsel (by simpa [loc'] using hEvStore)⟩

/-- **Forward evaluation of `Prog::_virtual_toStream64_<D>` at exact depth `toStream64Depth bs`:**
builds a `ByteStreamRel hOrig' bs sOrig` in `worldOrig` shadowed by `sOpt` in `hOpt` (`ShadowHeap`
and `HeapValRel`) for any `depth ≥ toStream64Depth bs`. -/
theorem eval_virtualToStream64_forward {d : DataByteListDesc} {worldOrig : World F}
    (hne : d.nilCtor ≠ d.consCtor)
    (hprepFn : ∀ vOrig,
      worldOrig.prepare (qualified (virtualToStream64Name d)) [vOrig] =
        .ok ([], [("xs", vOrig)], virtualToStream64Body d))
    (hu8 : U8FromFieldSpec worldOrig)
    {depth : Nat} {bs : List UInt8} {sOpt vOrig : SourceValue F} {hOpt hOrig : Heap F}
    (hsOpt : ByteStreamRel hOpt bs sOpt)
    (hdOrig : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (hDepth : toStream64Depth bs ≤ depth) :
    ∃ sOrig hOrig',
      Heap.Extends hOrig hOrig' ∧
      ByteStreamRel hOrig' bs sOrig ∧
      HeapValRel hOpt hOrig' sOpt sOrig ∧
      ShadowHeap d hOpt hOrig' ∧
      EvalFnN worldOrig depth (qualified (virtualToStream64Name d)) [vOrig] hOrig sOrig hOrig' := by
  have hBud : (bs.length ≤ 64 ∧ (bs = [] ∨ 1 ≤ depth)) ∨
      (64 < bs.length ∧ toStream64Depth (bs.drop 64) < depth) := by
    by_cases h0 : bs = []
    · left; exact ⟨by simp [h0], Or.inl h0⟩
    · by_cases hle : bs.length ≤ 64
      · left; refine ⟨hle, Or.inr ?_⟩
        have hpos : 0 < bs.length := List.length_pos_iff.mpr h0
        unfold toStream64Depth at hDepth; omega
      · right; refine ⟨by omega, ?_⟩
        unfold toStream64Depth at hDepth ⊢; rw [List.length_drop]; omega
  obtain ⟨sOrig, hOrig', ext, hbs', hvr, hsh', evBody⟩ :=
    eval_peelStep_forward hne hprepFn hu8 depth 64 [("xs", vOrig)] "xs" bs sOpt vOrig hOpt hOrig
      (by simp) hsOpt hdOrig hsh hBud
  exact ⟨sOrig, hOrig', ext, hbs', hvr, hsh', EvalFnN.intro (hprepFn vOrig) evBody⟩

/-! ### 4.5 Backward `TVR` Soundness of `_virtual_toStream64` & `StreamInBridge.ofToStream64` -/

private theorem eval_peelStep_of_TVR_N {P : Program} {cert : ShapeCert}
    {world : World F} (fc : FieldCompatible F) (hu8 : U8FromFieldSpec world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hfn : WorldHasFn world (qualified (virtualToStream64Name L.toWitnessDesc)) ["xs"]
      (virtualToStream64Body L.toWitnessDesc)) :
    ∀ (depth : Nat),
      ∀ (n : Nat) {locals : Environment F Nat} {xsNm : String}
        {fv : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F},
        locals.find? (·.1 == xsNm) = some (xsNm, w) →
        TVR P cert (scanFeatures P) h (.data dByte) fv w →
        EvalExprN world depth [] locals (peelStep L.toWitnessDesc n (.var xsNm)) h r h' →
        Heap.Extends h h' ∧
        ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧ ByteStreamRel h' bs r := by
  have hctor : constructorName [] (.named (qualified L.toWitnessDesc.enumName) []) = dataQName dByte := by
    simp [DataByteListLayout.toWitnessDesc, dataQName, constructorName, Generic.Ty.toCore, Instance.symbol]
  have hinst : instanceName [] "Lists::Node" (some [.field]) = Blake3Spec.byteStreamEnum :=
    Blake3Spec.byteStreamEnum_inst
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ihDepth =>
    intro n
    induction n with
    | zero =>
      intro locals xsNm fv w r h h' hfind htvr ev
      obtain ⟨vRem, h1, evX, evM⟩ := evalExprN_let_bind_inv ev
      obtain ⟨hfx, rfl⟩ := evalExprN_var_inv evX
      rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfx
      obtain ⟨_, rfl⟩ := hfx
      obtain ⟨vSc, h2, bs, arm, evSc, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
      obtain ⟨hfsc, rfl⟩ := evalExprN_var_inv evSc
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfsc
      obtain ⟨_, rfl⟩ := hfsc
      rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨_, hsel2⟩
      · obtain ⟨D', c', fl', idx', e', fs, ws, hd', hc', _, _, _, _, hfs, rfl, rfl⟩ :=
          TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
        rw [L.hdata, Option.some.injEq] at hd'; subst hd'
        rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
        · cases hfs
          simp only [World.matchPattern, matchPatternWith, hctor,
            bne_self_eq_false, Bool.false_or, List.length_nil, Bool.or_false] at hm1
          split at hm1
          · simp at hm1
          · simp [matchListWith, bind, Except.bind, pure, Except.pure] at hm1; subst hm1
            obtain ⟨_, _, evC, rfl, rfl⟩ := evalExprN_store_inv (by simpa [streamNilExpr] using evArm)
            cases evC with
            | construct ha =>
              cases ha; rw [hinst]
              exact ⟨Heap.Extends.snoc _ _, [], .nil hkNil, by simpa using ByteStreamRel.allocNil _⟩
        · exfalso
          cases hfs with
          | consInline _ _ hTl =>
            cases hTl with
            | consPtr _ _ _ hNil =>
              cases hNil
              simp [World.matchPattern, matchPatternWith, hctor] at hm1
            | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
          | consPtr hp _ _ _ =>
            rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
            · rw [h8] at hp; cases hp
            · rw [hNat] at hp; cases hp
      · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
        · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm2; subst hm2
          obtain ⟨d', vArg, _, hlt, evArg, calRec⟩ := KernelPrimSpec.evalExprN_call1_inv (by simpa using evArm)
          obtain ⟨hfa, rfl⟩ := evalExprN_var_inv evArg
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfa
          obtain ⟨_, rfl⟩ := hfa
          obtain ⟨_, bodyRec⟩ := evalFnN_plain_inv hfn (isPlainExpr_virtualToStream64Body _) calRec
          exact ihDepth d' hlt 64 (by simp) htvr bodyRec
        · exact False.elim (Blake3Spec.selectArm_nil_inv hsel3)
    | succ n ihN =>
      intro locals xsNm fv w r h h' hfind htvr ev
      obtain ⟨vSc, _, bs, arm, evSc, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv ev
      obtain ⟨hfx, rfl⟩ := evalExprN_var_inv evSc
      rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfx
      obtain ⟨_, rfl⟩ := hfx
      obtain ⟨D', c', fl', idx', e', fs, ws, hd', hc', _, _, _, _, hfs, rfl, rfl⟩ :=
        TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
      rw [L.hdata, Option.some.injEq] at hd'; subst hd'
      rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
      · cases hfs
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨_, hsel2⟩
        · simp only [World.matchPattern, matchPatternWith, hctor,
            bne_self_eq_false, Bool.false_or, List.length_nil, Bool.or_false] at hm1
          split at hm1
          · simp at hm1
          · simp [matchListWith, bind, Except.bind, pure, Except.pure] at hm1; subst hm1
            obtain ⟨_, _, evC, rfl, rfl⟩ := evalExprN_store_inv (by simpa [streamNilExpr] using evArm)
            cases evC with
            | construct ha =>
              cases ha; rw [hinst]
              exact ⟨Heap.Extends.snoc _ _, [], .nil hkNil, by simpa using ByteStreamRel.allocNil _⟩
        · exfalso
          rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
          · simp [World.matchPattern, matchPatternWith, hctor] at hm2
          · exact Blake3Spec.selectArm_nil_inv hsel3
      · cases hfs with
        | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
          cases hTl with
          | @consPtr _ _ _ _ _ addr wTail _ _ hat hTailTVR hNil =>
            cases hNil
            have hHdNat : ∃ m : Nat, m < natLimit ∧ vHd = .lit (.nat m) ∧ wHd = .field (m : F) := by
              rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
              · rw [h8] at hHd
                obtain ⟨m, hlt, rfl, rfl⟩ := TypedBackward.TVR_w8_inv hHd
                exact ⟨m, by unfold natLimit; omega, rfl, rfl⟩
              · rw [hNat] at hHd
                obtain ⟨m, _, hlt, rfl, rfl⟩ := TypedBackward.TVR_nat_inv hHd
                exact ⟨m, hlt, rfl, rfl⟩
            obtain ⟨m, hmLt, rfl, rfl⟩ := hHdNat
            rw [L.hTailRep] at hTailTVR
            have hTailTy : wTail.type = .enum (dataQName dByte) := by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwEq⟩ :=
                TypedBackward.TVR_data_noPtr_inv L.hnoPtr hTailTVR
              rw [hwEq]; simp
            rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
            · exfalso; simp [World.matchPattern, matchPatternWith, hctor] at hm1
            · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
              · simp only [World.matchPattern, matchPatternWith, hctor,
                  bne_self_eq_false, Bool.false_or, List.length_cons, List.length_nil,
                  Bool.or_false] at hm2
                split at hm2
                · simp at hm2
                · simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
                    matchListWith, bind, Except.bind, pure, Except.pure] at hm2
                  rw [matchPatternWith, matchPatternWith] at hm2
                  simp only [loadValue, hat, hTailTy, ne_eq, not_true_eq_false, ↓reduceIte,
                    bind, Except.bind, pure, Except.pure] at hm2
                  rw [matchPatternWith] at hm2
                  simp only [pure, Except.pure,
                    Except.ok.injEq, Option.some.injEq] at hm2
                  subst hm2
                  obtain ⟨_, _, evC, rfl, rfl⟩ := evalExprN_store_inv (by simpa [streamConsExpr] using evArm)
                  cases evC with
                  | construct ha =>
                    cases ha with | cons eHd t1 =>
                    cases t1 with | cons eTl t2 =>
                    cases t2
                    obtain ⟨_, vb', _, _, evB, calFF⟩ := KernelPrimSpec.evalExprN_call1_inv eHd
                    obtain ⟨hfb, rfl⟩ := evalExprN_var_inv evB
                    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq,
                      Prod.mk.injEq] at hfb
                    obtain ⟨_, rfl⟩ := hfb
                    obtain ⟨rfl, rfl, bNat, hbLt, hbEq⟩ := hu8.backward calFF.toEvalFn
                    have hbId : bNat = m :=
                      fc.natCast_inj56 (by unfold natLimit; omega) hmLt (Value.field.inj hbEq).symm
                    subst hbId
                    let b : UInt8 := UInt8.ofNat bNat
                    have hbToNat : b.toNat = bNat := by
                      simp only [b, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hbLt
                    have hFindT : ((("_vp_b" ++ toString (n + 1), Value.field (bNat : F)) ::
                        ("_vp_t" ++ toString (n + 1), wTail) :: locals).find?
                        (·.1 == "_vp_t" ++ toString (n + 1))) = some ("_vp_t" ++ toString (n + 1), wTail) := by
                      simp
                    obtain ⟨extTl, restBs, hFirTl, hStrTl⟩ := ihN hFindT hTailTVR eTl
                    rw [hinst]
                    refine ⟨extTl.trans (Heap.Extends.snoc _ _), b :: restBs,
                      by rw [← hbToNat]; exact .cons hkCons hFirTl, ?_⟩
                    simpa [Blake3Spec.bv, hbToNat] using ByteStreamRel.allocCons (b := b) hStrTl
              · exact False.elim (Blake3Spec.selectArm_nil_inv hsel3)
          | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
        | consPtr hp _ _ _ =>
          rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
          · rw [h8] at hp; cases hp
          · rw [hNat] at hp; cases hp

/-- Certified backward `TVR` soundness of `Prog::_virtual_toStream64_<D>`, enforcing `< 256`
on every byte via `UInt8::from_field` for both `.w8` and `.nat` `DataByteListLayout`. -/
theorem eval_virtualToStream64_of_TVR {P : Program} {cert : ShapeCert}
    {world : World F} (fc : FieldCompatible F) (hu8 : U8FromFieldSpec world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hfn : WorldHasFn world (qualified (virtualToStream64Name L.toWitnessDesc)) ["xs"]
      (virtualToStream64Body L.toWitnessDesc))
    {fv : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) fv w)
    (ev : EvalFn world (qualified (virtualToStream64Name L.toWitnessDesc)) [w] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧ ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (isPlainExpr_virtualToStream64Body _) evN
  exact eval_peelStep_of_TVR_N fc hu8 L hfn depth 64 (by simp) htvr body

/-- Constructive `StreamInBridge` using the proof-only `Prog::_virtual_toStream64_<D>` helper in
`virtualOrigWorld`. Plugs directly into `blake3_hash_words_certified_bigBoundSoundRelativeBelow_world`
with ZERO new `hBody` proofs! -/
def StreamInBridge.ofToStream64 {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hu8 : U8FromFieldSpec world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hfn : WorldHasFn world (qualified (virtualToStream64Name L.toWitnessDesc)) ["xs"]
      (virtualToStream64Body L.toWitnessDesc)) :
    StreamInBridge P cert world (.data dByte) where
  firBytes := fun v bs => FirByteListVal cNil.key cCons.key bs v
  unwrapExpr := fun nm => .call (qualified (virtualToStream64Name L.toWitnessDesc)) (some []) [.var nm]
  isPlain_unwrap := fun _ => by simp [isPlainExpr, isPlainList]
  eval_unwrap := fun _ _ _ _ _ _ _ hlook htvr ev => by
    obtain ⟨va, _, evA, evCal⟩ := Gadgets.evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq hlook evA
    exact eval_virtualToStream64_of_TVR fc hu8 L hfn htvr evCal

/-! ### 4.6 World-Polymorphic `blake3.hash_words` `BigBoundSoundRelativeBelow` & Exact-Depth `f13` Discharge -/

private theorem hasDoubleColon_dataName_se (d : Nat) :
    hasDoubleColon (dataName d).toList = false := by
  have hAux : ∀ cs : List Char, (∀ c ∈ cs, c ≠ ':') → hasDoubleColon cs = false := by
    intro cs hne
    induction cs with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b bs =>
        unfold hasDoubleColon
        have ha : a ≠ ':' := hne a List.mem_cons_self
        have hba : (a == ':') = false := beq_false_of_ne ha
        simp only [hba, Bool.false_and]
        exact ih (fun c hc => hne c (List.mem_cons_of_mem _ hc))
  have hDigit : ∀ k : Nat, k < 10 → k.digitChar ≠ ':' := by
    intro k hk; interval_cases k <;> decide
  have hNatDigits : ∀ n : Nat, ∀ c ∈ Lower.natDigits n, c ≠ ':' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      unfold Lower.natDigits
      split
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hDigit n (by omega)
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hl | hr
        · exact ih (n / 10) (by omega) c hl
        · simp only [List.mem_singleton] at hr; subst hr
          exact hDigit (n % 10) (Nat.mod_lt n (by omega))
  apply hAux
  intro c hc
  simp only [dataName, String.toList_ofList, List.mem_cons] at hc
  rcases hc with rfl | hd
  · decide
  · exact hNatDigits d c hd

private theorem evalExpr_construct_some_nil_inv_se {world : World F} {locals : Environment F Nat}
    {en ctor : String} {args : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct en (some []) ctor args) h r h') :
    ∃ vs, EvalArgs world [] locals args h vs h' ∧ r = .construct en ctor vs := by
  cases ev with
  | construct hargs =>
    refine ⟨_, hargs, ?_⟩
    simp [instanceName, Instance.symbol]

private theorem evalArgs_index_list_se {world : World F} {locals : Environment F Nat}
    {nm : String} {xs : List (SourceValue F)}
    (hlook : locals.find? (·.1 == nm) = some (nm, .tuple xs)) :
    ∀ {is : List Nat} {h h' : Heap F} {vs : List (SourceValue F)},
      (∀ i ∈ is, i < xs.length) →
      EvalArgs world [] locals (is.map fun i => .index (.var nm) i) h vs h' →
      vs = is.map (fun i => xs.getD i (.tuple [])) ∧ h' = h
  | [], _, _, _, _, ha => by cases ha; exact ⟨rfl, rfl⟩
  | i :: rest, _, _, _, hlt, ha => by
    cases ha with | cons eh et =>
    obtain ⟨v0, evV, hproj⟩ := Gadgets.evalExpr_index_inv eh
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq hlook evV
    have hi : i < xs.length := hlt i List.mem_cons_self
    simp only [projectValue, List.getElem?_eq_getElem hi, pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list_se hlook
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) et
    exact ⟨by simp [List.getD_eq_getElem?_getD, hi], rfl⟩

/-- World-polymorphic version of `CodecBytesBoundSound.blake3_hash_words_certified_bigBoundSoundRelativeBelow`:
accepts any `world` satisfying `Blake3LibraryWorld world` and `Blake3Contracts world` (in particular
`virtualOrigWorld` with `sIn := StreamInBridge.ofToStream64`). -/
theorem blake3_hash_words_certified_bigBoundSoundRelativeBelow_world {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ 2 ^ 57)
    (lib : Blake3Spec.Blake3LibraryWorld world)
    (hb3 : Blake3Spec.Blake3Contracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert world rIn)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → BoundLink.funParamReps P cert g fd = [rIn])
    (hRet : BoundLink.funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      d' < maxDepth → bytes.length < 64 * d' → Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    BigBoundSoundRelativeBelow P cert plan world g (qualified (funName g)) slope slack maxDepth := by
  let dDesc : WitnessIO.DigestWordsDesc := { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key }
  refine ⟨fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧ d' < maxDepth ∧ bytes.length < 64 * d' ∧
        Blake3.Pure.NativeInput bytes ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨v0, bytes, hvs, hfb, hdepth, hlen, hnat, hdig, hv⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hdepth hlen hnat hdig,
    fun _ _ _ _ _ _ ev => ev⟩
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplainOut : isPlainExpr (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws")) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact WitnessIO.isPlainExpr_fields8ToDigestWordsExpr dDesc "_b3_ws"
  have hplain : isPlainExpr (.letValue (.bind "_b3_ws")
      (.call "Blake3::pack_digest" (some [])
        [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws"))) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vWs, h1, evCall, evOut⟩ := evalExprN_let_bind_inv evBody
  obtain ⟨_, vHash, _, _, evHash, calPack⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := KernelPrimSpec.evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length < 64 * d' := by
    have hB := CodecBytesBoundSound.eval_blake3_hash_N_bound lib hStream calHash
    omega
  have hNat : Blake3.Pure.NativeInput bytes := by show bytes.length < 2 ^ 64; omega
  obtain ⟨_, rfl, hdig⟩ := hb3.hash_digest hStream hNat calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest calPack.toEvalFn
  have hno : hasDoubleColon (dataName dOut).toList = false := hasDoubleColon_dataName_se dOut
  have evOutE := evOut.toEvalExpr
  simp only [WitnessIO.fields8ToDigestWordsExpr, qualifyExprF, qualifyExpr, vE,
    Aiur.Generic.Expr.map, List.map_map, Function.comp_def,
    qualifyName, hno, Bool.false_eq_true, ↓reduceIte] at evOutE
  obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv_se evOutE
  set xs : List (SourceValue F) :=
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  obtain ⟨rfl, rfl⟩ := evalArgs_index_list_se (nm := "_b3_ws") (xs := xs) (by simp)
    (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
  have hListEq : ((List.range 8).map fun i => xs.getD i (.tuple [])) = xs := by
    apply List.ext_getElem (by simp [hxsLen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hListEq]
  have htvrOut : TVR P cert (scanFeatures P) h' (BoundLink.funRetRep P cert g)
      (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
      (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by
    rw [hRet]
    exact BoundLink.TVR_firDigestWords_unboxed hlay hUnboxed h' (Aiur.Library.Blake3.hashModel bytes)
  exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    ⟨_, bytes, rfl, hfb, hdLt, hLenBound, hNat, hdig, rfl⟩, hslots.ret_to_btvr h' _ _ htvrOut⟩

private theorem evalArgsN_index_rel_se {d : DataByteListDesc} {w1 w2 : World F} {depth : Nat}
    {loc1 loc2 : Environment F Nat} {nm : String} {v1 v2 : SourceValue F} {h1 h2 : Heap F}
    (hf1 : loc1.find? (·.1 == nm) = some (nm, v1))
    (hf2 : loc2.find? (·.1 == nm) = some (nm, v2))
    (hvr : HeapValRel h1 h2 v1 v2)
    (hno : ValNoStreamOrD d h1 v1) :
    ∀ {is : List Nat} {vs1 : List (SourceValue F)} {h1' : Heap F},
      EvalArgsN w1 depth [] loc1 (is.map fun i => .index (.var nm) i) h1 vs1 h1' →
      h1' = h1 ∧ ∃ vs2,
        EvalArgsN w2 depth [] loc2 (is.map fun i => .index (.var nm) i) h2 vs2 h2 ∧
        List.Forall₂ (HeapValRel h1 h2) vs1 vs2 ∧
        ∀ u ∈ vs1, ValNoStreamOrD d h1 u
  | [], [], _, ha => by
    cases ha; exact ⟨rfl, [], .nil, .nil, fun _ hu => nomatch hu⟩
  | [], _ :: _, _, ha => by cases ha
  | _ :: _, [], _, ha => by cases ha
  | i :: rest, r1 :: rs1, _, ha => by
    cases ha with | cons eh et =>
    cases eh with | index evV hproj =>
    obtain ⟨hfx, hmid⟩ := evalExprN_var_inv evV
    cases hmid
    rw [hf1, Option.some.injEq, Prod.mk.injEq] at hfx
    obtain ⟨_, rfl⟩ := hfx
    obtain ⟨r2, hproj2, hrr⟩ := projectValue_rel_se hvr hproj
    have hrNo : ValNoStreamOrD d h1 r1 := by
      cases hno with
      | @tuple vs hvs =>
        simp only [projectValue, pure, Except.pure] at hproj
        cases hg : vs[i]? with
        | none => rw [hg] at hproj; cases hproj
        | some u =>
          rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
          exact hvs u (List.mem_of_getElem? hg)
      | field _ | ptr _ _ _ _ | construct _ _ _ => simp [projectValue] at hproj
    obtain ⟨rfl, vs2, evTl2, hRelTl, hNoTl⟩ := evalArgsN_index_rel_se hf1 hf2 hvr hno et
    refine ⟨rfl, r2 :: vs2, .cons (.index (.var hf2) hproj2) evTl2, .cons hrr hRelTl, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hrNo
    · exact hNoTl u hu'

/-- **Exact-depth `f13` (`blake3.hash_words`) backward bridge (`bound_call_blake3_hash_words`):**
transports an `EvalFnN wOpt d'` call to Stage-A `blake3.hash_words` (taking `Bytes::Stream`)
to an `EvalFnN wOrig d'` call to virtual `blake3.hash_words` (taking `DataByteList` via
`Prog::_virtual_toStream64_<D>`) at **exact depth `d'`** (`+0` slack!), preserving
`StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`. -/
theorem bound_call_blake3_hash_words {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {wOpt wOrig : World F} {pred : String → Prop}
    {f13Sym argNm : String} {dOut : WitnessIO.DigestWordsDesc} {tOut : ByteListAbsTy}
    (hne : d.nilCtor ≠ d.consCtor)
    (hnoColOut : hasDoubleColon dOut.enumName.toList = false)
    (hOutNeD : qualified dOut.enumName ≠ qualified d.enumName)
    (hOutNeS : qualified dOut.enumName ≠ Blake3Spec.byteStreamEnum)
    (htOutNoD : absTyNoDClosed d closed tOut = true)
    (hfnOpt : WorldHasFn wOpt f13Sym [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [.var argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws"))))
    (hprepOrig : ∀ vOrig, wOrig.prepare f13Sym [vOrig] =
      .ok ([], [(argNm, vOrig)],
        .letValue (.bind "_b3_ws")
          (.call "Blake3::pack_digest" (some [])
            [.call "Blake3::hash" (some [])
              [.call (qualified (virtualToStream64Name d)) (some []) [.var argNm]]])
          (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws"))))
    (hprepTS64 : ∀ vOrig, wOrig.prepare (qualified (virtualToStream64Name d)) [vOrig] =
      .ok ([], [("xs", vOrig)], virtualToStream64Body d))
    (hlibOpt : Blake3Spec.Blake3LibraryWorld wOpt)
    (hu8Orig : U8FromFieldSpec wOrig)
    (hAgree : WorldRelAgreeOn wOpt wOrig pred)
    (hPredHash : pred "Blake3::hash")
    (hPredPack : pred "Blake3::pack_digest")
    (hPackNoD : ∀ dP v h r h', EvalFnN wOpt dP "Blake3::pack_digest" [v] h r h' →
      ValNoStreamOrD d h' r)
    {d' : Nat} {vOpt vOrig rOpt : SourceValue F} {hOpt hOpt' hOrig : Heap F}
    (hRel : StreamValRel d hOpt hOrig vOpt vOrig)
    (hTy : ValHasAbsTy2 d enums closed hOpt (.enum d.enumName) vOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (evOpt : EvalFnN wOpt d' f13Sym [vOpt] hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d enums closed hOpt' tOut rOpt ∧
      ShadowHeap d hOpt' hOrig' ∧
      EvalFnN wOrig d' f13Sym [vOrig] hOrig rOrig hOrig' := by
  have hplainOut : isPlainExpr (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws")) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact WitnessIO.isPlainExpr_fields8ToDigestWordsExpr dOut "_b3_ws"
  have hplainOpt : isPlainExpr (.letValue (.bind "_b3_ws")
      (.call "Blake3::pack_digest" (some [])
        [.call "Blake3::hash" (some []) [.var argNm]])
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws"))) = true := by
    simp [isPlainExpr, isPlainList, hplainOut]
  obtain ⟨_, evBodyOpt⟩ := evalFnN_plain_inv hfnOpt hplainOpt evOpt
  obtain ⟨vWsOpt, h2Opt, evCallOpt, evOutOpt⟩ := evalExprN_let_bind_inv evBodyOpt
  obtain ⟨dPack, vHashOpt, h1Opt, hltPack, evHashOpt, calPackOpt⟩ :=
    KernelPrimSpec.evalExprN_call1_inv evCallOpt
  obtain ⟨dHash, vArgOpt, h0Opt, hltHash, evArgOpt, calHashOpt⟩ :=
    KernelPrimSpec.evalExprN_call1_inv evHashOpt
  obtain ⟨hfa, h0eq⟩ := evalExprN_var_inv evArgOpt
  cases h0eq
  simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at hfa
  obtain ⟨_, rfl⟩ := hfa
  have hinstHash : instanceName [] "Blake3::hash" (some []) = "Blake3::hash" := by
    simp [instanceName, Instance.symbol]
  have hinstPack : instanceName [] "Blake3::pack_digest" (some []) = "Blake3::pack_digest" := by
    simp [instanceName, Instance.symbol]
  obtain ⟨bs0, hsOpt0⟩ := hTy.byteList_inv
  have hPair : ∃ bs, ByteStreamRel hOpt bs vOpt ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig := by
    cases hRel with
    | byteList hsOpt' hdOrig' => exact ⟨_, hsOpt', hdOrig'⟩
    | field _ => cases hsOpt0
    | tuple _ => cases hsOpt0
    | construct _ _ _ => cases hsOpt0
    | ptr hnoB htyEq _ _ _ _ _ =>
      cases hsOpt0 <;> exact False.elim (rewriteCoreTy_ne_byteStreamEnum' d hnoB htyEq.symm)
  obtain ⟨bs, hsOpt, hdOrig⟩ := hPair
  have hltTS : toStream64Depth bs < d' :=
    Nat.lt_trans (toStream64Depth_lt_of_blake3Hash hlibOpt hsOpt calHashOpt) hltHash
  obtain ⟨sOrig, h1Orig, extOrig01, _, hvrS, hsh1, calTS64⟩ :=
    eval_virtualToStream64_forward hne hprepTS64 hu8Orig hsOpt hdOrig hsh (Nat.le_refl _)
  obtain ⟨vHashOrig, h2Orig, extOpt01, extOrig12, hvrH, hsh2, calHashOrig⟩ :=
    evalFnN_rel_shadow hAgree dHash hPredHash (.cons hvrS .nil) hsh1 calHashOpt
  obtain ⟨vWsOrig, h3Orig, extOpt12, extOrig23, hvrWs, hsh3, calPackOrig⟩ :=
    evalFnN_rel_shadow hAgree dPack hPredPack (.cons hvrH .nil) hsh2 calPackOpt
  have hWsNoD : ValNoStreamOrD d h2Opt vWsOpt := hPackNoD dPack vHashOpt h1Opt vWsOpt h2Opt calPackOpt
  have hOutEq : qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws") =
      .construct (qualified dOut.enumName) (some []) dOut.mkCtor
        ((List.range 8).map fun i => .index (.var "_b3_ws") i) := by
    simp [WitnessIO.fields8ToDigestWordsExpr, qualifyExprF, qualifyExpr, vE,
      Aiur.Generic.Expr.map, List.map_map, Function.comp_def, qualifyName, hnoColOut]
  rw [hOutEq] at evOutOpt
  cases evOutOpt with | construct hargsOpt =>
  rename_i valuesOpt
  obtain ⟨rfl, vsOrig, hargsOrig, hvsRel, hvsNoD⟩ :=
    evalArgsN_index_rel_se (d := d) (w1 := wOpt) (w2 := wOrig) (depth := d')
      (loc1 := [("_b3_ws", vWsOpt), (argNm, vOpt)])
      (loc2 := [("_b3_ws", vWsOrig), (argNm, vOrig)])
      (by simp) (by simp) hvrWs hWsNoD hargsOpt
  have hinstOut : instanceName [] (qualified dOut.enumName) (some []) = qualified dOut.enumName := by
    simp [instanceName, Instance.symbol]
  have hOutOrig : EvalExprN wOrig d' [] [("_b3_ws", vWsOrig), (argNm, vOrig)]
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws")) h3Orig
      (.construct (qualified dOut.enumName) dOut.mkCtor vsOrig) h3Orig := by
    rw [hOutEq]
    simpa [hinstOut] using
      (EvalExprN.construct hargsOrig :
        EvalExprN wOrig d' [] [("_b3_ws", vWsOrig), (argNm, vOrig)]
          (.construct (qualified dOut.enumName) (some []) dOut.mkCtor
            ((List.range 8).map fun i => .index (.var "_b3_ws") i))
          h3Orig (.construct (instanceName [] (qualified dOut.enumName) (some [])) dOut.mkCtor vsOrig) h3Orig)
  have hinstTS : instanceName [] (qualified (virtualToStream64Name d)) (some []) =
      qualified (virtualToStream64Name d) := by
    simp [instanceName, Instance.symbol]
  have hEvTS : EvalExprN wOrig d' [] [(argNm, vOrig)]
      (.call (qualified (virtualToStream64Name d)) (some []) [.var argNm]) hOrig sOrig h1Orig :=
    .call hltTS
      (EvalArgsN.cons (.var (by simp)) .nil :
        EvalArgsN wOrig d' [] [(argNm, vOrig)] [.var argNm] hOrig [vOrig] hOrig)
      (by simpa [hinstTS] using calTS64)
  have hEvHash : EvalExprN wOrig d' [] [(argNm, vOrig)]
      (.call "Blake3::hash" (some [])
        [.call (qualified (virtualToStream64Name d)) (some []) [.var argNm]])
      hOrig vHashOrig h2Orig :=
    .call hltHash (.cons hEvTS .nil) (by simpa [hinstHash] using calHashOrig)
  have hEvPack : EvalExprN wOrig d' [] [(argNm, vOrig)]
      (.call "Blake3::pack_digest" (some [])
        [.call "Blake3::hash" (some [])
          [.call (qualified (virtualToStream64Name d)) (some []) [.var argNm]]])
      hOrig vWsOrig h3Orig :=
    .call hltPack (.cons hEvHash .nil) (by simpa [hinstPack] using calPackOrig)
  have hEvBody : EvalExprN wOrig d' [] [(argNm, vOrig)]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some [])
            [.call (qualified (virtualToStream64Name d)) (some []) [.var argNm]]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws")))
      hOrig (.construct (qualified dOut.enumName) dOut.mkCtor vsOrig) h3Orig :=
    .letValue hEvPack
      (by simp [World.matchPattern, matchPatternWith, pure, Except.pure] :
        wOrig.matchPattern [] h3Orig (.bind "_b3_ws") vWsOrig = .ok (some [("_b3_ws", vWsOrig)]))
      hOutOrig
  have hEvFnOrig : EvalFnN wOrig d' f13Sym [vOrig] hOrig
      (.construct (qualified dOut.enumName) dOut.mkCtor vsOrig) h3Orig :=
    EvalFnN.intro (hprepOrig vOrig) hEvBody
  have hResNoD : ValNoStreamOrD d hOpt'
      (.construct (instanceName [] (qualified dOut.enumName) (some [])) dOut.mkCtor valuesOpt) := by
    rw [hinstOut]
    exact .construct hOutNeD hOutNeS hvsNoD
  have hResHVR : HeapValRel hOpt' h3Orig
      (.construct (instanceName [] (qualified dOut.enumName) (some [])) dOut.mkCtor valuesOpt)
      (.construct (qualified dOut.enumName) dOut.mkCtor vsOrig) := by
    rw [hinstOut]
    exact .construct hvsRel
  exact ⟨.construct (qualified dOut.enumName) dOut.mkCtor vsOrig, h3Orig,
    extOpt01.trans extOpt12, (extOrig01.trans extOrig12).trans extOrig23,
    HeapValRel.toStreamValRel_of_noStreamOrD hResHVR hResNoD,
    .noD htOutNoD hResNoD,
    hsh3, hEvFnOrig⟩

end VirtualToStream64

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 5.1 Field-Only Hint Checker & Small Ported Helpers -/

mutual

/-- Decidable check that every `.hint t k _` inside `e` has a field-only core result type
(`coreTyFieldOnly (Lower.qualifyTy t).toCore = true`, covering `.field`, tuples, and arrays of
fields as emitted by `TypedLower`) AND every external (non-`Prog`, `::`-qualified) call target
belongs to `extSet`. -/
def exprHintsFieldOnly (extSet : List String) : Expr → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .builtin _ xs | .construct _ _ _ xs =>
      exprListHintsFieldOnly extSet xs
  | .call nm _ xs =>
      ((!hasDoubleColon nm.toList || isProgQualified nm) || extSet.contains nm) &&
      exprListHintsFieldOnly extSet xs
  | .index x _ | .project x _ | .store x | .load x | .neg x | .member x _ | .control _ x =>
      exprHintsFieldOnly extSet x
  | .repeat x _ => exprHintsFieldOnly extSet x
  | .slice x _ _ => exprHintsFieldOnly extSet x
  | .update _ xs => exprListHintsFieldOnly extSet xs
  | .record _ xs => exprListHintsFieldOnly extSet xs
  | .constructAs _ _ _ xs => exprListHintsFieldOnly extSet xs
  | .hint t k _ => coreTyFieldOnly (Lower.qualifyTy t).toCore && exprHintsFieldOnly extSet k
  | .binary _ l r => exprHintsFieldOnly extSet l && exprHintsFieldOnly extSet r
  | .letValue _ val body => exprHintsFieldOnly extSet val && exprHintsFieldOnly extSet body
  | .matchValue scrut arms => exprHintsFieldOnly extSet scrut && armsHintsFieldOnly extSet arms

def exprListHintsFieldOnly (extSet : List String) : List Expr → Bool
  | [] => true
  | x :: xs => exprHintsFieldOnly extSet x && exprListHintsFieldOnly extSet xs

def armsHintsFieldOnly (extSet : List String) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => exprHintsFieldOnly extSet b && armsHintsFieldOnly extSet rest

end

private theorem exprHintsFieldOnly_firstNilArm {d : DataByteListDesc} {extSet : List String} :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      armsHintsFieldOnly extSet arms = true →
      firstNilArm d arms = some eNil →
      exprHintsFieldOnly extSet eNil = true
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hA, hNil => by
    simp only [armsHintsFieldOnly, Bool.and_eq_true] at hA
    unfold firstNilArm at hNil
    split at hNil
    · injection hNil with hEq; subst hEq; exact hA.1
    · exact exprHintsFieldOnly_firstNilArm hA.2 hNil

private theorem exprHintsFieldOnly_firstConsArm {d : DataByteListDesc} {extSet : List String} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      armsHintsFieldOnly extSet arms = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      exprHintsFieldOnly extSet eCons = true
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hA, hCons => by
    simp only [armsHintsFieldOnly, Bool.and_eq_true] at hA
    unfold firstConsArm at hCons
    cases hm : matchConsArmPat d p with
    | none => rw [hm] at hCons; exact exprHintsFieldOnly_firstConsArm hA.2 hCons
    | some pp =>
      rw [hm] at hCons
      simp only [Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨_, _, rfl⟩
      exact hA.1

theorem absTyNoDClosed_of_coreTyFieldOnly {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} :
    ∀ {t : Lower.Ty}, coreTyFieldOnly (Lower.qualifyTy t).toCore = true →
      absTyNoDClosed d closed (absTyOfLower enums t) = true
  | .field, _ => by simp [absTyOfLower, absTyNoDClosed]
  | .array t 0, _ => by
    simp only [absTyOfLower]
    split <;> simp [absTyNoDClosed, absTyNoDClosedList]
  | .array t (k + 1), h => by
    have ht : coreTyFieldOnly (Lower.qualifyTy t).toCore = true := by
      simp only [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly,
        List.replicate_succ, coreTyFieldOnlyList_iff] at h
      exact h _ List.mem_cons_self
    have hRec := absTyNoDClosed_of_coreTyFieldOnly (d := d) (enums := enums) (closed := closed) ht
    simp only [absTyOfLower]
    cases hAbs : absTyOfLower enums t with
    | pf => simp [absTyNoDClosed]
    | ptr _ | tuple _ | «enum» _ =>
      rw [hAbs] at hRec
      simpa [absTyNoDClosed, absTyNoDClosedList_iff] using hRec
  | .tuple ts, h => by
    simp only [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly,
      coreTyFieldOnlyList_iff] at h
    have hAll : ∀ x ∈ ts, absTyNoDClosed d closed (absTyOfLower enums x) = true := by
      have hGo : ∀ {xs : List Lower.Ty},
          (∀ u ∈ (xs.map Lower.qualifyTy).map Aiur.Generic.Ty.toCore, coreTyFieldOnly u = true) →
          (∀ x ∈ xs, coreTyFieldOnly (Lower.qualifyTy x).toCore = true →
            absTyNoDClosed d closed (absTyOfLower enums x) = true) →
          ∀ x ∈ xs, absTyNoDClosed d closed (absTyOfLower enums x) = true := by
        intro xs hcf hstep y hy
        exact hstep y hy (hcf _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩))
      exact hGo h (fun x _ hx => absTyNoDClosed_of_coreTyFieldOnly hx)
    simp only [absTyOfLower]
    split
    · simp [absTyNoDClosed]
    · simp only [absTyNoDClosed, absTyNoDClosedList_iff]
      intro u hu
      have hMem : ∀ {xs : List Lower.Ty},
          (∀ x ∈ xs, absTyNoDClosed d closed (absTyOfLower enums x) = true) →
          ∀ y ∈ absTyOfLowerList enums xs, absTyNoDClosed d closed y = true := by
        intro xs
        induction xs with
        | nil => intro _ _ hy; simp [absTyOfLowerList] at hy
        | cons x rest ih =>
          intro hall y hy
          simp only [absTyOfLowerList, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hall x List.mem_cons_self
          · exact ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) y hy'
      exact hMem hAll u hu
  | .ptr _, h => by simp [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly] at h
  | .param _, h => by simp [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly] at h
  | .named _ _, h => by
    simp [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly] at h
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

omit [Field F] [DecidableEq F] in
theorem constantSafeForByteList_of_coreTyFieldOnly {d : DataByteListDesc} :
    ∀ {c : Constant F}, coreTyFieldOnly c.type = true → ConstantSafeForByteList d c
  | .field _, _ => by simp [ConstantSafeForByteList]
  | .tuple xs, h => by
    simp only [Value.type, coreTyFieldOnly, coreTyFieldOnlyList_iff] at h
    simp only [ConstantSafeForByteList]
    have hGo : ∀ {ys : List (Constant F)},
        (∀ t ∈ ys.map Value.type, coreTyFieldOnly t = true) →
        (∀ y ∈ ys, coreTyFieldOnly y.type = true → ConstantSafeForByteList d y) →
        ∀ y ∈ ys, ConstantSafeForByteList d y := by
      intro ys hcf hstep z hz
      exact hstep z hz (hcf _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
    exact hGo h (fun y _ hy => constantSafeForByteList_of_coreTyFieldOnly hy)
  | .construct _ _ _, h => by simp [Value.type, coreTyFieldOnly] at h
  | .ptr _ a, _ => Empty.elim a
termination_by c _ => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [DecidableEq F] in
private theorem constantSafeForByteList_streamValRel_se {d : DataByteListDesc}
    {hOpt hOrig : Heap F} :
    ∀ {c : Constant F}, ConstantSafeForByteList d c →
      StreamValRel d hOpt hOrig (c.toValue : SourceValue F) (c.toValue : SourceValue F)
  | .field x, _ => by
    simp only [Constant.toValue, Value.mapAddress]
    exact .field x
  | .tuple xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hc (fun y _ hcy => constantSafeForByteList_streamValRel_se hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .tuple hres
  | .construct nm ctor xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    rcases hc with ⟨hne1, hne2, hxs⟩
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hxs (fun y _ hcy => constantSafeForByteList_streamValRel_se hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .construct hne1 hne2 hres
  | .ptr _ a, _ => Empty.elim a
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

private theorem qualifyName_ne_of_safe_se {d : DataByteListDesc} {nm : String}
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

private theorem qualifyName_eq_qualified_of_noColon_se {nm : String}
    (h : hasDoubleColon nm.toList = false) : qualifyName nm = qualified nm := by
  simp [qualifyName, h]

private theorem qualifyName_eq_self_of_colon_se {nm : String}
    (h : hasDoubleColon nm.toList = true) : qualifyName nm = nm := by
  simp [qualifyName, h]

private theorem isZbsName_zbsHasVar_se (n : Nat) : isZbsName (zbsHasVar n) = true := by
  unfold isZbsName zbsHasVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsByteVar_se (n : Nat) : isZbsName (zbsByteVar n) = true := by
  unfold isZbsName zbsByteVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsRestVar_se (n : Nat) : isZbsName (zbsRestVar n) = true := by
  unfold isZbsName zbsRestVar; rw [String.toList_append]; rfl

private theorem ne_zbsHasVar_of_not_zbs_se {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsHasVar n := by
  intro h; rw [h, isZbsName_zbsHasVar_se] at hx; cases hx

private theorem ne_zbsByteVar_of_not_zbs_se {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsByteVar n := by
  intro h; rw [h, isZbsName_zbsByteVar_se] at hx; cases hx

private theorem ne_zbsRestVar_of_not_zbs_se {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsRestVar n := by
  intro h; rw [h, isZbsName_zbsRestVar_se] at hx; cases hx

private theorem zbsHasVar_ne_zbsByteVar_se (i j : Nat) : zbsHasVar i ≠ zbsByteVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsByteVar, String.toList_append] at hc

private theorem zbsHasVar_ne_zbsRestVar_se (i j : Nat) : zbsHasVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_ne_zbsRestVar_se (i j : Nat) : zbsByteVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsByteVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_inj_se {i j : Nat} (h : zbsByteVar i = zbsByteVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsByteVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem zbsRestVar_inj_se {i j : Nat} (h : zbsRestVar i = zbsRestVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsRestVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem namesNodup_iff_nodup_se {xs : List String} :
    namesNodup xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [namesNodup]
  | cons x rest ih =>
    simp [namesNodup, Bool.and_eq_true, List.nodup_cons, ih]

private theorem find?_eq_some_of_mem_nodup_se {α : Type} {key : α → String}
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

private theorem findDataByteListDesc_ctors_se {enums : List Aiur.Generic.EnumDecl}
    {d : DataByteListDesc}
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
          have hNilEq : cNil.name = d.nilCtor := congrArg DataByteListDesc.nilCtor hDesc
          have hConsEq : cCons.name = d.consCtor := congrArg DataByteListDesc.consCtor hDesc
          have hNilEmpty : cNil.fields = [] := List.isEmpty_iff.mp (by simpa using List.find?_some hNil)
          have hConsFields : cCons.fields = [.field, .ptr (.named d.enumName [])] :=
            beq_iff_eq.mp (by simpa using List.find?_some hCons)
          have hedMem : ed ∈ enums := List.mem_of_find?_eq_some hEn
          have hnd := hCtorNd ed hedMem
          have hFindNil : ed.constructors.find? (·.name == d.nilCtor) = some cNil := by
            rw [← hNilEq]
            exact find?_eq_some_of_mem_nodup_se hnd (List.mem_of_find?_eq_some hNil)
          have hFindCons : ed.constructors.find? (·.name == d.consCtor) = some cCons := by
            rw [← hConsEq]
            exact find?_eq_some_of_mem_nodup_se hnd (List.mem_of_find?_eq_some hCons)
          refine ⟨?_, ?_, ?_⟩
          · exact List.any_eq_true.mpr ⟨ed, hedMem, by simpa using List.find?_some hEn⟩
          · simp [findEnumCtorFields, hEn, hFindNil, hNilEmpty]
          · simp [findEnumCtorFields, hEn, hFindCons, hConsFields]
    · simp at hDesc

omit [DecidableEq F] in
private theorem byteStreamRel_type_se {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hs : ByteStreamRel h bs v) : v.type = .ptr (.enum Blake3Spec.byteStreamEnum) := by
  cases hs <;> simp [Value.type]

omit [DecidableEq F] in
private theorem dataByteListRel_type_se {en nilC consC : String} {h : Heap F} {bs : List UInt8}
    {v : SourceValue F} (hd : DataByteListRel en nilC consC h bs v) :
    v.type = .enum en := by
  cases hd <;> simp

private theorem ty_subst_nil_se (t : Lower.Ty) : t.subst [] = t :=
  Aiur.Generic.Ty.subst_nil t

mutual

private theorem exprSafeForByteListElim_plain_se {d : DataByteListDesc} :
    ∀ {e : Expr}, exprSafeForByteListElim d e = true → isPlainExpr e = true
  | .literal _, _ => by simp [isPlainExpr]
  | .var _, _ => by simp [isPlainExpr]
  | .tuple xs, h | .array xs, h | .builtin _ xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain_se h
  | .construct _ _ _ xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    split at h
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain_se h.2
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain_se h.2
  | .call _ _ xs, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain_se h.2
  | .index x _, h | .project x _, h | .store x, h | .load x, h | .neg x, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain_se h
  | .hint _ k _, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain_se h.2
  | .binary _ l r, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain_se h.1, exprSafeForByteListElim_plain_se h.2]
  | .letValue _ val body, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain_se h.1.2, exprSafeForByteListElim_plain_se h.2]
  | .matchValue scrut arms, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain_se h.1.1, armsSafeForByteListElim_plain_se h.2]
  | .global _ _, h | .control _ _, h | .constructAs _ _ _ _, h | .record _ _, h
  | .member _ _, h | .update _ _, h | .repeat _ _, h | .slice _ _ _, h => by
    simp [exprSafeForByteListElim] at h
termination_by e _ => sizeOf e

private theorem exprListSafeForByteListElim_plain_se {d : DataByteListDesc} :
    ∀ {xs : List Expr}, exprListSafeForByteListElim d xs = true → isPlainList xs = true
  | [], _ => by simp [isPlainList]
  | x :: xs, h => by
    simp only [exprListSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainList, exprSafeForByteListElim_plain_se h.1, exprListSafeForByteListElim_plain_se h.2]
termination_by xs _ => sizeOf xs

private theorem armsSafeForByteListElim_plain_se {d : DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)}, armsSafeForByteListElim d arms = true → isPlainArms arms = true
  | [], _ => by simp [isPlainArms]
  | (_, b) :: rest, h => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainArms, exprSafeForByteListElim_plain_se h.1, armsSafeForByteListElim_plain_se h.2]
termination_by arms _ => sizeOf arms

end

private theorem lookup_filter_fst_se {α : Type} (p : String → Bool)
    (xs : List (String × α)) (k : String) :
    (xs.filter fun a => p a.1).lookup k = if p k then xs.lookup k else none := by
  induction xs with
  | nil => simp [List.lookup]
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.filter_cons]
    cases hp : p k0 with
    | true =>
      simp only [↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; simp [hp]
      | false => exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; rw [ih]; simp [hp]
      | false => exact ih

private theorem lookup_dropBoundStepped_se (bound : List String)
    (stepped : List (String × String × String)) (k : String) :
    (dropBoundStepped bound stepped).lookup k = if !bound.contains k then stepped.lookup k else none :=
  lookup_filter_fst_se (fun s => !bound.contains s) stepped k

private theorem lookup_dropBoundLoadMap_se (bound : List String)
    (loadMap : List (String × String)) (k : String) :
    (dropBoundLoadMap bound loadMap).lookup k = if !bound.contains k then loadMap.lookup k else none :=
  lookup_filter_fst_se (fun s => !bound.contains s) loadMap k

private theorem find?_append_left_of_not_mem_se {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).find? (·.1 == k) = ys.find? (·.1 == k) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.find?]
    have hne : a.1 ≠ k := hnot a List.mem_cons_self
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

private theorem lookup_append_left_of_not_mem_se {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.cons_append, List.lookup]
    have hne : k ≠ k0 := Ne.symm (hnot (k0, v0) List.mem_cons_self)
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

private def simpleByteListPatsNe_se : Pat → Pat → Prop
  | .bind x, .bind y => x ≠ y
  | _, _ => True

private def consAbsEnvPrefix_se (d : DataByteListDesc) (p0 p1 : Pat) :
    List (String × ByteListAbsTy) :=
  (match p0 with | .bind q0 => [(q0, ByteListAbsTy.pf)] | _ => []) ++
  (match p1 with | .bind q1 => [(q1, ByteListAbsTy.ptr (.enum d.enumName))] | _ => [])

private def consOptLocals_se (p0 p1 : Pat) (useLM : Bool)
    (vB vR : SourceValue F) (hOptLen : Nat) (localsOpt : Environment F Nat) : Environment F Nat :=
  let localsMid : Environment F Nat := match p0 with
    | .bind q0 => (q0, vB) :: localsOpt
    | _ => localsOpt
  match p1, useLM with
  | .bind q1, false => (q1, Value.ptr vR.type hOptLen) :: localsMid
  | _, _ => localsMid

private def consOptHeap_se (p1 : Pat) (useLM : Bool) (hOpt : Heap F) (vR : SourceValue F) : Heap F :=
  match p1, useLM with
  | .bind _, false => hOpt ++ [vR]
  | _, _ => hOpt

omit [Field F] [DecidableEq F] in
private theorem consArmBinds_names_se (p0 p1 : Pat) (v0 v1 : SourceValue F)
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true) :
    (consArmBinds p0 p1 v0 v1).map Prod.fst = p0.bindingNames ++ p1.bindingNames := by
  cases p0 <;> simp [isSimpleByteListPat] at h0 <;>
    (cases p1 <;> simp [isSimpleByteListPat] at h1 <;>
      simp [consArmBinds, Aiur.Generic.Pattern.bindingNames])

/-! ### 5.2 `StreamEnvRel2` Extension Lemmas -/

omit [DecidableEq F] in
private theorem StreamEnvRel2.bind_zbs3 {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {vH vB vR : SourceValue F}
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed (c + 1) stepped loadMap env hOpt hOrig
      ((zbsHasVar c, vH) :: (zbsByteVar c, vB) :: (zbsRestVar c, vR) :: localsOpt) localsOrig where
  stepped_fresh sVar bNm rNm hmem := by
    obtain ⟨hz, k, hk, hb, hr⟩ := h.stepped_fresh sVar bNm rNm hmem
    exact ⟨hz, k, by omega, hb, hr⟩
  loadMap_fresh q rNm hmem := by
    obtain ⟨hz, k, hk, hr⟩ := h.loadMap_fresh q rNm hmem
    exact ⟨hz, k, by omega, hr⟩
  regular x t vOpt hz hlm henv hopt := by
    have h1 : zbsHasVar c ≠ x := (ne_zbsHasVar_of_not_zbs_se hz c).symm
    have h2 : zbsByteVar c ≠ x := (ne_zbsByteVar_of_not_zbs_se hz c).symm
    have h3 : zbsRestVar c ≠ x := (ne_zbsRestVar_of_not_zbs_se hz c).symm
    simp only [List.find?, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
      beq_eq_false_iff_ne.mpr h3] at hopt
    exact h.regular x t vOpt hz hlm henv hopt
  stepped_ok sVar bNm rNm hst := by
    obtain ⟨_, k, hk, rfl, rfl⟩ := h.stepped_fresh sVar bNm rNm (lookup_mem_se hst)
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar (zbsByteVar k) (zbsRestVar k) hst
    have hB1 : zbsHasVar c ≠ zbsByteVar k := zbsHasVar_ne_zbsByteVar_se c k
    have hB2 : zbsByteVar c ≠ zbsByteVar k := fun he => absurd (zbsByteVar_inj_se he) (by omega)
    have hB3 : zbsRestVar c ≠ zbsByteVar k := (zbsByteVar_ne_zbsRestVar_se k c).symm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar_se c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar_se c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj_se he) (by omega)
    refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, hs, hget, hdl⟩
    · simp [List.find?, beq_eq_false_iff_ne.mpr hB1, beq_eq_false_iff_ne.mpr hB2,
        beq_eq_false_iff_ne.mpr hB3, hb]
    · simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
        beq_eq_false_iff_ne.mpr hR3, hr]
  loadMap_ok q rNm hlm := by
    obtain ⟨_, k, hk, rfl⟩ := h.loadMap_fresh q rNm (lookup_mem_se hlm)
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q (zbsRestVar k) hlm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar_se c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar_se c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj_se he) (by omega)
    refine ⟨henv, rest, rVal, tailAddr, vTailOrig, ?_, hbs, hq, hget, hdl⟩
    simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
      beq_eq_false_iff_ne.mpr hR3, hr]

omit [DecidableEq F] in
private theorem StreamEnvRel2.add_stepped {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {sVar : String} {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (hsZbs : !isZbsName sVar = true)
    (hb : localsOpt.find? (·.1 == zbsByteVar k) = some (zbsByteVar k, .field (b.toNat : F)))
    (hr : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hs : localsOrig.find? (·.1 == sVar) = some (sVar,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]))
    (hget : hOrig[tailAddr]? = some vTailOrig)
    (hdl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c ((sVar, zbsByteVar k, zbsRestVar k) :: stepped) loadMap env
      hOpt hOrig localsOpt localsOrig where
  stepped_fresh sv bn rn hmem := by
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      exact ⟨hsZbs, k, hk, rfl, rfl⟩
    · exact h.stepped_fresh sv bn rn hrest
  loadMap_fresh := h.loadMap_fresh
  regular := h.regular
  stepped_ok sv bn rn hst := by
    simp only [List.lookup] at hst
    cases hEq : (sv == sVar) with
    | true =>
      rw [hEq] at hst; injection hst with hp; injection hp with hbn hrn; subst hbn hrn
      have hsv : sv = sVar := beq_iff_eq.mp hEq
      subst hsv
      exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩
    | false =>
      rw [hEq] at hst
      exact h.stepped_ok sv bn rn hst
  loadMap_ok := h.loadMap_ok

omit [DecidableEq F] in
private theorem StreamEnvRel2.extend_pat {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {bindsOpt bindsOrig : Environment F Nat} {bindsAbs : List (String × ByteListAbsTy)}
    {bound : List String}
    (hRelO : List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bindsOpt bindsOrig)
    (hRelA : List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bindsOpt bindsAbs)
    (hZbs : ∀ b ∈ bindsOpt, !isZbsName b.1 = true)
    (hNames : bindsOpt.map Prod.fst = bound)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c (dropBoundStepped bound stepped) (dropBoundLoadMap bound loadMap)
      (bindsAbs ++ env) hOpt hOrig (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig) := by
  have hOrigNames : bindsOrig.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelA hZbs hNames h
    induction hRelO with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hAbsNames : bindsAbs.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelO hZbs hNames h
    induction hRelA with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hNotZbsOpt : ∀ z, isZbsName z = true → ∀ b ∈ bindsOpt, b.1 ≠ z := by
    intro z hz b hb heq
    have hnb := hZbs b hb
    rw [heq, hz] at hnb; cases hnb
  have hSkipOrig : ∀ x, bound.contains x = false → ∀ b ∈ bindsOrig, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hOrigNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  have hSkipAbs : ∀ x, bound.contains x = false → ∀ b ∈ bindsAbs, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hAbsNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => h.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := fun q rn hm => h.loadMap_fresh q rn (List.mem_of_mem_filter hm)
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro x t vOpt hxZbs hlm henv hopt
    have hgo : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = false →
        (bo ++ localsOpt).find? (·.1 == x) = localsOpt.find? (·.1 == x) ∧
        (bi ++ localsOrig).find? (·.1 == x) = localsOrig.find? (·.1 == x) ∧
        (ba ++ env).lookup x = env.lookup x := by
      intro bo bi ba h1 h2 hnc
      induction h1 generalizing ba with
      | nil => cases h2; exact ⟨rfl, rfl, rfl⟩
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
        have hne1 : a1.1 ≠ x := Ne.symm hnc.1
        have hne2 : a2.1 ≠ x := by rw [← hd.1]; exact hne1
        have hne3 : x ≠ a3.1 := by rw [← hd2.1]; exact hnc.1
        obtain ⟨r1, r2, r3⟩ := ih tl2 hnc.2
        refine ⟨by simp [beq_eq_false_iff_ne.mpr hne1, r1],
                by simp [beq_eq_false_iff_ne.mpr hne2, r2],
                by simp [List.lookup, beq_eq_false_iff_ne.mpr hne3, r3]⟩
    have hhit : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = true →
        (ba ++ env).lookup x = some t →
        (bo ++ localsOpt).find? (·.1 == x) = some (x, vOpt) →
        ∃ vOrig, (bi ++ localsOrig).find? (·.1 == x) = some (x, vOrig) ∧
          StreamValRel d hOpt hOrig vOpt vOrig ∧ ValHasAbsTy2 d enums closed hOpt t vOpt := by
      intro bo bi ba h1 h2 hc ha ho
      induction h1 generalizing ba with
      | nil => simp at hc
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        rcases a1 with ⟨k1, v1⟩; rcases a2 with ⟨k2, v2⟩; rcases a3 with ⟨k3, t3⟩
        dsimp only at hd hd2
        rcases hd with ⟨rfl, hrv⟩; rcases hd2 with ⟨rfl, htv⟩
        by_cases hkx : k1 = x
        · subst hkx
          simp only [List.cons_append, List.find?, beq_self_eq_true, Option.some.injEq,
            Prod.mk.injEq, true_and] at ho
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at ha
          subst ho ha
          exact ⟨v2, by simp, hrv, htv⟩
        · have hne' : x ≠ k1 := Ne.symm hkx
          simp only [List.map_cons, List.contains_cons, beq_eq_false_iff_ne.mpr hne',
            Bool.false_or] at hc
          simp only [List.cons_append, List.find?, beq_eq_false_iff_ne.mpr hkx] at ho ⊢
          simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr hne'] at ha
          exact ih tl2 hc ha ho
    cases hbx : bound.contains x with
    | true =>
      rw [← hNames] at hbx
      exact hhit hRelO hRelA hbx henv hopt
    | false =>
      have hbx' : (bindsOpt.map Prod.fst).contains x = false := by rw [hNames]; exact hbx
      obtain ⟨r1, r2, r3⟩ := hgo hRelO hRelA hbx'
      rw [r1] at hopt; rw [r3] at henv; rw [r2]
      rw [lookup_dropBoundLoadMap_se] at hlm
      simp only [hbx, Bool.not_false, ↓reduceIte] at hlm
      exact h.regular x t vOpt hxZbs hlm henv hopt
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped_se] at hst
    cases hbc : bound.contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k, _, rfl, rfl⟩ := h.stepped_fresh sv bn rn (lookup_mem_se hst)
      obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
        h.stepped_ok sv (zbsByteVar k) (zbsRestVar k) hst
      refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, ?_, hget, hdl⟩
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsByteVar_se k))]; exact hb
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsRestVar_se k))]; exact hr
      · rw [find?_append_left_of_not_mem_se (hSkipOrig sv hbc)]; exact hs
  · intro q rn hlm
    rw [lookup_dropBoundLoadMap_se] at hlm
    cases hbc : bound.contains q with
    | true => rw [hbc] at hlm; simp at hlm
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hlm
      obtain ⟨_, k, _, rfl⟩ := h.loadMap_fresh q rn (lookup_mem_se hlm)
      obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
        h.loadMap_ok q (zbsRestVar k) hlm
      refine ⟨?_, rest, rVal, tailAddr, vTailOrig, ?_, hbs, ?_, hget, hdl⟩
      · rw [lookup_append_left_of_not_mem_se (hSkipAbs q hbc)]; exact henv
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsRestVar_se k))]; exact hr
      · rw [find?_append_left_of_not_mem_se (hSkipOrig q hbc)]; exact hq

omit [DecidableEq F] in
private theorem StreamEnvRel2.extend_cons {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {p0 p1 : Pat} {useLM : Bool}
    {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hNe01 : simpleByteListPatsNe_se p0 p1)
    (hrOpt : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hgetOrig : hOrig[tailAddr]? = some vTailOrig)
    (hdl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    let bound := p0.bindingNames ++ p1.bindingNames
    let stepped1 := dropBoundStepped bound stepped
    let loadMap0 := dropBoundLoadMap bound loadMap
    let loadMap1 := match p1 with
      | .bind q1 => if useLM then (q1, zbsRestVar k) :: loadMap0 else loadMap0
      | _ => loadMap0
    StreamEnvRel2 d enums closed c stepped1 loadMap1
      (consAbsEnvPrefix_se d p0 p1 ++ env)
      (consOptHeap_se p1 useLM hOpt rVal) hOrig
      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
        localsOrig) := by
  dsimp only
  have hExtOpt : Heap.Extends hOpt (consOptHeap_se p1 useLM hOpt rVal) := by
    cases p1 <;> cases useLM <;> first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
  have hM := h.mono hExtOpt (Heap.Extends.refl _)
  have hbs1 : ByteStreamRel (consOptHeap_se p1 useLM hOpt rVal) rest rVal := hbs.mono hExtOpt
  have hNotZbsP1 : ∀ q1, p1 = .bind q1 → !isZbsName q1 = true := by
    intro q1 heq; subst heq; simpa [isSimpleByteListPat] using h1
  have hFindZbs : ∀ z, isZbsName z = true →
      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == z) =
      localsOpt.find? (·.1 == z) := by
    intro z hz
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard => cases useLM <;> rfl
      | bind q1 =>
        cases useLM with
        | true => rfl
        | false =>
          have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
          simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne1]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      have hne0 : q0 ≠ z := fun he => by simp only [isSimpleByteListPat] at h0; rw [he, hz] at h0; cases h0
      cases p1 with
      | wildcard =>
        cases useLM <;> simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne0]
      | bind q1 =>
        have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
        cases useLM with
        | true => simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne0]
        | false => simp [consOptLocals_se, List.find?, beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne0]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  have hSkipOrig : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == x) =
      localsOrig.find? (·.1 == x) := by
    intro x hnc
    apply find?_append_left_of_not_mem_se
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      rw [← consArmBinds_names_se p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) h0 h1]
      exact List.mem_map.mpr ⟨pair, hmem, heq⟩
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  have hSkipEnv : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consAbsEnvPrefix_se d p0 p1 ++ env).lookup x = env.lookup x := by
    intro x hnc
    apply lookup_append_left_of_not_mem_se
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      cases p0 with
      | wildcard =>
        cases p1 with
        | wildcard => simp [consAbsEnvPrefix_se] at hmem
        | bind q1 =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | bind q0 =>
        cases p1 with
        | wildcard =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | bind q1 =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          rcases hmem with rfl | rfl
          · exact Or.inl heq.symm
          · exact Or.inr heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => hM.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := ?_
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro q rn hm
    cases p1 with
    | bind q1 =>
      cases useLM with
      | true =>
        simp only [↓reduceIte, List.mem_cons] at hm
        rcases hm with heq | hrest
        · injection heq with hq hr; subst hq hr
          exact ⟨hNotZbsP1 q rfl, k, hk, rfl⟩
        · exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hrest)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | wildcard => exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
  · intro x t vOpt hxZbs hlm henv hopt
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals_se] at hopt
        dsimp only [consAbsEnvPrefix_se] at henv
        dsimp only [consOptHeap_se] at hM ⊢
        simp only [Aiur.Generic.Pattern.bindingNames, List.append_nil] at hlm
        rw [lookup_dropBoundLoadMap_se] at hlm
        simp only [List.contains_nil, Bool.not_false, ↓reduceIte] at hlm
        simp only [List.nil_append] at henv
        simpa [consArmBinds] using hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        cases useLM with
        | true =>
          dsimp only [consOptLocals_se] at hopt
          dsimp only [consOptHeap_se] at hM ⊢
          simp only [↓reduceIte, List.lookup] at hlm
          cases hxq1 : (x == q1) with
          | true => rw [hxq1] at hlm; simp at hlm
          | false =>
            rw [hxq1] at hlm; dsimp only at hlm
            have hne1 : x ≠ q1 := beq_eq_false_iff_ne.mp hxq1
            rw [lookup_dropBoundLoadMap_se] at hlm
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hne1]
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            exact hM.regular x t vOpt hxZbs hlm henv hopt
        | false =>
          dsimp only [consOptLocals_se] at hopt
          dsimp only [consOptHeap_se] at hM hbs1 ⊢
          by_cases hxq1 : x = q1
          · subst hxq1
            dsimp only [consAbsEnvPrefix_se] at henv
            simp only [List.nil_append, List.cons_append, List.lookup, beq_self_eq_true,
              Option.some.injEq] at henv
            subst henv
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
            · simp [consArmBinds]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
              have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hdl
              refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum_se]) ?_
                hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
              simp [rewriteCoreTy, hTyR]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
              exact ValHasAbsTy2.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq1]
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne1'] at hopt
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            simp only [Bool.false_eq_true, ↓reduceIte] at hlm
            rw [lookup_dropBoundLoadMap_se] at hlm
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals_se] at hopt
        dsimp only [consOptHeap_se] at hM ⊢
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix_se] at henv
          simp only [List.append_nil, List.cons_append, List.lookup, beq_self_eq_true,
            Option.some.injEq] at henv
          subst henv
          simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
            true_and] at hopt
          subst hopt
          exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
        · have hne0' : q0 ≠ x := Ne.symm hxq0
          have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.wildcard Nat).bindingNames).contains x = false := by
            simp [Aiur.Generic.Pattern.bindingNames, hxq0]
          simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
          rw [hSkipEnv x hnc] at henv
          rw [hSkipOrig x hnc]
          rw [lookup_dropBoundLoadMap_se] at hlm
          simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
          exact hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        dsimp only [simpleByteListPatsNe_se] at hNe01
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix_se] at henv
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at henv
          subst henv
          have hne10 : q1 ≠ x := Ne.symm hNe01
          cases useLM with
          | true =>
            dsimp only [consOptLocals_se] at hopt
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
          | false =>
            dsimp only [consOptLocals_se] at hopt
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne10, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq, true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
        · by_cases hxq1 : x = q1
          · subst hxq1
            cases useLM with
            | true =>
              simp only [↓reduceIte, List.lookup, beq_self_eq_true] at hlm
              cases hlm
            | false =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consAbsEnvPrefix_se] at henv
              dsimp only [consOptHeap_se] at hbs1 ⊢
              have hne01' : q0 ≠ x := hNe01
              simp only [List.cons_append, List.nil_append, List.lookup,
                beq_eq_false_iff_ne.mpr hxq0, beq_self_eq_true, Option.some.injEq] at henv
              subst henv
              simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                true_and] at hopt
              subst hopt
              refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
              · simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hne01']
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
                have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hdl
                refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum_se]) ?_
                  hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
                simp [rewriteCoreTy, hTyR]
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
                exact ValHasAbsTy2.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne0' : q0 ≠ x := Ne.symm hxq0
            have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq0, hxq1]
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            cases useLM with
            | true =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consOptHeap_se] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [↓reduceIte, List.lookup, beq_eq_false_iff_ne.mpr hxq1] at hlm
              rw [lookup_dropBoundLoadMap_se] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
            | false =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consOptHeap_se] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne1',
                beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [Bool.false_eq_true, ↓reduceIte] at hlm
              rw [lookup_dropBoundLoadMap_se] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped_se] at hst
    cases hbc : (p0.bindingNames ++ p1.bindingNames).contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k', _, rfl, rfl⟩ := hM.stepped_fresh sv bn rn (lookup_mem_se hst)
      obtain ⟨b', rest', rVal', tailAddr', vTailOrig', hb', hr', hbs', hs', hget', hdl'⟩ :=
        hM.stepped_ok sv (zbsByteVar k') (zbsRestVar k') hst
      refine ⟨b', rest', rVal', tailAddr', vTailOrig', ?_, ?_, hbs', ?_, hget', hdl'⟩
      · rw [hFindZbs _ (isZbsName_zbsByteVar_se k')]; exact hb'
      · rw [hFindZbs _ (isZbsName_zbsRestVar_se k')]; exact hr'
      · rw [hSkipOrig sv hbc]; exact hs'
  · intro q rn hlm
    have hOld : ∀ hlm0 : (dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup q = some rn,
        (consAbsEnvPrefix_se d p0 p1 ++ env).lookup q = some (.ptr (.enum d.enumName)) ∧
        ∃ rest' rVal' tailAddr' vTailOrig',
          (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == rn) =
            some (rn, rVal') ∧
          ByteStreamRel (consOptHeap_se p1 useLM hOpt rVal) rest' rVal' ∧
          (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == q) =
            some (q, .ptr (.enum (qualified d.enumName)) tailAddr') ∧
          hOrig[tailAddr']? = some vTailOrig' ∧
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest' vTailOrig' := by
      intro hlm0
      rw [lookup_dropBoundLoadMap_se] at hlm0
      cases hbc : (p0.bindingNames ++ p1.bindingNames).contains q with
      | true => rw [hbc] at hlm0; simp at hlm0
      | false =>
        simp only [hbc, Bool.not_false, ↓reduceIte] at hlm0
        obtain ⟨_, k', _, rfl⟩ := hM.loadMap_fresh q rn (lookup_mem_se hlm0)
        obtain ⟨henv', rest', rVal', tailAddr', vTailOrig', hr', hbs', hq', hget', hdl'⟩ :=
          hM.loadMap_ok q (zbsRestVar k') hlm0
        refine ⟨by rw [hSkipEnv q hbc]; exact henv', rest', rVal', tailAddr', vTailOrig',
          by rw [hFindZbs _ (isZbsName_zbsRestVar_se k')]; exact hr', hbs',
          by rw [hSkipOrig q hbc]; exact hq', hget', hdl'⟩
    cases p1 with
    | wildcard => exact hOld hlm
    | bind q1 =>
      cases useLM with
      | false => exact hOld hlm
      | true =>
        simp only [↓reduceIte, List.lookup] at hlm
        cases hqq1 : (q == q1) with
        | true =>
          rw [hqq1] at hlm; injection hlm with hrEq; subst hrEq
          have hqEq : q = q1 := beq_iff_eq.mp hqq1
          subst hqEq
          refine ⟨?_, rest, rVal, tailAddr, vTailOrig,
            by rw [hFindZbs _ (isZbsName_zbsRestVar_se k)]; exact hrOpt, hbs1, ?_, hgetOrig, hdl⟩
          · cases p0 with
            | wildcard => simp [consAbsEnvPrefix_se]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe_se] at hNe01
              simp [consAbsEnvPrefix_se, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hNe01)]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
          · cases p0 with
            | wildcard => simp [consArmBinds]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe_se] at hNe01
              simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hNe01]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
        | false =>
          rw [hqq1] at hlm; exact hOld hlm
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1

omit [DecidableEq F] in
private theorem streamEnvRel2_init_params {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {hOpt hOrig : Heap F} :
    ∀ {params : List (String × Lower.Ty)} {argsOpt argsOrig : List (SourceValue F)},
      (params.map Prod.fst).Nodup →
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) (absTyOfLowerList enums (params.map Prod.snd)) argsOpt →
      StreamEnvRel2 d enums closed 0 [] []
        (params.map fun (nm, ty) => (nm, absTyOfLower enums ty))
        hOpt hOrig
        ((params.map Prod.fst).zip argsOpt)
        ((params.map Prod.fst).zip argsOrig) := by
  intro params argsOpt argsOrig hnd hRel hTy
  clear hnd
  refine
    { stepped_fresh := fun _ _ _ h => by cases h
      loadMap_fresh := fun _ _ h => by cases h
      regular := ?_
      stepped_ok := fun _ _ _ h => by simp [List.lookup] at h
      loadMap_ok := fun _ _ h => by simp [List.lookup] at h }
  intro x t vOpt _ _ henv hopt
  induction params generalizing argsOpt argsOrig with
  | nil => simp at henv
  | cons p rest ih =>
    rcases p with ⟨nm, pty⟩
    cases hTy with | cons ht1 htRest =>
    cases hRel with | cons hr1 hrRest =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?] at hopt ⊢
    simp only [List.map_cons, List.lookup] at henv
    by_cases hEq : nm = x
    · subst hEq
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hopt henv
      subst hopt henv
      exact ⟨_, by simp, hr1, ht1⟩
    · have hne1 : (nm == x) = false := beq_eq_false_iff_ne.mpr hEq
      have hne2 : (x == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
      rw [hne1] at hopt ⊢
      rw [hne2] at henv
      exact ih hrRest htRest henv hopt

/-! ### 5.3 ByteList Arm Selection & `wrapConsPat` Backward Inversion -/

private theorem firstNilArm_selectArm_se {d : DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstNilArm d arms = some eNil →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.nilCtor [])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some ([], qualifyExprF F eNil))
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hAll, hNil => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstNilArm at hNil
    cases p with
    | wildcard =>
      simp only [isNilArmPat, ↓reduceIte, Option.some.injEq] at hNil
      subst hNil
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [isNilArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hNil
            subst hNil
            rw [qualifyPatF_construct_named_se]
            simp only [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern,
              matchPatternWith, constructorName_named_nil_se, List.length_map, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false,
              matchListWith_attach_se, matchListWith_map_se, matchListWith,
              bind, Except.bind, pure, Except.pure]
          | cons p0 ps1 =>
            cases ps1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons p1 ps2 =>
              cases ps2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩
                simp only [isNilArmPat, Bool.false_eq_true, ↓reduceIte] at hNil
                rw [qualifyPatF_construct_named_se]
                simp [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern, matchPatternWith,
                  constructorName_named_nil_se, pure, Except.pure]
                exact firstNilArm_selectArm_se hNoCol hNeCtor hAllRest hNil
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstConsArm_selectArm_se {d : DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    {v0 v1 : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.consCtor [v0, v1])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (consArmBinds p0 p1 v0 v1, qualifyExprF F eCons))
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hAll, hCons => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstConsArm at hCons
    cases p with
    | wildcard =>
      simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [matchConsArmPat] at hCons
            rw [qualifyPatF_construct_named_se]
            simp [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern, matchPatternWith,
              constructorName_named_nil_se, pure, Except.pure]
            exact firstConsArm_selectArm_se hNoCol hNeCtor hAllRest hCons
          | cons q0 qs1 =>
            cases qs1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons q1 qs2 =>
              cases qs2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, hq0⟩, hq1⟩, _⟩
                simp only [matchConsArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hCons
                rcases hCons with ⟨rfl, rfl, rfl⟩
                rw [qualifyPatF_construct_named_se]
                simp only [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern,
                  matchPatternWith, constructorName_named_nil_se, List.length_map, List.length_cons,
                  List.length_nil, bne_self_eq_false, Bool.or_self,
                  matchListWith_attach_se, matchListWith_map_se]
                cases q0 <;> simp [isSimpleByteListPat] at hq0 <;>
                  (cases q1 <;> simp [isSimpleByteListPat] at hq1 <;>
                    simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
                      matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure])
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstNilArm_safe_ty_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hNilF : findEnumCtorFields prog.enums d.enumName d.nilCtor = some []) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstNilArm d arms = some eNil →
      exprSafeForByteListElim d eNil = true ∧ inferAbsTy? prog d env eNil = some tOut
  | [], _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, eNil, hSafe, hVal, hTy, hNil => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstNilArm at hNil
        split at hNil
        · next hIsNil =>
          injection hNil with heq; subst heq
          have hEnvEq : env' = env := by
            cases p with
            | wildcard => simp [bindPatAbsTy?] at hb; exact hb.symm
            | construct t ctor ps =>
              cases t with
              | named nm args =>
                cases args with
                | nil =>
                  cases ps with
                  | nil =>
                    simp only [isNilArmPat, Bool.and_eq_true, beq_iff_eq] at hIsNil
                    rcases hIsNil with ⟨rfl, rfl⟩
                    simp [bindPatAbsTy?, hNilF, absTyOfLowerList, bindPatListAbsTy?] at hb
                    exact hb.symm
                  | cons _ _ => simp [isNilArmPat] at hIsNil
                | cons _ _ => simp [isNilArmPat] at hIsNil
              | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIsNil
            | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
            | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIsNil
          subst hEnvEq
          exact ⟨hSafe.1, by rw [ht1, ht1Eq.1]⟩
        · cases rest with
          | nil => simp [firstNilArm] at hNil
          | cons a as =>
            exact firstNilArm_safe_ty_se hNilF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hNil

private theorem firstConsArm_safe_ty_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hEnAny : prog.enums.any (·.name == d.enumName) = true)
    (hConsF : findEnumCtorFields prog.enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])]) :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstConsArm d arms = some (p0, p1, eCons) →
      isSimpleByteListPat p0 = true ∧ isSimpleByteListPat p1 = true ∧
      simpleByteListPatsNe_se p0 p1 ∧
      exprSafeForByteListElim d eCons = true ∧
      inferAbsTy? prog d (consAbsEnvPrefix_se d p0 p1 ++ env) eCons = some tOut
  | [], _, _, _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, p0, p1, eCons, hSafe, hVal, hTy, hCons => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstConsArm at hCons
        cases hm : matchConsArmPat d p with
        | none =>
          rw [hm] at hCons
          cases rest with
          | nil => simp [firstConsArm] at hCons
          | cons a as =>
            exact firstConsArm_safe_ty_se hEnAny hConsF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hCons
        | some pp =>
          rw [hm] at hCons
          rcases pp with ⟨q0, q1⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCons
          rcases hCons with ⟨rfl, rfl, rfl⟩
          cases p with
          | wildcard =>
            simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [bindPatAbsTy?, Option.some.injEq] at hb; subst hb
            exact ⟨rfl, rfl, trivial, hSafe.1, by simpa [consAbsEnvPrefix_se, ht1Eq.1] using ht1⟩
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                cases ps with
                | nil => simp [matchConsArmPat] at hm
                | cons a0 as1 =>
                  cases as1 with
                  | nil => simp [matchConsArmPat] at hm
                  | cons a1 as2 =>
                    cases as2 with
                    | nil =>
                      simp only [matchConsArmPat] at hm
                      split at hm
                      · next hEq =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                        rcases hEq with ⟨rfl, rfl⟩
                        simp only [Option.some.injEq, Prod.mk.injEq] at hm
                        rcases hm with ⟨rfl, rfl⟩
                        have hValP := hVal.1
                        simp only [isValidByteListArmPat, beq_self_eq_true, Bool.and_self,
                          Bool.true_and, Bool.and_eq_true] at hValP
                        rcases hValP with ⟨⟨hs0, hs1⟩, hne01⟩
                        have hAbsF : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                            [.pf, .ptr (.enum d.enumName)] := by
                          simp [absTyOfLowerList, absTyOfLower, hEnAny]
                        simp only [bindPatAbsTy?, beq_self_eq_true, ↓reduceIte, hConsF, hAbsF,
                          List.length_cons, List.length_nil, bindPatListAbsTy?] at hb
                        have hEnv' : env' = consAbsEnvPrefix_se d a0 a1 ++ env := by
                          unfold consAbsEnvPrefix_se
                          cases a0 <;> simp [isSimpleByteListPat] at hs0 <;>
                            (cases a1 <;> simp [isSimpleByteListPat] at hs1 <;>
                              simp [bindPatAbsTy?] at hb <;> exact hb.symm)
                        have hNeProp : simpleByteListPatsNe_se a0 a1 := by
                          cases a0 with
                          | bind x =>
                            cases a1 with
                            | bind y => simpa [simpleByteListPatsNe_se] using hne01
                            | _ => trivial
                          | _ => trivial
                        rw [hEnv'] at ht1
                        exact ⟨hs0, hs1, hNeProp, hSafe.1, by rw [ht1, ht1Eq.1]⟩
                      · cases hm
                    | cons _ _ => simp [matchConsArmPat] at hm
              | cons _ _ => simp [matchConsArmPat] at hm
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm

private theorem armsMatchByteList_scrutTy_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {scrutTy tOut : ByteListAbsTy}
    (hEnSome : (prog.enums.find? (·.name == d.enumName)).isSome = true) :
    ∀ {arms : List (Pat × Expr)},
      armsMatchByteList d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env scrutTy arms = some tOut →
      scrutTy = .enum d.enumName
  | [], hMatch, _, _ => by simp [armsMatchByteList] at hMatch
  | (p, b) :: rest, hMatch, hVal, hTy => by
    simp only [armsMatchByteList, List.any_cons, Bool.or_eq_true] at hMatch
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p scrutTy env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        rcases hMatch with hMent | hRest
        · cases p with
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                have hNmEq : nm = d.enumName := by
                  have hv := hVal.1
                  cases ps with
                  | nil =>
                    simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                    exact hv.1
                  | cons q0 qs1 =>
                    cases qs1 with
                    | nil => simp [isValidByteListArmPat] at hv
                    | cons q1 qs2 =>
                      cases qs2 with
                      | nil =>
                        simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                        exact hv.1.1.1.1
                      | cons _ _ => simp [isValidByteListArmPat] at hv
                subst hNmEq
                cases scrutTy with
                | «enum» en' =>
                  simp only [bindPatAbsTy?] at hb
                  split at hb
                  · next heq => exact congrArg ByteListAbsTy.enum (beq_iff_eq.mp heq).symm
                  · cases hb
                | pf =>
                  simp only [bindPatAbsTy?] at hb
                  cases hfd : prog.enums.find? (·.name == d.enumName) with
                  | none => rw [hfd] at hEnSome; simp at hEnSome
                  | some _ => rw [hfd] at hb; simp at hb
                | tuple _ | ptr _ => simp [bindPatAbsTy?] at hb
              | cons _ _ => simp [isValidByteListArmPat] at hVal
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hVal
          | wildcard => simp [patMentionsEnum] at hMent
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isValidByteListArmPat] at hVal
        · cases rest with
          | nil => simp at hRest
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env scrutTy (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              exact armsMatchByteList_scrutTy_se hEnSome hRest hVal.2 ht2

private theorem varOnlyLoadedIn_firstNilArm_se {d : DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      varOnlyLoadedInArms v arms = true →
      firstNilArm d arms = some eNil →
      varOnlyLoadedIn v eNil = true
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hV, hNil => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstNilArm at hNil
    split at hNil
    · next hIs =>
      injection hNil with hEq; subst hEq
      have hEmpty : p.bindingNames = [] := by
        cases p with
        | wildcard => simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [Aiur.Generic.Pattern.bindingNames]
              | cons _ _ => simp [isNilArmPat] at hIs
            | cons _ _ => simp [isNilArmPat] at hIs
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIs
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIs
      rcases hV.1 with hmem | hok
      · rw [hEmpty] at hmem; simp at hmem
      · exact hok
    · exact varOnlyLoadedIn_firstNilArm_se hV.2 hNil

private theorem varOnlyLoadedIn_firstConsArm_se {d : DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      varOnlyLoadedInArms v arms = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      (p0.bindingNames ++ p1.bindingNames).contains v = true ∨ varOnlyLoadedIn v eCons = true
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hV, hCons => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstConsArm at hCons
    cases hm : matchConsArmPat d p with
    | none =>
      rw [hm] at hCons
      exact varOnlyLoadedIn_firstConsArm_se hV.2 hCons
    | some pp =>
      rw [hm] at hCons
      rcases pp with ⟨q0, q1⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      have hNames : p.bindingNames = q0.bindingNames ++ q1.bindingNames := by
        cases p with
        | wildcard =>
          simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩; simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [matchConsArmPat] at hm
              | cons a0 as1 =>
                cases as1 with
                | nil => simp [matchConsArmPat] at hm
                | cons a1 as2 =>
                  cases as2 with
                  | nil =>
                    simp only [matchConsArmPat] at hm
                    split at hm
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      rcases hm with ⟨rfl, rfl⟩
                      simp [Aiur.Generic.Pattern.bindingNames]
                    · cases hm
                  | cons _ _ => simp [matchConsArmPat] at hm
            | cons _ _ => simp [matchConsArmPat] at hm
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm
      rw [← hNames]
      exact hV.1

omit [DecidableEq F] in
private theorem qualifyExprF_letE_se (q : String) (v b : Expr) :
    qualifyExprF F (letE q v b) =
      .letValue (.bind q) (qualifyExprF F v) (qualifyExprF F b) := by
  simp [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map]

private theorem wrapConsPat_bind_plain_se {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {q0 bNm rNm : String} {body' : Expr}
    {vB res : SourceValue F} {hOpt hOpt' : Heap F}
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat (.bind q0) .wildcard true bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth [] ((q0, vB) :: localsOpt)
      (qualifyExprF F body') hOpt res hOpt' := by
  unfold wrapConsPat at ev
  cases body' with
  | var x =>
    dsimp only at ev
    cases hxq : (x == q0) with
    | true =>
      rw [hxq] at ev
      simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      have hxEq : x = q0 := beq_iff_eq.mp hxq
      subst hxEq
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact EvalExprN.var (by simp [List.find?])
    | false =>
      rw [hxq] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev
      rw [qualifyExprF_letE_se] at ev
      obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact evB
  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
    dsimp only at ev
    rw [qualifyExprF_letE_se] at ev
    obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
    obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
    rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
    exact evB

private theorem wrapConsPat_backward_se {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {p0 p1 : Pat} {useLM : Bool}
    {bNm rNm : String} {body' : Expr} {vB vR res : SourceValue F} {hOpt hOpt' : Heap F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hrZbs : isZbsName rNm = true)
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (hr : localsOpt.find? (·.1 == rNm) = some (rNm, vR))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat p0 p1 useLM bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth []
      (consOptLocals_se p0 p1 useLM vB vR hOpt.length localsOpt)
      (qualifyExprF F body')
      (consOptHeap_se p1 useLM hOpt vR)
      res hOpt' := by
  cases p0 with
  | wildcard =>
    cases p1 with
    | wildcard => exact ev
    | bind q1 =>
      cases useLM with
      | true => exact ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q1 (.store (vE rNm)) body')) hOpt res hOpt' at ev
        dsimp only [consOptLocals_se, consOptHeap_se]
        rw [qualifyExprF_letE_se] at ev
        obtain ⟨vPtr, h1m, evStore, evB⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv evV
        rw [hr] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | bind q0 =>
    cases p1 with
    | wildcard => exact wrapConsPat_bind_plain_se (rNm := rNm) hb ev
    | bind q1 =>
      cases useLM with
      | true => exact wrapConsPat_bind_plain_se (rNm := rNm) hb ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q0 (vE bNm) (letE q1 (.store (vE rNm)) body'))) hOpt res hOpt' at ev
        dsimp only [consOptLocals_se, consOptHeap_se]
        rw [qualifyExprF_letE_se, qualifyExprF_letE_se] at ev
        obtain ⟨v0, h1m, ev0, evRest⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨hfind0, rfl⟩ := evalExprN_var_inv ev0
        rw [hb] at hfind0; injection hfind0 with hp0; injection hp0 with _ hv0Eq; subst hv0Eq
        obtain ⟨vPtr, h2m, evStore, evB⟩ := evalExprN_let_bind_inv evRest
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind1, rfl⟩ := evalExprN_var_inv evV
        have hne0r : q0 ≠ rNm := by
          intro heq; simp only [isSimpleByteListPat] at h0; rw [heq, hrZbs] at h0; cases h0
        simp only [List.find?, beq_eq_false_iff_ne.mpr hne0r] at hfind1
        rw [hr] at hfind1; injection hfind1 with hp1; injection hp1 with _ hv1Eq; subst hv1Eq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
  | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
    simp [isSimpleByteListPat] at h0

private theorem evalExprN_let_tuple3_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExprN world depth [] locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExprN world depth [] ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨vz, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, vz, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_call0_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < depth ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

private theorem evalExprN_call1_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0]) h r h') :
    ∃ d' v0 h1, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalFnN world d' name [v0] h1 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0
  exact ⟨d', _, _, hlt, h0, hcal⟩

private theorem evalExprN_call2_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 h2, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalExprN world depth [] locals e1 h1 v1 h2 ∧
      EvalFnN world d' name [v0, v1] h2 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1
  exact ⟨d', _, _, _, _, hlt, h0, h1, hcal⟩

private theorem evalExprN_assertEq_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {a : Aiur.Assertion} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.builtin (.assertEq a) [e0, e1]) h r h') :
    ∃ v h1, EvalExprN world depth [] locals e0 h v h1 ∧
      EvalExprN world depth [] locals e1 h1 v h' ∧ r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst heq
    exact ⟨_, _, ev0, ev1, rfl⟩

/-! ### 5.4 `StreamWorldBridgeN` & Exact-Depth Backward Simulation (`+0` Slack) -/

/-- Depth-indexed world bridge linking a Stage-A (`rewriteByteListProgram d prog` + certified
linkers) execution world `worldOpt` back to the virtual original `prog` execution world
`worldOrig` at **exact call depth (`dOrig = dOpt`, `+0` slack)** while preserving `StreamValRel`,
`ValHasAbsTy2`, and `ShadowHeap`. -/
structure StreamWorldBridgeN (prog : Aiur.Generic.Program Nat)
    (d : DataByteListDesc) (closed boundNames extSet : List String)
    (worldOpt worldOrig : World F) : Prop where
  elig : canElimByteList d prog = true
  enumClosed : enumClosureNoD d prog.enums closed = true
  hintsFieldOnly : ∀ f ∈ prog.functions, f.name ∉ boundNames → exprHintsFieldOnly extSet f.body = true
  ixvm : IxVMIOWorld worldOpt
  progOpt : ∀ f ∈ prog.functions, f.name ∉ boundNames →
    WorldHasFn worldOpt (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F (rewriteByteListFn d f).body)
  progOrig : ∀ f ∈ prog.functions, f.name ∉ boundNames →
    ∀ {hOpt hOrig : Heap F} {argsOpt argsOrig : List (SourceValue F)},
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt)
        (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt →
      worldOrig.prepare (qualified f.name) argsOrig =
        .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF F f.body)
  bound_call : ∀ f ∈ prog.functions, f.name ∈ boundNames →
    ∀ {d' : Nat} {argsOpt argsOrig : List (SourceValue F)} {hOpt hOpt' hOrig : Heap F}
      {rOpt : SourceValue F},
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt)
        (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt →
      ShadowHeap d hOpt hOrig →
      EvalFnN worldOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFnN worldOrig d' (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧
        Heap.Extends hOrig hOrig' ∧
        StreamValRel d hOpt' hOrig' rOpt rOrig ∧
        ValHasAbsTy2 d prog.enums closed hOpt' (absTyOfLower prog.enums f.result) rOpt ∧
        ShadowHeap d hOpt' hOrig'
  hint_typed : ∀ t c, isHintSafeTy d t = true →
    coreTyFieldOnly (Lower.qualifyTy t).toCore = true →
    worldOpt.typed (Lower.qualifyTy t).toCore c = true →
    worldOrig.typed (Lower.qualifyTy t).toCore c = true ∧
    ConstantSafeForByteList d c ∧
    ValHasAbsTy2 d prog.enums closed ([] : Heap F) (absTyOfLower prog.enums t)
      (c.toValue : SourceValue F)
  ext_call : ∀ {d' : Nat} {fnName : String} {argsOpt argsOrig : List (SourceValue F)}
      {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F},
    (prog.functions.find? (·.name == fnName)).isNone →
    hasDoubleColon fnName.toList = true →
    !isProgQualified fnName = true →
    fnName ∈ extSet →
    (∀ a ∈ argsOpt, ValNoStreamOrD d hOpt a) →
    List.Forall₂ (HeapValRel hOpt hOrig) argsOpt argsOrig →
    ShadowHeap d hOpt hOrig →
    EvalFnN worldOpt d' fnName argsOpt hOpt rOpt hOpt' →
    ∃ rOrig hOrig',
      EvalFnN worldOrig d' fnName argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      ValNoStreamOrD d hOpt' rOpt ∧
      HeapValRel hOpt' hOrig' rOpt rOrig ∧
      ShadowHeap d hOpt' hOrig'

set_option maxHeartbeats 1600000 in
/-- **Exact-depth backward simulation for `rewriteByteListExpr` (`dOrig = dOpt`, `+0` slack):**
every `EvalExprN worldOpt depth` derivation of a zero-copy rewritten expression simulates back to
an `EvalExprN worldOrig depth` derivation of the original expression at the **same depth**,
preserving `StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`. -/
theorem evalExprN_rewriteByteList_backward_N {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig) :
    ∀ (depth : Nat) (e : Expr)
      (stepped : List (String × String × String))
      (loadMap : List (String × String)) (c : Nat)
      (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
      (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
      (vOpt : SourceValue F) (hOpt' : Heap F),
      exprSafeForByteListElim d e = true →
      exprHintsFieldOnly extSet e = true →
      inferAbsTy? prog d env e = some tOut →
      (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
      StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
      ShadowHeap d hOpt hOrig →
      EvalExprN worldOpt depth [] localsOpt
        (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
      ∃ vOrig hOrig',
        EvalExprN worldOrig depth [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧
        Heap.Extends hOrig hOrig' ∧
        StreamValRel d hOpt' hOrig' vOpt vOrig ∧
        ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
        ShadowHeap d hOpt' hOrig' := by
  have hElig := hBridge.elig
  simp only [canElimByteList, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hElig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDesc, hNoColD⟩, hNeCtor⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hEnumsAll⟩, _⟩, hFnsAll⟩ := hElig
  have hEnumsAll' : ∀ ed ∈ prog.enums,
      hasDoubleColon ed.name.toList = false ∧ ed.name.toList.contains '$' = false ∧
      (ed.constructors.map (·.name)).Nodup := by
    intro ed hed
    have h := List.all_eq_true.mp hEnumsAll ed hed
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, h.1.2, namesNodup_iff_nodup_se.mp h.2⟩
  have hFnsAll' : ∀ f ∈ prog.functions,
      hasDoubleColon f.name.toList = false ∧
      f.typeParams.isEmpty = true ∧
      (f.params.map Prod.fst).Nodup ∧
      exprSafeForByteListElim d f.body = true ∧
      inferAbsTy? prog d (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
        some (absTyOfLower prog.enums f.result) := by
    intro f hf
    have h := List.all_eq_true.mp hFnsAll f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, namesNodup_iff_nodup_se.mp h.1.1.1.1.2, h.1.2, h.2⟩
  obtain ⟨hEnAnyD, hNilF, hConsF⟩ :=
    findDataByteListDesc_ctors_se hDesc (fun ed hed => (hEnumsAll' ed hed).2.2)
  have hEnSomeD : (prog.enums.find? (·.name == d.enumName)).isSome = true := by
    obtain ⟨ed, hed, hnm⟩ := List.any_eq_true.mp hEnAnyD
    exact List.find?_isSome.mpr ⟨ed, hed, hnm⟩
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ihDepth =>
    suffices hMain : ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
        ∀ (stepped : List (String × String × String))
          (loadMap : List (String × String)) (c : Nat)
          (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
          (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
          (vOpt : SourceValue F) (hOpt' : Heap F),
        exprSafeForByteListElim d e = true →
        exprHintsFieldOnly extSet e = true →
        inferAbsTy? prog d env e = some tOut →
        (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
        StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
        ShadowHeap d hOpt hOrig →
        EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
        ∃ vOrig hOrig',
          EvalExprN worldOrig depth [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧
          Heap.Extends hOrig hOrig' ∧
          StreamValRel d hOpt' hOrig' vOpt vOrig ∧
          ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
          ShadowHeap d hOpt' hOrig' by
      intro e stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt' hS hH hT hL hE hsh ev
      exact hMain (sizeOf e) e (Nat.le_refl _) stepped loadMap c env tOut localsOpt localsOrig
        hOpt hOrig vOpt hOpt' hS hH hT hL hE hsh ev
    intro sz
    induction sz using Nat.strongRecOn with
    | _ sz ihSz =>
      have evalList : ∀ {xs : List Expr} {ts : List ByteListAbsTy}
          {stepped : List (String × String × String)} {loadMap : List (String × String)}
          {c : Nat} {env : List (String × ByteListAbsTy)}
          {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {vsOpt : List (SourceValue F)} {hOpt' : Heap F},
          sizeOf xs < sz →
          exprListSafeForByteListElim d xs = true →
          exprListHintsFieldOnly extSet xs = true →
          inferAbsTyList? prog d env xs = some ts →
          (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true) →
          StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
          ShadowHeap d hOpt hOrig →
          EvalArgsN worldOpt depth [] localsOpt
            ((rewriteByteListExprList d stepped loadMap c xs).1.map (qualifyExprF F))
            hOpt vsOpt hOpt' →
          ∃ vsOrig hOrig',
            EvalArgsN worldOrig depth [] localsOrig (xs.map (qualifyExprF F)) hOrig vsOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧
            Heap.Extends hOrig hOrig' ∧
            List.Forall₂ (StreamValRel d hOpt' hOrig') vsOpt vsOrig ∧
            List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt') ts vsOpt ∧
            ShadowHeap d hOpt' hOrig' := by
        intro xs
        induction xs with
        | nil =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt' _ _ _ hT _ _ hsh evA
          simp only [inferAbsTyList?, Option.some.injEq] at hT; subst hT
          simp only [rewriteByteListExprList, List.map_nil] at evA
          cases evA
          exact ⟨[], hOrig, .nil, Heap.Extends.refl _, Heap.Extends.refl _, .nil, .nil, hsh⟩
        | cons x xs ihL =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt'
            hszL hS hH hT hL hE hsh evA
          simp only [exprListSafeForByteListElim, Bool.and_eq_true] at hS
          simp only [exprListHintsFieldOnly, Bool.and_eq_true] at hH
          simp only [inferAbsTyList?] at hT
          cases ht1 : inferAbsTy? prog d env x with
          | none => rw [ht1] at hT; simp at hT
          | some t1 =>
            rw [ht1] at hT
            cases hts : inferAbsTyList? prog d env xs with
            | none => rw [hts] at hT; simp at hT
            | some ts1 =>
              rw [hts] at hT; dsimp only at hT; simp only [Option.some.injEq] at hT; subst hT
              simp only [rewriteByteListExprList, List.map_cons] at evA
              cases evA with | cons evX evXs =>
              have hSzX : sizeOf x < sz := by simp at hszL; omega
              have hSzXs : sizeOf xs < sz := by simp at hszL; omega
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.1
              have hLMxs : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.2
              obtain ⟨vOrig1, hOrig1, evOrig1, extOpt1, extOrig1, hRel1, hTy1, hsh1⟩ :=
                ihSz (sizeOf x) hSzX x (Nat.le_refl _) stepped loadMap c env t1
                  localsOpt localsOrig hOpt hOrig _ _ hS.1 hH.1 ht1 hLMx hE hsh evX
              have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c x).2 :=
                (rewriteByteListExpr_plain d stepped loadMap c x (exprSafeForByteListElim_plain_se hS.1)).2
              obtain ⟨vsOrig1, hOrig2, evOrigRest, extOpt2, extOrig2, hRelRest, hTyRest, hsh2⟩ :=
                ihL hSzXs hS.2 hH.2 hts hLMxs ((hE.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evXs
              exact ⟨vOrig1 :: vsOrig1, hOrig2, .cons evOrig1 evOrigRest,
                extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                .cons (hRel1.mono extOpt2 extOrig2) hRelRest,
                .cons (hTy1.mono extOpt2) hTyRest, hsh2⟩
      intro e hsz stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt'
        hSafe hHints hTy hLM hEnv hsh ev
      cases e with
      | literal n =>
        simp only [inferAbsTy?, Option.some.injEq] at hTy; subst hTy
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.field (n : F), hOrig, .literal, Heap.Extends.refl _, Heap.Extends.refl _,
          .field _, .noD rfl (.field _), hsh⟩
      | var x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        have hLMNone : loadMap.lookup x = none := by
          cases hlk : loadMap.lookup x with
          | none => rfl
          | some _ =>
            have hv := hLM x (by simp [hlk])
            simp [varOnlyLoadedIn] at hv
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
        obtain ⟨vOrig, horig, hr, ht⟩ := hEnv.regular x tOut vOpt (by simpa using hSafe) hLMNone hTy hfind
        exact ⟨vOrig, hOrig, .var horig, Heap.Extends.refl _, Heap.Extends.refl _, hr, ht, hsh⟩
      | tuple xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | tuple evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          refine ⟨.tuple vsOrig, hOrig', .tuple evArgsO, extOpt, extOrig, .tuple hRelA, ?_, hsh'⟩
          split
          · next hall =>
            exact .noD rfl (.tuple (valHasAbsTy2_all_pf hall hTyA))
          · exact .tuple hTyA
      | array xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | array evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          refine ⟨.tuple vsOrig, hOrig', .array evArgsO, extOpt, extOrig, .tuple hRelA, ?_, hsh'⟩
          split
          · next hall =>
            exact .noD rfl (.tuple (valHasAbsTy2_all_pf hall hTyA))
          · exact .tuple hTyA
      | index x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | index evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX, hsh'⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .index evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_, hsh'⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                exact .noD rfl (hTyX.pf_inv.tuple_inv wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                exact hTyX.index_inv hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | project x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | project evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX, hsh'⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .project evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_, hsh'⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                exact .noD rfl (hTyX.pf_inv.tuple_inv wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                exact hTyX.index_inv hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | store x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          obtain ⟨uOpt, hOpt1, evX, rfl, rfl⟩ := evalExprN_store_inv ev
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨uOrig, hOrig1, evXO, extOpt1, extOrig1, hRelU, hTyU, hsh1⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig uOpt hOpt1 hSafe hHints htx hLM hEnv hsh evX
          have hno : coreTyNoByteStream uOrig.type :=
            hRelU.orig_noByteStream (qualified_ne_byteStreamEnum_se d.enumName)
          have htyEq : uOpt.type = rewriteCoreTy d uOrig.type := hRelU.type_eq
          have hNeBS : uOpt.type ≠ .enum Blake3Spec.byteStreamEnum := by
            rw [htyEq]; exact rewriteCoreTy_ne_byteStreamEnum' d hno
          have extOpt : Heap.Extends hOpt (hOpt1 ++ [uOpt]) := extOpt1.trans (Heap.Extends.snoc _ _)
          have extOrig : Heap.Extends hOrig (hOrig1 ++ [uOrig]) := extOrig1.trans (Heap.Extends.snoc _ _)
          refine ⟨.ptr uOrig.type hOrig1.length, hOrig1 ++ [uOrig], .store evXO, extOpt, extOrig,
            .ptr hno htyEq (by simp) (by simp) rfl rfl
              (hRelU.mono (Heap.Extends.snoc _ _) (Heap.Extends.snoc _ _)),
            .ptr hNeBS (by simp) rfl (hTyU.mono (Heap.Extends.snoc _ _)),
            hsh1.snoc_both (.ofStreamValRel hRelU)⟩
      | load x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | ptr tInner =>
            simp only [Option.some.injEq] at hTy; subst hTy
            by_cases hVarX : ∃ vName, x = .var vName
            · obtain ⟨vName, rfl⟩ := hVarX
              simp only [rewriteByteListExpr] at ev
              cases hlk : loadMap.lookup vName with
              | some rNm =>
                rw [hlk] at ev
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨hfindR, rfl⟩ := evalExprN_var_inv ev
                obtain ⟨henvV, rest, rVal, tailAddr, vTailOrig, hrOpt, hbs, hfindOrig, hgetOrig, hdl⟩ :=
                  hEnv.loadMap_ok vName rNm hlk
                simp only [inferAbsTy?] at htx
                rw [henvV] at htx; injection htx with hp; injection hp with htEq; subst htEq
                rw [hrOpt] at hfindR; injection hfindR with hp2; injection hp2 with _ hrEq; subst hrEq
                refine ⟨vTailOrig, hOrig, .load (.var hfindOrig)
                    (by simp [loadValue, hgetOrig, dataByteListRel_type_se hdl, bind, Except.bind, pure, Except.pure]),
                  Heap.Extends.refl _, Heap.Extends.refl _, .byteList hbs hdl, .byteList hbs, hsh⟩
              | none =>
                rw [hlk] at ev
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨vPtrOpt, evV, hload⟩ := evalExprN_load_inv ev
                obtain ⟨hfindOpt, rfl⟩ := evalExprN_var_inv evV
                simp only [exprSafeForByteListElim] at hSafe
                simp only [inferAbsTy?] at htx
                obtain ⟨vPtrOrig, hfindOrig, hRelP, hTyP⟩ :=
                  hEnv.regular vName (.ptr tInner) vPtrOpt (by simpa using hSafe) hlk htx hfindOpt
                cases vPtrOpt with
                | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
                | ptr tyOpt aOpt =>
                  obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv_of_ptr
                  simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
                  subst hload
                  cases hRelP with
                  | byteList hs _ =>
                    cases hs <;> exact absurd rfl hNeBS
                  | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                    rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                    exact ⟨_, hOrig, .load (.var hfindOrig)
                      (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                      Heap.Extends.refl _, Heap.Extends.refl _, hRelU, hTyU, hsh⟩
            · rw [rewriteByteListExpr_load_nonVar d stepped loadMap c (fun vName hv => hVarX ⟨vName, hv⟩)] at ev
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hLM v hv
                cases x with
                | var vName => exact absurd ⟨vName, rfl⟩ hVarX
                | _ => exact this
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
              obtain ⟨vPtrOpt, evX, hload⟩ := evalExprN_load_inv ev
              have hszX : sizeOf x < sz := by simp at hsz; omega
              obtain ⟨vPtrOrig, hOrig', evXO, extOpt, extOrig, hRelP, hTyP, hsh'⟩ :=
                ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env (.ptr tInner)
                  localsOpt localsOrig hOpt hOrig vPtrOpt hOpt' hSafe hHints htx hLMx hEnv hsh evX
              cases vPtrOpt with
              | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
              | ptr tyOpt aOpt =>
                obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv_of_ptr
                simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
                subst hload
                cases hRelP with
                | byteList hs _ =>
                  cases hs <;> exact absurd rfl hNeBS
                | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                  rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                  exact ⟨_, hOrig', .load evXO
                    (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                    extOpt, extOrig, hRelU, hTyU, hsh'⟩
          | pf | tuple _ | «enum» _ => simp at hTy
      | hint t k ch =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        simp only [inferAbsTy?] at hTy
        cases htk : inferAbsTy? prog d env k with
        | none => rw [htk] at hTy; simp at hTy
        | some tk =>
          rw [htk] at hTy
          simp only [hSafe.1, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq] at hTy
          subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | hint evK htyped =>
          have hszK : sizeOf k < sz := by simp at hsz; omega
          obtain ⟨vKOrig, hOrig', evKO, extOpt, extOrig, _, _, hsh'⟩ :=
            ihSz (sizeOf k) hszK k (Nat.le_refl _) stepped loadMap c env tk
              localsOpt localsOrig hOpt hOrig _ _ hSafe.2 hHints.2 htk hLM hEnv hsh evK
          rw [ty_subst_nil_se] at htyped
          obtain ⟨htypedO, hSafeC, hAbsC⟩ := hBridge.hint_typed t _ hSafe.1 hHints.1 htyped
          have hExtNil : Heap.Extends ([] : Heap F) hOpt' := ⟨hOpt', rfl⟩
          refine ⟨_, hOrig', .hint evKO ?_, extOpt, extOrig,
            constantSafeForByteList_streamValRel_se hSafeC, hAbsC.mono hExtNil, hsh'⟩
          rwa [ty_subst_nil_se]
      | neg x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | pf =>
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hTy; subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | neg evX hneg =>
            have hszX : sizeOf x < sz := by simp at hsz; omega
            obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, _, hsh'⟩ :=
              ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
            cases hRelX with
            | field a =>
              simp only [evalNeg, Except.ok.injEq] at hneg; subst hneg
              exact ⟨.field (-a), hOrig', .neg evXO rfl, extOpt, extOrig, .field _,
                .noD rfl (.field _), hsh'⟩
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalNeg] at hneg
            | byteList hs _ => cases hs <;> simp [evalNeg] at hneg
          | tuple _ | ptr _ | «enum» _ => simp at hTy
      | binary op l r =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        simp only [inferAbsTy?] at hTy
        cases htl : inferAbsTy? prog d env l with
        | none => rw [htl] at hTy; simp at hTy
        | some tl =>
          cases htr : inferAbsTy? prog d env r with
          | none => rw [htl, htr] at hTy; simp at hTy
          | some tr =>
            rw [htl, htr] at hTy
            cases tl <;> cases tr <;> simp at hTy
            subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            obtain ⟨vLOpt, vROpt, hOpt1, evL, evR, hop⟩ := evalExprN_binary_inv ev
            have hszL : sizeOf l < sz := by simp at hsz; omega
            have hszR : sizeOf r < sz := by simp at hsz; omega
            have hLMl : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v l = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            have hLMr : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v r = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
            obtain ⟨vLOrig, hOrig1, evLO, extOpt1, extOrig1, hRelL, _, hsh1⟩ :=
              ihSz (sizeOf l) hszL l (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig vLOpt hOpt1 hSafe.1 hHints.1 htl hLMl hEnv hsh evL
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c l).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c l (exprSafeForByteListElim_plain_se hSafe.1)).2
            obtain ⟨vROrig, hOrig2, evRO, extOpt2, extOrig2, hRelR, _, hsh2⟩ :=
              ihSz (sizeOf r) hszR r (Nat.le_refl _) stepped loadMap _ env .pf
                localsOpt localsOrig hOpt1 hOrig1 vROpt hOpt' hSafe.2 hHints.2 htr hLMr
                ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evR
            cases hRelL with
            | field a =>
              cases hRelR with
              | field b =>
                have hvField : ∃ y : F, vOpt = .field y := by
                  cases op with
                  | add | sub | mul => simp [evalBinOp] at hop; exact ⟨_, hop.symm⟩
                  | div =>
                    simp only [evalBinOp] at hop
                    split at hop
                    · cases hop
                    · injection hop with h; exact ⟨_, h.symm⟩
                obtain ⟨y, rfl⟩ := hvField
                exact ⟨.field y, hOrig2, .binary evLO evRO hop,
                  extOpt1.trans extOpt2, extOrig1.trans extOrig2, .field y,
                  .noD rfl (.field _), hsh2⟩
              | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
              | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
            | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
      | builtin op xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | builtin evArgs happ =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          cases op with
          | ascribe tyA =>
            cases ts with
            | nil => simp at hTy
            | cons t1 ts1 =>
              cases ts1 with
              | cons _ _ => simp at hTy
              | nil =>
                simp only [Option.some.injEq] at hTy; subst hTy
                cases hTyA with | cons ht1 hnil =>
                cases hnil
                cases hRelA with | cons hr1 hnil2 =>
                cases hnil2
                simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
                exact ⟨_, hOrig', .builtin evArgsO rfl, extOpt, extOrig, hr1, ht1, hsh'⟩
          | debug msg =>
            simp only [Option.some.injEq] at hTy; subst hTy
            simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
            exact ⟨.tuple [], hOrig', .builtin evArgsO rfl, extOpt, extOrig, .tuple .nil,
              .noD rfl (.tuple fun _ h => nomatch h), hsh'⟩
          | assertEq msg =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩ <;> simp at hTy
            subst hTy
            cases hTyA with | cons _ tT1 =>
            cases tT1 with | cons _ tT2 =>
            cases tT2
            cases hRelA with | cons hr1 tR1 =>
            cases tR1 with | cons hr2 tR2 =>
            cases tR2
            simp only [Builtin.apply] at happ
            obtain ⟨hpf, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
            subst heq
            obtain ⟨rfl, hpfO⟩ := hr1.pointerFree_eq hpf
            obtain ⟨rfl, _⟩ := hr2.pointerFree_eq hpf
            exact ⟨.tuple [], hOrig',
              .builtin evArgsO (by simp [Builtin.apply, Aiur.evalAssertEq_ok, hpfO]),
              extOpt, extOrig, .tuple .nil, .noD rfl (.tuple fun _ h => nomatch h), hsh'⟩
          | ptrEq =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩
            · simp at hTy
            · simp at hTy
            · cases t1 <;> cases t2 <;> simp at hTy
              subst hTy
              cases hTyA with | cons ht1 tT1 =>
              cases tT1 with | cons ht2 tT2 =>
              cases tT2
              cases hRelA with | cons hr1 tR1 =>
              cases tR1 with | cons hr2 tR2 =>
              cases tR2
              simp only [Builtin.ptrEqEval] at happ
              cases hr1 with
              | field _ | tuple _ | construct _ _ _ => simp at happ
              | byteList hs _ =>
                cases hs <;> (
                  obtain ⟨hNeBS1, _⟩ := ht1.ptr_inv_of_ptr
                  exact absurd rfl hNeBS1)
              | ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1 =>
                cases hr2 with
                | field _ | tuple _ | construct _ _ _ => simp at happ
                | byteList hs _ =>
                  cases hs <;> (
                    obtain ⟨hNeBS2, _⟩ := ht2.ptr_inv_of_ptr
                    exact absurd rfl hNeBS2)
                | ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2 =>
                  obtain ⟨htyEq, _, _, eqB, rfl, heqImp⟩ := happ
                  subst htyEq
                  have htyOrigEq := rewriteCoreTy_inj d hno1 hno2 (hty1.symm.trans hty2)
                  subst htyOrigEq
                  have ha1Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR1).1
                  have ha2Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR2).1
                  refine ⟨.field (if eqB then 1 else 0), hOrig',
                    .builtin evArgsO ⟨rfl, ha1Lt, ha2Lt, eqB, rfl, fun heqT => ?_⟩,
                    extOpt, extOrig, .field _, .noD rfl (.field _), hsh'⟩
                  exact StreamValRel.heapValueEq
                    (.ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1)
                    (.ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2)
                    (heqImp heqT)
            · simp at hTy
      | construct nm targs ctor xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hta : (targs != some []) with
        | true => rw [hta] at hTy; simp at hTy
        | false =>
          rw [hta] at hTy; simp only [Bool.false_eq_true, ite_false] at hTy
          have htargsEq : targs = some [] := by simpa using hta
          subst htargsEq
          cases hts : inferAbsTyList? prog d env xs with
          | none => rw [hts] at hTy; simp at hTy
          | some ts =>
            rw [hts] at hTy; dsimp only at hTy
            by_cases hnmD : nm = d.enumName
            · subst hnmD
              simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
                Bool.or_eq_true, beq_iff_eq] at hSafe
              rcases hSafe with ⟨hNilOrCons, hXsSafe⟩
              rcases hNilOrCons with ⟨rfl, hEmpty⟩ | ⟨rfl, hLen2⟩
              · have hXsNil : xs = [] := List.isEmpty_iff.mp hEmpty
                subst hXsNil
                simp only [inferAbsTyList?, Option.some.injEq] at hts; subst hts
                simp only [hNilF, absTyOfLowerList, beq_self_eq_true, ↓reduceIte,
                  Option.some.injEq] at hTy; subst hTy
                rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
                simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self,
                  ↓reduceIte, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev ⊢
                have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
                rw [hqNil] at ev
                obtain ⟨_, _, hcal⟩ := evalExprN_call0_inv_se ev
                obtain ⟨extOpt, hBS⟩ := WitnessIO.ixvmIo_stream_nil_sound hBridge.ixvm hcal.toEvalFn
                refine ⟨.construct (qualified d.enumName) d.nilCtor [], hOrig, ?_,
                  extOpt, Heap.Extends.refl _, .byteList hBS .nil, .byteList hBS,
                  hsh.mono_opt extOpt⟩
                have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                  simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon_se hNoColD]
                rw [← hinst]
                exact .construct .nil
              · rcases xs with _ | ⟨eB, _ | ⟨eTail, _ | _⟩⟩ <;> simp at hLen2
                simp only [hConsF] at hTy
                have hAbsC : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                    [.pf, .ptr (.enum d.enumName)] := by
                  simp [absTyOfLowerList, absTyOfLower, hEnAnyD]
                rw [hAbsC] at hTy
                split at hTy
                · next htsEq =>
                  simp only [Option.some.injEq] at hTy; subst hTy
                  have htsEq' : ts = [.pf, .ptr (.enum d.enumName)] := beq_iff_eq.mp htsEq
                  subst htsEq'
                  simp only [inferAbsTyList?] at hts
                  cases htB : inferAbsTy? prog d env eB with
                  | none => rw [htB] at hts; simp at hts
                  | some tB =>
                    cases htT : inferAbsTy? prog d env eTail with
                    | none => rw [htB, htT] at hts; simp at hts
                    | some tT =>
                      rw [htB, htT] at hts
                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hts
                      rcases hts with ⟨rfl, rfl⟩
                      simp only [exprListSafeForByteListElim, Bool.and_true, Bool.and_eq_true] at hXsSafe
                      simp only [exprListHintsFieldOnly, Bool.and_true, Bool.and_eq_true] at hHints
                      have hLMb : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eB = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.1
                      have hLMt : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eTail = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.2
                      have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
                      have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                        simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon_se hNoColD]
                      by_cases hStTail : ∃ eT, eTail = .store eT
                      · obtain ⟨eT, rfl⟩ := hStTail
                        have hRWConsSt : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, .store eT])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eT).1] := by
                          rw [rewriteByteListExpr.eq_def]; dsimp only
                          simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWConsSt] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, vTOpt, hOpt1, hOpt2, _, evB, evT, hcal⟩ := evalExprN_call2_inv_se ev
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eT < sz := by simp at hsz; omega
                        simp only [exprSafeForByteListElim] at hXsSafe
                        simp only [exprHintsFieldOnly] at hHints
                        simp only [inferAbsTy?] at htT
                        cases htT0 : inferAbsTy? prog d env eT with
                        | none => rw [htT0] at htT; simp at htT
                        | some tT0 =>
                          rw [htT0] at htT; simp only [Option.some.injEq, ByteListAbsTy.ptr.injEq] at htT
                          subst htT
                          obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _, hsh1⟩ :=
                            ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                              localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 hHints.1 htB hLMb hEnv hsh evB
                          have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                            (rewriteByteListExpr_plain d stepped loadMap c eB
                              (exprSafeForByteListElim_plain_se hXsSafe.1)).2
                          obtain ⟨vTOrig, hOrig2, evTO, extOpt2, extOrig2, hRelT, hTyT, hsh2⟩ :=
                            ihSz (sizeOf eT) hszT eT (Nat.le_refl _) stepped loadMap _ env (.enum d.enumName)
                              localsOpt localsOrig hOpt1 hOrig1 vTOpt hOpt2 hXsSafe.2 hHints.2 htT0 hLMt
                              ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evT
                          obtain ⟨bs0, hBS0⟩ := hTyT.byteList_inv
                          have hPtrBS : ∃ addr, vTOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                            cases hBS0 <;> exact ⟨_, rfl⟩
                          obtain ⟨addr, rfl⟩ := hPtrBS
                          obtain ⟨bs, hBS, hDL⟩ := hRelT.byteStream_inv
                          obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                            WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                          have hVBOrig : vBOrig = .field (b.toNat : F) := by
                            cases hRelB with
                            | field _ => rfl
                            | byteList hs _ => cases hs
                          subst hVBOrig
                          have hDL' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                              (hOrig2 ++ [vTOrig]) (b :: bs)
                              (.construct (qualified d.enumName) d.consCtor
                                [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hOrig2.length]) :=
                            .cons (by simp) (hDL.mono (Heap.Extends.snoc _ _))
                          have hsh3 : ShadowHeap d hOpt' (hOrig2 ++ [vTOrig]) :=
                            (hsh2.snoc_orig_byteList hBS hDL).mono_opt extOpt3
                          refine ⟨_, hOrig2 ++ [vTOrig], ?_,
                            (extOpt1.trans extOpt2).trans extOpt3,
                            (extOrig1.trans extOrig2).trans (Heap.Extends.snoc _ _),
                            .byteList hBS' hDL', .byteList hBS', hsh3⟩
                          dsimp only [Option.map, List.map]
                          have hTyO : vTOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hDL
                          have hEv := EvalExprN.construct (name := qualifyName d.enumName) (typeArgs := some [])
                            (ctor := d.consCtor) (.cons evBO (.cons (.store evTO) .nil))
                          simpa only [hinst, hTyO, qualifyExprF] using hEv
                      · have hRWCons : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, eTail])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               .load (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eTail).1] := by
                          cases eTail with
                          | store eT => exact absurd ⟨eT, rfl⟩ hStTail
                          | _ =>
                            rw [rewriteByteListExpr.eq_def]; dsimp only
                            simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWCons] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, uTailOpt, hOpt1, hOpt2, _, evB, evLoadT, hcal⟩ :=
                          evalExprN_call2_inv_se ev
                        obtain ⟨vPtrOpt, evTail, hloadT⟩ := evalExprN_load_inv evLoadT
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eTail < sz := by simp at hsz; omega
                        obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _, hsh1⟩ :=
                          ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                            localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 hHints.1 htB hLMb hEnv hsh evB
                        have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                          (rewriteByteListExpr_plain d stepped loadMap c eB
                            (exprSafeForByteListElim_plain_se hXsSafe.1)).2
                        obtain ⟨vPtrOrig, hOrig2, evTO, extOpt2, extOrig2, hRelPtr, hTyPtr, hsh2⟩ :=
                          ihSz (sizeOf eTail) hszT eTail (Nat.le_refl _) stepped loadMap _ env (.ptr (.enum d.enumName))
                            localsOpt localsOrig hOpt1 hOrig1 vPtrOpt hOpt2 hXsSafe.2 hHints.2 htT hLMt
                            ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evTail
                        cases vPtrOpt with
                        | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hloadT
                        | ptr tyOpt aOpt =>
                          obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyPtr.ptr_inv_of_ptr
                          simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hloadT
                          subst hloadT
                          cases hRelPtr with
                          | byteList hs _ => cases hs <;> exact absurd rfl hNeBS
                          | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                            rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                            obtain ⟨bs0, hBS0⟩ := hTyU.byteList_inv
                            have hPtrBS : ∃ addr, uOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                              cases hBS0 <;> exact ⟨_, rfl⟩
                            obtain ⟨addr, rfl⟩ := hPtrBS
                            obtain ⟨bs, hBS, hDL⟩ := hRelU.byteStream_inv
                            obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                              WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                            have hVBOrig : vBOrig = .field (b.toNat : F) := by
                              cases hRelB with
                              | field _ => rfl
                              | byteList hs _ => cases hs
                            subst hVBOrig
                            have hTyOrigEq : _ = Aiur.Ty.enum (qualified d.enumName) :=
                              htyOrig.symm.trans (dataByteListRel_type_se hDL)
                            rw [hTyOrigEq] at evTO
                            have hDL' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                                hOrig2 (b :: bs)
                                (.construct (qualified d.enumName) d.consCtor
                                  [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) _]) :=
                              .cons hgetOrig hDL
                            refine ⟨_, hOrig2, ?_,
                              (extOpt1.trans extOpt2).trans extOpt3, extOrig1.trans extOrig2,
                              .byteList hBS' hDL', .byteList hBS', hsh2.mono_opt extOpt3⟩
                            dsimp only [Option.map, List.map]
                            have hEv := EvalExprN.construct (name := qualifyName d.enumName) (typeArgs := some [])
                              (ctor := d.consCtor) (.cons evBO (.cons evTO .nil))
                            simpa only [hinst, qualifyExprF] using hEv
                · cases hTy
            · simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_eq_true, ite_false,
                Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSafe
              obtain ⟨⟨⟨_, hneQ⟩, hNoDol⟩, hXsSafe⟩ := hSafe
              rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
              simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_and,
                Bool.false_eq_true, ite_false, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                List.map_map, Function.comp_def] at ev ⊢
              obtain ⟨vsOpt, evArgs, rfl⟩ := evalExprN_construct_inv ev
              have hszXs : sizeOf xs < sz := by simp at hsz; omega
              obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
                evalList hszXs hXsSafe hHints hts hLM hEnv hsh evArgs
              have hQNe := qualifyName_ne_of_safe_se hnmD hneQ hNoDol
              have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              dsimp only [Option.map, List.map]
              refine ⟨.construct (qualifyName nm) ctor vsOrig, hOrig', ?_, extOpt, extOrig,
                .construct hQNe.1 hQNe.2 hRelA, ?_, hsh'⟩
              · have hEv := EvalExprN.construct (name := qualifyName nm) (typeArgs := some [])
                  (ctor := ctor) evArgsO
                have hmap : List.map (qualifyExprF F) xs =
                    List.map (fun x => Aiur.Generic.Expr.map Nat.cast (qualifyExpr x)) xs := rfl
                simpa only [hinst, hmap] using hEv
              · cases hF : findEnumCtorFields prog.enums nm ctor with
                | some fields =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next htsEq =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    have htsEq' : ts = absTyOfLowerList prog.enums fields := beq_iff_eq.mp htsEq
                    subst htsEq'
                    unfold findEnumCtorFields at hF
                    cases hed : prog.enums.find? (·.name == nm) with
                    | none => rw [hed] at hF; simp at hF
                    | some ed =>
                      rw [hed] at hF; dsimp only at hF
                      cases hc : ed.constructors.find? (·.name == ctor) with
                      | none => rw [hc] at hF; simp at hF
                      | some ctorDecl =>
                        rw [hc] at hF; simp only [Option.some.injEq] at hF; subst hF
                        have hEdNm : ed.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hed)
                        have hNoColNm : hasDoubleColon nm.toList = false := by
                          rw [← hEdNm]; exact (hEnumsAll' ed (List.mem_of_find?_eq_some hed)).1
                        rw [qualifyName_eq_qualified_of_noColon_se hNoColNm]
                        exact .enum hnmD hed hc hTyA
                  · cases hTy
                | none =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next hcond =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    simp only [Bool.and_eq_true] at hcond
                    exact .noD rfl (.construct hQNe.1 hQNe.2 (valHasAbsTy2_all_pf hcond.2 hTyA))
                  · cases hTy
      | call nm targs xs =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true, beq_iff_eq] at hSafe
        obtain ⟨rfl, hXsSafe⟩ := hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        obtain ⟨hCallExt, hXsHints⟩ := hHints
        simp only [inferAbsTy?, bne_self_eq_false, Bool.false_eq_true, ite_false] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          obtain ⟨d', vsOpt, hOpt1, hlt, evArgs, hcal⟩ := evalExprN_call_inv ev
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig1, evArgsO, extOpt1, extOrig1, hRelA, hTyA, hsh1⟩ :=
            evalList hszXs hXsSafe hXsHints hts hLM hEnv hsh evArgs
          cases hfn : prog.functions.find? (·.name == nm) with
          | some fnDecl =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next htsEq =>
              simp only [Option.some.injEq] at hTy; subst hTy
              have htsEq' : ts = absTyOfLowerList prog.enums (fnDecl.params.map Prod.snd) := beq_iff_eq.mp htsEq
              subst htsEq'
              have hFnMem : fnDecl ∈ prog.functions := List.mem_of_find?_eq_some hfn
              have hFnNm : fnDecl.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hfn)
              subst hFnNm
              obtain ⟨hNoColF, _, hParamNd, hBodySafe, hBodyTy⟩ := hFnsAll' fnDecl hFnMem
              rw [qualifyName_eq_qualified_of_noColon_se hNoColF] at hcal ⊢
              have hinstQ : instanceName [] (qualified fnDecl.name) (some []) = qualified fnDecl.name := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              by_cases hBound : fnDecl.name ∈ boundNames
              · obtain ⟨vOrig, hOrig2, hEvalFnO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                  hBridge.bound_call fnDecl hFnMem hBound hRelA hTyA hsh1 hcal
                refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                  hRelRes, hTyRes, hsh2⟩
                exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
              · have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d fnDecl).body) = true := by
                  rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
                  exact (rewriteByteListExpr_plain d [] [] 0 fnDecl.body
                    (exprSafeForByteListElim_plain_se hBodySafe)).1
                obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt fnDecl hFnMem hBound) hPlainBody hcal
                have hEnvInit := streamEnvRel2_init_params hParamNd hRelA hTyA
                obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                  ihDepth d' hlt fnDecl.body [] [] 0
                    (fnDecl.params.map fun (pnm, pty) => (pnm, absTyOfLower prog.enums pty))
                    (absTyOfLower prog.enums fnDecl.result)
                    ((fnDecl.params.map Prod.fst).zip vsOpt)
                    ((fnDecl.params.map Prod.fst).zip vsOrig)
                    hOpt1 hOrig1 vOpt hOpt' hBodySafe
                    (hBridge.hintsFieldOnly fnDecl hFnMem hBound) hBodyTy
                    (fun _ hv => by simp [List.lookup] at hv) hEnvInit hsh1 evBody
                have hEvalFnO : EvalFnN worldOrig d' (qualified fnDecl.name) vsOrig hOrig1 vOrig hOrig2 :=
                  .intro (hBridge.progOrig fnDecl hFnMem hBound hRelA hTyA) evBodyO
                refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                  hRelRes, hTyRes, hsh2⟩
                exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
            · cases hTy
          | none =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next hcond =>
              simp only [Option.some.injEq] at hTy; subst hTy
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨hCol, hNotProg⟩, hAllPf⟩ := hcond
              rw [qualifyName_eq_self_of_colon_se hCol] at hcal ⊢
              have hNoDArgs : ∀ a ∈ vsOpt, ValNoStreamOrD d hOpt1 a := valHasAbsTy2_all_pf hAllPf hTyA
              have hHVRArgs : List.Forall₂ (HeapValRel hOpt1 hOrig1) vsOpt vsOrig := by
                clear hcal hBridge evArgs evArgsO hTyA hAllPf
                induction hRelA with
                | nil => exact .nil
                | cons hd _ ih =>
                  exact .cons (StreamValRel.toHeapValRel_of_noStreamOrD hd (hNoDArgs _ List.mem_cons_self))
                    (ih fun a ha => hNoDArgs a (List.mem_cons_of_mem _ ha))
              have hNmExt : nm ∈ extSet := by
                have hNpF : isProgQualified nm = false := by cases h : isProgQualified nm <;> simp_all
                simp only [hCol, hNpF, Bool.not_true, Bool.false_or] at hCallExt
                exact List.contains_iff_mem.mp hCallExt
              obtain ⟨vOrig, hOrig2, hEvalFnO, extOpt2, extOrig2, hNoDRes, hHVRRes, hsh2⟩ :=
                hBridge.ext_call (by simp [hfn]) hCol (by simpa using hNotProg) hNmExt
                  hNoDArgs hHVRArgs hsh1 hcal
              refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                HeapValRel.toStreamValRel_of_noStreamOrD hHVRRes hNoDRes, .noD rfl hNoDRes, hsh2⟩
              have hinstN : instanceName [] nm (some []) = nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstN])
            · cases hTy
      | letValue pat val body =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hPatSafe, hValSafe⟩, hBodySafe⟩ := hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        simp only [inferAbsTy?] at hTy
        cases htVal : inferAbsTy? prog d env val with
        | none => rw [htVal] at hTy; simp at hTy
        | some tVal =>
          rw [htVal] at hTy; dsimp only at hTy
          cases hBind : bindPatAbsTy? prog.enums pat tVal env with
          | none => rw [hBind] at hTy; simp at hTy
          | some env1 =>
            rw [hBind] at hTy; dsimp only at hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | letValue evVal hMatch evBody =>
            rename_i vValOpt hOpt1 bindsOpt
            have hszVal : sizeOf val < sz := by simp at hsz; omega
            have hszBody : sizeOf body < sz := by simp at hsz; omega
            have hLMval : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v val = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            obtain ⟨vValOrig, hOrig1, evValO, extOpt1, extOrig1, hRelVal, hTyVal, hsh1⟩ :=
              ihSz (sizeOf val) hszVal val (Nat.le_refl _) stepped loadMap c env tVal
                localsOpt localsOrig hOpt hOrig vValOpt hOpt1 hValSafe hHints.1 htVal hLMval hEnv hsh evVal
            obtain ⟨bindsOrig, hMatchO, hRelBinds, hZbsBinds, hNamesBinds⟩ :=
              (StreamValRel.matchPattern_sim hPatSafe hRelVal).1 bindsOpt hMatch
            obtain ⟨bindsAbs, rfl, hTyBinds⟩ :=
              ValHasAbsTy2.matchPattern_bind hBridge.enumClosed hPatSafe hTyVal hBind hMatch
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c val).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c val
                (exprSafeForByteListElim_plain_se hValSafe)).2
            have hEnv1 := ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe).extend_pat
              hRelBinds hTyBinds hZbsBinds hNamesBinds
            have hLMbody : ∀ v, ((dropBoundLoadMap pat.bindingNames loadMap).lookup v).isSome →
                varOnlyLoadedIn v body = true := by
              intro v hv
              rw [lookup_dropBoundLoadMap_se] at hv
              cases hct : pat.bindingNames.contains v with
              | true => rw [hct] at hv; simp at hv
              | false =>
                simp only [hct, Bool.not_false, ↓reduceIte] at hv
                have hlv := hLM v hv
                simp only [varOnlyLoadedIn, hct, Bool.false_or, Bool.and_eq_true] at hlv
                exact hlv.2
            obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
              ihSz (sizeOf body) hszBody body (Nat.le_refl _)
                (dropBoundStepped pat.bindingNames stepped)
                (dropBoundLoadMap pat.bindingNames loadMap)
                _ (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBodySafe hHints.2 hTy hLMbody hEnv1 hsh1 evBody
            exact ⟨vOrig, hOrig2, .letValue evValO hMatchO evBodyO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes, hsh2⟩
      | matchValue scrut arms =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hScrutSafe, hArmsCond⟩, hArmsSafe⟩ := hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        obtain ⟨hScrutHints, hArmsHints⟩ := hHints
        simp only [inferAbsTy?] at hTy
        cases htScrut : inferAbsTy? prog d env scrut with
        | none => rw [htScrut] at hTy; simp at hTy
        | some tScrut =>
          rw [htScrut] at hTy; dsimp only at hTy
          have hszScrut : sizeOf scrut < sz := by simp at hsz; omega
          have hLMscrut : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v scrut = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
          have hLMarms : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v arms = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
          by_cases hBLArms : armsMatchByteList d arms = true
          · simp only [hBLArms, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hArmsCond
            obtain ⟨hValidArms, hHasArm⟩ := hArmsCond
            have htScrutEq : tScrut = .enum d.enumName :=
              armsMatchByteList_scrutTy_se hEnSomeD hBLArms hValidArms hTy
            subst htScrutEq
            have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
            cases hNil : firstNilArm d arms with
            | some eNil =>
              cases hCons : firstConsArm d arms with
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_some_some d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.matchE, vE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evMatch⟩ := evalExprN_let_tuple3_inv_se ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_se evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS, hsh1a⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain_se hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evMatch
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                cases bs with
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty_se hNilF hArmsSafe hValidArms hTy hNil
                  have hNilHints := exprHintsFieldOnly_firstNilArm hArmsHints hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm_se (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilHints hNilTy hLMnil hEnvNil hsh1a evArmM
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes, hsh2⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm_se hNoColD hNeCtor hValidArms hNil) evNilO
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, zero_ne_one, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                    firstConsArm_safe_ty_se hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                  have hConsHints := exprHintsFieldOnly_firstConsArm hArmsHints hCons
                  obtain ⟨hNilSafe, _⟩ := firstNilArm_safe_ty_se hNilF hArmsSafe hValidArms hTy hNil
                  have hc3Le : c1 + 1 ≤ (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap (c1 + 1) eNil
                      (exprSafeForByteListElim_plain_se hNilSafe)).2
                  have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                      some (zbsByteVar c1, .field (b.toNat : F)) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar_se c1 c1)]
                  have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                      some (zbsRestVar c1, vR) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar_se c1 c1),
                      beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar_se c1 c1)]
                  have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se c1)
                    hBFind hRFind evArmM
                  have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                  let stepped0 : List (String × String × String) := (match scrut with
                    | .var sVar => if (loadMap.lookup sVar).isNone then
                        (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                    | _ => stepped)
                  let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                  let loadMap1 : List (String × String) := (match p1 with
                    | .bind q1 =>
                      if useLM
                      then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                    | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                  have hEnvStepped : StreamEnvRel2 d prog.enums closed (c1 + 1)
                      stepped0 loadMap env hOpt1a hOrig1a
                      ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                    dsimp only [stepped0]
                    cases scrut with
                    | var sVar =>
                      dsimp only
                      split
                      · simp only [exprSafeForByteListElim] at hScrutSafe
                        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                        obtain ⟨hfindOrigS, _⟩ := evalExprN_var_inv evScrutO
                        exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                          hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                      · exact hEnvBase
                    | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                    | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                    | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                    | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                      exact hEnvBase
                  have hEnvCons := (hEnvStepped.weaken_c hc3Le).extend_cons
                    (k := c1) (b := b) (useLM := useLM)
                    (Nat.lt_of_lt_of_le (Nat.lt_succ_self c1) hc3Le) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                  have hEnvCons' : StreamEnvRel2 d prog.enums closed
                      (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2
                      (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                      loadMap1
                      (consAbsEnvPrefix_se d p0 p1 ++ env)
                      (consOptHeap_se p1 useLM hOpt1a vR) hOrig1a
                      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                        localsOrig) := by
                    cases p1 with
                    | wildcard => exact hEnvCons
                    | bind q1 => exact hEnvCons
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hszCons : sizeOf eCons < sz := by
                    have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                  have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                      varOnlyLoadedIn v eCons = true := by
                    intro v hv
                    have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                        varOnlyLoadedIn v eCons = true := by
                      intro hv0
                      rw [lookup_dropBoundLoadMap_se] at hv0
                      cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                      | true => rw [hct] at hv0; simp at hv0
                      | false =>
                        simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                        rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                        · rw [hmem] at hct; cases hct
                        · exact hok
                    cases p1 with
                    | wildcard => exact hOldLM hv
                    | bind q1 =>
                      dsimp only [loadMap1, useLM] at hv
                      cases hvol : varOnlyLoadedIn q1 eCons with
                      | false =>
                        simp only [hvol] at hv
                        simp only [Bool.false_eq_true, ↓reduceIte] at hv
                        exact hOldLM hv
                      | true =>
                        simp only [hvol] at hv
                        simp only [↓reduceIte, List.lookup] at hv
                        cases hvq : (v == q1) with
                        | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                        | false => rw [hvq] at hv; exact hOldLM hv
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap_se p1 u hOpt1a vR) := by
                    intro u; cases p1 <;> cases u <;>
                      first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                  have evBody' : EvalExprN worldOpt depth []
                      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (qualifyExprF F (rewriteByteListExpr d
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 eCons).1)
                      (consOptHeap_se p1 useLM hOpt1a vR)
                      vOpt hOpt' := by
                    cases p1 with
                    | wildcard => cases scrut <;> exact evBody
                    | bind q1 => cases scrut <;> exact evBody
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                    ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                      hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh1a.mono_opt (hExtStep useLM)) evBody'
                  refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                    extOrig1a.trans extOrig2, hRelRes, hTyRes, hsh2⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO
              | none =>
                rw [rewriteByteListExpr_matchValue_some_none d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_se ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_se evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS, hsh1a⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain_se hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evSeq
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                obtain ⟨_, hOpt1b, evAssert, evNilBody⟩ := evalExprN_let_wildcard_inv evSeq
                obtain ⟨vEq, hOpt1c, evHVar, evZero, _⟩ := evalExprN_assertEq_inv_se evAssert
                obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                rw [hEqH] at evZero
                simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                  true_and] at hfindH; subst hfindH
                obtain ⟨hEq0, hEqZ⟩ := evalExprN_literal_inv evZero
                rw [hEqZ] at evNilBody
                cases bs with
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, _⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  exact absurd (Value.field.inj hEq0) one_ne_zero
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty_se hNilF hArmsSafe hValidArms hTy hNil
                  have hNilHints := exprHintsFieldOnly_firstNilArm hArmsHints hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm_se (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilHints hNilTy hLMnil hEnvNil hsh1a evNilBody
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes, hsh2⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm_se hNoColD hNeCtor hValidArms hNil) evNilO
            | none =>
              cases hCons : firstConsArm d arms with
              | none =>
                simp [hNil, hCons] at hHasArm
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_none_some d stepped loadMap c hBLArms hNil hCons] at ev
                obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                  firstConsArm_safe_ty_se hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                have hConsHints := exprHintsFieldOnly_firstConsArm hArmsHints hCons
                have hszCons : sizeOf eCons < sz := by
                  have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                cases hHit : lookupSteppedScrut stepped scrut with
                | some pair =>
                  rcases pair with ⟨bNm, rNm⟩
                  rw [hHit] at ev
                  cases scrut with
                  | var sVar =>
                    simp only [lookupSteppedScrut] at hHit
                    obtain ⟨_, k, hk, rfl, rfl⟩ := hEnv.stepped_fresh sVar bNm rNm (lookup_mem_se hHit)
                    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hBFind, hRFind, hBSRest,
                      hfindOrigS, hgetTail, hDLRest⟩ := hEnv.stepped_ok sVar _ _ hHit
                    have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se k)
                      hBFind hRFind ev
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar k) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvCons := hEnv.extend_cons (k := k) (b := b) (useLM := useLM)
                      hk hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel2 d prog.enums closed c
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                        loadMap1
                        (consAbsEnvPrefix_se d p0 p1 ++ env)
                        (consOptHeap_se p1 useLM hOpt rVal) hOrig
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap_se] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt (consOptHeap_se p1 u hOpt rVal) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                          loadMap1 c eCons).1)
                        (consOptHeap_se p1 useLM hOpt rVal)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => exact evBody
                      | bind q1 => exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ c _ tOut _ _ _ hOrig vOpt hOpt'
                        hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh.mono_opt (hExtStep useLM)) evBody'
                    refine ⟨vOrig, hOrig2, ?_, (hExtStep useLM).trans extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue (.var hfindOrigS)
                      (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO
                  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                    simp [lookupSteppedScrut] at hHit
                | none =>
                  rw [hHit] at ev
                  dsimp only at ev
                  simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_one] at ev
                  obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_se ev
                  obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_se evStep
                  obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS, hsh1a⟩ :=
                    ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                      localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
                  have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap c scrut
                      (exprSafeForByteListElim_plain_se hScrutSafe)).2
                  obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                  have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                    cases hBS0 <;> exact ⟨_, rfl⟩
                  obtain ⟨addr, rfl⟩ := hPtrS
                  obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                  obtain ⟨hEqStep, hStepRes⟩ :=
                    WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                  rw [hEqStep] at evSeq
                  set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                  obtain ⟨_, hOpt1b, evAssert, evConsWrap⟩ := evalExprN_let_wildcard_inv evSeq
                  obtain ⟨vEq, hOpt1c, evHVar, evOne, _⟩ := evalExprN_assertEq_inv_se evAssert
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evOne
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  obtain ⟨hEq1, hEqZ⟩ := evalExprN_literal_inv evOne
                  rw [hEqZ] at evConsWrap
                  cases bs with
                  | nil =>
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                    rcases hStepRes with ⟨rfl, rfl, rfl⟩
                    exact absurd (Value.field.inj hEq1) zero_ne_one
                  | cons b rest =>
                    obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                    rcases hTupEq with ⟨rfl, rfl, rfl⟩
                    cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                    have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                        some (zbsByteVar c1, .field (b.toNat : F)) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar_se c1 c1)]
                    have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                        some (zbsRestVar c1, vR) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar_se c1 c1),
                        beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar_se c1 c1)]
                    have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se c1)
                      hBFind hRFind evConsWrap
                    have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                      (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                    let stepped0 : List (String × String × String) := (match scrut with
                      | .var sVar => if (loadMap.lookup sVar).isNone then
                          (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                      | _ => stepped)
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvStepped : StreamEnvRel2 d prog.enums closed (c1 + 1)
                        stepped0 loadMap env hOpt1a hOrig1a
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                      dsimp only [stepped0]
                      cases scrut with
                      | var sVar =>
                        dsimp only
                        split
                        · simp only [exprSafeForByteListElim] at hScrutSafe
                          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                          obtain ⟨hfindOrigS, _⟩ := evalExprN_var_inv evScrutO
                          exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                            hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                        · exact hEnvBase
                      | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                      | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                      | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                      | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                        exact hEnvBase
                    have hEnvCons := hEnvStepped.extend_cons
                      (k := c1) (b := b) (useLM := useLM)
                      (Nat.lt_succ_self c1) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel2 d prog.enums closed (c1 + 1)
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (consAbsEnvPrefix_se d p0 p1 ++ env)
                        (consOptHeap_se p1 useLM hOpt1a vR) hOrig1a
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap_se] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap_se p1 u hOpt1a vR) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                          loadMap1 (c1 + 1) eCons).1)
                        (consOptHeap_se p1 useLM hOpt1a vR)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => cases scrut <;> exact evBody
                      | bind q1 => cases scrut <;> exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                        hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh1a.mono_opt (hExtStep useLM)) evBody'
                    refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                      extOrig1a.trans extOrig2, hRelRes, hTyRes, hsh2⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue evScrutO
                      (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO
          · have hBLFalse : armsMatchByteList d arms = false := by
              cases h : armsMatchByteList d arms <;> simp_all
            simp only [hBLFalse, Bool.false_eq_true, ↓reduceIte] at hArmsCond
            rw [rewriteByteListExpr_matchValue_false d stepped loadMap c hBLFalse] at ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
              Function.comp_def] at ev ⊢
            cases ev with | matchValue evScrut hSel evBranch =>
            rename_i vSOpt hOpt1 bindsOpt armBodyOpt
            obtain ⟨vSOrig, hOrig1, evScrutO, extOpt1, extOrig1, hRelS, hTyS, hsh1⟩ :=
              ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env tScrut
                localsOpt localsOrig hOpt hOrig vSOpt hOpt1 hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
            have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c scrut
                (exprSafeForByteListElim_plain_se hScrutSafe)).2
            have hSelSim : ∀ {as : List (Pat × Expr)} {c0 : Nat},
                sizeOf as < sz →
                as.all (fun a => patSafeForByteListElim d a.1) = true →
                armsSafeForByteListElim d as = true →
                armsHintsFieldOnly extSet as = true →
                inferArmsAbsTy? prog d env tScrut as = some tOut →
                (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v as = true) →
                SourceSemantics.selectArm worldOpt [] hOpt1 vSOpt
                  ((rewriteByteListArms d stepped loadMap c0 as).1.map fun a =>
                    (qualifyPatF F a.1, qualifyExprF F a.2)) =
                  .ok (some (bindsOpt, armBodyOpt)) →
                ∃ (p : Pat) (b : Expr) (cArm : Nat) (bindsOrig : Environment F Nat)
                  (bindsAbs : List (String × ByteListAbsTy)),
                  c0 ≤ cArm ∧ sizeOf b < sz ∧
                  armBodyOpt = qualifyExprF F (rewriteByteListExpr d
                    (dropBoundStepped p.bindingNames stepped)
                    (dropBoundLoadMap p.bindingNames loadMap) cArm b).1 ∧
                  exprSafeForByteListElim d b = true ∧
                  exprHintsFieldOnly extSet b = true ∧
                  inferAbsTy? prog d (bindsAbs ++ env) b = some tOut ∧
                  (∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                    varOnlyLoadedIn v b = true) ∧
                  SourceSemantics.selectArm worldOrig [] hOrig1 vSOrig
                    (as.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
                    .ok (some (bindsOrig, qualifyExprF F b)) ∧
                  List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt1 hOrig1 a.2 b.2)
                    bindsOpt bindsOrig ∧
                  List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d prog.enums closed hOpt1 a.2 b.2)
                    bindsOpt bindsAbs ∧
                  (∀ b ∈ bindsOpt, !isZbsName b.1 = true) ∧
                  bindsOpt.map Prod.fst = p.bindingNames := by
              intro as
              induction as with
              | nil =>
                intro c0 _ _ _ _ _ _ hs
                simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
              | cons arm rest ihA =>
                rcases arm with ⟨p, b⟩
                intro c0 hszA hPAll hASafe hAHints hATy hALM hs
                simp only [List.all_cons, Bool.and_eq_true] at hPAll
                simp only [armsSafeForByteListElim, Bool.and_eq_true] at hASafe
                simp only [armsHintsFieldOnly, Bool.and_eq_true] at hAHints
                unfold inferArmsAbsTy? at hATy
                cases hbind : bindPatAbsTy? prog.enums p tScrut env with
                | none => rw [hbind] at hATy; simp at hATy
                | some env' =>
                  rw [hbind] at hATy; dsimp only at hATy
                  cases htb : inferAbsTy? prog d env' b with
                  | none => rw [htb] at hATy; simp at hATy
                  | some t1 =>
                    rw [htb] at hATy; dsimp only at hATy
                    have hArmRes : t1 = tOut ∧
                        (rest ≠ [] → inferArmsAbsTy? prog d env tScrut rest = some tOut) := by
                      cases rest with
                      | nil => simp only [Option.some.injEq] at hATy; exact ⟨hATy, fun h => absurd rfl h⟩
                      | cons a1 as1 =>
                        cases ht2 : inferArmsAbsTy? prog d env tScrut (a1 :: as1) with
                        | none => rw [ht2] at hATy; simp at hATy
                        | some t2 =>
                          rw [ht2] at hATy; dsimp only at hATy
                          split at hATy
                          · next heq =>
                            simp only [Option.some.injEq] at hATy
                            have heq' : t1 = t2 := beq_iff_eq.mp heq
                            exact ⟨hATy, fun _ => by rw [← heq', hATy]⟩
                          · cases hATy
                    simp only [rewriteByteListArms, List.map_cons, SourceSemantics.selectArm,
                      bind, Except.bind, pure, Except.pure] at hs ⊢
                    cases hmOpt : worldOpt.matchPattern [] hOpt1 (qualifyPatF F p) vSOpt with
                    | error _ => rw [hmOpt] at hs; cases hs
                    | ok optB =>
                      rw [hmOpt] at hs
                      cases optB with
                      | some bOpt =>
                        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        obtain ⟨bOrig, hmOrig, hRelB, hZbsB, hNmsB⟩ :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).1 bOpt hmOpt
                        obtain ⟨bAbs, rfl, hTyB⟩ :=
                          ValHasAbsTy2.matchPattern_bind hBridge.enumClosed hPAll.1 hTyS hbind hmOpt
                        rw [hmOrig]
                        have hszB : sizeOf b < sz := by simp at hszA; omega
                        have hLMB : ∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                            varOnlyLoadedIn v b = true := by
                          intro v hv
                          rw [lookup_dropBoundLoadMap_se] at hv
                          cases hct : p.bindingNames.contains v with
                          | true => rw [hct] at hv; simp at hv
                          | false =>
                            simp only [hct, Bool.not_false, ↓reduceIte] at hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, hct, Bool.false_or, Bool.and_eq_true] at ha
                            exact ha.1
                        exact ⟨p, b, c0, bOrig, bAbs, Nat.le_refl _, hszB, rfl, hASafe.1, hAHints.1,
                          by rw [htb, hArmRes.1], hLMB, rfl, hRelB, hTyB, hZbsB, hNmsB⟩
                      | none =>
                        simp only at hs
                        have hmOrig : worldOrig.matchPattern [] hOrig1 (qualifyPatF F p) vSOrig = Except.ok none :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).2 hmOpt
                        rw [hmOrig]; simp only
                        cases rest with
                        | nil =>
                          simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
                        | cons a1 as1 =>
                          have hszRest : sizeOf (a1 :: as1) < sz := by simp at hszA ⊢; omega
                          have hcBLe : c0 ≤ (rewriteByteListExpr d
                              (dropBoundStepped p.bindingNames stepped)
                              (dropBoundLoadMap p.bindingNames loadMap) c0 b).2 :=
                            (rewriteByteListExpr_plain d _ _ c0 b
                              (exprSafeForByteListElim_plain_se hASafe.1)).2
                          have hLMR : ∀ v, (loadMap.lookup v).isSome →
                              varOnlyLoadedInArms v (a1 :: as1) = true := by
                            intro v hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, Bool.and_eq_true] at ha
                            simpa only [varOnlyLoadedInArms, Bool.and_eq_true] using ha.2
                          obtain ⟨p', b', cArm, bOrig, bAbs, hcArmLe, hszB', hBodyEq, hBSafe',
                            hBHints', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
                            ihA hszRest hPAll.2 hASafe.2 hAHints.2 (hArmRes.2 (by simp)) hLMR hs
                          exact ⟨p', b', cArm, bOrig, bAbs, Nat.le_trans hcBLe hcArmLe, hszB',
                            hBodyEq, hBSafe', hBHints', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩
            have hszArms : sizeOf arms < sz := by simp at hsz; omega
            obtain ⟨p, b, cArm, bindsOrig, bindsAbs, hcArmLe, hszB, rfl, hBSafe, hBHints, hBTy, hLMB,
              hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
              hSelSim hszArms hArmsCond hArmsSafe hArmsHints hTy hLMarms hSel
            have hEnvArm := ((hEnv.mono extOpt1 extOrig1).weaken_c (Nat.le_trans hc1Le hcArmLe)).extend_pat
              hRelB hTyB hZbsB hNmsB
            obtain ⟨vOrig, hOrig2, evBranchO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
              ihSz (sizeOf b) hszB b (Nat.le_refl _)
                (dropBoundStepped p.bindingNames stepped)
                (dropBoundLoadMap p.bindingNames loadMap)
                cArm (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBSafe hBHints hBTy hLMB hEnvArm hsh1 evBranch
            exact ⟨vOrig, hOrig2, .matchValue evScrutO hSelO evBranchO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes, hsh2⟩
      | global _ _ | control _ _ | constructAs _ _ _ _ | record _ _
      | member _ _ | update _ _ | «repeat» _ _ | slice _ _ _ =>
        simp [exprSafeForByteListElim] at hSafe

/-- **Certified whole-program depth-preserving backward soundness of Stage A
(`rewriteByteListProgram_backward_N`, exact `dOrig = dOpt`, `+0` depth slack):**
any `EvalFnN worldOpt depth` derivation of any function `f ∈ prog.functions` on
`StreamValRel`-related, `ValHasAbsTy2`-typed arguments with `ShadowHeap` simulates back to an
`EvalFnN worldOrig depth` derivation of `f` in `worldOrig` at the **same depth `depth`**,
preserving `StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`. -/
theorem rewriteByteListProgram_backward_N {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
    {f : Fn} (hf : f ∈ prog.functions)
    {depth : Nat} {argsOpt argsOrig : List (SourceValue F)} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt)
      (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalFnN worldOpt depth (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN worldOrig depth (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' (absTyOfLower prog.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  by_cases hBound : f.name ∈ boundNames
  · exact hBridge.bound_call f hf hBound hRelArgs hTyArgs hsh ev
  · have hElig := hBridge.elig
    simp only [canElimByteList, Bool.and_eq_true] at hElig
    have hfAll := List.all_eq_true.mp hElig.2 f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfAll
    have hParamNd : (f.params.map Prod.fst).Nodup := namesNodup_iff_nodup_se.mp hfAll.1.1.1.1.2
    have hBodySafe : exprSafeForByteListElim d f.body = true := hfAll.1.2
    have hBodyTy : inferAbsTy? prog d
        (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
        some (absTyOfLower prog.enums f.result) := hfAll.2
    have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d f).body) = true := by
      rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
      exact (rewriteByteListExpr_plain d [] [] 0 f.body
        (exprSafeForByteListElim_plain_se hBodySafe)).1
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt f hf hBound) hPlainBody ev
    have hEnvInit := streamEnvRel2_init_params hParamNd hRelArgs hTyArgs
    obtain ⟨rOrig, hOrig', evBodyO, extOpt, extOrig, hRelRes, hTyRes, hsh'⟩ :=
      evalExprN_rewriteByteList_backward_N hBridge depth f.body [] [] 0
        (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty))
        (absTyOfLower prog.enums f.result)
        ((f.params.map Prod.fst).zip argsOpt)
        ((f.params.map Prod.fst).zip argsOrig)
        hOpt hOrig rOpt hOpt' hBodySafe (hBridge.hintsFieldOnly f hf hBound) hBodyTy
        (fun _ hv => by simp [List.lookup] at hv) hEnvInit hsh evBody
    exact ⟨rOrig, hOrig', .intro (hBridge.progOrig f hf hBound hRelArgs hTyArgs) evBodyO,
      extOpt, extOrig, hRelRes, hTyRes, hsh'⟩

end DepthPreservingBackward

/-! ## Section 6: Existential `ParamsStreamRel` → `ParamsRel` Lifting -/

section ParamsStreamLift

open IxCCAiur.IxVM.Wire (DigestWords)

variable {F : Type} [Field F] [DecidableEq F]

/-- Lowered type helper matching `BoxedValRel boxed`: `.ptr t` if `boxed`, else `t`. -/
def boxedLowerTy (boxed : Bool) (t : Lower.Ty) : Lower.Ty :=
  if boxed then .ptr t else t

def bytesLowerTy (desc : ParamsDesc) : Lower.Ty :=
  .named (dataName desc.bytes.dataId) []

def digestLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.digest.isPtr (.named (dataName desc.digest.dataId) [])

def bytesPairLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.bytesPair.isPtr (.named (dataName desc.bytesPair.dataId) [])

def bytesListLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.bytesList.isPtr (.named (dataName desc.bytesList.dataId) [])

def tagsPairLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.tagsPair.isPtr (.named (dataName desc.tagsPair.dataId) [])

def tagsListLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.tagsList.isPtr (.named (dataName desc.tagsList.dataId) [])

def paramsLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.params.isPtr (.named (dataName desc.params.dataId) [])

/-- Decidable check that `enums` declares `enumName` with constructor `ctorName` having exact
lowered field types `expectedFields`. -/
def checkEnumCtorFields (enums : List Aiur.Generic.EnumDecl) (enumName ctorName : String)
    (expectedFields : List Lower.Ty) : Bool :=
  match enums.find? (·.name == enumName) with
  | none => false
  | some ed =>
    match ed.constructors.find? (·.name == ctorName) with
    | none => false
    | some c => c.fields == expectedFields

/-- Decidable check that `enums` (from `lpOrig.program.enums`) matches all 7 `ParamsDesc` enum
declarations, with all 6 non-byteList enums distinct from `desc.byteListDesc.enumName`. -/
def checkParamsDescEnums (enums : List Aiur.Generic.EnumDecl) (desc : ParamsDesc) : Bool :=
  let bytesNm := dataName desc.bytes.dataId
  let digNm := dataName desc.digest.dataId
  let bpNm := dataName desc.bytesPair.dataId
  let blNm := dataName desc.bytesList.dataId
  let tpNm := dataName desc.tagsPair.dataId
  let tlNm := dataName desc.tagsList.dataId
  let pNm := dataName desc.params.dataId
  enums.any (·.name == bytesNm) &&
  (digNm != bytesNm) &&
  checkEnumCtorFields enums digNm desc.digest.mkCtor (List.replicate 8 .field) &&
  (bpNm != bytesNm) &&
  checkEnumCtorFields enums bpNm desc.bytesPair.mkCtor
    [boxedLowerTy desc.bytesPair.fstNeedsPtr (digestLowerTy desc),
     boxedLowerTy desc.bytesPair.sndNeedsPtr (bytesLowerTy desc)] &&
  (blNm != bytesNm) &&
  checkEnumCtorFields enums blNm desc.bytesList.nilCtor [] &&
  checkEnumCtorFields enums blNm desc.bytesList.consCtor
    [boxedLowerTy desc.bytesList.headNeedsPtr (bytesPairLowerTy desc),
     boxedLowerTy desc.bytesList.tailNeedsPtr (bytesListLowerTy desc)] &&
  (tpNm != bytesNm) &&
  checkEnumCtorFields enums tpNm desc.tagsPair.mkCtor
    [boxedLowerTy desc.tagsPair.fstNeedsPtr (digestLowerTy desc),
     boxedLowerTy desc.tagsPair.sndNeedsPtr .field] &&
  (tlNm != bytesNm) &&
  checkEnumCtorFields enums tlNm desc.tagsList.nilCtor [] &&
  checkEnumCtorFields enums tlNm desc.tagsList.consCtor
    [boxedLowerTy desc.tagsList.headNeedsPtr (tagsPairLowerTy desc),
     boxedLowerTy desc.tagsList.tailNeedsPtr (tagsListLowerTy desc)] &&
  (pNm != bytesNm) &&
  checkEnumCtorFields enums pNm desc.params.mkCtor
    [boxedLowerTy desc.params.claimNeedsPtr (bytesLowerTy desc),
     boxedLowerTy desc.params.constsNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.blobsNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.rolesNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.treesNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.hintsNeedsPtr (tagsListLowerTy desc),
     boxedLowerTy desc.params.adviceNeedsPtr (bytesListLowerTy desc)]

omit [Field F] [DecidableEq F] in
private theorem checkEnumCtorFields_sound {enums : List Aiur.Generic.EnumDecl}
    {enumName ctorName : String} {expectedFields : List Lower.Ty}
    (h : checkEnumCtorFields enums enumName ctorName expectedFields = true) :
    enums.any (·.name == enumName) = true ∧
    ∃ ed c, enums.find? (·.name == enumName) = some ed ∧
      ed.constructors.find? (·.name == ctorName) = some c ∧
      c.fields = expectedFields := by
  unfold checkEnumCtorFields at h
  cases hed : enums.find? (·.name == enumName) with
  | none => rw [hed] at h; cases h
  | some ed =>
    rw [hed] at h; dsimp only at h
    cases hc : ed.constructors.find? (·.name == ctorName) with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h; simp only [beq_iff_eq] at h
      refine ⟨List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hed,
        by simpa using List.find?_some hed⟩, ed, c, rfl, hc, h⟩

omit [Field F] [DecidableEq F] in
private theorem absTyOfLower_boxed_se {enums : List Aiur.Generic.EnumDecl}
    (boxed : Bool) (t : Lower.Ty) :
    absTyOfLower enums (boxedLowerTy boxed t) =
      if boxed then .ptr (absTyOfLower enums t) else absTyOfLower enums t := by
  cases boxed <;> rfl

omit [Field F] [DecidableEq F] in
private theorem absTyOfLower_named_of_any_se {enums : List Aiur.Generic.EnumDecl} {nm : String}
    (hany : enums.any (·.name == nm) = true) :
    absTyOfLower enums (.named nm []) = .enum nm := by
  simp [absTyOfLower, hany]

omit [Field F] [DecidableEq F] in
private theorem qualified_dataName_ne_of_ne_se {id1 id2 : Nat}
    (hne : dataName id1 ≠ dataName id2) :
    dataQName id1 ≠ qualified (dataName id2) := by
  intro h
  have h1 := congrArg (fun s => s.toList.drop 6) h
  simp [dataQName, qualified, moduleName, String.toList_append] at h1
  exact hne (String.ext h1)

omit [Field F] [DecidableEq F] in
private theorem qualified_dataName_ne_byteStream_se (id : Nat) :
    dataQName id ≠ Blake3Spec.byteStreamEnum := by
  intro h
  have h1 := congrArg (fun s => s.toList.head?) h
  have hL : (dataQName id).toList.head? = some 'P' := by
    simp [dataQName, qualified, moduleName, String.toList_append]
  have hR : Blake3Spec.byteStreamEnum.toList.head? = some '$' := by
    simp [Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol]
  rw [hL, hR] at h1
  cases h1

omit [DecidableEq F] in
/-- Lift any `ByteStreamRel hOpt bs vOpt` into a virtual `DataByteListRel` value on an
extended `hOrig1`, maintaining `ShadowHeap d hOpt hOrig1`. -/
theorem liftDataByteList_of_byteStreamRel {d : DataByteListDesc} {hOpt : Heap F} :
    ∀ {bs : List UInt8} {vOpt : SourceValue F} {hOrig0 : Heap F},
      ShadowHeap d hOpt hOrig0 →
      ByteStreamRel hOpt bs vOpt →
      ∃ hOrig1 vOrig,
        Heap.Extends hOrig0 hOrig1 ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig1 bs vOrig ∧
        ShadowHeap d hOpt hOrig1
  | [], _, hOrig0, hsh0, _ =>
    ⟨hOrig0, .construct (qualified d.enumName) d.nilCtor [], Heap.Extends.refl _, .nil, hsh0⟩
  | b :: rest, _, hOrig0, hsh0, hbs => by
    cases hbs with | @cons _ _ aOpt _ vTailOpt hAt hHead hTail =>
    obtain ⟨hOrig1, vTailOrig, ext01, hdlTail, hsh1⟩ :=
      liftDataByteList_of_byteStreamRel hsh0 hTail
    have hTailPtr : ∃ aTail, vTailOpt = .ptr (.enum Blake3Spec.byteStreamEnum) aTail := by
      cases hTail with
      | nil _ => exact ⟨_, rfl⟩
      | cons _ _ _ => exact ⟨_, rfl⟩
    obtain ⟨aTail, rfl⟩ := hTailPtr
    let hOrig2 := hOrig1 ++ [vTailOrig]
    have ext12 : Heap.Extends hOrig1 hOrig2 := Heap.Extends.snoc _ _
    exact ⟨hOrig2,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hOrig1.length],
      ext01.trans ext12,
      .cons (by simp [hOrig2]) (hdlTail.mono ext12),
      hsh1.snoc_orig_byteList hTail hdlTail⟩

omit [DecidableEq F] in
/-- Generic `BoxedValRel` lifting combinator handling all 15 boxed/unboxed fields across
`ParamsStreamRel` → `ParamsRel` uniformly while preserving `StreamValRel`, `ValHasAbsTy2`,
and `ShadowHeap`. -/
private theorem liftBoxedValRel_se {α : Type} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F}
    {boxed : Bool} {ROpt ROrig : Heap F → α → SourceValue F → Prop}
    {t : ByteListAbsTy} {a : α} {vOpt : SourceValue F} {hOrig0 : Heap F}
    (hneDB : qualified d.enumName ≠ Blake3Spec.byteStreamEnum)
    (hMono : ∀ {h1 h2 : Heap F} {x w}, Heap.Extends h1 h2 → ROrig h1 x w → ROrig h2 x w)
    (hLift : ∀ (hOrigA : Heap F) (wOpt : SourceValue F),
      ShadowHeap d hOpt hOrigA → ROpt hOpt a wOpt →
      ∃ hOrigB wOrig,
        Heap.Extends hOrigA hOrigB ∧
        ROrig hOrigB a wOrig ∧
        StreamValRel d hOpt hOrigB wOpt wOrig ∧
        ValHasAbsTy2 d enums closed hOpt t wOpt ∧
        ShadowHeap d hOpt hOrigB)
    (hsh0 : ShadowHeap d hOpt hOrig0)
    (hBox : BoxedValRel boxed ROpt hOpt a vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      BoxedValRel boxed ROrig hOrig1 a vOrig ∧
      StreamValRel d hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 d enums closed hOpt (if boxed then .ptr t else t) vOpt ∧
      ShadowHeap d hOpt hOrig1 := by
  cases boxed with
  | false =>
    simp only [BoxedValRel, Bool.false_eq_true, ↓reduceIte] at hBox ⊢
    exact hLift hOrig0 vOpt hsh0 hBox
  | true =>
    simp only [BoxedValRel, ↓reduceIte] at hBox ⊢
    obtain ⟨addrOpt, innerOpt, hAtOpt, rfl, hInOpt⟩ := hBox
    obtain ⟨hOrig1, innerOrig, ext01, hInOrig, hRelIn, hTyIn, hsh1⟩ :=
      hLift hOrig0 innerOpt hsh0 hInOpt
    let hOrig2 := hOrig1 ++ [innerOrig]
    have ext12 : Heap.Extends hOrig1 hOrig2 := Heap.Extends.snoc _ _
    have hnoB : coreTyNoByteStream innerOrig.type := hRelIn.orig_noByteStream hneDB
    have htyEq : innerOpt.type = rewriteCoreTy d innerOrig.type := hRelIn.type_eq
    have hRelIn2 : StreamValRel d hOpt hOrig2 innerOpt innerOrig :=
      hRelIn.mono (Heap.Extends.refl _) ext12
    have hRelPtr : StreamValRel d hOpt hOrig2
        (.ptr innerOpt.type addrOpt) (.ptr innerOrig.type hOrig1.length) :=
      .ptr hnoB htyEq hAtOpt (by simp [hOrig2]) rfl rfl hRelIn2
    have hTyPtr : ValHasAbsTy2 d enums closed hOpt (.ptr t) (.ptr innerOpt.type addrOpt) :=
      .ptr (htyEq ▸ rewriteCoreTy_ne_byteStreamEnum' d hnoB) hAtOpt rfl hTyIn
    have hsh2 : ShadowHeap d hOpt hOrig2 :=
      hsh1.snoc_orig_shadow hAtOpt (ShadowValRel.ofStreamValRel hRelIn)
    exact ⟨hOrig2, .ptr innerOrig.type hOrig1.length, ext01.trans ext12,
      ⟨hOrig1.length, innerOrig, by simp [hOrig2], rfl, hMono ext12 hInOrig⟩,
      hRelPtr, hTyPtr, hsh2⟩

omit [DecidableEq F] in
private theorem streamValRel_fieldList_se {d : DataByteListDesc} {hOpt hOrig : Heap F} :
    ∀ ns : List Nat,
      List.Forall₂ (StreamValRel d hOpt hOrig)
        (ns.map fun n => .field (n : F)) (ns.map fun n => .field (n : F))
  | [] => .nil
  | _ :: rest => .cons (.field _) (streamValRel_fieldList_se rest)

omit [DecidableEq F] in
private theorem liftDigestWordsRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt hOrig0 : Heap F} {dig : DigestWords} {vOpt : SourceValue F}
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hsh0 : ShadowHeap desc.byteListDesc hOpt hOrig0)
    (hDig : DigestWordsRel desc hOpt dig vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      DigestWordsRel desc hOrig1 dig vOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (digestLowerTy desc)) vOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig1 := by
  obtain ⟨hAny, ed, c, hed, hc, hcf⟩ := checkEnumCtorFields_sound hDigCtor
  rw [digestLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAny]
  refine liftBoxedValRel_se (qualified_dataName_ne_byteStream_se desc.bytes.dataId)
    (fun _ h => h) (fun hOrigA wOpt hshA hw => ?_) hsh0 hDig
  subst hw
  have hvsRel := streamValRel_fieldList_se (F := F) (d := desc.byteListDesc) (hOpt := hOpt)
    (hOrig := hOrigA) (digestToNats dig)
  have hvsTy : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
      (absTyOfLowerList enums c.fields)
      ((digestToNats dig).map fun n => .field (n : F)) := by
    rw [hcf]
    rcases dig with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
    simp only [digestToNats, List.replicate, absTyOfLowerList, absTyOfLower]
    exact .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) .nil
  exact ⟨hOrigA, _, Heap.Extends.refl _, rfl,
    .construct (qualified_dataName_ne_of_ne_se hneDig)
      (qualified_dataName_ne_byteStream_se desc.digest.dataId) hvsRel,
    .enum hneDig hed hc hvsTy, hshA⟩

omit [DecidableEq F] in
private theorem liftKeyedBytesPairRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt hOrig0 : Heap F}
    {kb : DigestWords × List UInt8} {vOpt : SourceValue F}
    (hBytesAny : enums.any (·.name == dataName desc.bytes.dataId) = true)
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneBP : dataName desc.bytesPair.dataId ≠ desc.byteListDesc.enumName)
    (hBPCtor : checkEnumCtorFields enums (dataName desc.bytesPair.dataId) desc.bytesPair.mkCtor
      [boxedLowerTy desc.bytesPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.bytesPair.sndNeedsPtr (bytesLowerTy desc)] = true)
    (hsh0 : ShadowHeap desc.byteListDesc hOpt hOrig0)
    (hBP : KeyedBytesPairStreamRel desc hOpt kb vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      KeyedBytesPairRel desc hOrig1 kb vOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (bytesPairLowerTy desc)) vOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig1 := by
  obtain ⟨hAnyBP, edBP, cBP, hedBP, hcBP, hcfBP⟩ := checkEnumCtorFields_sound hBPCtor
  rw [bytesPairLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyBP]
  have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
    qualified_dataName_ne_byteStream_se desc.bytes.dataId
  refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
    (fun ext ⟨wk, wbs, hw, hk, hbs⟩ => ⟨wk, wbs, hw,
      BoxedValRel.mono ext hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext hbs (fun e h' => DataByteListRel.mono e h')⟩)
    (fun hOrigA wOpt hshA ⟨wkOpt, wbsOpt, hwEq, hkOpt, hbsOpt⟩ => ?_) hsh0 hBP
  subst hwEq
  obtain ⟨hOrig1, wkOrig, extA1, hkOrig, hRelK, hTyK, hsh1⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := DigestWordsRel desc) (t := absTyOfLower enums (digestLowerTy desc)) hneDB
      (fun e h' => DigestWordsRel.mono e h')
      (fun h0 w0 hs0 hd0 => liftDigestWordsRel_se (closed := closed) hneDig hDigCtor hs0 hd0)
      hshA hkOpt
  obtain ⟨hOrig2, wbsOrig, ext12, hbsOrig, hRelBS, hTyBS, hsh2⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
      (t := .enum desc.byteListDesc.enumName) hneDB
      (fun e h' => DataByteListRel.mono e h')
      (fun h0 w0 hs0 hbs0 => by
        obtain ⟨h1, v1, ext01, hdl1, hs1⟩ := liftDataByteList_of_byteStreamRel hs0 hbs0
        exact ⟨h1, v1, ext01, hdl1, .byteList hbs0 hdl1, .byteList hbs0, hs1⟩)
      hsh1 hbsOpt
  have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
      (absTyOfLowerList enums cBP.fields) [wkOpt, wbsOpt] := by
    rw [hcfBP]
    simp only [absTyOfLowerList, absTyOfLower_boxed_se, bytesLowerTy,
      absTyOfLower_named_of_any_se hBytesAny]
    exact .cons hTyK (.cons hTyBS .nil)
  exact ⟨hOrig2,
    .construct (dataQName desc.bytesPair.dataId) desc.bytesPair.mkCtor [wkOrig, wbsOrig],
    extA1.trans ext12,
    ⟨wkOrig, wbsOrig, rfl,
      BoxedValRel.mono ext12 hkOrig (fun e h' => DigestWordsRel.mono e h'), hbsOrig⟩,
    .construct (qualified_dataName_ne_of_ne_se hneBP)
      (qualified_dataName_ne_byteStream_se desc.bytesPair.dataId)
      (.cons (hRelK.mono (Heap.Extends.refl _) ext12) (.cons hRelBS .nil)),
    .enum hneBP hedBP hcBP hTyFlds, hsh2⟩

omit [DecidableEq F] in
private theorem liftKeyedBytesListRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F}
    (hBytesAny : enums.any (·.name == dataName desc.bytes.dataId) = true)
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneBP : dataName desc.bytesPair.dataId ≠ desc.byteListDesc.enumName)
    (hBPCtor : checkEnumCtorFields enums (dataName desc.bytesPair.dataId) desc.bytesPair.mkCtor
      [boxedLowerTy desc.bytesPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.bytesPair.sndNeedsPtr (bytesLowerTy desc)] = true)
    (hneBL : dataName desc.bytesList.dataId ≠ desc.byteListDesc.enumName)
    (hBLNil : checkEnumCtorFields enums (dataName desc.bytesList.dataId) desc.bytesList.nilCtor [] = true)
    (hBLCons : checkEnumCtorFields enums (dataName desc.bytesList.dataId) desc.bytesList.consCtor
      [boxedLowerTy desc.bytesList.headNeedsPtr (bytesPairLowerTy desc),
       boxedLowerTy desc.bytesList.tailNeedsPtr (bytesListLowerTy desc)] = true) :
    ∀ {xs : List (DigestWords × List UInt8)} {vOpt : SourceValue F} {hOrig0 : Heap F},
      ShadowHeap desc.byteListDesc hOpt hOrig0 →
      KeyedBytesListStreamRel desc hOpt xs vOpt →
      ∃ hOrig1 vOrig,
        Heap.Extends hOrig0 hOrig1 ∧
        KeyedBytesListRel desc hOrig1 xs vOrig ∧
        StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
        ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (bytesListLowerTy desc)) vOpt ∧
        ShadowHeap desc.byteListDesc hOpt hOrig1
  | [], vOpt, hOrig0, hsh0, hNil => by
    obtain ⟨hAnyBL, edBL, cNil, hedBL, hcNil, hcfNil⟩ := checkEnumCtorFields_sound hBLNil
    rw [bytesListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyBL]
    refine liftBoxedValRel_se (qualified_dataName_ne_byteStream_se desc.bytes.dataId)
      (fun _ h => h) (fun hOrigA wOpt hshA hw => ?_) hsh0 hNil
    subst hw
    exact ⟨hOrigA, _, Heap.Extends.refl _, rfl,
      .construct (qualified_dataName_ne_of_ne_se hneBL)
        (qualified_dataName_ne_byteStream_se desc.bytesList.dataId) .nil,
      .enum hneBL hedBL hcNil (by rw [hcfNil]; exact .nil), hshA⟩
  | kb :: rest, vOpt, hOrig0, hsh0, hCons => by
    obtain ⟨hAnyBL, edBL, cCons, hedBL, hcCons, hcfCons⟩ := checkEnumCtorFields_sound hBLCons
    have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
      qualified_dataName_ne_byteStream_se desc.bytes.dataId
    rw [bytesListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyBL]
    refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
      (fun ext ⟨whd, wtl, hw, hhd, htl⟩ => ⟨whd, wtl, hw,
        BoxedValRel.mono ext hhd (fun e h' => KeyedBytesPairRel.mono e h'),
        BoxedValRel.mono ext htl (fun e h' => KeyedBytesListRel.mono e h')⟩)
      (fun hOrigA wOpt hshA ⟨whdOpt, wtlOpt, hwEq, hhdOpt, htlOpt⟩ => ?_) hsh0 hCons
    subst hwEq
    obtain ⟨hOrig1, whdOrig, extA1, hhdOrig, hRelHd, hTyHd, hsh1⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedBytesPairRel desc) (t := absTyOfLower enums (bytesPairLowerTy desc)) hneDB
        (fun e h' => KeyedBytesPairRel.mono e h')
        (fun h0 w0 hs0 hbp0 => liftKeyedBytesPairRel_se (closed := closed) hBytesAny hneDig hDigCtor hneBP hBPCtor hs0 hbp0)
        hshA hhdOpt
    obtain ⟨hOrig2, wtlOrig, ext12, htlOrig, hRelTl, hTyTl, hsh2⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
        (fun e h' => KeyedBytesListRel.mono e h')
        (fun h0 w0 hs0 hbl0 => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor hneBP hBPCtor
          hneBL hBLNil hBLCons hs0 hbl0)
        hsh1 htlOpt
    have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
        (absTyOfLowerList enums cCons.fields) [whdOpt, wtlOpt] := by
      rw [hcfCons]
      simp only [absTyOfLowerList, absTyOfLower_boxed_se]
      exact .cons hTyHd (.cons hTyTl .nil)
    exact ⟨hOrig2,
      .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whdOrig, wtlOrig],
      extA1.trans ext12,
      ⟨whdOrig, wtlOrig, rfl,
        BoxedValRel.mono ext12 hhdOrig (fun e h' => KeyedBytesPairRel.mono e h'), htlOrig⟩,
      .construct (qualified_dataName_ne_of_ne_se hneBL)
        (qualified_dataName_ne_byteStream_se desc.bytesList.dataId)
        (.cons (hRelHd.mono (Heap.Extends.refl _) ext12) (.cons hRelTl .nil)),
      .enum hneBL hedBL hcCons hTyFlds, hsh2⟩

omit [DecidableEq F] in
private theorem liftKeyedTagsPairRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt hOrig0 : Heap F}
    {kt : DigestWords × Nat} {vOpt : SourceValue F}
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneTP : dataName desc.tagsPair.dataId ≠ desc.byteListDesc.enumName)
    (hTPCtor : checkEnumCtorFields enums (dataName desc.tagsPair.dataId) desc.tagsPair.mkCtor
      [boxedLowerTy desc.tagsPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.tagsPair.sndNeedsPtr .field] = true)
    (hsh0 : ShadowHeap desc.byteListDesc hOpt hOrig0)
    (hTP : KeyedTagsPairRel desc hOpt kt vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      KeyedTagsPairRel desc hOrig1 kt vOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (tagsPairLowerTy desc)) vOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig1 := by
  obtain ⟨hAnyTP, edTP, cTP, hedTP, hcTP, hcfTP⟩ := checkEnumCtorFields_sound hTPCtor
  rw [tagsPairLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyTP]
  have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
    qualified_dataName_ne_byteStream_se desc.bytes.dataId
  refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
    (fun ext ⟨wk, wtag, hw, hk, ht⟩ => ⟨wk, wtag, hw,
      BoxedValRel.mono ext hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext ht (fun _ h' => h')⟩)
    (fun hOrigA wOpt hshA ⟨wkOpt, wtOpt, hwEq, hkOpt, htOpt⟩ => ?_) hsh0 hTP
  subst hwEq
  obtain ⟨hOrig1, wkOrig, extA1, hkOrig, hRelK, hTyK, hsh1⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := DigestWordsRel desc) (t := absTyOfLower enums (digestLowerTy desc)) hneDB
      (fun e h' => DigestWordsRel.mono e h')
      (fun h0 w0 hs0 hd0 => liftDigestWordsRel_se (closed := closed) hneDig hDigCtor hs0 hd0)
      hshA hkOpt
  obtain ⟨hOrig2, wtOrig, ext12, htOrig, hRelT, hTyT, hsh2⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := fun _ n w => w = .field (n : F)) (t := .pf) hneDB
      (fun _ h' => h')
      (fun h0 w0 hs0 hw0 => by
        subst hw0
        exact ⟨h0, .field _, Heap.Extends.refl _, rfl, .field _, .noD rfl (.field _), hs0⟩)
      hsh1 htOpt
  have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
      (absTyOfLowerList enums cTP.fields) [wkOpt, wtOpt] := by
    rw [hcfTP]
    simp only [absTyOfLowerList, absTyOfLower_boxed_se, absTyOfLower]
    exact .cons hTyK (.cons hTyT .nil)
  exact ⟨hOrig2,
    .construct (dataQName desc.tagsPair.dataId) desc.tagsPair.mkCtor [wkOrig, wtOrig],
    extA1.trans ext12,
    ⟨wkOrig, wtOrig, rfl,
      BoxedValRel.mono ext12 hkOrig (fun e h' => DigestWordsRel.mono e h'), htOrig⟩,
    .construct (qualified_dataName_ne_of_ne_se hneTP)
      (qualified_dataName_ne_byteStream_se desc.tagsPair.dataId)
      (.cons (hRelK.mono (Heap.Extends.refl _) ext12) (.cons hRelT .nil)),
    .enum hneTP hedTP hcTP hTyFlds, hsh2⟩

omit [DecidableEq F] in
private theorem liftKeyedTagsListRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F}
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneTP : dataName desc.tagsPair.dataId ≠ desc.byteListDesc.enumName)
    (hTPCtor : checkEnumCtorFields enums (dataName desc.tagsPair.dataId) desc.tagsPair.mkCtor
      [boxedLowerTy desc.tagsPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.tagsPair.sndNeedsPtr .field] = true)
    (hneTL : dataName desc.tagsList.dataId ≠ desc.byteListDesc.enumName)
    (hTLNil : checkEnumCtorFields enums (dataName desc.tagsList.dataId) desc.tagsList.nilCtor [] = true)
    (hTLCons : checkEnumCtorFields enums (dataName desc.tagsList.dataId) desc.tagsList.consCtor
      [boxedLowerTy desc.tagsList.headNeedsPtr (tagsPairLowerTy desc),
       boxedLowerTy desc.tagsList.tailNeedsPtr (tagsListLowerTy desc)] = true) :
    ∀ {xs : List (DigestWords × Nat)} {vOpt : SourceValue F} {hOrig0 : Heap F},
      ShadowHeap desc.byteListDesc hOpt hOrig0 →
      KeyedTagsListRel desc hOpt xs vOpt →
      ∃ hOrig1 vOrig,
        Heap.Extends hOrig0 hOrig1 ∧
        KeyedTagsListRel desc hOrig1 xs vOrig ∧
        StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
        ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (tagsListLowerTy desc)) vOpt ∧
        ShadowHeap desc.byteListDesc hOpt hOrig1
  | [], vOpt, hOrig0, hsh0, hNil => by
    obtain ⟨hAnyTL, edTL, cNil, hedTL, hcNil, hcfNil⟩ := checkEnumCtorFields_sound hTLNil
    rw [tagsListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyTL]
    refine liftBoxedValRel_se (qualified_dataName_ne_byteStream_se desc.bytes.dataId)
      (fun _ h => h) (fun hOrigA wOpt hshA hw => ?_) hsh0 hNil
    subst hw
    exact ⟨hOrigA, _, Heap.Extends.refl _, rfl,
      .construct (qualified_dataName_ne_of_ne_se hneTL)
        (qualified_dataName_ne_byteStream_se desc.tagsList.dataId) .nil,
      .enum hneTL hedTL hcNil (by rw [hcfNil]; exact .nil), hshA⟩
  | kt :: rest, vOpt, hOrig0, hsh0, hCons => by
    obtain ⟨hAnyTL, edTL, cCons, hedTL, hcCons, hcfCons⟩ := checkEnumCtorFields_sound hTLCons
    have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
      qualified_dataName_ne_byteStream_se desc.bytes.dataId
    rw [tagsListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyTL]
    refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
      (fun ext ⟨whd, wtl, hw, hhd, htl⟩ => ⟨whd, wtl, hw,
        BoxedValRel.mono ext hhd (fun e h' => KeyedTagsPairRel.mono e h'),
        BoxedValRel.mono ext htl (fun e h' => KeyedTagsListRel.mono e h')⟩)
      (fun hOrigA wOpt hshA ⟨whdOpt, wtlOpt, hwEq, hhdOpt, htlOpt⟩ => ?_) hsh0 hCons
    subst hwEq
    obtain ⟨hOrig1, whdOrig, extA1, hhdOrig, hRelHd, hTyHd, hsh1⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedTagsPairRel desc) (t := absTyOfLower enums (tagsPairLowerTy desc)) hneDB
        (fun e h' => KeyedTagsPairRel.mono e h')
        (fun h0 w0 hs0 htp0 => liftKeyedTagsPairRel_se (closed := closed) hneDig hDigCtor hneTP hTPCtor hs0 htp0)
        hshA hhdOpt
    obtain ⟨hOrig2, wtlOrig, ext12, htlOrig, hRelTl, hTyTl, hsh2⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedTagsListRel desc) (t := absTyOfLower enums (tagsListLowerTy desc)) hneDB
        (fun e h' => KeyedTagsListRel.mono e h')
        (fun h0 w0 hs0 htl0 => liftKeyedTagsListRel_se (closed := closed) hneDig hDigCtor hneTP hTPCtor
          hneTL hTLNil hTLCons hs0 htl0)
        hsh1 htlOpt
    have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
        (absTyOfLowerList enums cCons.fields) [whdOpt, wtlOpt] := by
      rw [hcfCons]
      simp only [absTyOfLowerList, absTyOfLower_boxed_se]
      exact .cons hTyHd (.cons hTyTl .nil)
    exact ⟨hOrig2,
      .construct (dataQName desc.tagsList.dataId) desc.tagsList.consCtor [whdOrig, wtlOrig],
      extA1.trans ext12,
      ⟨whdOrig, wtlOrig, rfl,
        BoxedValRel.mono ext12 hhdOrig (fun e h' => KeyedTagsPairRel.mono e h'), htlOrig⟩,
      .construct (qualified_dataName_ne_of_ne_se hneTL)
        (qualified_dataName_ne_byteStream_se desc.tagsList.dataId)
        (.cons (hRelHd.mono (Heap.Extends.refl _) ext12) (.cons hRelTl .nil)),
      .enum hneTL hedTL hcCons hTyFlds, hsh2⟩

omit [DecidableEq F] in
/-- **Existential `ParamsStreamRel` → `ParamsRel` Lifting (`exists_paramsRel_streamValRel_of_paramsStreamRel`):**
given any `ParamsStreamRel desc hOpt p vpOpt` produced by `readParamsStreamFn`, constructs a
virtual heap `hOrig` and value `vpOrig` satisfying:
- `ParamsRel desc hOrig p vpOrig`,
- `StreamValRel desc.byteListDesc hOpt hOrig vpOpt vpOrig`,
- `ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (paramsLowerTy desc)) vpOpt`,
- `ShadowHeap desc.byteListDesc hOpt hOrig` (for `+0` ROM constructor-depth bounding!). -/
theorem exists_paramsRel_streamValRel_of_paramsStreamRel
    {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {hOpt : Heap F} {p : VerifyParams} {vpOpt : SourceValue F}
    (hEnums : checkParamsDescEnums enums desc = true)
    (hStream : ParamsStreamRel desc hOpt p vpOpt) :
    ∃ hOrig vpOrig,
      ParamsRel desc hOrig p vpOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig vpOpt vpOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (paramsLowerTy desc)) vpOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig := by
  unfold checkParamsDescEnums at hEnums
  dsimp only at hEnums
  simp only [Bool.and_eq_true, bne_iff_ne] at hEnums
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBytesAny, hneDig⟩, hDigCtor⟩, hneBP⟩, hBPCtor⟩, hneBL⟩, hBLNil⟩, hBLCons⟩,
    hneTP⟩, hTPCtor⟩, hneTL⟩, hTLNil⟩, hTLCons⟩, hneP⟩, hPCtor⟩ := hEnums
  obtain ⟨hAnyP, edP, cP, hedP, hcP, hcfP⟩ := checkEnumCtorFields_sound hPCtor
  have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
    qualified_dataName_ne_byteStream_se desc.bytes.dataId
  have hshEmpty : ShadowHeap desc.byteListDesc hOpt ([] : Heap F) :=
    fun _ _ hget => by simp at hget
  rw [paramsLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyP]
  obtain ⟨hOrig, vpOrig, _, hPRel, hSRel, hTy, hsh⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (hOrig0 := []) (t := .enum (dataName desc.params.dataId))
      (ROrig := fun h p' v' => ∃ w0 w1 w2 w3 w4 w5 w6,
        v' = .construct (dataQName desc.params.dataId) desc.params.mkCtor [w0, w1, w2, w3, w4, w5, w6] ∧
        BoxedValRel desc.params.claimNeedsPtr
          (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor) h p'.claim w0 ∧
        BoxedValRel desc.params.constsNeedsPtr (KeyedBytesListRel desc) h p'.consts w1 ∧
        BoxedValRel desc.params.blobsNeedsPtr (KeyedBytesListRel desc) h p'.blobs w2 ∧
        BoxedValRel desc.params.rolesNeedsPtr (KeyedBytesListRel desc) h p'.roles w3 ∧
        BoxedValRel desc.params.treesNeedsPtr (KeyedBytesListRel desc) h p'.trees w4 ∧
        BoxedValRel desc.params.hintsNeedsPtr (KeyedTagsListRel desc) h p'.hints w5 ∧
        BoxedValRel desc.params.adviceNeedsPtr (KeyedBytesListRel desc) h p'.advice w6)
      hneDB
      (fun ext ⟨w0, w1, w2, w3, w4, w5, w6, hw, h0, h1, h2, h3, h4, h5, h6⟩ =>
        ⟨w0, w1, w2, w3, w4, w5, w6, hw,
          BoxedValRel.mono ext h0 (fun e h' => DataByteListRel.mono e h'),
          BoxedValRel.mono ext h1 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h2 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h3 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h4 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h5 (fun e h' => KeyedTagsListRel.mono e h'),
          BoxedValRel.mono ext h6 (fun e h' => KeyedBytesListRel.mono e h')⟩)
      (fun hOrigA wOpt hshA ⟨w0Opt, w1Opt, w2Opt, w3Opt, w4Opt, w5Opt, w6Opt,
          hwEq, h0Opt, h1Opt, h2Opt, h3Opt, h4Opt, h5Opt, h6Opt⟩ => by
        subst hwEq
        obtain ⟨h1, w0Orig, e01, h0Orig, r0, t0, s1⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (t := .enum desc.byteListDesc.enumName)
            (ROrig := DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
            hneDB (fun e h' => DataByteListRel.mono e h')
            (fun hA wA hsA hbsA => by
              obtain ⟨hB, vB, extAB, hdlB, hsB⟩ := liftDataByteList_of_byteStreamRel hsA hbsA
              exact ⟨hB, vB, extAB, hdlB, .byteList hbsA hdlB, .byteList hbsA, hsB⟩)
            hshA h0Opt
        obtain ⟨h2, w1Orig, e12, h1Orig, r1, t1, s2⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s1 h1Opt
        obtain ⟨h3, w2Orig, e23, h2Orig, r2, t2, s3⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s2 h2Opt
        obtain ⟨h4, w3Orig, e34, h3Orig, r3, t3, s4⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s3 h3Opt
        obtain ⟨h5, w4Orig, e45, h4Orig, r4, t4, s5⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s4 h4Opt
        obtain ⟨h6, w5Orig, e56, h5Orig, r5, t5, s6⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedTagsListRel desc) (t := absTyOfLower enums (tagsListLowerTy desc)) hneDB
            (fun e h' => KeyedTagsListRel.mono e h')
            (fun hA wA hsA htlA => liftKeyedTagsListRel_se (closed := closed) hneDig hDigCtor
              hneTP hTPCtor hneTL hTLNil hTLCons hsA htlA)
            s5 h5Opt
        obtain ⟨h7, w6Orig, e67, h6Orig, r6, t6, s7⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s6 h6Opt
        have e57 : Heap.Extends h5 h7 := e56.trans e67
        have e47 : Heap.Extends h4 h7 := e45.trans e57
        have e37 : Heap.Extends h3 h7 := e34.trans e47
        have e27 : Heap.Extends h2 h7 := e23.trans e37
        have e17 : Heap.Extends h1 h7 := e12.trans e27
        have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
            (absTyOfLowerList enums cP.fields)
            [w0Opt, w1Opt, w2Opt, w3Opt, w4Opt, w5Opt, w6Opt] := by
          rw [hcfP]
          simp only [absTyOfLowerList, absTyOfLower_boxed_se, bytesLowerTy,
            absTyOfLower_named_of_any_se hBytesAny]
          exact .cons t0 <| .cons t1 <| .cons t2 <| .cons t3 <| .cons t4 <| .cons t5 <| .cons t6 .nil
        exact ⟨h7,
          .construct (dataQName desc.params.dataId) desc.params.mkCtor
            [w0Orig, w1Orig, w2Orig, w3Orig, w4Orig, w5Orig, w6Orig],
          e01.trans e17,
          ⟨w0Orig, w1Orig, w2Orig, w3Orig, w4Orig, w5Orig, w6Orig, rfl,
            BoxedValRel.mono e17 h0Orig (fun e h' => DataByteListRel.mono e h'),
            BoxedValRel.mono e27 h1Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e37 h2Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e47 h3Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e57 h4Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e67 h5Orig (fun e h' => KeyedTagsListRel.mono e h'),
            h6Orig⟩,
          .construct (qualified_dataName_ne_of_ne_se hneP)
            (qualified_dataName_ne_byteStream_se desc.params.dataId)
            (.cons (r0.mono (Heap.Extends.refl _) e17) <|
             .cons (r1.mono (Heap.Extends.refl _) e27) <|
             .cons (r2.mono (Heap.Extends.refl _) e37) <|
             .cons (r3.mono (Heap.Extends.refl _) e47) <|
             .cons (r4.mono (Heap.Extends.refl _) e57) <|
             .cons (r5.mono (Heap.Extends.refl _) e67) <|
             .cons r6 .nil),
          .enum hneP hedP hcP hTyFlds, s7⟩)
      hshEmpty hStream
  exact ⟨hOrig, vpOrig, hPRel, hSRel, hTy, hsh⟩

end ParamsStreamLift

/-! ## Section 7: Concrete `virtualOrigWorld`, World Transports, & Stage-A Bridge Assembly -/

section VirtualOrigWorld

variable {F : Type} [Field F] [DecidableEq F]

/-- Specification for the single Stage-A `blake3.hash_words` (`f13`) binding in `virtualOrigWorld`:
`(fnName, argNm, dOut)`. -/
structure F13StageASpec where
  fnName : String
  argNm : String
  dOut : WitnessIO.DigestWordsDesc
  deriving BEq, DecidableEq, Repr

/-- Proof-only virtual body for `f13` (`blake3.hash_words`) taking `DataByteList` via
`Prog::_virtual_toStream64_<D>` (identical to `blake3_hash_words_certified_bigBoundSoundRelativeBelow_world`
with `StreamInBridge.ofToStream64`). -/
def virtualF13Body (F : Type) [Field F] (d : DataByteListDesc) (spec : F13StageASpec) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "_b3_ws")
    (.call "Blake3::pack_digest" (some [])
      [.call "Blake3::hash" (some [])
        [.call (qualified (virtualToStream64Name d)) (some []) [.var spec.argNm]]])
    (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws"))

/-- Decidable predicate identifying the `"Prog::*"` symbols overridden by `virtualOrigWorld`:
`Prog::_virtual_toStream64_<D>`, optional `Prog::<f13>`, and all unbound functions of `lpOrig`. -/
def isExcludedVirtualProgName (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec) (nm : String) : Bool :=
  (nm == qualified (virtualToStream64Name d)) ||
  (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) ||
  lpOrig.program.functions.any (fun f => !boundNames.contains f.name && (nm == qualified f.name))

/-- Proof-only virtual original-`DataByteList` execution world layered over
`wOpt := unfusedWorldExcept skip sPruned.world lpRun.program.functions`:
- binds `Prog::_virtual_toStream64_<D>` to the 64-byte unrolled `peelStep 64` body,
- binds `Prog::<f13>` (when present) to `virtualF13Body`,
- binds every unbound `f ∈ lpOrig.program.functions` to its original un-rewritten `qualifyExprF F f.body`,
- falls through verbatim to `wOpt.prepare` on ALL non-`Prog` library functions, ALL 21 non-`f13`
  bound functions, and ALL `_ixvm_*` linker helpers in `lpRun.program.functions`! -/
def virtualOrigWorld (wOpt : World F) (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec) : World F where
  prepare nm args :=
    if nm == qualified (virtualToStream64Name d) then
      match args with
      | [v] => .ok ([], [("xs", v)], virtualToStream64Body d)
      | _ => .error (.unboundVariable nm)
    else if (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) then
      match f13Spec?, args with
      | some spec, [v] => .ok ([], [(spec.argNm, v)], virtualF13Body F d spec)
      | _, _ => .error (.unboundVariable nm)
    else
      match lpOrig.program.functions.find?
          (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
      | some f =>
        if args.length == f.params.length then
          .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)
        else .error (.unboundVariable nm)
      | none => wOpt.prepare nm args
  typed := wOpt.typed
  constant := wOpt.constant
  constDepth := wOpt.constDepth

omit [DecidableEq F] in
theorem sameAuxWorld_virtualOrigWorld (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec) :
    InlineFuseProof.SameAuxWorld (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?) wOpt :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_toStream64 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (v : SourceValue F) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare
      (qualified (virtualToStream64Name d)) [v] =
    .ok ([], [("xs", v)], virtualToStream64Body d) := by
  simp [virtualOrigWorld]

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_f13 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (spec : F13StageASpec)
    (hneTS : spec.fnName ≠ virtualToStream64Name d) (v : SourceValue F) :
    (virtualOrigWorld wOpt lpOrig d boundNames (some spec)).prepare
      (qualified spec.fnName) [v] =
    .ok ([], [(spec.argNm, v)], virtualF13Body F d spec) := by
  have hneQ : qualified spec.fnName ≠ qualified (virtualToStream64Name d) := by
    intro h
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hneTS (String.ext h1)
  simp [virtualOrigWorld, hneQ]

omit [DecidableEq F] in
theorem virtualOrigWorld_hasFn_f13 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (spec : F13StageASpec)
    (hneTS : spec.fnName ≠ virtualToStream64Name d) :
    WorldHasFn (virtualOrigWorld wOpt lpOrig d boundNames (some spec))
      (qualified spec.fnName) [spec.argNm] (virtualF13Body F d spec) := by
  have hneQ : qualified spec.fnName ≠ qualified (virtualToStream64Name d) := by
    intro h
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hneTS (String.ext h1)
  intro args types locals expr hprep
  simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneQ, beq_self_eq_true, ↓reduceIte] at hprep
  cases args with
  | nil => cases hprep
  | cons v rest =>
    cases rest with
    | cons _ _ => cases hprep
    | nil =>
      injection hprep with hEq
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_other (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    {nm : String} (hNotExcl : isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm = false)
    (args : List (SourceValue F)) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare nm args =
    wOpt.prepare nm args := by
  unfold isExcludedVirtualProgName at hNotExcl
  simp only [Bool.or_eq_false_iff] at hNotExcl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hNotExcl
  have hfind : lpOrig.program.functions.find?
      (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = none := by
    cases hf : lpOrig.program.functions.find?
        (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
    | none => rfl
    | some f =>
      have hfs := List.find?_some hf
      have hany : lpOrig.program.functions.any
          (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = true :=
        List.any_eq_true.mpr ⟨f, List.mem_of_find?_eq_some hf, hfs⟩
      rw [hany] at h3; cases h3
  simp only [virtualOrigWorld, h1, h2, hfind, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem isExcludedVirtualProgName_nonProg (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    {nm : String} (hnp : InlineFuseProof.isProgQName nm = false) :
    isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm = false := by
  have hneQ : ∀ s : String, (nm == qualified s) = false := by
    intro s
    refine beq_eq_false_iff_ne.mpr fun heq => ?_
    subst heq
    rw [InlineFuseProof.isProgQName_qualified] at hnp
    cases hnp
  unfold isExcludedVirtualProgName
  have h1 : (nm == qualified (virtualToStream64Name d)) = false := hneQ _
  have h2 : (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) = false := by
    cases f13Spec? with | none => rfl | some spec => exact hneQ spec.fnName
  have h3 : lpOrig.program.functions.any
      (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = false := by
    cases ha : lpOrig.program.functions.any
        (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
    | false => rfl
    | true =>
      obtain ⟨f, _, hcond⟩ := List.any_eq_true.mp ha
      simp only [hneQ f.name, Bool.and_false] at hcond
      cases hcond
  simp only [h1, h2, h3, Bool.or_false]

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_nonProg (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    {nm : String} (hnp : InlineFuseProof.isProgQName nm = false)
    (args : List (SourceValue F)) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare nm args =
    wOpt.prepare nm args :=
  virtualOrigWorld_prepare_other wOpt lpOrig d boundNames f13Spec?
    (isExcludedVirtualProgName_nonProg lpOrig d boundNames f13Spec? hnp) args

omit [Field F] [DecidableEq F] in
private theorem find?_unbound_eq_some_se {fns : List Fn} {boundNames : List String} {f : Fn}
    (hnd : (fns.map (·.name)).Nodup) (hf : f ∈ fns) (hUnb : f.name ∉ boundNames) :
    fns.find? (fun g => !boundNames.contains g.name && (qualified f.name == qualified g.name)) =
    some f := by
  induction fns with
  | nil => cases hf
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hf with rfl | hrest
    · have hnot : boundNames.contains f.name = false := by
        cases hc : boundNames.contains f.name with
        | false => rfl
        | true => exact False.elim (hUnb (List.contains_iff_mem.mp hc))
      simp only [hnot, Bool.not_false, beq_self_eq_true, Bool.and_self]
    · have hneG : f.name ≠ g.name := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨f, hrest, rfl⟩)
      have hneQG : qualified f.name ≠ qualified g.name := by
        intro h
        have h1 := congrArg (fun s => s.toList.drop 6) h
        simp [qualified, moduleName, String.toList_append] at h1
        exact hneG (String.ext h1)
      simp only [beq_eq_false_iff_ne.mpr hneQG, Bool.and_false]
      exact ih hnd.2 hrest

omit [Field F] [DecidableEq F] in
private theorem match_f13_ne_unbound_se {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {f : Fn} (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    (hUnb : f.name ∉ boundNames) :
    (match f13Spec? with
      | some spec => qualified f.name == qualified spec.fnName
      | none => false) = false := by
  cases f13Spec? with
  | none => rfl
  | some spec =>
    refine beq_eq_false_iff_ne.mpr fun h => ?_
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hUnb ((String.ext h1) ▸ hF13InBound spec rfl)

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_unbound (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    {f : Fn} (hf : f ∈ lpOrig.program.functions) (hUnb : f.name ∉ boundNames)
    {args : List (SourceValue F)} (hlen : args.length = f.params.length) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare (qualified f.name) args =
    .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body) := by
  have hneTS : qualified f.name ≠ qualified (virtualToStream64Name d) := by
    intro h
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hNoTS f hf (String.ext h1)
  have hfind := find?_unbound_eq_some_se hNdOrig hf hUnb
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS, hfind, hlen,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  | some spec =>
    have hneF13 : qualified f.name ≠ qualified spec.fnName := by
      intro h
      have h1 := congrArg (fun s => s.toList.drop 6) h
      simp [qualified, moduleName, String.toList_append] at h1
      exact hUnb ((String.ext h1) ▸ hF13InBound spec rfl)
    simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS,
      beq_eq_false_iff_ne.mpr hneF13, hfind, hlen,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem virtualOrigWorld_hasFn_unbound (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    {f : Fn} (hf : f ∈ lpOrig.program.functions) (hUnb : f.name ∉ boundNames) :
    WorldHasFn (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?)
      (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) := by
  intro args types locals expr hprep
  by_cases hlen : args.length = f.params.length
  · rw [virtualOrigWorld_prepare_unbound wOpt lpOrig d boundNames f13Spec?
      hNdOrig hNoTS hF13InBound hf hUnb hlen] at hprep
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    exact ⟨rfl, by simp [hlen], rfl, rfl⟩
  · have hneTS : qualified f.name ≠ qualified (virtualToStream64Name d) := by
      intro h
      have h1 := congrArg (fun s => s.toList.drop 6) h
      simp [qualified, moduleName, String.toList_append] at h1
      exact hNoTS f hf (String.ext h1)
    have hfind := find?_unbound_eq_some_se hNdOrig hf hUnb
    cases f13Spec? with
    | none =>
      simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS, hfind,
        beq_eq_false_iff_ne.mpr hlen, Bool.false_eq_true, ↓reduceIte] at hprep
      cases hprep
    | some spec =>
      have hneF13 : qualified f.name ≠ qualified spec.fnName := by
        intro h
        have h1 := congrArg (fun s => s.toList.drop 6) h
        simp [qualified, moduleName, String.toList_append] at h1
        exact hUnb ((String.ext h1) ▸ hF13InBound spec rfl)
      simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS,
        beq_eq_false_iff_ne.mpr hneF13, hfind,
        beq_eq_false_iff_ne.mpr hlen, Bool.false_eq_true, ↓reduceIte] at hprep
      cases hprep

/-! ### 7.1 Call-Closed `Prog` Subworld Checker (`checkProgSubClosed`) & Exact Transport -/

mutual

/-- Decidable check that every `.call nm targs xs` in `e` either calls a non-`"Prog::"` function
(possibly polymorphic) OR calls a monomorphic (`none` or `some []`) `"Prog::"` symbol in
`subNames`. -/
def exprCallsInSub {α : Type} (subNames : List String) : Aiur.Generic.Expr α → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListCallsInSub subNames xs
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => exprCallsInSub subNames v
  | .letValue _ v b => exprCallsInSub subNames v && exprCallsInSub subNames b
  | .binary _ l r => exprCallsInSub subNames l && exprCallsInSub subNames r
  | .call nm targs xs =>
      (!InlineFuseProof.isProgQName nm ||
        ((targs == none || targs == some []) && subNames.contains nm)) &&
      exprListCallsInSub subNames xs
  | .matchValue s arms => exprCallsInSub subNames s && exprArmsCallsInSub subNames arms

def exprListCallsInSub {α : Type} (subNames : List String) : List (Aiur.Generic.Expr α) → Bool
  | [] => true
  | x :: xs => exprCallsInSub subNames x && exprListCallsInSub subNames xs

def exprArmsCallsInSub {α : Type} (subNames : List String) :
    List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
  | [] => true
  | (_, b) :: rest => exprCallsInSub subNames b && exprArmsCallsInSub subNames rest

end

end VirtualOrigWorld

section SubworldPureHelpers

variable {F : Type}

mutual

private theorem exprCallsInSub_map {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (e : Aiur.Generic.Expr α), exprCallsInSub subNames (e.map f) = exprCallsInSub subNames e
  | .literal _ | .var _ | .global _ _ => by simp [Aiur.Generic.Expr.map, exprCallsInSub]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprListCallsInSub_map subNames f xs]
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f v]
  | .letValue _ v b => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f v,
      exprCallsInSub_map subNames f b]
  | .binary _ l r => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f l,
      exprCallsInSub_map subNames f r]
  | .call _ _ xs => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprListCallsInSub_map subNames f xs]
  | .matchValue s arms => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f s,
      exprArmsCallsInSub_map subNames f arms]

private theorem exprListCallsInSub_map {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (xs : List (Aiur.Generic.Expr α)),
      exprListCallsInSub subNames (xs.map (Aiur.Generic.Expr.map f)) =
      exprListCallsInSub subNames xs
  | [] => rfl
  | x :: xs => by
    simp [exprListCallsInSub, exprCallsInSub_map subNames f x, exprListCallsInSub_map subNames f xs]

private theorem exprArmsCallsInSub_map {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)),
      exprArmsCallsInSub subNames (arms.map fun (p, b) => (p.map f, b.map f)) =
      exprArmsCallsInSub subNames arms
  | [] => rfl
  | (_, b) :: rest => by
    simp [exprArmsCallsInSub, exprCallsInSub_map subNames f b,
      exprArmsCallsInSub_map subNames f rest]

end

/-- Predicate for the shared call-closed subworld agreed between `wOpt` and `virtualOrigWorld`:
every non-`"Prog::"` library symbol, plus every `"Prog::"` symbol in `subNames`. -/
def subworldPred (subNames : List String) (nm : String) : Prop :=
  InlineFuseProof.isProgQName nm = false ∨ subNames.contains nm = true

mutual

private theorem exprCallsInSub_to_exprPredClosed {subNames : List String} :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsInSub subNames e = true →
      ExprPredClosed (subworldPred subNames) [] e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsInSub_to_exprPredClosed h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsInSub_to_exprPredClosed (e := v) h
  | .letValue _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprCallsInSub_to_exprPredClosed h.2⟩
  | .binary _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprCallsInSub_to_exprPredClosed h.2⟩
  | .call nm targs _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    refine ⟨?_, exprListCallsInSub_to_exprPredClosed h.2⟩
    rcases Bool.or_eq_true _ _ |>.mp h.1 with hnp | hsub
    · left
      exact InlineFuseDriverBridge.isProgQName_instanceName_false [] targs
        (by simpa [Bool.not_eq_true'] using hnp)
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
      rcases hsub.1 with rfl | rfl
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
  | .matchValue _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprArmsCallsInSub_to_exprPredClosed h.2⟩

private theorem exprListCallsInSub_to_exprPredClosed {subNames : List String} :
    ∀ {xs : List (Aiur.Generic.Expr F)}, exprListCallsInSub subNames xs = true →
      ExprPredClosedList (subworldPred subNames) [] xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [exprListCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprListCallsInSub_to_exprPredClosed h.2⟩

private theorem exprArmsCallsInSub_to_exprPredClosed {subNames : List String} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsInSub subNames arms = true →
      ExprPredClosedArms (subworldPred subNames) [] arms
  | [], _ => trivial
  | (_, _) :: _, h => by
    simp only [exprArmsCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprArmsCallsInSub_to_exprPredClosed h.2⟩

end

mutual

private theorem exprCallsInSub_to_exprCallsSatisfy {subNames : List String} :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsInSub subNames e = true →
      InlineFuseDriverBridge.exprCallsSatisfy (subworldPred subNames) [] e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsInSub_to_exprCallsSatisfy h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsInSub_to_exprCallsSatisfy (e := v) h
  | .letValue _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprCallsInSub_to_exprCallsSatisfy h.2⟩
  | .binary _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprCallsInSub_to_exprCallsSatisfy h.2⟩
  | .call nm targs _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    refine ⟨?_, exprListCallsInSub_to_exprCallsSatisfy h.2⟩
    rcases Bool.or_eq_true _ _ |>.mp h.1 with hnp | hsub
    · left
      exact InlineFuseDriverBridge.isProgQName_instanceName_false [] targs
        (by simpa [Bool.not_eq_true'] using hnp)
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
      rcases hsub.1 with rfl | rfl
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
  | .matchValue _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprArmsCallsInSub_to_exprCallsSatisfy h.2⟩

private theorem exprListCallsInSub_to_exprCallsSatisfy {subNames : List String} :
    ∀ {xs : List (Aiur.Generic.Expr F)}, exprListCallsInSub subNames xs = true →
      InlineFuseDriverBridge.exprListCallsSatisfy (subworldPred subNames) [] xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [exprListCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprListCallsInSub_to_exprCallsSatisfy h.2⟩

private theorem exprArmsCallsInSub_to_exprCallsSatisfy {subNames : List String} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsInSub subNames arms = true →
      InlineFuseDriverBridge.exprArmsCallsSatisfy (subworldPred subNames) [] arms
  | [], _ => trivial
  | (_, _) :: _, h => by
    simp only [exprArmsCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprArmsCallsInSub_to_exprCallsSatisfy h.2⟩

end

mutual

private theorem exprCallsSatisfy_to_exprPredClosed {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {e : Aiur.Generic.Expr F},
      InlineFuseDriverBridge.exprCallsSatisfy P types e → ExprPredClosed Q types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h =>
    exprListCallsSatisfy_to_exprPredClosed himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_to_exprPredClosed himp (e := v) h
  | .letValue _ _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprCallsSatisfy_to_exprPredClosed himp h.2⟩
  | .binary _ _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprCallsSatisfy_to_exprPredClosed himp h.2⟩
  | .call _ _ _, h =>
    ⟨himp _ h.1, exprListCallsSatisfy_to_exprPredClosed himp h.2⟩
  | .matchValue _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprArmsCallsSatisfy_to_exprPredClosed himp h.2⟩

private theorem exprListCallsSatisfy_to_exprPredClosed {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprListCallsSatisfy P types xs → ExprPredClosedList Q types xs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprListCallsSatisfy_to_exprPredClosed himp h.2⟩

private theorem exprArmsCallsSatisfy_to_exprPredClosed {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprArmsCallsSatisfy P types arms → ExprPredClosedArms Q types arms
  | [], _ => trivial
  | (_, _) :: _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprArmsCallsSatisfy_to_exprPredClosed himp h.2⟩

end

mutual

private theorem exprCallsSatisfy_mono {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {e : Aiur.Generic.Expr F},
      InlineFuseDriverBridge.exprCallsSatisfy P types e →
      InlineFuseDriverBridge.exprCallsSatisfy Q types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsSatisfy_mono himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_mono himp (e := v) h
  | .letValue _ _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprCallsSatisfy_mono himp h.2⟩
  | .binary _ _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprCallsSatisfy_mono himp h.2⟩
  | .call _ _ _, h => ⟨himp _ h.1, exprListCallsSatisfy_mono himp h.2⟩
  | .matchValue _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprArmsCallsSatisfy_mono himp h.2⟩

private theorem exprListCallsSatisfy_mono {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprListCallsSatisfy P types xs →
      InlineFuseDriverBridge.exprListCallsSatisfy Q types xs
  | [], _ => trivial
  | _ :: _, h => ⟨exprCallsSatisfy_mono himp h.1, exprListCallsSatisfy_mono himp h.2⟩

private theorem exprArmsCallsSatisfy_mono {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprArmsCallsSatisfy P types arms →
      InlineFuseDriverBridge.exprArmsCallsSatisfy Q types arms
  | [], _ => trivial
  | (_, _) :: _, h => ⟨exprCallsSatisfy_mono himp h.1, exprArmsCallsSatisfy_mono himp h.2⟩

end

end SubworldPureHelpers

section VirtualOrigWorld2

variable {F : Type} [Field F] [DecidableEq F]

/-- Decidable checker that `subNames` is a call-closed set of non-excluded `"Prog::*"` functions
in `fnsRun` (covering all 21 non-`f13` bound functions plus any `_ixvm_*` helpers they invoke). -/
def checkProgSubClosed (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String)
    (f13Spec? : Option F13StageASpec) (subNames : List String) : Bool :=
  subNames.all (fun nm => !isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm) &&
  fnsRun.all fun f =>
    !subNames.contains (qualified f.name) || exprCallsInSub subNames (qualifyExpr f.body)

/-- Collect all `"Prog::*"` functions in `fnsRun` reachable from `seeds` (bounded BFS). -/
def collectProgSubNames (fnsRun : List Fn) (seeds : List String) (fuel : Nat := 512) :
    List String :=
  go fuel seeds []
where
  collectExpr : Expr → List String
    | .literal _ | .var _ | .global _ _ => []
    | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
    | .record _ xs | .update _ xs | .builtin _ xs => collectList xs
    | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
    | .store v | .load v | .hint _ v _ | .neg v | .control _ v => collectExpr v
    | .letValue _ v b | .binary _ v b => collectExpr v ++ collectExpr b
    | .call nm _ xs =>
      let q := qualifyName nm
      (if InlineFuseProof.isProgQName q then [q] else []) ++ collectList xs
    | .matchValue s arms => collectExpr s ++ collectArms arms
  collectList : List Expr → List String
    | [] => []
    | x :: xs => collectExpr x ++ collectList xs
  collectArms : List (Pat × Expr) → List String
    | [] => []
    | (_, b) :: rest => collectExpr b ++ collectArms rest
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, nm :: rest, seen =>
      if seen.contains nm then go fuel rest seen
      else
        let seen' := nm :: seen
        let nexts := match fnsRun.find? (fun f => qualified f.name == nm) with
          | some f => collectExpr f.body
          | none => []
        go fuel (nexts ++ rest) seen'

omit [Field F] in
/-- Helper: `stripProgAndSkipWorld` prepared bodies satisfy `exprCallsSatisfy (isProgQName = false)`. -/
private theorem stripProgAndSkipWorld_body_noProgCalls_se {skip : List String} {s : Generic.Source F}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    {m : String} {a : List (SourceValue F)}
    {ts : Types} {locs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hprep : (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world).prepare m a =
      .ok (ts, locs, body)) :
    InlineFuseDriverBridge.exprCallsSatisfy (fun x => InlineFuseProof.isProgQName x = false) ts body := by
  simp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
    cases hlm : Aiur.lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok c =>
      rw [hlm] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
  | some key =>
    rw [hof] at hprep; dsimp only at hprep
    cases hpf : InlineFuseProof.isProgQName key.name with
    | true => simp only [hpf, Bool.true_or, ↓reduceIte] at hprep; cases hprep
    | false =>
      cases hsf0 : skip.contains key.name with
      | true => simp only [hsf0, Bool.or_true, ↓reduceIte] at hprep; cases hprep
      | false =>
        simp only [hpf, hsf0, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hprep
        simp only [Source.world, sourceWorld] at hprep
        cases hsf : s.program.sourceFunction? m with
        | none =>
          rw [hsf] at hprep
          simp only [bind, Except.bind, pure, Except.pure] at hprep
          cases hlm : Aiur.lookupMap s.tables m a with
          | error _ => rw [hlm] at hprep; cases hprep
          | ok c =>
            rw [hlm] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
        | some sf =>
          rw [hsf] at hprep
          simp only [SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ :=
              InlineFuseDriverBridge.sourceFunction?_eq_some hsf
            rw [hof] at hof'; cases hof'; subst hsfEq
            have hmem := List.mem_of_find?_eq_some hfn
            have hname : sfn.name = key.name := by simpa using List.find?_some hfn
            have hall := List.all_eq_true.mp hlib sfn hmem
            rw [hname, hpf, hsf0] at hall
            simp only [Bool.false_or] at hall
            exact InlineFuseDriverBridge.exprCallsSatisfy_of_bool
              (fun _ cts hcb => by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb
                exact InlineFuseDriverBridge.isProgQName_instanceName_false tenv cts hcb.1)
              hall
          · cases hprep

/-- Exact-depth equality transport (`virtualOrigWorld` → `wOpt`) on the shared call-closed subworld
`subworldPred subNames` (all non-`Prog` library functions AND all 21 non-`f13` bound functions +
their `_ixvm_*` helpers). -/
theorem evalFnN_virtualOrigWorld_to_wOpt {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hPred : subworldPred subNames nm)
    (ev : EvalFnN (virtualOrigWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec?) depth nm args h r h') :
    EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) depth nm args h r h' := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorld wOpt lpOrig d boundNames f13Spec?
  simp only [checkProgSubClosed, Bool.and_eq_true] at hSubClosed
  obtain ⟨hNotExclAll, hFnsSub⟩ := hSubClosed
  have hPrepEq : ∀ m a, subworldPred subNames m → wOrig.prepare m a = wOpt.prepare m a := by
    intro m a hm
    rcases hm with hnp | hsub
    · exact virtualOrigWorld_prepare_nonProg wOpt lpOrig d boundNames f13Spec? hnp a
    · have hne := List.all_eq_true.mp hNotExclAll m (List.contains_iff_mem.mp hsub)
      simp only [Bool.not_eq_true'] at hne
      exact virtualOrigWorld_prepare_other wOpt lpOrig d boundNames f13Spec? hne a
  refine InlineFuseDriverBridge.evalFnN_transfer_closed (P := subworldPred subNames)
    (sameAuxWorld_virtualOrigWorld wOpt lpOrig d boundNames f13Spec?)
    (fun m a res hm hp => by rwa [hPrepEq m a hm] at hp)
    (fun m a ts locs body hm hp => ?_) hPred ev
  rw [hPrepEq m a hm] at hp
  cases hnp : InlineFuseProof.isProgQName m with
  | false =>
    dsimp only [wOpt] at hp
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp a] at hp
    exact exprCallsSatisfy_mono (fun x hx => Or.inl hx)
      (stripProgAndSkipWorld_body_noProgCalls_se hlib hp)
  | true =>
    have hsub : subNames.contains m = true := by
      rcases hm with h1 | h2
      · rw [hnp] at h1; cases h1
      · exact h2
    dsimp only [wOpt] at hp
    simp only [InlineFuseDriverBridge.unfusedWorldExcept, InlineFuseProof.overlayWorld] at hp
    cases hf : fnsRun.find? (fun f => qualified f.name == m) with
    | some f =>
      rw [hf] at hp; dsimp only at hp
      split at hp
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
        have hqEq : qualified f.name = m := beq_iff_eq.mp (by simpa using List.find?_some hf)
        have hSubF := List.all_eq_true.mp hFnsSub f hfMem
        rw [hqEq, hsub] at hSubF
        simp only [Bool.not_true, Bool.false_or] at hSubF
        have hMap : exprCallsInSub subNames (qualifyExprF F f.body) = true := by
          simpa [qualifyExprF, exprCallsInSub_map] using hSubF
        exact exprCallsInSub_to_exprCallsSatisfy hMap
      · cases hp
    | none =>
      rw [hf] at hp
      have hbad : (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world).prepare m a =
          .error (.unboundVariable m) := by
        have hnd : m.toList.head? ≠ some '$' := by
          intro hhd
          unfold InlineFuseProof.isProgQName at hnp
          cases hl : m.toList with
          | nil => rw [hl] at hhd; cases hhd
          | cons c cs =>
            rw [hl] at hhd hnp
            simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            simp [List.take] at hnp
        have hof : (Instance.ofSymbol m).toOption = some ⟨m, []⟩ := by
          cases hl : m.toList with
          | nil => simp [Instance.ofSymbol, hl, Except.toOption]
          | cons c cs =>
            rw [hl] at hnd
            have hc : c ≠ '$' := by simpa using hnd
            simp [Instance.ofSymbol, hl, hc, Except.toOption]
        simp [InlineFuseDriverBridge.stripProgAndSkipWorld, hof, hnp]
      rw [hbad] at hp; cases hp

/-- Exact-depth transport of non-`"Prog::"` calls from `virtualOrigWorld` all the way back to
`s.world`. -/
theorem evalFnN_virtualOrigWorld_nonProg_to_source {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (ev : EvalFnN (virtualOrigWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec?) depth nm args h r h') :
    EvalFnN s.world depth nm args h r h' :=
  InlineFuseDriverBridge.evalFnN_unfusedWorldExcept_to_source hlib fnsRun hnp
    (evalFnN_virtualOrigWorld_to_wOpt hlib hSubClosed (Or.inl hnp) ev)

theorem evalFn_virtualOrigWorld_nonProg_to_source {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (ev : EvalFn (virtualOrigWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec?) nm args h r h') :
    EvalFn s.world nm args h r h' := by
  obtain ⟨k, evN⟩ := EvalFnN.ofEvalFn ev
  exact (evalFnN_virtualOrigWorld_nonProg_to_source hlib hSubClosed hnp evN).toEvalFn

/-! ### 7.2 `BigLoweredWorld`, `Blake3LibraryWorld`, `Blake3Contracts`, & `U8FromFieldSpec` on `virtualOrigWorld` -/

/-- Discharge `BigLoweredWorld` for `virtualOrigWorld` directly from computable checks on `s`
and `lpOrig`! -/
theorem bigLoweredWorld_virtualOrigWorld (fc : FieldCompatible64 F)
    {skip : List String}
    {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
    {s : Generic.Source F} {fnsRun : List Fn}
    {d : DataByteListDesc} {f13Spec? : Option F13StageASpec} {subNames : List String}
    (htier : InlineFuseDriverBridge.checkTypedTier s lpOrig.tier = true)
    (hKp : plan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundFids.map funName)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d (boundFids.map funName) f13Spec? subNames = true) :
    BigLoweredWorld P cert sched lpOrig plan
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec?)
      boundFids := by
  have htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec?) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev => evalFn_virtualOrigWorld_nonProg_to_source hlib hSubClosed hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    apply InlineFuseDriverBridge.byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact TypedGadgets.byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply InlineFuseDriverBridge.u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
    exact Gadgets.U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply InlineFuseDriverBridge.u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2
  · intro hne
    apply BigNatChainBridge.kernelPrimContracts_transfer htr
    exact KernelPrimSpec.KernelPrimContracts.ofCheck fc.toFieldCompatible (hKp hne)
  · intro g hg hUnb
    have hNotIn : g.name ∉ boundFids.map funName := by
      intro hm
      obtain ⟨fid, hfid, heq⟩ := List.mem_map.mp hm
      exact (hUnb fid hfid).1 heq.symm
    exact virtualOrigWorld_hasFn_unbound _ lpOrig d (boundFids.map funName) f13Spec?
      hNdOrig hNoTS hF13InBound hg hNotIn

/-- Transfer `Blake3LibraryWorld` across any world `w2` that shares auxiliary fields with `w1`
and transfers all non-`"Prog::"` `prepare` and `EvalFn` calls back to `w1`. -/
theorem blake3LibraryWorld_transfer {w1 w2 : World F}
    (haux : InlineFuseProof.SameAuxWorld w2 w1)
    (hprep : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      w2.prepare nm args = .ok res → w1.prepare nm args = .ok res)
    (htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn w2 nm args h r h' → EvalFn w1 nm args h r h')
    (hlib : Blake3Spec.Blake3LibraryWorld w1) :
    Blake3Spec.Blake3LibraryWorld w2 := by
  have hfn : ∀ {nm ps body}, InlineFuseProof.isProgQName nm = false →
      WorldHasFn w1 nm ps body → WorldHasFn w2 nm ps body :=
    fun hnp hw args ts locs e hp => hw args ts locs e (hprep _ _ _ hnp hp)
  exact
    { maps :=
        { from_field := fun v h r h' ev => hlib.maps.from_field v h r h' (htr _ _ _ _ _ (by decide) ev)
          range_pair := fun v1 v2 h r h' ev => hlib.maps.range_pair v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor := fun v1 v2 h r h' ev => hlib.maps.raw_xor v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor_split4 := fun v1 v2 h r h' ev => hlib.maps.raw_xor_split4 v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor_split7 := fun v1 v2 h r h' ev => hlib.maps.raw_xor_split7 v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev) }
      constDepth_pos := haux.constDepth_eq ▸ hlib.constDepth_pos
      const_bytes := fun n hn => by rw [haux.constant_eq]; exact hlib.const_bytes n hn
      const_u32_zero := by rw [haux.constant_eq]; exact hlib.const_u32_zero
      u8_to_field := hfn (by decide) hlib.u8_to_field
      u8_from_fields := hfn (by decide) hlib.u8_from_fields
      u8_xor := hfn (by decide) hlib.u8_xor
      u8_xor_split4 := hfn (by decide) hlib.u8_xor_split4
      u8_xor_split7 := hfn (by decide) hlib.u8_xor_split7
      u8_xor_check_right := hfn (by decide) hlib.u8_xor_check_right
      u8_xor_split4_check_right := hfn (by decide) hlib.u8_xor_split4_check_right
      u8_xor_split7_check_right := hfn (by decide) hlib.u8_xor_split7_check_right
      u8_join4 := hfn (by decide) hlib.u8_join4
      u8_join7 := hfn (by decide) hlib.u8_join7
      u32_from_bytes := hfn (by decide) hlib.u32_from_bytes
      u32_to_bytes := hfn (by decide) hlib.u32_to_bytes
      u32_compact_field := hfn (by decide) hlib.u32_compact_field
      u32_compact := hfn (by decide) hlib.u32_compact
      u32_from_fields := hfn (by decide) hlib.u32_from_fields
      u32_add := hfn (by decide) hlib.u32_add
      u32_add3 := hfn (by decide) hlib.u32_add3
      u32_xor := hfn (by decide) hlib.u32_xor
      u32_rotr8 := hfn (by decide) hlib.u32_rotr8
      u32_rotr16 := hfn (by decide) hlib.u32_rotr16
      u32_xor_rotr7 := hfn (by decide) hlib.u32_xor_rotr7
      u32_xor_rotr12 := hfn (by decide) hlib.u32_xor_rotr12
      u32_add3_xor_rotr16 := hfn (by decide) hlib.u32_add3_xor_rotr16
      u32_add3_xor_rotr8 := hfn (by decide) hlib.u32_add3_xor_rotr8
      u32_add_xor_rotr12 := hfn (by decide) hlib.u32_add_xor_rotr12
      u32_add_xor_rotr7 := hfn (by decide) hlib.u32_add_xor_rotr7
      u64_is_zero := hfn (by decide) hlib.u64_is_zero
      u64_wrapping_succ := hfn (by decide) hlib.u64_wrapping_succ
      fields_is_zero := hfn (by decide) hlib.fields_is_zero
      blake3_iv := hfn (by decide) hlib.blake3_iv
      blake3_g_function := hfn (by decide) hlib.blake3_g_function
      blake3_compress_inner_j := hfn (by decide) hlib.blake3_compress_inner_j
      blake3_permute_state := hfn (by decide) hlib.blake3_permute_state
      blake3_compress_init := hfn (by decide) hlib.blake3_compress_init
      blake3_compress := hfn (by decide) hlib.blake3_compress
      blake3_take_block := hfn (by decide) hlib.blake3_take_block
      blake3_bytes_to_block := hfn (by decide) hlib.blake3_bytes_to_block
      blake3_pad_block := hfn (by decide) hlib.blake3_pad_block
      blake3_finish := hfn (by decide) hlib.blake3_finish
      blake3_compress_chunks := hfn (by decide) hlib.blake3_compress_chunks
      blake3_hash_blocks := hfn (by decide) hlib.blake3_hash_blocks
      blake3_next_layer := hfn (by decide) hlib.blake3_next_layer
      blake3_compress_layer := hfn (by decide) hlib.blake3_compress_layer
      blake3_hash := hfn (by decide) hlib.blake3_hash
      blake3_digest_bytes := hfn (by decide) hlib.blake3_digest_bytes
      blake3_address_to_fields := hfn (by decide) hlib.blake3_address_to_fields
      blake3_address_from_fields := hfn (by decide) hlib.blake3_address_from_fields
      blake3_verify_bytes_against := hfn (by decide) hlib.blake3_verify_bytes_against
      blake3_bytes_to_addr := hfn (by decide) hlib.blake3_bytes_to_addr
      blake3_pack_word := hfn (by decide) hlib.blake3_pack_word
      blake3_pack_digest := hfn (by decide) hlib.blake3_pack_digest }

theorem blake3LibraryWorld_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    Blake3Spec.Blake3LibraryWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) :=
  blake3LibraryWorld_transfer
    (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun)
    (fun _ _ _ hnp hp => unfusedWorldExcept_prepare_nonProg_sub hnp hp)
    (fun _ _ _ _ _ hnp ev => InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fnsRun hnp ev)
    hb3

theorem blake3LibraryWorld_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    Blake3Spec.Blake3LibraryWorld
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?) :=
  blake3LibraryWorld_transfer
    ((sameAuxWorld_virtualOrigWorld _ _ _ _ _).trans
      (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun))
    (fun _ _ _ hnp hp => by
      rw [virtualOrigWorld_prepare_nonProg _ lpOrig d boundNames f13Spec? hnp] at hp
      exact unfusedWorldExcept_prepare_nonProg_sub hnp hp)
    (fun _ _ _ _ _ hnp ev => evalFn_virtualOrigWorld_nonProg_to_source hlib hSubClosed hnp ev)
    hb3

theorem u8FromFieldSpec_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hSkipU8 : skip.contains "UInt8::from_field" = false)
    (hU8Map : checkU8FromFieldMap s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    U8FromFieldSpec
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?) := by
  refine U8FromFieldSpec.of_prepare_and_lib (u8FromFieldSpec_of_check hU8Map hb3) (fun b => ?_)
    (blake3LibraryWorld_virtualOrigWorld hlib hSubClosed hb3)
  rw [virtualOrigWorld_prepare_nonProg _ lpOrig d boundNames f13Spec? (by decide),
      ← InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_nonProg skip s.world fnsRun (by decide),
      InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped
        skip s.world (by decide) hSkipU8]

/-! ### 7.3 `WorldRelAgreeOn wOpt virtualOrigWorld` & `StreamWorldBridgeN` Assembly -/

omit [Field F] [DecidableEq F] in
private theorem wellFormed_eq_of_heapValRel_se {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} :
    ∀ {v1 v2 : SourceValue F}, HeapValRel h1 h2 v1 v2 →
      Generic.wellFormed enums v1 = Generic.wellFormed enums v2
  | _, _, .field _ => rfl
  | _, _, .ptr _ _ _ _ _ => by simp [Generic.wellFormed]
  | _, _, .tuple items => by
    simp only [Generic.wellFormed]
    have go : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys →
        (∀ a ∈ xs, ∀ b, HeapValRel h1 h2 a b → Generic.wellFormed enums a = Generic.wellFormed enums b) →
        (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
      intro xs ys hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq]
        rw [ih _ List.mem_cons_self _ hd, ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
    exact go items (fun _ _ _ h => wellFormed_eq_of_heapValRel_se h)
  | _, _, .construct items => by
    simp only [Generic.wellFormed]
    have hty : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys → xs.map Value.type = ys.map Value.type := by
      intro xs ys hfl
      induction hfl with
      | nil => rfl
      | cons hd _ ihr => simp [hd.type_eq, ihr]
    have hwf : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys →
        (∀ a ∈ xs, ∀ b, HeapValRel h1 h2 a b → Generic.wellFormed enums a = Generic.wellFormed enums b) →
        (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
      intro xs ys hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq]
        rw [ih _ List.mem_cons_self _ hd, ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
    cases enums _ >>= fun d => d.constructors.find? _ with
    | none => rfl
    | some ctor =>
      rw [hty items, hwf items (fun _ _ _ h => wellFormed_eq_of_heapValRel_se h)]
termination_by v1 _ _ => sizeOf v1
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem pointerFree_of_toConstant?_some_se :
    ∀ {v : SourceValue F} {c : Constant F}, v.toConstant? = some c → v.pointerFree = true
  | .field _, _, _ => by simp [Value.pointerFree]
  | .ptr _ _, _, h => by simp [Value.toConstant?] at h
  | .tuple xs, _, h => by
    simp only [Value.toConstant?] at h
    cases hmapM : xs.mapM Value.toConstant? with
    | none => rw [hmapM] at h; cases h
    | some cs =>
      simp only [Value.pointerFree]
      have go : ∀ {ys : List (SourceValue F)} {ds : List (Constant F)},
          (∀ y ∈ ys, ∀ d, y.toConstant? = some d → y.pointerFree = true) →
          ys.mapM Value.toConstant? = some ds →
          (ys.map Value.pointerFree).all id = true := by
        intro ys ds ih hm
        induction ys generalizing ds with
        | nil => rfl
        | cons y rest ihr =>
          simp only [List.mapM_cons, bind, Option.bind, pure] at hm
          cases h1 : y.toConstant? with
          | none => rw [h1] at hm; cases hm
          | some d1 =>
            rw [h1] at hm; dsimp only at hm
            cases h2 : rest.mapM Value.toConstant? with
            | none => rw [h2] at hm; cases hm
            | some ds' =>
              rw [h2] at hm; simp only [Option.some.injEq] at hm; subst hm
              simp [ih y List.mem_cons_self d1 h1, ihr (fun z hz => ih z (List.mem_cons_of_mem _ hz)) h2]
      exact go (fun y hy _ hd =>
        have _ := List.sizeOf_lt_of_mem hy
        pointerFree_of_toConstant?_some_se hd) hmapM
  | .construct _ _ xs, _, h => by
    simp only [Value.toConstant?] at h
    cases hmapM : xs.mapM Value.toConstant? with
    | none => rw [hmapM] at h; cases h
    | some cs =>
      simp only [Value.pointerFree]
      have go : ∀ {ys : List (SourceValue F)} {ds : List (Constant F)},
          (∀ y ∈ ys, ∀ d, y.toConstant? = some d → y.pointerFree = true) →
          ys.mapM Value.toConstant? = some ds →
          (ys.map Value.pointerFree).all id = true := by
        intro ys ds ih hm
        induction ys generalizing ds with
        | nil => rfl
        | cons y rest ihr =>
          simp only [List.mapM_cons, bind, Option.bind, pure] at hm
          cases h1 : y.toConstant? with
          | none => rw [h1] at hm; cases hm
          | some d1 =>
            rw [h1] at hm; dsimp only at hm
            cases h2 : rest.mapM Value.toConstant? with
            | none => rw [h2] at hm; cases hm
            | some ds' =>
              rw [h2] at hm; simp only [Option.some.injEq] at hm; subst hm
              simp [ih y List.mem_cons_self d1 h1, ihr (fun z hz => ih z (List.mem_cons_of_mem _ hz)) h2]
      exact go (fun y hy _ hd =>
        have _ := List.sizeOf_lt_of_mem hy
        pointerFree_of_toConstant?_some_se hd) hmapM
termination_by v _ _ => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem envRel_zip_se {h1 h2 : Heap F} :
    ∀ {ps : List String} {xs ys : List (SourceValue F)},
      List.Forall₂ (HeapValRel h1 h2) xs ys →
      EnvRel h1 h2 (ps.zip xs) (ps.zip ys)
  | [], _, _, _ => .nil
  | _ :: _, [], [], .nil => .nil
  | _ :: _ps, _ :: _, _ :: _, .cons hd tl => .cons ⟨rfl, hd⟩ (envRel_zip_se tl)

omit [Field F] [DecidableEq F] in
private theorem map_type_eq_of_heapValRel_list_se {h1 h2 : Heap F}
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    xs.map Value.type = ys.map Value.type := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [hd.type_eq, ih]

omit [Field F] [DecidableEq F] in
private theorem map_wellFormed_eq_of_heapValRel_list_se {h1 h2 : Heap F}
    (enum? : String → Option Aiur.EnumDecl)
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    (xs.map (Generic.wellFormed enum?)).all id =
    (ys.map (Generic.wellFormed enum?)).all id := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    rw [wellFormed_eq_of_heapValRel_se hd, ih]

omit [Field F] [DecidableEq F] in
private theorem eq_of_heapValRel_list_pointerFree_se {h1 h2 : Heap F}
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys)
    (hpf : (xs.map Value.pointerFree).all id = true) : xs = ys := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hpf
    rw [hd.eq_of_pointerFree hpf.1, ih hpf.2]

/-- Construct `WorldRelAgreeOn wOpt virtualOrigWorld (subworldPred subNames)` from
`checkLibNoProgCallsExcept` and `checkProgSubClosed`. -/
theorem worldRelAgreeOn_wOpt_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true) :
    WorldRelAgreeOn
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?)
      (subworldPred subNames) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorld wOpt lpOrig d boundNames f13Spec?
  simp only [checkProgSubClosed, Bool.and_eq_true] at hSubClosed
  obtain ⟨hNotExclAll, hFnsSub⟩ := hSubClosed
  have hPrepEq : ∀ m a, subworldPred subNames m → wOrig.prepare m a = wOpt.prepare m a := by
    intro m a hm
    rcases hm with hnp | hsub
    · exact virtualOrigWorld_prepare_nonProg wOpt lpOrig d boundNames f13Spec? hnp a
    · have hne := List.all_eq_true.mp hNotExclAll m (List.contains_iff_mem.mp hsub)
      simp only [Bool.not_eq_true'] at hne
      exact virtualOrigWorld_prepare_other wOpt lpOrig d boundNames f13Spec? hne a
  refine ⟨fun _ _ h => h, fun _ _ _ h => h, Nat.le_refl _, ?_⟩
  intro nm h1 h2 args1 args2 types locals1 body hPred hArgs hprep1
  rw [hPrepEq nm args2 hPred]
  cases hnp : InlineFuseProof.isProgQName nm with
  | false =>
    dsimp only [wOpt] at hprep1 ⊢
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args1] at hprep1
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args2]
    have hClosed : ExprPredClosed (subworldPred subNames) types body :=
      exprCallsSatisfy_to_exprPredClosed (fun x hx => Or.inl hx)
        (stripProgAndSkipWorld_body_noProgCalls_se hlib hprep1)
    refine ⟨hClosed, ?_⟩
    simp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at hprep1 ⊢
    have hSrcRel : ∀ {hprepS : s.world.prepare nm args1 = .ok (types, locals1, body)},
        ∃ locals2, EnvRel h1 h2 locals1 locals2 ∧
          s.world.prepare nm args2 = .ok (types, locals2, body) := by
      intro hprepS
      cases hsf : s.program.sourceFunction? nm with
      | some sfn =>
        simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS ⊢
        split at hprepS
        · next hcond =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
          obtain ⟨rfl, rfl, rfl⟩ := hprepS
          have hTypesEq : args1.map Value.type = args2.map Value.type :=
            map_type_eq_of_heapValRel_list_se hArgs
          have hWfEq : (args1.map (Generic.wellFormed s.program.enum?)).all id =
              (args2.map (Generic.wellFormed s.program.enum?)).all id :=
            map_wellFormed_eq_of_heapValRel_list_se s.program.enum? hArgs
          have hcond2 : sfn.params.map Prod.snd = args2.map Value.type ∧
              (args2.map (Generic.wellFormed s.program.enum?)).all id = true :=
            ⟨hcond.1.trans hTypesEq, hWfEq ▸ hcond.2⟩
          simp only [hcond2]
          exact ⟨(sfn.params.map Prod.fst).zip args2, envRel_zip_se hArgs, rfl⟩
        · cases hprepS
      | none =>
        simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS ⊢
        cases hlm : Aiur.lookupMap s.tables nm args1 with
        | error _ => rw [hlm] at hprepS; cases hprepS
        | ok c =>
          rw [hlm] at hprepS
          simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
          obtain ⟨rfl, rfl, rfl⟩ := hprepS
          obtain ⟨_, key, _, _, _, hConst, _, _⟩ := Aiur.lookupMap_spec hlm
          have hPfAll : (Value.tuple args1).pointerFree = true :=
            pointerFree_of_toConstant?_some_se hConst
          simp only [Value.pointerFree] at hPfAll
          have hEqArgs : args1 = args2 :=
            eq_of_heapValRel_list_pointerFree_se hArgs hPfAll
          rw [← hEqArgs, hlm]
          exact ⟨[], .nil, rfl⟩
    cases hof : (Instance.ofSymbol nm).toOption with
    | none =>
      rw [hof] at hprep1; exact hSrcRel (hprepS := hprep1)
    | some key =>
      rw [hof] at hprep1; dsimp only at hprep1 ⊢
      cases hbad : InlineFuseProof.isProgQName key.name || skip.contains key.name with
      | true => rw [hbad] at hprep1; simp at hprep1
      | false =>
        rw [hbad] at hprep1; simp only [Bool.false_eq_true, ↓reduceIte] at hprep1 ⊢
        exact hSrcRel (hprepS := hprep1)
  | true =>
    have hsub : subNames.contains nm = true := by
      rcases hPred with h1 | h2
      · rw [hnp] at h1; cases h1
      · exact h2
    dsimp only [wOpt] at hprep1 ⊢
    simp only [InlineFuseDriverBridge.unfusedWorldExcept, InlineFuseProof.overlayWorld] at hprep1 ⊢
    cases hf : fnsRun.find? (fun f => qualified f.name == nm) with
    | some f =>
      rw [hf] at hprep1; dsimp only at hprep1 ⊢
      split at hprep1
      · next hlen =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hprep1
        obtain ⟨rfl, rfl, rfl⟩ := hprep1
        have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
        have hqEq : qualified f.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
        have hSubF := List.all_eq_true.mp hFnsSub f hfMem
        rw [hqEq, hsub] at hSubF
        simp only [Bool.not_true, Bool.false_or] at hSubF
        have hMap : exprCallsInSub subNames (qualifyExprF F f.body) = true := by
          simpa [qualifyExprF, exprCallsInSub_map] using hSubF
        have hlen2 : (args2.length == f.params.length) = true := by
          rw [← hArgs.length_eq]; exact hlen
        refine ⟨exprCallsInSub_to_exprPredClosed hMap, (f.params.map Prod.fst).zip args2,
          envRel_zip_se hArgs, by simp [hlen2]⟩
      · cases hprep1
    | none =>
      rw [hf] at hprep1
      have hnd : nm.toList.head? ≠ some '$' := by
        intro hhd
        unfold InlineFuseProof.isProgQName at hnp
        cases hl : nm.toList with
        | nil => rw [hl] at hhd; cases hhd
        | cons c cs =>
          rw [hl] at hhd hnp
          simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          simp [List.take] at hnp
      have hof : (Instance.ofSymbol nm).toOption = some ⟨nm, []⟩ := by
        cases hl : nm.toList with
        | nil => simp [Instance.ofSymbol, hl, Except.toOption]
        | cons c cs =>
          rw [hl] at hnd
          have hc : c ≠ '$' := by simpa using hnd
          simp [Instance.ofSymbol, hl, hc, Except.toOption]
      simp [InlineFuseDriverBridge.stripProgAndSkipWorld, hof, hnp] at hprep1

/-- Decidable predicate that `cert.lookup nm` certifies `ValNoStreamOrD` unconditionally. -/
def retCertUncondSafe (cert : List (String × RetSafety)) (nm : String) : Bool :=
  match cert.lookup nm with
  | some (.uncond sh) | some (.both sh) => sh.isSafe
  | _ => false

/-- Decidable check that `f13Spec` matches the `f13` (`blake3.hash_words`) function in `lpOrig`
and its zero-copy Stage-A rewritten body in `fnsRun`. -/
def checkF13StageA (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (closed boundNames : List String)
    (cert : List (String × RetSafety)) (spec : F13StageASpec) : Bool :=
  boundNames.contains spec.fnName &&
  (spec.fnName != virtualToStream64Name d) &&
  (spec.dOut.enumName != d.enumName) &&
  !hasDoubleColon spec.dOut.enumName.toList &&
  !spec.dOut.enumName.toList.contains '$' &&
  retCertUncondSafe cert "Blake3::pack_digest" &&
  (match lpOrig.program.functions.find? (·.name == spec.fnName) with
   | none => false
   | some fOrig =>
     (fOrig.params == [(spec.argNm, .named d.enumName [])]) &&
     absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums fOrig.result)) &&
  (match fnsRun.find? (·.name == spec.fnName) with
   | none => false
   | some fRun =>
     (fRun.params.map Prod.fst == [spec.argNm]) &&
     (fRun.body == letE "_b3_ws"
       (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE spec.argNm]])
       (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")))

/-- Decidable check that every non-`f13` bound function in `lpOrig` is `D`-free on all params
and result, lies in `subNames`, and is certified `ValNoStreamOrD`-returning in `cert`. -/
def checkBoundNonF13StageA (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (closed boundNames subNames : List String) (cert : List (String × RetSafety))
    (f13Spec? : Option F13StageASpec) : Bool :=
  lpOrig.program.functions.all fun f =>
    if !boundNames.contains f.name then true
    else if (match f13Spec? with | some spec => f.name == spec.fnName | none => false) then true
    else
      absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) &&
      absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) &&
      subNames.contains (qualified f.name) &&
      retCertGuaranteesNoD cert (qualified f.name)

/-- Collect all external (non-`Prog`, `::`-qualified) call targets appearing in unbound functions
of `lpOrig.program.functions`. -/
def collectStageAExtCalls (lpOrig : LoweredProgram) (boundNames : List String) : List String :=
  goFns lpOrig.program.functions []
where
  addUniq (nm : String) (acc : List String) : List String :=
    if acc.contains nm then acc else nm :: acc
  goExpr : Expr → List String → List String
    | .literal _, acc | .var _, acc | .global _ _, acc => acc
    | .tuple xs, acc | .array xs, acc | .construct _ _ _ xs, acc | .constructAs _ _ _ xs, acc
    | .record _ xs, acc | .update _ xs, acc | .builtin _ xs, acc => goList xs acc
    | .repeat v _, acc | .index v _, acc | .slice v _ _, acc | .member v _, acc | .project v _, acc
    | .store v, acc | .load v, acc | .hint _ v _, acc | .neg v, acc | .control _ v, acc => goExpr v acc
    | .letValue _ v b, acc | .binary _ v b, acc => goExpr b (goExpr v acc)
    | .call nm _ xs, acc =>
      let acc' :=
        if hasDoubleColon nm.toList && !isProgQualified nm then addUniq nm acc else acc
      goList xs acc'
    | .matchValue s arms, acc => goArms arms (goExpr s acc)
  goList : List Expr → List String → List String
    | [], acc => acc
    | x :: xs, acc => goList xs (goExpr x acc)
  goArms : List (Pat × Expr) → List String → List String
    | [], acc => acc
    | (_, b) :: rest, acc => goArms rest (goExpr b acc)
  goFns : List Fn → List String → List String
    | [], acc => acc
    | f :: rest, acc =>
      if boundNames.contains f.name then goFns rest acc
      else goFns rest (goExpr f.body acc)

/-- Auto-discover the Stage-A `f13` (`blake3.hash_words`) spec in `(lpOrig, fnsRun)` (if any
bound function has the Stage-A zero-copy `Blake3::pack_digest (Blake3::hash arg)` body on
`d.enumName`). -/
def discoverF13StageASpec? (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) : Option F13StageASpec :=
  lpOrig.program.functions.findSome? fun fOrig =>
    if !boundNames.contains fOrig.name then none
    else
      match fOrig.params with
      | [(argNm, .named en [])] =>
        if en != d.enumName then none
        else
          match fnsRun.find? (·.name == fOrig.name) with
          | none => none
          | some fRun =>
            match fRun.body with
            | .letValue (.bind "_b3_ws")
                (.call "Blake3::pack_digest" (some [])
                  [.call "Blake3::hash" (some []) [.var a]])
                (.construct dOutNm (some []) mkCtor _) =>
              if a == argNm then
                some { fnName := fOrig.name, argNm := argNm,
                       dOut := { enumName := dOutNm, mkCtor := mkCtor } }
              else none
            | _ => none
      | _ => none

/-- Full decidable Stage-A bridge checker verifying every hypothesis needed to construct
`StreamWorldBridgeN`, `BigLoweredWorld`, `Blake3LibraryWorld`, `U8FromFieldSpec`, and
`BigBoundHookBelow` on `virtualOrigWorld` (zero open side-conditions). -/
def checkStreamElimStageABridge (s : Generic.Source F) (skip : List String)
    (lpOrig : LoweredProgram) (fnsRun : List Fn) (d : DataByteListDesc)
    (boundNames closed extSet subNames : List String)
    (cert : List (String × RetSafety)) (f13Spec? : Option F13StageASpec) : Bool :=
  canElimByteList d lpOrig.program &&
  enumClosureNoD d lpOrig.program.enums closed &&
  decide (lpOrig.program.functions.map (·.name)).Nodup &&
  decide (fnsRun.map (·.name)).Nodup &&
  lpOrig.program.functions.all (fun f => f.name != virtualToStream64Name d) &&
  lpOrig.program.functions.all (fun f =>
    boundNames.contains f.name || exprHintsFieldOnly extSet f.body) &&
  extSet.all (fun nm => retCertGuaranteesNoD cert nm) &&
  checkCombinedRetSafetyMap s fnsRun d cert &&
  checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames &&
  checkBoundNonF13StageA lpOrig d closed boundNames subNames cert f13Spec? &&
  (match f13Spec? with
   | none => true
   | some spec => checkF13StageA lpOrig fnsRun d closed boundNames cert spec) &&
  checkU8FromFieldMap s &&
  !skip.contains "UInt8::from_field"

/-- Compute all Stage-A certificate witnesses `(closed, extSet, subNames, cert, f13Spec?)`
deterministically from `(s, lpOrig, fnsRun, d, boundNames)` (verified independently by the
decidable checker `checkStreamElimStageABridge`). -/
def computeStageAWitnesses (s : Generic.Source F) (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) :
    List String × List String × List String × List (String × RetSafety) × Option F13StageASpec :=
  let closed := computeNoDEnums d lpOrig.program.enums
  let extSet := collectStageAExtCalls lpOrig boundNames
  let f13Spec? := discoverF13StageASpec? lpOrig fnsRun d boundNames
  let nonF13BoundQ : List String :=
    (boundNames.filter fun nm =>
      match f13Spec? with | some spec => nm != spec.fnName | none => true).map qualified
  let subNames := collectProgSubNames fnsRun nonF13BoundQ
  let certSeeds := "Blake3::pack_digest" :: (extSet ++ nonF13BoundQ)
  let cert := computeCombinedRetSafetyMap s fnsRun d certSeeds
  (closed, extSet, subNames, cert, f13Spec?)

private theorem isProgQName_false_of_not_isProgQualified {nm : String}
    (h : !isProgQualified nm = true) : InlineFuseProof.isProgQName nm = false := by
  cases hq : InlineFuseProof.isProgQName nm with
  | false => rfl
  | true =>
    have hEq : isProgQualified nm = true := by
      unfold isProgQualified
      unfold InlineFuseProof.isProgQName at hq
      simpa [moduleName, String.toList_append] using hq
    rw [hEq] at h; cases h

/-- **Main Stage-A `StreamWorldBridgeN` Constructor (`streamWorldBridgeN_of_virtualOrigWorld`):**
constructs `StreamWorldBridgeN lpOrig.program d closed boundNames extSet wOpt wOrig` directly
from `checkStreamElimStageABridge = true`, `checkLibNoProgCallsExcept`, `IxVMIOWorld wOpt`,
`Blake3LibraryWorld s.world`, and the rewritten unbound-function inclusion `hRunSubStream`! -/
theorem streamWorldBridgeN_of_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn} {d : DataByteListDesc}
    {boundNames closed extSet subNames : List String}
    {cert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    (hStageA : checkStreamElimStageABridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames cert f13Spec? = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hixOpt : IxVMIOWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
    (hb3S : Blake3Spec.Blake3LibraryWorld s.world)
    (hRunSubStream : ∀ f ∈ lpOrig.program.functions, f.name ∉ boundNames →
      rewriteByteListFn d f ∈ fnsRun) :
    StreamWorldBridgeN lpOrig.program d closed boundNames extSet
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorld wOpt lpOrig d boundNames f13Spec?
  unfold checkStreamElimStageABridge at hStageA
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hStageA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hElig, hClosed⟩, hNdOrig⟩, hNdRun⟩, hNoTSB⟩, hHintsB⟩, hExtSafeB⟩,
    hCertChk⟩, hSubClosed⟩, hNonF13⟩, hF13Chk⟩, hU8Map⟩, hSkipU8⟩ := hStageA
  have hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d := fun f hf =>
    bne_iff_ne.mp (List.all_eq_true.mp hNoTSB f hf)
  have hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames := by
    intro spec hsp
    rw [hsp] at hF13Chk
    unfold checkF13StageA at hF13Chk
    simp only [Bool.and_eq_true] at hF13Chk
    exact List.contains_iff_mem.mp hF13Chk.1.1.1.1.1.1.1
  have hAgree : WorldRelAgreeOn wOpt wOrig (subworldPred subNames) :=
    worldRelAgreeOn_wOpt_virtualOrigWorld hlib hSubClosed
  have hHasRun := InlineFuseProof.overlayWorld_hasFns
    (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world) hNdRun
  have hNeCtor : d.nilCtor ≠ d.consCtor := by
    have hE := hElig
    simp only [canElimByteList, Bool.and_eq_true, bne_iff_ne] at hE
    exact hE.1.1.1.1.1.1.1.1.2
  have hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true := by
    have hE := hElig
    simp only [canElimByteList, Bool.and_eq_true, beq_iff_eq] at hE
    have hDesc := hE.1.1.1.1.1.1.1.1.1.1
    unfold findDataByteListDesc at hDesc
    dsimp only at hDesc
    cases hEn : lpOrig.program.enums.find? (·.name == d.enumName) with
    | none => rw [hEn] at hDesc; simp at hDesc
    | some ed =>
      exact List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hEn,
        by simpa using List.find?_some hEn⟩
  refine
    { elig := hElig
      enumClosed := hClosed
      hintsFieldOnly := fun f hf hUnb => by
        have h := List.all_eq_true.mp hHintsB f hf
        rcases (Bool.or_eq_true _ _).mp h with hc | hh
        · exact False.elim (hUnb (List.contains_iff_mem.mp hc))
        · exact hh
      ixvm := hixOpt
      progOpt := fun f hf hUnb => by
        have hMem := hRunSubStream f hf hUnb
        have hwf : WorldHasFn wOpt (qualified (rewriteByteListFn d f).name)
            ((rewriteByteListFn d f).params.map Prod.fst)
            (qualifyExprF F (rewriteByteListFn d f).body) := hHasRun (rewriteByteListFn d f) hMem
        have hNmEq : (rewriteByteListFn d f).name = f.name := rfl
        have hPsEq : (rewriteByteListFn d f).params.map Prod.fst = f.params.map Prod.fst := by
          simp [rewriteByteListFn]
        simpa only [hNmEq, hPsEq] using hwf
      progOrig := fun f hf hUnb _ _ _ argsOrig hRelArgs hTyArgs => by
        have hlen : argsOrig.length = f.params.length := by
          have h1 := hRelArgs.length_eq
          have h2 := hTyArgs.length_eq
          have h3 : (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)).length = f.params.length := by
            let rec aux : ∀ xs : List Lower.Ty, (absTyOfLowerList lpOrig.program.enums xs).length = xs.length
              | [] => rfl
              | _ :: rest => congrArg Nat.succ (aux rest)
            rw [aux, List.length_map]
          omega
        exact virtualOrigWorld_prepare_unbound wOpt lpOrig d boundNames f13Spec?
          hNdOrig hNoTS hF13InBound hf hUnb hlen
      bound_call := ?_
      hint_typed := ?_
      ext_call := ?_ }
  · intro f hf hBound d' argsOpt argsOrig hOpt hOpt' hOrig rOpt hRelArgs hTyArgs hsh evOpt
    by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ f.name = spec.fnName
    · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
      rw [hsp] at hF13Chk
      unfold checkF13StageA at hF13Chk
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hF13Chk
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hneTS⟩, hOutNeD⟩, hNoColOut⟩, hOutNoDol⟩, hPackSafe⟩, hOrigMatch⟩, hRunMatch⟩ := hF13Chk
      have hFindOrig : lpOrig.program.functions.find? (·.name == spec.fnName) = some f := by
        rw [← hfnEq]
        exact find?_eq_some_of_mem_nodup_se (key := (·.name)) hNdOrig hf
      rw [hFindOrig] at hOrigMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hOrigMatch
      obtain ⟨hParamsEq, hResNoD⟩ := hOrigMatch
      cases hFindRun : fnsRun.find? (·.name == spec.fnName) with
      | none => rw [hFindRun] at hRunMatch; cases hRunMatch
      | some fRun =>
        rw [hFindRun] at hRunMatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hRunMatch
        obtain ⟨hRunPs, hRunBody⟩ := hRunMatch
        have hRunMem : fRun ∈ fnsRun := List.mem_of_find?_eq_some hFindRun
        have hRunNm : fRun.name = spec.fnName := beq_iff_eq.mp (by simpa using List.find?_some hFindRun)
        have hwfOpt : WorldHasFn wOpt (qualified spec.fnName) [spec.argNm]
            (.letValue (.bind "_b3_ws")
              (.call "Blake3::pack_digest" (some [])
                [.call "Blake3::hash" (some []) [.var spec.argNm]])
              (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws"))) := by
          have hwf0 := hHasRun fRun hRunMem
          rw [hRunNm, hRunPs, hRunBody] at hwf0
          have hBodyQ : qualifyExprF F (letE "_b3_ws"
                (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE spec.argNm]])
                (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) =
              .letValue (.bind "_b3_ws")
                (.call "Blake3::pack_digest" (some [])
                  [.call "Blake3::hash" (some []) [.var spec.argNm]])
                (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) := by
            have hq1 : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := by decide
            have hq2 : qualifyName "Blake3::hash" = "Blake3::hash" := by decide
            simp [letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Pattern.map,
              Aiur.Generic.Expr.map, hq1, hq2]
          dsimp only [wOpt]
          rw [InlineFuseDriverBridge.unfusedWorldExcept]
          simpa only [hBodyQ] using hwf0
        rw [hParamsEq] at hTyArgs
        simp only [List.map_cons, List.map_nil, absTyOfLowerList,
          absTyOfLower_named_of_any_se hEnAnyD] at hTyArgs
        cases hTyArgs with | cons hTy0 hTyRest =>
        cases hTyRest
        cases hRelArgs with | cons hRel0 hRelRest =>
        cases hRelRest
        rw [hfnEq] at evOpt ⊢
        have hQNeOut : qualified spec.dOut.enumName ≠ qualified d.enumName ∧
            qualified spec.dOut.enumName ≠ Blake3Spec.byteStreamEnum := by
          have hneQ : spec.dOut.enumName ≠ qualified d.enumName := by
            intro h; have hcol := congrArg (fun s => hasDoubleColon s.toList) h
            have hQCol : hasDoubleColon (qualified d.enumName).toList = true := by
              simp [qualified, moduleName, String.toList_append, hasDoubleColon]
            rw [hNoColOut, hQCol] at hcol; cases hcol
          have h := qualifyName_ne_of_safe_se hOutNeD hneQ hOutNoDol
          simpa [qualifyName_eq_qualified_of_noColon_se hNoColOut] using h
        have hPackNoD : ∀ dP v h r h',
            EvalFnN wOpt dP "Blake3::pack_digest" [v] h r h' → ValNoStreamOrD d h' r := by
          intro dP v h r h' evP
          have hRet := evalFnN_ret_shape_unfusedWorldExcept (skip := skip) hCertChk dP evP
          unfold retCertUncondSafe at hPackSafe
          cases hlu : cert.lookup "Blake3::pack_digest" with
          | none => rw [hlu] at hPackSafe; cases hPackSafe
          | some rs =>
            rw [hlu] at hPackSafe
            cases rs with
            | none | cond => cases hPackSafe
            | uncond sh => exact (hRet.1 sh (Or.inl hlu)).toNoStreamOrD hPackSafe
            | both sh => exact (hRet.1 sh (Or.inr hlu)).toNoStreamOrD hPackSafe
        obtain ⟨rOrig, hOrig', extOpt, extOrig, hRelR, hTyR, hsh', evOrig⟩ :=
          bound_call_blake3_hash_words hNeCtor hNoColOut hQNeOut.1 hQNeOut.2 hResNoD hwfOpt
            (fun v => by
              rw [hsp]
              exact virtualOrigWorld_prepare_f13 wOpt lpOrig d boundNames spec hneTS v)
            (fun v => virtualOrigWorld_prepare_toStream64 wOpt lpOrig d boundNames f13Spec? v)
            (blake3LibraryWorld_unfusedWorldExcept hlib hb3S)
            (u8FromFieldSpec_virtualOrigWorld hSkipU8 hU8Map hlib hSubClosed hb3S)
            hAgree (Or.inl (by decide)) (Or.inl (by decide)) hPackNoD hRel0 hTy0 hsh evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hRelR, hTyR, hsh'⟩
    · have hCond := List.all_eq_true.mp hNonF13 f hf
      have hBCont : boundNames.contains f.name = true := List.contains_iff_mem.mpr hBound
      have hCondParts :
          absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) = true ∧
          absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) = true ∧
          subNames.contains (qualified f.name) = true ∧
          retCertGuaranteesNoD cert (qualified f.name) = true := by
        cases hsp : f13Spec? with
        | none =>
          rw [hsp] at hCond
          simp only [hBCont, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hCond
          exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        | some spec =>
          rw [hsp] at hCond
          have hne : f.name ≠ spec.fnName := fun heq => hIsF13 ⟨spec, hsp, heq⟩
          simp only [hBCont, beq_eq_false_iff_ne.mpr hne, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Bool.and_eq_true] at hCond
          exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
      obtain ⟨hParamsNoD, hResNoD, hSubF, hCertF⟩ := hCondParts
      have hArgsNoD : ∀ a ∈ argsOpt, ValNoStreamOrD d hOpt a := by
        have aux : ∀ {ts : List ByteListAbsTy} {vs : List (SourceValue F)},
            absTyNoDClosedList d closed ts = true →
            List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt) ts vs →
            ∀ v ∈ vs, ValNoStreamOrD d hOpt v := by
          intro ts vs hts hfl
          induction hfl with
          | nil => intro _ hm; cases hm
          | cons hd _ ih =>
            simp only [absTyNoDClosedList, Bool.and_eq_true] at hts
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hd.valNoStreamOrD_of_absTyNoD hClosed hts.1
            · exact ih hts.2 v hv'
        exact aux hParamsNoD hTyArgs
      have hHVRArgs : List.Forall₂ (HeapValRel hOpt hOrig) argsOpt argsOrig := by
        clear evOpt hTyArgs
        induction hRelArgs with
        | nil => exact .nil
        | cons hd _ ih =>
          exact .cons (StreamValRel.toHeapValRel_of_noStreamOrD hd (hArgsNoD _ List.mem_cons_self))
            (ih fun a ha => hArgsNoD a (List.mem_cons_of_mem _ ha))
      obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
        evalFnN_rel_shadow hAgree d' (Or.inr hSubF) hHVRArgs hsh evOpt
      have hResNoDVal : ValNoStreamOrD d hOpt' rOpt :=
        evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hArgsNoD hCertF evOpt
      exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig,
        HeapValRel.toStreamValRel_of_noStreamOrD hvrR hResNoDVal,
        .noD hResNoD hResNoDVal, hsh'⟩
  · intro t c _ hfo hty
    refine ⟨hty, ?_, ?_⟩
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact .noD (absTyNoDClosed_of_coreTyFieldOnly hfo)
        (ValNoStreamOrD.of_constantSafe (constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)))
  · intro d' fnName argsOpt argsOrig hOpt hOpt' hOrig rOpt _ _ hNotProg hNmExt hNoDArgs hHVRArgs hsh evOpt
    have hnp : InlineFuseProof.isProgQName fnName = false :=
      isProgQName_false_of_not_isProgQualified hNotProg
    obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
      evalFnN_rel_shadow hAgree d' (Or.inl hnp) hHVRArgs hsh evOpt
    have hCertExt : retCertGuaranteesNoD cert fnName = true :=
      List.all_eq_true.mp hExtSafeB fnName hNmExt
    have hNoDRes : ValNoStreamOrD d hOpt' rOpt :=
      evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hNoDArgs hCertExt evOpt
    exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hNoDRes, hvrR, hsh'⟩

/-- **Stage-A `BigBoundHookBelow` on `virtualOrigWorld` (`bigBoundHookBelow_virtualOrigWorld`):**
discharges `BigBoundHookBelow` across ALL bound functions on `virtualOrigWorld` with ZERO new
`hBody` proofs:
- every non-`f13` bound function transfers directly to `hBoundOpt` (on `wOpt`) via
  `evalFnN_virtualOrigWorld_to_wOpt`,
- optional `f13` (`blake3.hash_words`) discharges directly via `StreamInBridge.ofToStream64` +
  `blake3_hash_words_certified_bigBoundSoundRelativeBelow_world`! -/
theorem bigBoundHookBelow_virtualOrigWorld {skip : List String} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundFids : List FunId} {f13Spec? : Option F13StageASpec}
    {subNames : List String} {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d (boundFids.map funName) f13Spec? subNames = true)
    (hBoundOpt : ∀ g ∈ boundFids,
      (∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName) →
      subNames.contains (qualified (funName g)) = true ∧
      ∀ {fd : Fun}, P.fun? g = some fd → g < P.size →
        ∀ d' < maxDepth, ∀ vs ws h r h',
          BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
            (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd) vs ws →
          IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g).params vs →
          EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            d' (qualified (funName g)) ws h r h' →
          ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (d' + 1) k ∧
            IxCC.Fir.evalCall P k g vs = .ok v ∧
            BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
              (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r)
    (hBoundF13 : ∀ spec, f13Spec? = some spec → ∀ g ∈ boundFids, funName g = spec.fnName →
      ∀ {fd : Fun}, P.fun? g = some fd → g < P.size →
        ∀ d' < maxDepth, ∀ vs ws h r h',
          BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
            (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd) vs ws →
          IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g).params vs →
          EvalFnN (virtualOrigWorld
            (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            lpOrig d (boundFids.map funName) f13Spec?)
            d' (qualified (funName g)) ws h r h' →
          ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (d' + 1) k ∧
            IxCC.Fir.evalCall P k g vs = .ok v ∧
            BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
              (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r) :
    CodecBytesBoundSound.BigBoundHookBelow P cert plan
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec?)
      boundFids (some (slope, slack)) maxDepth := by
  intro g hg fd hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ funName g = spec.fnName
  · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
    exact hBoundF13 spec hsp g hg hfnEq hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  · have hNot : ∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName :=
      fun spec hsp heq => hIsF13 ⟨spec, hsp, heq⟩
    obtain ⟨hSubG, hOptG⟩ := hBoundOpt g hg hNot
    have evOpt := evalFnN_virtualOrigWorld_to_wOpt hlib hSubClosed (Or.inr hSubG) evOrig
    exact hOptG hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOpt

/-- Decidable check that the root function `rootName` in `lpOrig.program.functions` is unbound
and has parameter types `paramsLowerTy desc :: List.replicate 8 .field`. -/
def checkRootStreamSig (lpOrig : LoweredProgram) (desc : ParamsDesc)
    (boundNames : List String) (rootName : String) : Bool :=
  match lpOrig.program.functions.find? (·.name == rootName) with
  | some fRoot =>
    !boundNames.contains fRoot.name &&
    (fRoot.params.map Prod.snd == paramsLowerTy desc :: List.replicate 8 .field)
  | none => false

omit [Field F] [DecidableEq F] in
theorem checkRootStreamSig_sound {lpOrig : LoweredProgram} {desc : ParamsDesc}
    {boundNames : List String} {rootName : String}
    (h : checkRootStreamSig lpOrig desc boundNames rootName = true) :
    ∃ fRoot ∈ lpOrig.program.functions,
      fRoot.name = rootName ∧
      fRoot.name ∉ boundNames ∧
      fRoot.params.map Prod.snd = paramsLowerTy desc :: List.replicate 8 .field := by
  unfold checkRootStreamSig at h
  cases hf : lpOrig.program.functions.find? (·.name == rootName) with
  | none => rw [hf] at h; cases h
  | some fRoot =>
    rw [hf] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    have hMem : fRoot ∈ lpOrig.program.functions := List.mem_of_find?_eq_some hf
    have hNm : fRoot.name = rootName := beq_iff_eq.mp (by simpa using List.find?_some hf)
    refine ⟨fRoot, hMem, hNm, ?_, h.2⟩
    intro hIn
    have hc := List.contains_iff_mem.mpr hIn
    rw [hc] at h; cases h.1

/-- **Root-Call Stage-A Backward Bridge (`evalFnN_root_paramsStream_backward_N`):**
lifts an accepted depth-`dRoot` root evaluation on `ParamsStreamRel` in `wOpt` to an accepted
exact-depth-`dRoot` root evaluation on `ParamsRel` in `wOrig`, preserving `ShadowHeap` (**+0**
depth slack, **+0** ROM slack). -/
theorem evalFnN_root_paramsStream_backward_N {lpOrig : LoweredProgram} {desc : ParamsDesc}
    {closed boundNames extSet : List String} {wOpt wOrig : World F}
    {root : FunId} {dRoot : Nat} {p : VerifyParams} {dig : IxCCAiur.IxVM.Wire.DigestWords}
    {vpOpt : SourceValue F} {hOpt1 hOpt' : Heap F}
    (hBridge : StreamWorldBridgeN lpOrig.program desc.byteListDesc closed boundNames extSet wOpt wOrig)
    (hDescEnums : checkParamsDescEnums lpOrig.program.enums desc = true)
    (hRootSig : checkRootStreamSig lpOrig desc boundNames (funName root) = true)
    (hStream : ParamsStreamRel desc hOpt1 p vpOpt)
    (evOpt : EvalFnN wOpt dRoot (qualified (funName root))
      (vpOpt :: (digestToFields (F := F) dig).map .field) hOpt1 (.field 1) hOpt') :
    ∃ hOrig1 hOrig' vpOrig,
      ParamsRel desc hOrig1 p vpOrig ∧
      ShadowHeap desc.byteListDesc hOpt' hOrig' ∧
      EvalFnN wOrig dRoot (qualified (funName root))
        (vpOrig :: (digestToFields (F := F) dig).map .field) hOrig1 (.field 1) hOrig' := by
  obtain ⟨fRoot, hfRoot, hRootNm, _, hParamsEq⟩ := checkRootStreamSig_sound hRootSig
  obtain ⟨hOrig1, vpOrig, hPRel, hSRel, hTyVp, hsh1⟩ :=
    exists_paramsRel_streamValRel_of_paramsStreamRel (closed := closed) hDescEnums hStream
  have hDigRel : List.Forall₂ (StreamValRel desc.byteListDesc hOpt1 hOrig1)
      ((digestToFields (F := F) dig).map .field) ((digestToFields (F := F) dig).map .field) := by
    let rec aux : ∀ xs : List F,
        List.Forall₂ (StreamValRel desc.byteListDesc hOpt1 hOrig1) (xs.map .field) (xs.map .field)
      | [] => .nil
      | x :: rest => .cons (.field x) (aux rest)
    exact aux (digestToFields (F := F) dig)
  have hDigTy : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc lpOrig.program.enums closed hOpt1)
      (absTyOfLowerList lpOrig.program.enums (List.replicate 8 .field))
      ((digestToFields (F := F) dig).map .field) := by
    rcases dig with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
    simp only [digestToFields, digestToNats, List.replicate, absTyOfLowerList, absTyOfLower]
    exact .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) .nil
  have hRelArgs : List.Forall₂ (StreamValRel desc.byteListDesc hOpt1 hOrig1)
      (vpOpt :: (digestToFields (F := F) dig).map .field)
      (vpOrig :: (digestToFields (F := F) dig).map .field) :=
    .cons hSRel hDigRel
  have hTyArgs : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc lpOrig.program.enums closed hOpt1)
      (absTyOfLowerList lpOrig.program.enums (fRoot.params.map Prod.snd))
      (vpOpt :: (digestToFields (F := F) dig).map .field) := by
    rw [hParamsEq]
    exact .cons hTyVp hDigTy
  have evOpt' : EvalFnN wOpt dRoot (qualified fRoot.name)
      (vpOpt :: (digestToFields (F := F) dig).map .field) hOpt1 (.field 1) hOpt' := by
    rwa [hRootNm]
  obtain ⟨rOrig, hOrig', evOrig, _, _, hRelR, _, hsh'⟩ :=
    rewriteByteListProgram_backward_N hBridge hfRoot hRelArgs hTyArgs hsh1 evOpt'
  cases hRelR with
  | field =>
    rw [hRootNm] at evOrig
    exact ⟨hOrig1, hOrig', vpOrig, hPRel, hsh', evOrig⟩
  | byteList hbs _ => cases hbs

end VirtualOrigWorld2

/-! ## Section 8: Mechanical Axiom Fences -/

/-- info: 'IxCC.AiurBackend.StreamElimBridge.evalFnN_root_paramsStream_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnN_root_paramsStream_backward_N

/-- info: 'IxCC.AiurBackend.StreamElimBridge.btvr_firValCtorDepth_le_romValDepthBound_of_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms btvr_firValCtorDepth_le_romValDepthBound_of_shadow

/-- info: 'IxCC.AiurBackend.StreamElimBridge.evalFnN_rel_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnN_rel_shadow

/-- info: 'IxCC.AiurBackend.StreamElimBridge.evalFnN_ret_shape_unfusedWorldExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnN_ret_shape_unfusedWorldExcept

/-- info: 'IxCC.AiurBackend.StreamElimBridge.bound_call_blake3_hash_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_call_blake3_hash_words

/-- info: 'IxCC.AiurBackend.StreamElimBridge.blake3_hash_words_certified_bigBoundSoundRelativeBelow_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_certified_bigBoundSoundRelativeBelow_world

/-- info: 'IxCC.AiurBackend.StreamElimBridge.rewriteByteListProgram_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteByteListProgram_backward_N

/-- info: 'IxCC.AiurBackend.StreamElimBridge.exists_paramsRel_streamValRel_of_paramsStreamRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_paramsRel_streamValRel_of_paramsStreamRel

/-- info: 'IxCC.AiurBackend.StreamElimBridge.streamWorldBridgeN_of_virtualOrigWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamWorldBridgeN_of_virtualOrigWorld

/-- info: 'IxCC.AiurBackend.StreamElimBridge.bigLoweredWorld_virtualOrigWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigLoweredWorld_virtualOrigWorld

/-- info: 'IxCC.AiurBackend.StreamElimBridge.bigBoundHookBelow_virtualOrigWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHookBelow_virtualOrigWorld

end IxCC.AiurBackend.StreamElimBridge
