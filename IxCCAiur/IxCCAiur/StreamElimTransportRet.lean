import IxCCAiur.StreamElimCore
import Batteries.Tactic.OpenPrivate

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

open private matchListWith_attach_se from IxCCAiur.StreamElimCore

/-! ## Section 3: Exact-Depth `HeapValRel` + `ShadowHeap` World Transport & Return-Safety Gate -/

section WorldTransportAndRetSafety

variable {F : Type} [Field F] [DecidableEq F]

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
private theorem lookup_mem_se_ret {α : Type} {l : List (String × α)} {k : String} {v : α}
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
        · simpa [checkRetSafetyEntry] using hall (nm, .uncond sh) (lookup_mem_se_ret hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se_ret hlu)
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
        · simpa [checkRetSafetyEntry] using hall (nm, .cond) (lookup_mem_se_ret hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se_ret hlu)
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

private theorem unfusedWorldExcept_prepare_nonProg_sub_ret {skip : List String}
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
    fun _ _ _ hnp hprep => unfusedWorldExcept_prepare_nonProg_sub_ret hnp hprep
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
        · simpa [checkCombinedRetSafetyEntry] using hall (nm, .uncond sh) (lookup_mem_se_ret hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se_ret hlu)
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
                have hmem := lookup_mem_se_ret hlu0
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
        · simpa [checkCombinedRetSafetyEntry] using hall (nm, .cond) (lookup_mem_se_ret hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se_ret hlu)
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


end IxCC.AiurBackend.StreamElimBridge
