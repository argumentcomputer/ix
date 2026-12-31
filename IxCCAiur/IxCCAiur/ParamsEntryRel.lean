import IxCCAiur.WitnessIOProofs
import IxCCAiur.ParamsEntryDefs
import IxCCAiur.TypedBackwardCore

/-! # Structured-Parameter Heap Value Relations & `TVR`/`ValsOk` Bridges (`IxCCAiur.ParamsEntryRel`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ParamsEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId CtorInfo evalCall)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValOk ValsOk)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified funName ctorNameOf
   callE vE litE letE seqE matchE addE subE assertion
   hasDoubleColon hasDoubleColon_false_of_no_colon
   qualifyName qualifyTy qualifyExpr qualifyPat qualifyExprF
   qualifyName_funName isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
  (Rep Features scanFeatures repOf dataName dataQName dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.World (worldHasFn_of_check)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv evalExprN_store_inv)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRDataFields TVRs TypedLoweredWorld PtrEqClockBudget coreProgram dummyEnc
   evalExprN_tuple0_inv evalExprN_call1_inv evalExprN_call2_inv evalExprN_match_lit_wild_inv
   ptrEqClockBudget_of_wraps_nil)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel DataByteListDesc DataByteListRel IxVMIOWorld
   streamToDataByteListName streamToDataByteListBody
   ixvmIo_read_byte_stream_sound ixvmIo_read_tag_sound ixvmIo_read_tag64_sound streamToDataByteList_sound)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)

/-! ## Section 5: Heap Value Relations & Input-Direction `TVR` / `ValsOk` Bridges -/

section ValueRelations

variable {F : Type} [Field F]

/-- Uniform boxed/unboxed heap-value relation combinator matching `wrapStore`:
when `boxed = false`, relates `v` directly via `R`; when `boxed = true`,
`v = .ptr inner.type addr` pointing to `h[addr]? = some inner` with `R h a inner`. -/
def BoxedValRel {α : Type} (boxed : Bool) (R : Heap F → α → SourceValue F → Prop)
    (h : Heap F) (a : α) (v : SourceValue F) : Prop :=
  if boxed then
    ∃ addr inner, h[addr]? = some inner ∧ v = .ptr inner.type addr ∧ R h a inner
  else
    R h a v

omit [Field F] in
theorem BoxedValRel.mono {α : Type} {boxed : Bool}
    {R : Heap F → α → SourceValue F → Prop}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) {a : α} {v : SourceValue F}
    (hr : BoxedValRel boxed R h₁ a v)
    (hMono : ∀ {h₁ h₂ : Heap F} {x v}, Heap.Extends h₁ h₂ → R h₁ x v → R h₂ x v) :
    BoxedValRel boxed R h₂ a v := by
  cases boxed with
  | false => exact hMono ext hr
  | true =>
    obtain ⟨addr, inner, hAt, rfl, hIn⟩ := hr
    exact ⟨addr, inner, ext.getElem?_eq hAt, rfl, hMono ext hIn⟩

/-- Heap representation relation for `DigestWords` at `desc.digest`. -/
def DigestWordsRel (desc : ParamsDesc) (h : Heap F) (d : DigestWords) (v : SourceValue F) : Prop :=
  BoxedValRel desc.digest.isPtr
    (fun _ d' w => w = .construct (dataQName desc.digest.dataId) desc.digest.mkCtor
      ((digestToNats d').map fun n => .field (n : F)))
    h d v

theorem DigestWordsRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {d : DigestWords} {v : SourceValue F} (hr : DigestWordsRel desc h₁ d v) :
    DigestWordsRel desc h₂ d v :=
  BoxedValRel.mono ext hr (fun _ h => h)

/-- Heap representation relation for `DigestWords × List UInt8` at `desc.bytesPair`. -/
def KeyedBytesPairRel (desc : ParamsDesc) (h : Heap F)
    (kb : DigestWords × List UInt8) (v : SourceValue F) : Prop :=
  BoxedValRel desc.bytesPair.isPtr
    (fun h' kb' w => ∃ wk wbs,
      w = .construct (dataQName desc.bytesPair.dataId) desc.bytesPair.mkCtor [wk, wbs] ∧
      BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h' kb'.1 wk ∧
      BoxedValRel desc.bytesPair.sndNeedsPtr
        (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
        h' kb'.2 wbs)
    h kb v

theorem KeyedBytesPairRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {kb : DigestWords × List UInt8} {v : SourceValue F} (hr : KeyedBytesPairRel desc h₁ kb v) :
    KeyedBytesPairRel desc h₂ kb v :=
  BoxedValRel.mono ext hr (fun ext' ⟨wk, wbs, hw, hk, hbs⟩ =>
    ⟨wk, wbs, hw,
      BoxedValRel.mono ext' hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext' hbs (fun e h' => DataByteListRel.mono e h')⟩)

/-- Heap representation relation for `List (DigestWords × List UInt8)` at `desc.bytesList`. -/
def KeyedBytesListRel (desc : ParamsDesc) :
    Heap F → List (DigestWords × List UInt8) → SourceValue F → Prop
  | h, [], v =>
      BoxedValRel desc.bytesList.isPtr
        (fun _ (_ : Unit) w =>
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
        h () v
  | h, kb :: rest, v =>
      BoxedValRel desc.bytesList.isPtr
        (fun h' (_ : Unit) w => ∃ whd wtl,
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
          BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairRel desc) h' kb whd ∧
          BoxedValRel desc.bytesList.tailNeedsPtr
            (fun h'' (_ : Unit) w'' => KeyedBytesListRel desc h'' rest w'') h' () wtl)
        h () v

theorem KeyedBytesListRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {xs : List (DigestWords × List UInt8)} {v : SourceValue F}
    (hr : KeyedBytesListRel desc h₁ xs v) : KeyedBytesListRel desc h₂ xs v := by
  induction xs generalizing h₁ h₂ v with
  | nil => exact BoxedValRel.mono ext hr (fun _ h => h)
  | cons _ _ ih =>
    exact BoxedValRel.mono ext hr (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
      ⟨whd, wtl, hw,
        BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairRel.mono e h'),
        BoxedValRel.mono ext' htl (fun e h' => ih e h')⟩)

/-- Heap representation relation for `DigestWords × Nat` at `desc.tagsPair`. -/
def KeyedTagsPairRel (desc : ParamsDesc) (h : Heap F)
    (kt : DigestWords × Nat) (v : SourceValue F) : Prop :=
  BoxedValRel desc.tagsPair.isPtr
    (fun h' kt' w => ∃ wk wtag,
      w = .construct (dataQName desc.tagsPair.dataId) desc.tagsPair.mkCtor [wk, wtag] ∧
      BoxedValRel desc.tagsPair.fstNeedsPtr (DigestWordsRel desc) h' kt'.1 wk ∧
      BoxedValRel desc.tagsPair.sndNeedsPtr
        (fun _ n w' => w' = .field (n : F)) h' kt'.2 wtag)
    h kt v

theorem KeyedTagsPairRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {kt : DigestWords × Nat} {v : SourceValue F} (hr : KeyedTagsPairRel desc h₁ kt v) :
    KeyedTagsPairRel desc h₂ kt v :=
  BoxedValRel.mono ext hr (fun ext' ⟨wk, wtag, hw, hk, ht⟩ =>
    ⟨wk, wtag, hw,
      BoxedValRel.mono ext' hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext' ht (fun _ h' => h')⟩)

/-- Heap representation relation for `List (DigestWords × Nat)` at `desc.tagsList`. -/
def KeyedTagsListRel (desc : ParamsDesc) :
    Heap F → List (DigestWords × Nat) → SourceValue F → Prop
  | h, [], v =>
      BoxedValRel desc.tagsList.isPtr
        (fun _ (_ : Unit) w =>
          w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.nilCtor [])
        h () v
  | h, kt :: rest, v =>
      BoxedValRel desc.tagsList.isPtr
        (fun h' (_ : Unit) w => ∃ whd wtl,
          w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.consCtor [whd, wtl] ∧
          BoxedValRel desc.tagsList.headNeedsPtr (KeyedTagsPairRel desc) h' kt whd ∧
          BoxedValRel desc.tagsList.tailNeedsPtr
            (fun h'' (_ : Unit) w'' => KeyedTagsListRel desc h'' rest w'') h' () wtl)
        h () v

theorem KeyedTagsListRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {xs : List (DigestWords × Nat)} {v : SourceValue F}
    (hr : KeyedTagsListRel desc h₁ xs v) : KeyedTagsListRel desc h₂ xs v := by
  induction xs generalizing h₁ h₂ v with
  | nil => exact BoxedValRel.mono ext hr (fun _ h => h)
  | cons _ _ ih =>
    exact BoxedValRel.mono ext hr (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
      ⟨whd, wtl, hw,
        BoxedValRel.mono ext' hhd (fun e h' => KeyedTagsPairRel.mono e h'),
        BoxedValRel.mono ext' htl (fun e h' => ih e h')⟩)

/-- Heap representation relation for the 7-field `VerifyParams` record at `desc.params`. -/
def ParamsRel (desc : ParamsDesc) (h : Heap F) (p : VerifyParams) (v : SourceValue F) : Prop :=
  BoxedValRel desc.params.isPtr
    (fun h' p' w => ∃ w0 w1 w2 w3 w4 w5 w6,
      w = .construct (dataQName desc.params.dataId) desc.params.mkCtor
        [w0, w1, w2, w3, w4, w5, w6] ∧
      BoxedValRel desc.params.claimNeedsPtr
        (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
        h' p'.claim w0 ∧
      BoxedValRel desc.params.constsNeedsPtr (KeyedBytesListRel desc) h' p'.consts w1 ∧
      BoxedValRel desc.params.blobsNeedsPtr (KeyedBytesListRel desc) h' p'.blobs w2 ∧
      BoxedValRel desc.params.rolesNeedsPtr (KeyedBytesListRel desc) h' p'.roles w3 ∧
      BoxedValRel desc.params.treesNeedsPtr (KeyedBytesListRel desc) h' p'.trees w4 ∧
      BoxedValRel desc.params.hintsNeedsPtr (KeyedTagsListRel desc) h' p'.hints w5 ∧
      BoxedValRel desc.params.adviceNeedsPtr (KeyedBytesListRel desc) h' p'.advice w6)
    h p v

/-- Zero-copy `Bytes::Stream` heap relation for `DigestWords × List UInt8` at `desc.bytesPair`. -/
def KeyedBytesPairStreamRel (desc : ParamsDesc) (h : Heap F)
    (kb : DigestWords × List UInt8) (v : SourceValue F) : Prop :=
  BoxedValRel desc.bytesPair.isPtr
    (fun h' kb' w => ∃ wk wbs,
      w = .construct (dataQName desc.bytesPair.dataId) desc.bytesPair.mkCtor [wk, wbs] ∧
      BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h' kb'.1 wk ∧
      BoxedValRel desc.bytesPair.sndNeedsPtr ByteStreamRel h' kb'.2 wbs)
    h kb v

theorem KeyedBytesPairStreamRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {kb : DigestWords × List UInt8} {v : SourceValue F} (hr : KeyedBytesPairStreamRel desc h₁ kb v) :
    KeyedBytesPairStreamRel desc h₂ kb v :=
  BoxedValRel.mono ext hr (fun ext' ⟨wk, wbs, hw, hk, hbs⟩ =>
    ⟨wk, wbs, hw,
      BoxedValRel.mono ext' hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext' hbs (fun e h' => ByteStreamRel.mono e h')⟩)

/-- Zero-copy `Bytes::Stream` heap relation for `List (DigestWords × List UInt8)` at `desc.bytesList`. -/
def KeyedBytesListStreamRel (desc : ParamsDesc) :
    Heap F → List (DigestWords × List UInt8) → SourceValue F → Prop
  | h, [], v =>
      BoxedValRel desc.bytesList.isPtr
        (fun _ (_ : Unit) w =>
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
        h () v
  | h, kb :: rest, v =>
      BoxedValRel desc.bytesList.isPtr
        (fun h' (_ : Unit) w => ∃ whd wtl,
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
          BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairStreamRel desc) h' kb whd ∧
          BoxedValRel desc.bytesList.tailNeedsPtr
            (fun h'' (_ : Unit) w'' => KeyedBytesListStreamRel desc h'' rest w'') h' () wtl)
        h () v

theorem KeyedBytesListStreamRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {xs : List (DigestWords × List UInt8)} {v : SourceValue F}
    (hr : KeyedBytesListStreamRel desc h₁ xs v) : KeyedBytesListStreamRel desc h₂ xs v := by
  induction xs generalizing h₁ h₂ v with
  | nil => exact BoxedValRel.mono ext hr (fun _ h => h)
  | cons _ _ ih =>
    exact BoxedValRel.mono ext hr (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
      ⟨whd, wtl, hw,
        BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairStreamRel.mono e h'),
        BoxedValRel.mono ext' htl (fun e h' => ih e h')⟩)

/-- Zero-copy `Bytes::Stream` heap relation for `VerifyParams` at `desc.params`. -/
def ParamsStreamRel (desc : ParamsDesc) (h : Heap F) (p : VerifyParams) (v : SourceValue F) : Prop :=
  BoxedValRel desc.params.isPtr
    (fun h' p' w => ∃ w0 w1 w2 w3 w4 w5 w6,
      w = .construct (dataQName desc.params.dataId) desc.params.mkCtor
        [w0, w1, w2, w3, w4, w5, w6] ∧
      BoxedValRel desc.params.claimNeedsPtr ByteStreamRel h' p'.claim w0 ∧
      BoxedValRel desc.params.constsNeedsPtr (KeyedBytesListStreamRel desc) h' p'.consts w1 ∧
      BoxedValRel desc.params.blobsNeedsPtr (KeyedBytesListStreamRel desc) h' p'.blobs w2 ∧
      BoxedValRel desc.params.rolesNeedsPtr (KeyedBytesListStreamRel desc) h' p'.roles w3 ∧
      BoxedValRel desc.params.treesNeedsPtr (KeyedBytesListStreamRel desc) h' p'.trees w4 ∧
      BoxedValRel desc.params.hintsNeedsPtr (KeyedTagsListRel desc) h' p'.hints w5 ∧
      BoxedValRel desc.params.adviceNeedsPtr (KeyedBytesListStreamRel desc) h' p'.advice w6)
    h p v

/-! ### Input-Direction `TVR` + `ValsOk` Bridge Lemmas -/

omit [Field F] in
private theorem ctorFieldsAt?_sound {P : Program} {D : DataDecl CtorKey}
    {idx : Nat} {ctorName : String} {arity : Nat} {fl : List Shape}
    (h : ctorFieldsAt? P D idx ctorName arity = some fl) :
    ∃ entry : Lam.CtorInfo,
      P.ctors[idx]? = some entry ∧
      entry.arity = arity ∧
      ctorNameOf idx entry.key = ctorName ∧
      (entry.key, fl) ∈ D.ctors ∧
      fl.length = arity ∧
      (ctorInfoAt P idx).key = entry.key := by
  unfold ctorFieldsAt? at h
  cases hg : P.ctors[idx]? with
  | none => rw [hg] at h; cases h
  | some entry =>
    rw [hg] at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hf : D.ctors.find? (fun p => p.1 == entry.key) with
      | none => rw [hf] at h; cases h
      | some p =>
        rw [hf] at h
        dsimp only at h
        split at h
        · rename_i hflLen
          simp only [Option.some.injEq] at h
          subst h
          have hmem : p ∈ D.ctors := List.mem_of_find?_eq_some hf
          have hbf := List.find?_some hf
          have hp1 : p.1 = entry.key := beq_iff_eq.mp hbf
          have hpair : (entry.key, p.2) ∈ D.ctors := by
            cases p; simp only at hp1 ⊢; rw [← hp1]; exact hmem
          exact ⟨entry, rfl, hcond.1, hcond.2, hpair, beq_iff_eq.mp hflLen, by
            simp [ctorInfoAt, hg]⟩
        · cases h
    · cases h

theorem tvr_valOk_of_byteShapeOk {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {sh : Shape} {owner : Nat} (hok : byteShapeOk P cert feat sh = true)
    (b : UInt8) :
    TVR P cert feat h (repOf P cert feat sh) (.lit (.nat b.toNat)) (.field (b.toNat : F)) ∧
    ValOk cert dummyEnc sh (.lit (.nat b.toNat)) ∧
    dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false := by
  have hlt256 : b.toNat < 256 := b.toNat_lt
  cases sh with
  | word w =>
    cases w with
    | w8 =>
      simp only [byteShapeOk, decide_eq_true_eq] at hok
      rw [hok]
      exact ⟨.w8 hlt256, .word hlt256, rfl⟩
    | w16 | w32 | w64 => simp [byteShapeOk] at hok
  | nat =>
    simp only [byteShapeOk, decide_eq_true_eq] at hok
    rw [hok]
    refine ⟨.nat ?_, .nat _, rfl⟩
    have : 256 ≤ natLimit := by decide
    omega
  | natLt bound =>
    simp only [byteShapeOk, decide_eq_true_eq] at hok
    rw [hok.2]
    have hle : 256 ≤ natLimit := by decide
    refine ⟨.nat (by omega), .natLt (by omega), rfl⟩
  | any | irr | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ => simp [byteShapeOk] at hok

theorem tvr_valOk_of_u32ShapeOk {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {sh : Shape} {owner : Nat} (hok : u32ShapeOk P cert feat sh = true)
    {n : Nat} (hn : n < 2 ^ 32) :
    TVR P cert feat h (repOf P cert feat sh) (.lit (.nat n)) (.field (n : F)) ∧
    ValOk cert dummyEnc sh (.lit (.nat n)) ∧
    dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false := by
  have hle : 2 ^ 32 ≤ natLimit := by decide
  cases sh with
  | nat =>
    simp only [u32ShapeOk, decide_eq_true_eq] at hok
    rw [hok]
    exact ⟨.nat (by omega), .nat _, rfl⟩
  | natLt bound =>
    simp only [u32ShapeOk, decide_eq_true_eq] at hok
    rw [hok.2]
    exact ⟨.nat (by omega), .natLt (by omega), rfl⟩
  | any | irr | word _ | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [u32ShapeOk] at hok

theorem tvr_valOk_of_u56ShapeOk {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {sh : Shape} {owner : Nat} (hok : u56ShapeOk P cert feat sh = true)
    {n : Nat} (hn : n < natLimit) :
    TVR P cert feat h (repOf P cert feat sh) (.lit (.nat n)) (.field (n : F)) ∧
    ValOk cert dummyEnc sh (.lit (.nat n)) ∧
    dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false := by
  cases sh with
  | nat =>
    simp only [u56ShapeOk, decide_eq_true_eq] at hok
    rw [hok]
    exact ⟨.nat (by omega), .nat _, rfl⟩
  | natLt bound =>
    simp only [u56ShapeOk, decide_eq_true_eq] at hok
    rw [hok.2]
    exact ⟨.nat (by omega), .natLt (by omega), rfl⟩
  | any | irr | word _ | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [u56ShapeOk] at hok

omit [Field F] in
private theorem dataShapeOk_sound {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Nat} {sh : Shape} (h : dataShapeOk P cert feat d sh = true) :
    sh = .data d ∧ repOf P cert feat sh = .data d := by
  simpa only [dataShapeOk, decide_eq_true_eq] using h

private theorem dataByteListRel_val_type {enumName nilCtor consCtor : String}
    {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hr : DataByteListRel enumName nilCtor consCtor h bs v) :
    v.type = .enum enumName := by
  cases hr <;> simp only [Value.type]

private theorem tvr_of_boxed_data {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {d : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
    {fl : List Shape} {idx : Nat} {entry : Lam.CtorInfo}
    {fs : List Fir.Val} {isPtr : Bool} {v : SourceValue F}
    (hPtrEq : dataIsPtr P cert feat d = isPtr)
    (hdata : cert.data? d = some D)
    (hctor : (c.key, fl) ∈ D.ctors)
    (atIdx : P.ctors[idx]? = some entry)
    (keyEq : entry.key = c.key)
    (arityEq : fs.length = entry.arity)
    (flLen : fl.length = entry.arity)
    (hBox : BoxedValRel isPtr (fun h' (_ : Unit) w =>
      ∃ ws, w = .construct (dataQName d) (ctorNameOf idx c.key) ws ∧
        TVRDataFields P cert feat h' d fl fs ws) h () v) :
    TVR P cert feat h (.data d) (.ctor c fs) v := by
  cases isPtr with
  | false =>
    obtain ⟨ws, rfl, hfields⟩ := hBox
    exact .dataVal hPtrEq hdata hctor atIdx keyEq arityEq flLen hfields
  | true =>
    obtain ⟨addr, inner, hAt, rfl, ws, rfl, hfields⟩ := hBox
    simp only [Value.type]
    exact .dataPtrVal hPtrEq hAt hdata hctor atIdx keyEq arityEq flLen hfields

private theorem tvrDataFields_cons_boxed {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {owner : Nat} {sh : Shape} {fl : List Shape}
    {v : Fir.Val} {vs : List Fir.Val} {w : SourceValue F} {ws : List (SourceValue F)}
    {needsPtr : Bool}
    (hPtrEq : dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = needsPtr)
    (hHead : BoxedValRel needsPtr (fun h' v' w' =>
      TVR P cert feat h' (repOf P cert feat sh) v' w') h v w)
    (hTail : TVRDataFields P cert feat h owner fl vs ws) :
    TVRDataFields P cert feat h owner (sh :: fl) (v :: vs) (w :: ws) := by
  cases needsPtr with
  | false => exact .consInline hPtrEq hHead hTail
  | true =>
    obtain ⟨addr, inner, hAt, rfl, hTvr⟩ := hHead
    exact .consPtr hPtrEq hAt hTvr hTail

omit [Field F] in
private theorem boxedValRel_imp {α β : Type} {boxed : Bool}
    {R₁ : Heap F → α → SourceValue F → Prop} {R₂ : Heap F → β → SourceValue F → Prop}
    {h : Heap F} {a : α} {b : β} {v : SourceValue F}
    (hImp : ∀ w, R₁ h a w → R₂ h b w)
    (hr : BoxedValRel boxed R₁ h a v) : BoxedValRel boxed R₂ h b v := by
  cases boxed with
  | false => exact hImp v hr
  | true =>
    obtain ⟨addr, inner, hAt, rfl, hIn⟩ := hr
    exact ⟨addr, inner, hAt, rfl, hImp inner hIn⟩

omit [Field F] in
private theorem extract_valOk_boxed {α : Type} {boxed : Bool} {R : Heap F → α → SourceValue F → Prop}
    {PProp : Prop} {h : Heap F} {a : α} {v : SourceValue F}
    (hImp : ∀ w, R h a w → PProp) (hr : BoxedValRel boxed R h a v) : PProp := by
  cases boxed with
  | false => exact hImp v hr
  | true =>
    obtain ⟨_, inner, _, _, hIn⟩ := hr
    exact hImp inner hIn

/-- **Input-direction byte-list bridge (`DataByteListRel` → `TVR` + `ValOk`)**:
every `DataByteListRel` byte list on heap `h` corresponds to `firEncBytes P desc bs`
under both `TVR (.data desc.bytes.dataId)` and `ValOk (.data desc.bytes.dataId)`. -/
theorem dataByteListRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc} (hOk : checkByteListDesc P cert feat desc.bytes = true)
    {h : Heap F} :
    ∀ {bs : List UInt8} {v : SourceValue F},
      DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor h bs v →
      TVR P cert feat h (.data desc.bytes.dataId) (firEncBytes P desc bs) v ∧
      ValOk cert dummyEnc (.data desc.bytes.dataId) (firEncBytes P desc bs) := by
  unfold checkByteListDesc at hOk
  cases hdata : cert.data? desc.bytes.dataId with
  | none => rw [hdata] at hOk; cases hOk
  | some D =>
    rw [hdata] at hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
    obtain ⟨⟨hNoPtr, hTailPtr⟩, hCtors⟩ := hOk
    cases hNilF : ctorFieldsAt? P D desc.bytes.idxNil desc.bytes.nilCtor 0 with
    | none => rw [hNilF] at hCtors; cases hCtors
    | some flNil =>
      rw [hNilF] at hCtors
      cases flNil with
      | cons _ _ => cases hCtors
      | nil =>
        cases hConsF : ctorFieldsAt? P D desc.bytes.idxCons desc.bytes.consCtor 2 with
        | none => rw [hConsF] at hCtors; cases hCtors
        | some flCons =>
          rw [hConsF] at hCtors
          rcases flCons with _ | ⟨shHead, _ | ⟨shTail, _ | _⟩⟩
          · cases hCtors
          · cases hCtors
          · simp only [Bool.and_eq_true] at hCtors
            obtain ⟨hHeadOk, hTailShOk⟩ := hCtors
            obtain ⟨hTailShEq, hTailRepEq⟩ := dataShapeOk_sound hTailShOk
            obtain ⟨nilE, atNil, arNil, nmNil, memNil, _, keyNil⟩ := ctorFieldsAt?_sound hNilF
            obtain ⟨consE, atCons, arCons, nmCons, memCons, _, keyCons⟩ := ctorFieldsAt?_sound hConsF
            intro bs v hr
            induction hr with
            | nil =>
              refine ⟨?_, .data hdata (keyNil.symm ▸ memNil) .nil⟩
              rw [← nmNil, ← keyNil]
              exact .dataVal hNoPtr hdata (keyNil.symm ▸ memNil) atNil keyNil.symm
                (by simp [arNil]) (by simp [arNil]) .nil
            | @cons b bs' addr tailVal atAddr hTail ih =>
              obtain ⟨hHeadTvr, hHeadVal, hHeadNoPtr⟩ :=
                tvr_valOk_of_byteShapeOk (owner := desc.bytes.dataId) (h := h) hHeadOk b
              obtain ⟨hTailTvr, hTailVal⟩ := ih
              have hType : tailVal.type = .enum (dataQName desc.bytes.dataId) :=
                dataByteListRel_val_type hTail
              refine ⟨?_, .data hdata (keyCons.symm ▸ memCons)
                (.cons hHeadVal (.cons (hTailShEq ▸ hTailVal) .nil))⟩
              rw [← nmCons, ← keyCons, ← hType]
              exact .dataVal hNoPtr hdata (keyCons.symm ▸ memCons) atCons keyCons.symm
                (by simp [arCons]) (by simp [arCons])
                (.consInline hHeadNoPtr hHeadTvr
                  (.consPtr (by rw [hTailRepEq]; exact hTailPtr) atAddr
                    (by rw [hTailRepEq]; exact hTailTvr) .nil))
          · cases hCtors

/-- **Input-direction `DigestWords` bridge (`DigestWordsRel` → `TVR` + `ValOk`)**. -/
theorem digestWordsRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc} (hOk : checkDigestDesc P cert feat desc.digest = true)
    {h : Heap F} {d : DigestWords} {v : SourceValue F}
    (hLt : digestAllLt32 d) (hr : DigestWordsRel desc h d v) :
    TVR P cert feat h (.data desc.digest.dataId) (firEncDigestVal P desc d) v ∧
    ValOk cert dummyEnc (.data desc.digest.dataId) (firEncDigestVal P desc d) := by
  unfold checkDigestDesc at hOk
  cases hdata : cert.data? desc.digest.dataId with
  | none => rw [hdata] at hOk; cases hOk
  | some D =>
    rw [hdata] at hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
    obtain ⟨hIsPtr, hCtor⟩ := hOk
    cases hMkF : ctorFieldsAt? P D desc.digest.idxMk desc.digest.mkCtor 8 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true] at hCtor
        obtain ⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hCtor
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hLt
        obtain ⟨t0, v0, np0⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs0 hw0
        obtain ⟨t1, v1, np1⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs1 hw1
        obtain ⟨t2, v2, np2⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs2 hw2
        obtain ⟨t3, v3, np3⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs3 hw3
        obtain ⟨t4, v4, np4⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs4 hw4
        obtain ⟨t5, v5, np5⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs5 hw5
        obtain ⟨t6, v6, np6⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs6 hw6
        obtain ⟨t7, v7, np7⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs7 hw7
        have hFields : TVRDataFields P cert feat h desc.digest.dataId
            [s0, s1, s2, s3, s4, s5, s6, s7]
            ((digestToNats d).map fun n => .lit (.nat n))
            ((digestToNats d).map fun n => .field (n : F)) :=
          .consInline np0 t0 (.consInline np1 t1 (.consInline np2 t2 (.consInline np3 t3
            (.consInline np4 t4 (.consInline np5 t5 (.consInline np6 t6 (.consInline np7 t7 .nil)))))))
        have hVals : ValsOk cert dummyEnc [s0, s1, s2, s3, s4, s5, s6, s7]
            ((digestToNats d).map fun n => .lit (.nat n)) :=
          .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons v6 (.cons v7 .nil)))))))
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [digestToNats, arMk]) (by simp [arMk]) ?_,
          .data hdata (keyMk.symm ▸ memMk) hVals⟩
        exact boxedValRel_imp (fun w hw => ⟨_, by rw [← nmMk, ← keyMk] at hw; exact hw, hFields⟩) hr
      · cases hCtor

/-- **Input-direction pair bridge (`KeyedBytesPairRel` → `TVR` + `ValOk`)**. -/
theorem keyedBytesPairRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hBytesOk : checkByteListDesc P cert feat desc.bytes = true)
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.bytesPair desc.digest.dataId
      (dataShapeOk P cert feat desc.bytes.dataId) = true)
    {h : Heap F} {kb : DigestWords × List UInt8} {v : SourceValue F}
    (hLt : digestAllLt32 kb.1) (hr : KeyedBytesPairRel desc h kb v) :
    TVR P cert feat h (.data desc.bytesPair.dataId) (firEncBytesPair P desc kb) v ∧
    ValOk cert dummyEnc (.data desc.bytesPair.dataId) (firEncBytesPair P desc kb) := by
  unfold checkPairDesc at hPairOk
  cases hdata : cert.data? desc.bytesPair.dataId with
  | none => rw [hdata] at hPairOk; cases hPairOk
  | some D =>
    rw [hdata] at hPairOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hPairOk
    obtain ⟨hIsPtr, hCtor⟩ := hPairOk
    cases hMkF : ctorFieldsAt? P D desc.bytesPair.idxMk desc.bytesPair.mkCtor 2 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨shFst, _ | ⟨shSnd, _ | _⟩⟩
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true, beq_iff_eq] at hCtor
        obtain ⟨⟨⟨hFstSh, hSndSh⟩, hFstPtr⟩, hSndPtr⟩ := hCtor
        obtain ⟨hFstEq, hFstRep⟩ := dataShapeOk_sound hFstSh
        obtain ⟨hSndEq, hSndRep⟩ := dataShapeOk_sound hSndSh
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        have hValPair : ValOk cert dummyEnc (.data desc.bytesPair.dataId)
            (firEncBytesPair P desc kb) :=
          extract_valOk_boxed (fun _ ⟨_, _, _, hk, hbs⟩ =>
            .data hdata (keyMk.symm ▸ memMk)
              (.cons (hFstEq ▸ extract_valOk_boxed (fun _ h => (digestWordsRel_to_tvr_valOk hDigOk hLt h).2) hk)
              (.cons (hSndEq ▸ extract_valOk_boxed (fun _ h => (dataByteListRel_to_tvr_valOk hBytesOk h).2) hbs)
              .nil))) hr
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [arMk]) (by simp [arMk]) ?_, hValPair⟩
        refine boxedValRel_imp (fun w ⟨wk, wbs, hw, hk, hbs⟩ => ?_) hr
        refine ⟨[wk, wbs], by rw [← nmMk, ← keyMk] at hw; exact hw, ?_⟩
        refine tvrDataFields_cons_boxed hFstPtr ?_ (tvrDataFields_cons_boxed hSndPtr ?_ .nil)
        · exact boxedValRel_imp
            (fun wk' hk' => by rw [hFstRep]; exact (digestWordsRel_to_tvr_valOk hDigOk hLt hk').1)
            hk
        · exact boxedValRel_imp
            (fun wbs' hbs' => by rw [hSndRep]; exact (dataByteListRel_to_tvr_valOk hBytesOk hbs').1)
            hbs
      · cases hCtor

/-- **Input-direction keyed-bytes list bridge (`KeyedBytesListRel` → `TVR` + `ValOk`)**. -/
theorem keyedBytesListRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hBytesOk : checkByteListDesc P cert feat desc.bytes = true)
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.bytesPair desc.digest.dataId
      (dataShapeOk P cert feat desc.bytes.dataId) = true)
    (hListOk : checkListDesc P cert feat desc.bytesList desc.bytesPair.dataId = true)
    {h : Heap F} :
    ∀ {xs : List (DigestWords × List UInt8)} {v : SourceValue F},
      (∀ x ∈ xs, digestAllLt32 x.1) →
      KeyedBytesListRel desc h xs v →
      TVR P cert feat h (.data desc.bytesList.dataId) (firEncBytesList P desc xs) v ∧
      ValOk cert dummyEnc (.data desc.bytesList.dataId) (firEncBytesList P desc xs) := by
  unfold checkListDesc at hListOk
  cases hdata : cert.data? desc.bytesList.dataId with
  | none => rw [hdata] at hListOk; cases hListOk
  | some D =>
    rw [hdata] at hListOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hListOk
    obtain ⟨hIsPtr, hCtors⟩ := hListOk
    cases hNilF : ctorFieldsAt? P D desc.bytesList.idxNil desc.bytesList.nilCtor 0 with
    | none => rw [hNilF] at hCtors; cases hCtors
    | some flNil =>
      rw [hNilF] at hCtors
      cases flNil with
      | cons _ _ => cases hCtors
      | nil =>
        cases hConsF : ctorFieldsAt? P D desc.bytesList.idxCons desc.bytesList.consCtor 2 with
        | none => rw [hConsF] at hCtors; cases hCtors
        | some flCons =>
          rw [hConsF] at hCtors
          rcases flCons with _ | ⟨shHd, _ | ⟨shTl, _ | _⟩⟩
          · cases hCtors
          · cases hCtors
          · simp only [Bool.and_eq_true, beq_iff_eq] at hCtors
            obtain ⟨⟨⟨hHdSh, hTlSh⟩, hHdPtr⟩, hTlPtr⟩ := hCtors
            obtain ⟨hHdEq, hHdRep⟩ := dataShapeOk_sound hHdSh
            obtain ⟨hTlEq, hTlRep⟩ := dataShapeOk_sound hTlSh
            obtain ⟨nilE, atNil, arNil, nmNil, memNil, _, keyNil⟩ := ctorFieldsAt?_sound hNilF
            obtain ⟨consE, atCons, arCons, nmCons, memCons, _, keyCons⟩ := ctorFieldsAt?_sound hConsF
            intro xs
            induction xs with
            | nil =>
              intro v _ hr
              dsimp only [KeyedBytesListRel] at hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyNil.symm ▸ memNil) atNil keyNil.symm
                (by simp [arNil]) (by simp [arNil]) ?_,
                .data hdata (keyNil.symm ▸ memNil) .nil⟩
              exact boxedValRel_imp
                (fun w hw => ⟨[], by rw [← nmNil, ← keyNil] at hw; exact hw, .nil⟩) hr
            | cons kb rest ih =>
              intro v hLts hr
              have hKbLt : digestAllLt32 kb.1 := hLts kb List.mem_cons_self
              have hRestLt : ∀ x ∈ rest, digestAllLt32 x.1 :=
                fun x hx => hLts x (List.mem_cons_of_mem _ hx)
              dsimp only [KeyedBytesListRel] at hr
              have hPairAndTl :
                  ValOk cert dummyEnc shHd (firEncBytesPair P desc kb) ∧
                  ValOk cert dummyEnc shTl (firEncBytesList P desc rest) :=
                extract_valOk_boxed (fun _ ⟨_, _, _, hhd, htl⟩ =>
                  ⟨hHdEq ▸ extract_valOk_boxed (fun _ h => (keyedBytesPairRel_to_tvr_valOk hBytesOk hDigOk hPairOk hKbLt h).2) hhd,
                   hTlEq ▸ extract_valOk_boxed (fun _ h => (ih hRestLt h).2) htl⟩) hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyCons.symm ▸ memCons) atCons keyCons.symm
                (by simp [arCons]) (by simp [arCons]) ?_,
                .data hdata (keyCons.symm ▸ memCons)
                  (.cons hPairAndTl.1 (.cons hPairAndTl.2 .nil))⟩
              refine boxedValRel_imp (fun w ⟨whd, wtl, hw, hhd, htl⟩ => ?_) hr
              refine ⟨[whd, wtl], by rw [← nmCons, ← keyCons] at hw; exact hw, ?_⟩
              refine tvrDataFields_cons_boxed hHdPtr ?_ (tvrDataFields_cons_boxed hTlPtr ?_ .nil)
              · exact boxedValRel_imp
                  (fun whd' hhd' => by
                    rw [hHdRep]
                    exact (keyedBytesPairRel_to_tvr_valOk hBytesOk hDigOk hPairOk hKbLt hhd').1)
                  hhd
              · exact boxedValRel_imp
                  (fun wtl' htl' => by rw [hTlRep]; exact (ih hRestLt htl').1)
                  htl
          · cases hCtors

/-- **Input-direction tag-pair bridge (`KeyedTagsPairRel` → `TVR` + `ValOk`)**. -/
theorem keyedTagsPairRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.tagsPair desc.digest.dataId
      (u56ShapeOk P cert feat) = true)
    {h : Heap F} {kt : DigestWords × Nat} {v : SourceValue F}
    (hLt : digestAllLt32 kt.1) (hTagLt : kt.2 < natLimit)
    (hr : KeyedTagsPairRel desc h kt v) :
    TVR P cert feat h (.data desc.tagsPair.dataId) (firEncTagsPair P desc kt) v ∧
    ValOk cert dummyEnc (.data desc.tagsPair.dataId) (firEncTagsPair P desc kt) := by
  unfold checkPairDesc at hPairOk
  cases hdata : cert.data? desc.tagsPair.dataId with
  | none => rw [hdata] at hPairOk; cases hPairOk
  | some D =>
    rw [hdata] at hPairOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hPairOk
    obtain ⟨hIsPtr, hCtor⟩ := hPairOk
    cases hMkF : ctorFieldsAt? P D desc.tagsPair.idxMk desc.tagsPair.mkCtor 2 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨shFst, _ | ⟨shSnd, _ | _⟩⟩
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true, beq_iff_eq] at hCtor
        obtain ⟨⟨⟨hFstSh, hSndSh⟩, hFstPtr⟩, hSndPtr⟩ := hCtor
        obtain ⟨hFstEq, hFstRep⟩ := dataShapeOk_sound hFstSh
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        obtain ⟨hTagTvr, hTagVal, _⟩ :=
          tvr_valOk_of_u56ShapeOk (owner := desc.tagsPair.dataId) (h := h) hSndSh hTagLt
        have hValK : ValOk cert dummyEnc shFst (firEncDigestVal P desc kt.1) :=
          hFstEq ▸ extract_valOk_boxed (fun _ ⟨_, _, _, hk, _⟩ =>
            extract_valOk_boxed (fun _ h => (digestWordsRel_to_tvr_valOk hDigOk hLt h).2) hk) hr
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [arMk]) (by simp [arMk]) ?_,
          .data hdata (keyMk.symm ▸ memMk) (.cons hValK (.cons hTagVal .nil))⟩
        refine boxedValRel_imp (fun w ⟨wk, wtag, hw, hk, htag⟩ => ?_) hr
        refine ⟨[wk, wtag], by rw [← nmMk, ← keyMk] at hw; exact hw, ?_⟩
        refine tvrDataFields_cons_boxed hFstPtr ?_ (tvrDataFields_cons_boxed hSndPtr ?_ .nil)
        · exact boxedValRel_imp
            (fun wk' hk' => by rw [hFstRep]; exact (digestWordsRel_to_tvr_valOk hDigOk hLt hk').1)
            hk
        · exact boxedValRel_imp (fun wtag' hEq => by subst hEq; exact hTagTvr) htag
      · cases hCtor

/-- **Input-direction keyed-tags list bridge (`KeyedTagsListRel` → `TVR` + `ValOk`)**. -/
theorem keyedTagsListRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.tagsPair desc.digest.dataId
      (u56ShapeOk P cert feat) = true)
    (hListOk : checkListDesc P cert feat desc.tagsList desc.tagsPair.dataId = true)
    {h : Heap F} :
    ∀ {xs : List (DigestWords × Nat)} {v : SourceValue F},
      (∀ x ∈ xs, digestAllLt32 x.1) →
      (∀ x ∈ xs, x.2 < natLimit) →
      KeyedTagsListRel desc h xs v →
      TVR P cert feat h (.data desc.tagsList.dataId) (firEncTagsList P desc xs) v ∧
      ValOk cert dummyEnc (.data desc.tagsList.dataId) (firEncTagsList P desc xs) := by
  unfold checkListDesc at hListOk
  cases hdata : cert.data? desc.tagsList.dataId with
  | none => rw [hdata] at hListOk; cases hListOk
  | some D =>
    rw [hdata] at hListOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hListOk
    obtain ⟨hIsPtr, hCtors⟩ := hListOk
    cases hNilF : ctorFieldsAt? P D desc.tagsList.idxNil desc.tagsList.nilCtor 0 with
    | none => rw [hNilF] at hCtors; cases hCtors
    | some flNil =>
      rw [hNilF] at hCtors
      cases flNil with
      | cons _ _ => cases hCtors
      | nil =>
        cases hConsF : ctorFieldsAt? P D desc.tagsList.idxCons desc.tagsList.consCtor 2 with
        | none => rw [hConsF] at hCtors; cases hCtors
        | some flCons =>
          rw [hConsF] at hCtors
          rcases flCons with _ | ⟨shHd, _ | ⟨shTl, _ | _⟩⟩
          · cases hCtors
          · cases hCtors
          · simp only [Bool.and_eq_true, beq_iff_eq] at hCtors
            obtain ⟨⟨⟨hHdSh, hTlSh⟩, hHdPtr⟩, hTlPtr⟩ := hCtors
            obtain ⟨hHdEq, hHdRep⟩ := dataShapeOk_sound hHdSh
            obtain ⟨hTlEq, hTlRep⟩ := dataShapeOk_sound hTlSh
            obtain ⟨nilE, atNil, arNil, nmNil, memNil, _, keyNil⟩ := ctorFieldsAt?_sound hNilF
            obtain ⟨consE, atCons, arCons, nmCons, memCons, _, keyCons⟩ := ctorFieldsAt?_sound hConsF
            intro xs
            induction xs with
            | nil =>
              intro v _ _ hr
              dsimp only [KeyedTagsListRel] at hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyNil.symm ▸ memNil) atNil keyNil.symm
                (by simp [arNil]) (by simp [arNil]) ?_,
                .data hdata (keyNil.symm ▸ memNil) .nil⟩
              exact boxedValRel_imp
                (fun w hw => ⟨[], by rw [← nmNil, ← keyNil] at hw; exact hw, .nil⟩) hr
            | cons kt rest ih =>
              intro v hLts hTags hr
              have hKtLt : digestAllLt32 kt.1 := hLts kt List.mem_cons_self
              have hKtTag : kt.2 < natLimit := hTags kt List.mem_cons_self
              have hRestLt : ∀ x ∈ rest, digestAllLt32 x.1 :=
                fun x hx => hLts x (List.mem_cons_of_mem _ hx)
              have hRestTag : ∀ x ∈ rest, x.2 < natLimit :=
                fun x hx => hTags x (List.mem_cons_of_mem _ hx)
              dsimp only [KeyedTagsListRel] at hr
              have hPairAndTl :
                  ValOk cert dummyEnc shHd (firEncTagsPair P desc kt) ∧
                  ValOk cert dummyEnc shTl (firEncTagsList P desc rest) :=
                extract_valOk_boxed (fun _ ⟨_, _, _, hhd, htl⟩ =>
                  ⟨hHdEq ▸ extract_valOk_boxed (fun _ h => (keyedTagsPairRel_to_tvr_valOk hDigOk hPairOk hKtLt hKtTag h).2) hhd,
                   hTlEq ▸ extract_valOk_boxed (fun _ h => (ih hRestLt hRestTag h).2) htl⟩) hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyCons.symm ▸ memCons) atCons keyCons.symm
                (by simp [arCons]) (by simp [arCons]) ?_,
                .data hdata (keyCons.symm ▸ memCons)
                  (.cons hPairAndTl.1 (.cons hPairAndTl.2 .nil))⟩
              refine boxedValRel_imp (fun w ⟨whd, wtl, hw, hhd, htl⟩ => ?_) hr
              refine ⟨[whd, wtl], by rw [← nmCons, ← keyCons] at hw; exact hw, ?_⟩
              refine tvrDataFields_cons_boxed hHdPtr ?_ (tvrDataFields_cons_boxed hTlPtr ?_ .nil)
              · exact boxedValRel_imp
                  (fun whd' hhd' => by
                    rw [hHdRep]
                    exact (keyedTagsPairRel_to_tvr_valOk hDigOk hPairOk hKtLt hKtTag hhd').1)
                  hhd
              · exact boxedValRel_imp
                  (fun wtl' htl' => by rw [hTlRep]; exact (ih hRestLt hRestTag htl').1)
                  htl
          · cases hCtors

/-- **Input-direction `VerifyParams` bridge (`ParamsRel` → `TVR` + `ValOk`)**. -/
theorem paramsRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hBytesOk : checkByteListDesc P cert feat desc.bytes = true)
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hBPairOk : checkPairDesc P cert feat desc.bytesPair desc.digest.dataId
      (dataShapeOk P cert feat desc.bytes.dataId) = true)
    (hBListOk : checkListDesc P cert feat desc.bytesList desc.bytesPair.dataId = true)
    (hTPairOk : checkPairDesc P cert feat desc.tagsPair desc.digest.dataId
      (u56ShapeOk P cert feat) = true)
    (hTListOk : checkListDesc P cert feat desc.tagsList desc.tagsPair.dataId = true)
    (hParamsOk : checkParamsStructDesc P cert feat desc = true)
    {h : Heap F} {p : VerifyParams} {v : SourceValue F}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hr : ParamsRel desc h p v) :
    TVR P cert feat h (.data desc.params.dataId) (firEncParams P desc p) v ∧
    ValOk cert dummyEnc (.data desc.params.dataId) (firEncParams P desc p) := by
  unfold checkParamsStructDesc at hParamsOk
  dsimp only at hParamsOk
  cases hdata : cert.data? desc.params.dataId with
  | none => rw [hdata] at hParamsOk; cases hParamsOk
  | some D =>
    rw [hdata] at hParamsOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hParamsOk
    obtain ⟨hIsPtr, hCtor⟩ := hParamsOk
    cases hMkF : ctorFieldsAt? P D desc.params.idxMk desc.params.mkCtor 7 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | _⟩⟩⟩⟩⟩⟩⟩
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true, beq_iff_eq] at hCtor
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩,
          hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩ := hCtor
        obtain ⟨hs0Eq, hs0Rep⟩ := dataShapeOk_sound hs0
        obtain ⟨hs1Eq, hs1Rep⟩ := dataShapeOk_sound hs1
        obtain ⟨hs2Eq, hs2Rep⟩ := dataShapeOk_sound hs2
        obtain ⟨hs3Eq, hs3Rep⟩ := dataShapeOk_sound hs3
        obtain ⟨hs4Eq, hs4Rep⟩ := dataShapeOk_sound hs4
        obtain ⟨hs5Eq, hs5Rep⟩ := dataShapeOk_sound hs5
        obtain ⟨hs6Eq, hs6Rep⟩ := dataShapeOk_sound hs6
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩ := hKeys
        have hVals : ValsOk cert dummyEnc [s0, s1, s2, s3, s4, s5, s6]
            [firEncBytes P desc p.claim, firEncBytesList P desc p.consts,
             firEncBytesList P desc p.blobs, firEncBytesList P desc p.roles,
             firEncBytesList P desc p.trees, firEncTagsList P desc p.hints,
             firEncBytesList P desc p.advice] :=
          extract_valOk_boxed (fun _ ⟨_, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6⟩ =>
            .cons (hs0Eq ▸ extract_valOk_boxed (fun _ hb => (dataByteListRel_to_tvr_valOk hBytesOk hb).2) h0)
            (.cons (hs1Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk1 hb).2) h1)
            (.cons (hs2Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk2 hb).2) h2)
            (.cons (hs3Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk3 hb).2) h3)
            (.cons (hs4Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk4 hb).2) h4)
            (.cons (hs5Eq ▸ extract_valOk_boxed (fun _ hb => (keyedTagsListRel_to_tvr_valOk hDigOk hTPairOk hTListOk hk5 hHints hb).2) h5)
            (.cons (hs6Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk6 hb).2) h6)
            .nil))))))) hr
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [arMk]) (by simp [arMk]) ?_,
          .data hdata (keyMk.symm ▸ memMk) hVals⟩
        refine boxedValRel_imp (fun w ⟨w0, w1, w2, w3, w4, w5, w6, hw, h0, h1, h2, h3, h4, h5, h6⟩ => ?_) hr
        refine ⟨[w0, w1, w2, w3, w4, w5, w6], by rw [← nmMk, ← keyMk] at hw; exact hw, ?_⟩
        exact tvrDataFields_cons_boxed hp0
          (boxedValRel_imp (fun _ hb => by rw [hs0Rep]; exact (dataByteListRel_to_tvr_valOk hBytesOk hb).1) h0)
          (tvrDataFields_cons_boxed hp1
            (boxedValRel_imp (fun _ hb => by rw [hs1Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk1 hb).1) h1)
            (tvrDataFields_cons_boxed hp2
              (boxedValRel_imp (fun _ hb => by rw [hs2Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk2 hb).1) h2)
              (tvrDataFields_cons_boxed hp3
                (boxedValRel_imp (fun _ hb => by rw [hs3Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk3 hb).1) h3)
                (tvrDataFields_cons_boxed hp4
                  (boxedValRel_imp (fun _ hb => by rw [hs4Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk4 hb).1) h4)
                  (tvrDataFields_cons_boxed hp5
                    (boxedValRel_imp (fun _ hb => by rw [hs5Rep]; exact (keyedTagsListRel_to_tvr_valOk hDigOk hTPairOk hTListOk hk5 hHints hb).1) h5)
                    (tvrDataFields_cons_boxed hp6
                      (boxedValRel_imp (fun _ hb => by rw [hs6Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk6 hb).1) h6)
                      .nil))))))
      · cases hCtor

/-- **Full 17-argument entry bridge**: from `desc.matches P cert root = true`,
`ParamsRel desc h p vp`, and `claimDigestAllLt32 d`, constructs BOTH `TVRs` and `ValsOk`
for `firEncParams P desc p :: firEncDigestArgs d`, plus confirms the root's return
representation satisfies `isFieldNat = true`. -/
theorem paramsAndDigest_to_tvrs_valsOk {P : Program} {cert : ShapeCert}
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd)
    {desc : ParamsDesc} (hdesc : desc.matches P cert root = true)
    {h : Heap F} {p : VerifyParams} {vp : SourceValue F} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hParams : ParamsRel desc h p vp) (hDig : claimDigestAllLt32 d) :
    TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
      (firEncParams P desc p :: firEncDigestArgs d)
      (vp :: (digestToFields (F := F) d).map .field) ∧
    ValsOk cert dummyEnc (cert.fn root).params
      (firEncParams P desc p :: firEncDigestArgs d) ∧
    (repOf P cert (scanFeatures P) (cert.fn root).ret).isFieldNat = true := by
  unfold ParamsDesc.matches at hdesc
  dsimp only at hdesc
  rw [hfun] at hdesc
  simp only [Bool.and_eq_true, beq_iff_eq] at hdesc
  obtain ⟨⟨⟨⟨⟨⟨⟨hBytes, hDigD⟩, hBPair⟩, hBList⟩, hTPair⟩, hTList⟩, hPStruct⟩,
    ⟨hVarEq, hRetFn⟩, hParamMatch⟩ := hdesc
  have hMapEq : ((fd.params.map Prod.fst).map fun x =>
      repOf P cert (scanFeatures P) ((cert.fn root).var x)) =
      (cert.fn root).params.map (repOf P cert (scanFeatures P)) := by
    rw [← hVarEq]
    simp only [List.map_map]
    rfl
  rw [hMapEq]
  cases hpList : (cert.fn root).params with
  | nil => rw [hpList] at hParamMatch; cases hParamMatch
  | cons shP rest0 =>
    rw [hpList] at hParamMatch
    rcases rest0 with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨s9, _ | ⟨s10, _ | ⟨s11, _ | ⟨s12, _ | ⟨s13, _ | ⟨s14, _ | ⟨s15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · simp only [Bool.and_eq_true] at hParamMatch
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hshP, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩, hs10⟩, hs11⟩, hs12⟩, hs13⟩, hs14⟩, hs15⟩ := hParamMatch
      obtain ⟨hshPEq, hshPRep⟩ := dataShapeOk_sound hshP
      obtain ⟨hPTvr, hPVal⟩ :=
        paramsRel_to_tvr_valOk hBytes hDigD hBPair hBList hTPair hTList hPStruct hKeys hHints hParams
      obtain ⟨⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩,
        ⟨hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15⟩⟩ := hDig
      obtain ⟨t0, v0, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs0 hw0
      obtain ⟨t1, v1, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs1 hw1
      obtain ⟨t2, v2, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs2 hw2
      obtain ⟨t3, v3, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs3 hw3
      obtain ⟨t4, v4, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs4 hw4
      obtain ⟨t5, v5, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs5 hw5
      obtain ⟨t6, v6, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs6 hw6
      obtain ⟨t7, v7, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs7 hw7
      obtain ⟨t8, v8, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs8 hw8
      obtain ⟨t9, v9, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs9 hw9
      obtain ⟨t10, v10, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs10 hw10
      obtain ⟨t11, v11, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs11 hw11
      obtain ⟨t12, v12, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs12 hw12
      obtain ⟨t13, v13, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs13 hw13
      obtain ⟨t14, v14, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs14 hw14
      obtain ⟨t15, v15, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs15 hw15
      refine ⟨?_, ?_, hRetFn⟩
      · simp only [List.map_cons, List.map_nil, firEncDigestArgs, digestToFields, claimDigestToNats, digestToNats, List.cons_append, List.nil_append]
        exact .cons (hshPRep.symm ▸ hPTvr)
          (.cons t0 (.cons t1 (.cons t2 (.cons t3 (.cons t4 (.cons t5 (.cons t6 (.cons t7
          (.cons t8 (.cons t9 (.cons t10 (.cons t11 (.cons t12 (.cons t13 (.cons t14 (.cons t15 .nil))))))))))))))))
      · simp only [firEncDigestArgs, claimDigestToNats, digestToNats, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
        exact .cons (hshPEq.symm ▸ hPVal)
          (.cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons v6 (.cons v7
          (.cons v8 (.cons v9 (.cons v10 (.cons v11 (.cons v12 (.cons v13 (.cons v14 (.cons v15 .nil))))))))))))))))
    · cases hParamMatch

end ValueRelations


end IxCC.AiurBackend.ParamsEntry
