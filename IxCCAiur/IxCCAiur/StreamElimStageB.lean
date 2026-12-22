import IxCCAiur.StreamElimBridge
import IxCCAiur.CertifiedBindingsCodecBytes

/-! # Stage A × Stage B Certified Composition Glue (`IxCCAiur.StreamElimStageB`)

Closes the Stage A (`ByteList → Bytes::Stream` + `readParamsStreamFn`) × Stage B
(9 certified `BytesPrim` / `IxCodec` stream-typed bindings) composition gap identified in `#436`,
preserving **exact `dOrig = dOpt` (`+0` depth slack)** and **`+0` ROM slack (`ShadowHeap`)**
without touching or copying untouched stream tails:

1. **Section 1 (Pure `DataByteList` Combinators & Bidirectional `isCodecPure` Simulation):**
   - `popDOneE`, `popDBytesE` (0 `.store`, `hOrig' = hOrig`), `consDVarsE` (`ShadowHeap.snoc_orig_byteList`).
   - `vPrependWord4E` & `vPrependDigestE` (depth-1 `hint` + depth-0 `UInt8::from_field` + `assertEq`
     + `C21` stores onto untouched tail, shared by `write_u32_le`, `prepend_digest`, and `digest_to_stream`).
   - `CodecValRel` + decidable `isCodecPure` bidirectional simulation (`wOpt ↔ wOrig`) at exact depth.
2. **Section 2 (Lockstep `DataByteList` Mirrors of `IxCodec` Read/Skip/Slice Helpers):**
   - Pure `DataByteList` mirrors of `read_u64_le`, `read_tag_u64_add`, `read_tag_wide`,
     `read_tag_tail`, `read_tag{0,2,4}`, `read_addr32`, `skip_bytes_n` (8-byte unrolled),
     and `read_bytes_slice` (8-byte unrolled).
   - Bidirectional lockstep bisimulation at **exact depth `dSub`** against `CodecPrimWorld`,
     so untouched tails are NEVER traversed and backward soundness reuses `CodecPrimContracts`
     and `eval_skip_bytes_n_N_bound` / `eval_read_bytes_slice_N_bound` directly.
3. **Section 3 (`StageBOpKind`, `StageBSpec`, `virtualOrigWorldAB`, & Decidable Checker):**
   - Discovers and checks all 9 Stage B stream-typed bindings alongside `f13` (`blake3.hash_words`)
     and all `D`-free `kp`/`bp` bindings, building `virtualOrigWorldAB` and `checkStreamElimStageABBridge`.
4. **Section 4 (`bigLoweredWorld_virtualOrigWorldAB` & `streamWorldBridgeN_of_virtualOrigWorldAB`):**
   - Discharges `StreamWorldBridgeN.bound_call` for `f13`, all 9 Stage B ops, and all `D`-free bound ops.
5. **Section 5 (`BigBoundSoundRelativeBelow` on `virtualOrigWorldAB` for All 9 Stage B Ops):**
   - Zero new `hBody` proofs: every theorem accepts the exact same `hBody` signature as
     `CertifiedBindingsCodecBytes`, plus `bigBoundHookBelow_virtualOrigWorldAB`.
6. **Section 6 (`#guard_msgs #print axioms` Fences):**
   - Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`. -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.StreamElimStageB

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn funName qualified qualifyName qualifyExpr qualifyExprF qualifyTy
   vE litE addE subE callE letE matchE seqE natLimit isPlainExpr isPlainList
   hasDoubleColon moduleName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName dataIsPtr scanFeatures)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BigLoweredWorld BTVR BTVRs bigFast paramBigReps retBigRep RelClockBound)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.Blake3Spec (byteStreamEnum)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListDesc DataByteListRel)
open IxCC.AiurBackend.CompressionIntrinsics
  (canElimByteList rewriteByteListFn ByteListAbsTy absTyOfLower absTyOfLowerList isProgQualified)
open IxCC.AiurBackend.CompressionIntrinsicsProof (StreamValRel)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.StreamElimBridge
  (ValNoStreamOrD ValHasAbsTy2 ShadowValRel ShadowHeap
   WorldRelAgreeOn evalFnN_rel_shadow U8FromFieldSpec u8FromFieldSpec_of_check
   checkU8FromFieldMap F13StageASpec checkF13StageA discoverF13StageASpec?
   virtualToStream64Name virtualToStream64Body bound_call_blake3_hash_words
   StreamWorldBridgeN RetShape RetSafety checkCombinedRetSafetyMap
   computeCombinedRetSafetyMap retCertGuaranteesNoD retCertUncondSafe
   evalFnN_ret_shape_unfusedWorldExcept evalFnN_ret_valNoStreamOrD_unfusedWorldExcept
   enumClosureNoD computeNoDEnums absTyNoDClosed absTyNoDClosedList
   collectStageAExtCalls collectProgSubNames subworldPred
   blake3LibraryWorld_transfer exprHintsFieldOnly)
open IxCC.AiurBackend.BoundLink (DigestWordsLayout)
open IxCC.AiurBackend.CodecBytesBoundSound
  (BigBoundHookBelow BigBoundSoundRelativeBelow BigSlotBridge
   DigestWordsInLayout ParseTagNLayout ParseAddrWordsLayout
   ParseBytesLayout SkipResLayout DataByteListLayout
   StreamInBridge StreamOutBridge firDigestWordsNat unpackDigestWordsBody
   wrapWords8Body mkTagResultBody)

private def mulE (a b : Expr) : Expr := .binary .mul a b

/-- Kernel-reducible string prefix predicate on `toList`. -/
def strHasPrefix (pre s : String) : Bool :=
  s.toList.take pre.toList.length == pre.toList

/-! ## Section 1: Pure `DataByteList` Combinators, `CodecValRel`, & `isCodecPure` Simulation -/

section Combinators

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Pure existential materialization of a `ByteStreamRel` for any `bs : List UInt8` on a fresh heap. -/
theorem byteStreamRel_exists_of_list (bs : List UInt8) :
    ∃ (h : Heap F) (s : SourceValue F), ByteStreamRel h bs s := by
  let a := Aiur.Library.Bytes.allocByteStream (F := F) byteStreamEnum [] bs
  exact ⟨a.2, a.1, Aiur.Library.Bytes.alloc_byte_stream_rep byteStreamEnum [] bs⟩

/-- Pure `DataByteList` 1-byte pop (zero `.store`, zero function calls). -/
def popDOneE (d : DataByteListDesc) (cur : Expr) (bVar rVar : String)
    (failExpr contExpr : Expr) : Expr :=
  matchE cur
    [(.construct (.named d.enumName []) d.nilCtor [], failExpr),
     (.construct (.named d.enumName []) d.consCtor [.bind bVar, .bind (rVar ++ "_p")],
      letE rVar (.load (vE (rVar ++ "_p"))) contExpr)]

/-- Pure `DataByteList` `k`-byte pop mirroring `CodecPrimSpec.popBytesE` (zero `.store`). -/
def popDBytesE (d : DataByteListDesc) (failExpr : Expr) :
    List String → Expr → String → Expr → Expr
  | [], cur, restVar, cont => letE restVar cur cont
  | [bVar], cur, restVar, cont =>
    popDOneE d cur bVar restVar failExpr cont
  | bVar :: b2 :: more, cur, restVar, cont =>
    let rTmp := bVar ++ "_r"
    popDOneE d cur bVar rTmp failExpr
      (popDBytesE d failExpr (b2 :: more) (vE rTmp) restVar cont)

/-- Pure `DataByteList` `k`-byte prepend mirroring `CodecPrimSpec.consVarsE`. -/
def consDVarsE (d : DataByteListDesc) : List String → Expr → Expr
  | [], tailExpr => tailExpr
  | b :: bs, tailExpr =>
    .construct d.enumName (some []) d.consCtor [vE b, .store (consDVarsE d bs tailExpr)]

/-- Empty `DataByteList` literal expression (`C14()`). -/
def dataNilE (d : DataByteListDesc) : Expr :=
  .construct d.enumName (some []) d.nilCtor []

/-- Linear pack of 2 `Field` expressions `b0 + 256*b1`. -/
def pack2FE (b0 b1 : Expr) : Expr :=
  addE b0 (mulE (litE 256) b1)

/-- Linear pack of 3 `Field` expressions `b0 + 256*b1 + 65536*b2`. -/
def pack3FE (b0 b1 b2 : Expr) : Expr :=
  addE (pack2FE b0 b1) (mulE (litE 65536) b2)

/-- Linear pack of 4 `Field` expressions `b0 + 256*b1 + 65536*b2 + 16777216*b3`. -/
def pack4FE (b0 b1 b2 b3 : Expr) : Expr :=
  addE (pack3FE b0 b1 b2) (mulE (litE 16777216) b3)

/-- Linear pack of 7 `Field` expressions into one `< 2^56` `Field`. -/
def pack7FE (b0 b1 b2 b3 b4 b5 b6 : Expr) : Expr :=
  addE (addE (addE (pack4FE b0 b1 b2 b3)
    (mulE (litE 4294967296) b4))
    (mulE (litE 1099511627776) b5))
    (mulE (litE 281474976710656) b6)

/-- `UInt8::to_field` call wrapper matching `CodecPrimSpec.u8ToF`. -/
def u8ToFE (e : Expr) : Expr :=
  callE "UInt8::to_field" [e]

/-- Depth-1 `DataByteList` 4-byte LE word prepender: hints 4 byte fields, range-checks each via
depth-0 `UInt8::from_field`, asserts `pack4FE = wExpr`, and prepends 4 `DataByteList` cells
onto `tailExpr` (never traversing `tailExpr`!). -/
def vPrependWord4E (d : DataByteListDesc) (pfx : String) (wExpr tailExpr : Expr) : Expr :=
  let b0 := pfx ++ "_0"
  let b1 := pfx ++ "_1"
  let b2 := pfx ++ "_2"
  let b3 := pfx ++ "_3"
  .letValue (.tuple [.bind b0, .bind b1, .bind b2, .bind b3])
    (.hint (.tuple [.field, .field, .field, .field]) wExpr "bytes_le") <|
  seqE (callE "UInt8::from_field" [vE b0]) <|
  seqE (callE "UInt8::from_field" [vE b1]) <|
  seqE (callE "UInt8::from_field" [vE b2]) <|
  seqE (callE "UInt8::from_field" [vE b3]) <|
  seqE (.builtin (.assertEq (Lower.assertion "stageB.word4: recompose"))
    [pack4FE (vE b0) (vE b1) (vE b2) (vE b3), wExpr]) <|
  consDVarsE d [b0, b1, b2, b3] tailExpr

/-- Depth-1 `DataByteList` 32-byte digest prepender from `[Field; 8]` expression `arrExpr`
onto `tailExpr` (never traversing `tailExpr`!). -/
def vPrependDigest8E (d : DataByteListDesc) (arrExpr tailExpr : Expr) : Expr :=
  letE "_sb_arr" arrExpr <|
  (List.range 8).foldr (fun i acc =>
    vPrependWord4E d s!"_sb_w{i}" (.index (vE "_sb_arr") i) acc) tailExpr

/-- Pop 4 bytes from `cur` (`DataByteList`), pack into 1 LE `UInt32` field `wVar`, bind tail
to `restVar`, and continue with `contExpr` (jumping to `failExpr` on EOF). -/
def popDWord4E (d : DataByteListDesc) (cur : Expr) (wVar restVar : String)
    (failExpr contExpr : Expr) : Expr :=
  popDBytesE d failExpr ["_b0", "_b1", "_b2", "_b3"] cur restVar <|
  letE wVar (pack4FE (u8ToFE (vE "_b0")) (u8ToFE (vE "_b1"))
              (u8ToFE (vE "_b2")) (u8ToFE (vE "_b3"))) contExpr

/-- Structural value relation between `Bytes::Stream` (`hS`) and `DataByteList` (`hD`)
inside `IxCodec` read/skip/slice bodies (fields, tuples of scalars/streams, and byte streams). -/
inductive CodecValRel (d : DataByteListDesc) (hS hD : Heap F) :
    SourceValue F → SourceValue F → Prop where
  | field (x : F) : CodecValRel d hS hD (.field x) (.field x)
  | tuple {xs ys : List (SourceValue F)}
      (items : List.Forall₂ (CodecValRel d hS hD) xs ys) :
      CodecValRel d hS hD (.tuple xs) (.tuple ys)
  | stream {bs : List UInt8} {vS vD : SourceValue F}
      (hs : ByteStreamRel hS bs vS)
      (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD) :
      CodecValRel d hS hD vS vD

/-- Pointwise non-`"_v_"` environment lookup relation for `CodecValRel` (immune to internal `"_v_p"`
pointer temporaries and binder order). -/
def CodecEnvRel (d : DataByteListDesc) (hS hD : Heap F)
    (locS locD : Environment F Nat) : Prop :=
  ∀ x, (!strHasPrefix "_v_" x) = true →
    (∀ vS, locS.find? (·.1 == x) = some (x, vS) →
      ∃ vD, locD.find? (·.1 == x) = some (x, vD) ∧ CodecValRel d hS hD vS vD) ∧
    (∀ vD, locD.find? (·.1 == x) = some (x, vD) →
      ∃ vS, locS.find? (·.1 == x) = some (x, vS) ∧ CodecValRel d hS hD vS vD)

private theorem evalExprN_var_inv_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {x : String} {h h' : Heap F} {v v0 : SourceValue F}
    (ev : EvalExprN w d types loc (.var x) h v h')
    (hf : loc.find? (·.1 == x) = some (x, v0)) : v0 = v ∧ h = h' := by
  cases ev with
  | var hf' => rw [hf'] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; exact ⟨hf.2.symm, rfl⟩

private theorem evalExprN_tuple2_inv_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d types loc (.tuple [e0, e1]) h r h') :
    ∃ v0 v1 h1, r = .tuple [v0, v1] ∧
      EvalExprN w d types loc e0 h v0 h1 ∧ EvalExprN w d types loc e1 h1 v1 h' := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1
    exact ⟨_, _, _, rfl, a0, a1⟩

private theorem evalExprN_tuple3_inv_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d types loc (.tuple [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2, r = .tuple [v0, v1, v2] ∧
      EvalExprN w d types loc e0 h v0 h1 ∧ EvalExprN w d types loc e1 h1 v1 h2 ∧
      EvalExprN w d types loc e2 h2 v2 h' := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2
    exact ⟨_, _, _, _, _, rfl, a0, a1, a2⟩

private theorem evalExprN_tuple4_inv_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d types loc (.tuple [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3, r = .tuple [v0, v1, v2, v3] ∧
      EvalExprN w d types loc e0 h v0 h1 ∧ EvalExprN w d types loc e1 h1 v1 h2 ∧
      EvalExprN w d types loc e2 h2 v2 h3 ∧ EvalExprN w d types loc e3 h3 v3 h' := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2 with | cons a3 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, _, _, rfl, a0, a1, a2, a3⟩

private theorem evalExprN_tuple5_inv_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F}
    {r : SourceValue F}
    (ev : EvalExprN w d types loc (.tuple [e0, e1, e2, e3, e4]) h r h') :
    ∃ v0 v1 v2 v3 v4 h1 h2 h3 h4, r = .tuple [v0, v1, v2, v3, v4] ∧
      EvalExprN w d types loc e0 h v0 h1 ∧ EvalExprN w d types loc e1 h1 v1 h2 ∧
      EvalExprN w d types loc e2 h2 v2 h3 ∧ EvalExprN w d types loc e3 h3 v3 h4 ∧
      EvalExprN w d types loc e4 h4 v4 h' := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2 with | cons a3 t3 =>
    cases t3 with | cons a4 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, _, _, rfl, a0, a1, a2, a3, a4⟩

private theorem evalExprN_let_wild_inv_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d types loc (.letValue .wildcard e1 e2) h r h') :
    ∃ v1 h1, EvalExprN w d types loc e1 h v1 h1 ∧ EvalExprN w d types loc e2 h1 r h' := by
  cases ev with
  | letValue ev1 hm ev2 =>
    simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, ev1, by simpa using ev2⟩

private theorem evalExprN_matchValue_nil_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {scr body : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' h'' : Heap F} {v r : SourceValue F}
    (evScr : EvalExprN w d types loc scr h v h')
    (hsel : SourceSemantics.selectArm w types h' v arms = .ok (some ([], body)))
    (evBody : EvalExprN w d types loc body h' r h'') :
    EvalExprN w d types loc (.matchValue scr arms) h r h'' :=
  .matchValue evScr hsel (by simpa using evBody)

omit [DecidableEq F] in
theorem CodecValRel.mono {d : DataByteListDesc} {hS hS' hD hD' : Heap F}
    (extS : Heap.Extends hS hS') (extD : Heap.Extends hD hD') :
    ∀ {vS vD : SourceValue F}, CodecValRel d hS hD vS vD → CodecValRel d hS' hD' vS vD
  | _, _, .field x => .field x
  | _, _, .tuple items => .tuple (by
      have go : ∀ {xs ys}, List.Forall₂ (CodecValRel d hS hD) xs ys →
          (∀ x ∈ xs, ∀ y, CodecValRel d hS hD x y → CodecValRel d hS' hD' x y) →
          List.Forall₂ (CodecValRel d hS' hD') xs ys := by
        intro xs ys hfl ih
        induction hfl with
        | nil => exact .nil
        | cons hd _ ihr =>
          exact .cons (ih _ List.mem_cons_self _ hd)
            (ihr fun a ha => ih a (List.mem_cons_of_mem _ ha))
      exact go items fun _ _ _ h => h.mono extS extD)
  | _, _, .stream hs hd => .stream (hs.mono extS) (hd.mono extD)
termination_by vS _ _ => sizeOf vS
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [DecidableEq F] in
theorem CodecValRel.toStreamValRel {d : DataByteListDesc} {hS hD : Heap F} :
    ∀ {vS vD : SourceValue F}, CodecValRel d hS hD vS vD → StreamValRel d hS hD vS vD
  | _, _, .field x => .field x
  | _, _, .tuple items => .tuple (by
      have go : ∀ {xs ys}, List.Forall₂ (CodecValRel d hS hD) xs ys →
          (∀ x ∈ xs, ∀ y, CodecValRel d hS hD x y → StreamValRel d hS hD x y) →
          List.Forall₂ (StreamValRel d hS hD) xs ys := by
        intro xs ys hfl ih
        induction hfl with
        | nil => exact .nil
        | cons hd _ ihr =>
          exact .cons (ih _ List.mem_cons_self _ hd)
            (ihr fun a ha => ih a (List.mem_cons_of_mem _ ha))
      exact go items fun _ _ _ h => h.toStreamValRel)
  | _, _, .stream hs hd => .byteList hs hd
termination_by vS _ _ => sizeOf vS
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [DecidableEq F] in
theorem CodecEnvRel.mono {d : DataByteListDesc} {hS hS' hD hD' : Heap F}
    {locS locD : Environment F Nat}
    (extS : Heap.Extends hS hS') (extD : Heap.Extends hD hD')
    (h : CodecEnvRel d hS hD locS locD) : CodecEnvRel d hS' hD' locS locD := by
  intro x hx
  exact ⟨fun vS hf =>
      let ⟨vD, hfD, hr⟩ := (h x hx).1 vS hf
      ⟨vD, hfD, hr.mono extS extD⟩,
    fun vD hf =>
      let ⟨vS, hfS, hr⟩ := (h x hx).2 vD hf
      ⟨vS, hfS, hr.mono extS extD⟩⟩

omit [DecidableEq F] in
theorem CodecEnvRel.nil {d : DataByteListDesc} {hS hD : Heap F} :
    CodecEnvRel d hS hD [] [] := by
  intro x _
  exact ⟨fun _ hf => by simp at hf, fun _ hf => by simp at hf⟩

omit [DecidableEq F] in
theorem CodecEnvRel.cons {d : DataByteListDesc} {hS hD : Heap F}
    {locS locD : Environment F Nat} {nm : String} {vS vD : SourceValue F}
    (hr : CodecValRel d hS hD vS vD) (h : CodecEnvRel d hS hD locS locD) :
    CodecEnvRel d hS hD ((nm, vS) :: locS) ((nm, vD) :: locD) := by
  intro x hx
  constructor
  · intro uS hf
    simp only [List.find?_cons] at hf ⊢
    by_cases hnm : (nm == x) = true
    · rw [hnm] at hf ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hf ⊢
      obtain ⟨rfl, rfl⟩ := hf; exact ⟨vD, ⟨rfl, rfl⟩, hr⟩
    · have hnf : (nm == x) = false := Bool.eq_false_iff.mpr hnm
      rw [hnf] at hf ⊢; exact (h x hx).1 uS hf
  · intro uD hf
    simp only [List.find?_cons] at hf ⊢
    by_cases hnm : (nm == x) = true
    · rw [hnm] at hf ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hf ⊢
      obtain ⟨rfl, rfl⟩ := hf; exact ⟨vS, ⟨rfl, rfl⟩, hr⟩
    · have hnf : (nm == x) = false := Bool.eq_false_iff.mpr hnm
      rw [hnf] at hf ⊢; exact (h x hx).2 uD hf

omit [DecidableEq F] in
theorem CodecEnvRel.popStep {d : DataByteListDesc} {hS hD : Heap F}
    {locS locD : Environment F Nat} {bVar rVar : String} {b : UInt8}
    {sTl vTl ptrV : SourceValue F}
    (hne : bVar ≠ rVar) (hr : CodecValRel d hS hD sTl vTl)
    (h : CodecEnvRel d hS hD locS locD) :
    CodecEnvRel d hS hD
      ((bVar, .field (b.toNat : F)) :: (rVar, sTl) :: locS)
      ((rVar, vTl) :: (bVar, .field (b.toNat : F)) :: ("_v_p", ptrV) :: locD) := by
  intro x hx
  have hvp : ("_v_p" == x) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hx
  constructor
  · intro uS hf
    simp only [List.find?_cons] at hf ⊢
    by_cases hb : (bVar == x) = true
    · have hbx : bVar = x := beq_iff_eq.mp hb
      have hrf : (rVar == x) = false := beq_eq_false_iff_ne.mpr (hbx ▸ hne.symm)
      rw [hb] at hf; rw [hrf, hb]
      simp only [Option.some.injEq, Prod.mk.injEq] at hf ⊢
      obtain ⟨rfl, rfl⟩ := hf; exact ⟨_, ⟨rfl, rfl⟩, .field _⟩
    · have hbf : (bVar == x) = false := Bool.eq_false_iff.mpr hb
      rw [hbf] at hf
      by_cases hr' : (rVar == x) = true
      · rw [hr'] at hf ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at hf ⊢
        obtain ⟨rfl, rfl⟩ := hf; exact ⟨vTl, ⟨rfl, rfl⟩, hr⟩
      · have hrf : (rVar == x) = false := Bool.eq_false_iff.mpr hr'
        rw [hrf] at hf ⊢; rw [hbf, hvp]
        exact (h x hx).1 uS hf
  · intro uD hf
    simp only [List.find?_cons] at hf ⊢
    by_cases hr' : (rVar == x) = true
    · have hrx : rVar = x := beq_iff_eq.mp hr'
      have hbf : (bVar == x) = false := beq_eq_false_iff_ne.mpr (hrx ▸ hne)
      rw [hr'] at hf; rw [hbf, hr']
      simp only [Option.some.injEq, Prod.mk.injEq] at hf ⊢
      obtain ⟨rfl, rfl⟩ := hf; exact ⟨sTl, ⟨rfl, rfl⟩, hr⟩
    · have hrf : (rVar == x) = false := Bool.eq_false_iff.mpr hr'
      rw [hrf] at hf
      by_cases hb : (bVar == x) = true
      · rw [hb] at hf ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at hf ⊢
        obtain ⟨rfl, rfl⟩ := hf; exact ⟨_, ⟨rfl, rfl⟩, .field _⟩
      · have hbf : (bVar == x) = false := Bool.eq_false_iff.mpr hb
        rw [hbf, hvp] at hf; rw [hbf, hrf]
        exact (h x hx).2 uD hf

omit [DecidableEq F] in
theorem CodecEnvRel.find?_fwd {d : DataByteListDesc} {hS hD : Heap F}
    {locS locD : Environment F Nat} (h : CodecEnvRel d hS hD locS locD)
    {nm : String} (hnm : (!strHasPrefix "_v_" nm) = true) {vS : SourceValue F}
    (hf : locS.find? (·.1 == nm) = some (nm, vS)) :
    ∃ vD, locD.find? (·.1 == nm) = some (nm, vD) ∧ CodecValRel d hS hD vS vD :=
  (h nm hnm).1 vS hf

omit [DecidableEq F] in
theorem CodecEnvRel.find?_bwd {d : DataByteListDesc} {hS hD : Heap F}
    {locS locD : Environment F Nat} (h : CodecEnvRel d hS hD locS locD)
    {nm : String} (hnm : (!strHasPrefix "_v_" nm) = true) {vD : SourceValue F}
    (hf : locD.find? (·.1 == nm) = some (nm, vD)) :
    ∃ vS, locS.find? (·.1 == nm) = some (nm, vS) ∧ CodecValRel d hS hD vS vD :=
  (h nm hnm).2 vD hf

omit [DecidableEq F] in
theorem CodecValRel.field_inv_fwd {d : DataByteListDesc} {hS hD : Heap F}
    {x : F} {vD : SourceValue F} (h : CodecValRel d hS hD (.field x) vD) :
    vD = .field x := by
  cases h with
  | field _ => rfl
  | stream hs _ => cases hs

omit [DecidableEq F] in
theorem CodecValRel.field_inv_bwd {d : DataByteListDesc} {hS hD : Heap F}
    {vS : SourceValue F} {x : F} (h : CodecValRel d hS hD vS (.field x)) :
    vS = .field x := by
  cases h with
  | field _ => rfl
  | stream _ hd => cases hd

omit [DecidableEq F] in
theorem byteStreamRel_det_sb (fc : FieldCompatible F) {h : Heap F}
    {l1 l2 : List UInt8} {v : SourceValue F}
    (h1 : ByteStreamRel h l1 v) (h2 : ByteStreamRel h l2 v) : l1 = l2 :=
  Aiur.Library.List.repList_inj (fun {b1 b2 _} hb1 hb2 => by
    rw [hb1] at hb2
    injection hb2 with hbCast
    have hnat : b1.toNat = b2.toNat :=
      fc.natCast_inj (by have := b1.toNat_lt; omega) (by have := b2.toNat_lt; omega) hbCast
    exact UInt8.toNat_inj.mp hnat) h1 h2

omit [DecidableEq F] in
theorem CodecValRel.stream_inv_fwd (fc : FieldCompatible F) {d : DataByteListDesc} {hS hD : Heap F}
    {bs : List UInt8} {vS vD : SourceValue F}
    (hs : ByteStreamRel hS bs vS) (h : CodecValRel d hS hD vS vD) :
    DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD := by
  cases h with
  | field _ => cases hs
  | tuple _ => cases hs
  | stream hs' hd' =>
    have hEq := byteStreamRel_det_sb fc hs hs'
    subst hEq; exact hd'

omit [DecidableEq F] in
theorem dataByteListRel_det_sb (fc : FieldCompatible F) {en nilC consC : String}
    (hne : nilC ≠ consC) {h : Heap F} :
    ∀ {l1 l2 : List UInt8} {v : SourceValue F},
      DataByteListRel en nilC consC h l1 v →
      DataByteListRel en nilC consC h l2 v →
      l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 v h1 h2
    cases h1
    generalize hv : (Value.construct en nilC [] : SourceValue F) = v0 at h2
    cases h2 with
    | nil => rfl
    | cons _ _ => injection hv with _ hc; exact False.elim (hne hc)
  | cons b1 tl1 ih =>
    intro l2 v h1 h2
    cases h1 with | cons hp1 htl1 =>
    generalize hv : (Value.construct en consC [.field (b1.toNat : F), .ptr (.enum en) _] : SourceValue F) = v0 at h2
    cases h2 with
    | nil => injection hv with _ hc; exact False.elim (hne hc.symm)
    | @cons b2 tl2 addr2 vTl2 hp2 htl2 =>
      injection hv with _ _ hargs
      injection hargs with hbF hptrF
      injection hbF with hbCast
      injection hptrF with hptrE
      injection hptrE with _ haddrEq
      subst haddrEq
      have hbEq : b1 = b2 := by
        have hnat : b1.toNat = b2.toNat :=
          fc.natCast_inj (by have := b1.toNat_lt; omega) (by have := b2.toNat_lt; omega) hbCast
        exact UInt8.toNat_inj.mp hnat
      rw [hp1, Option.some.injEq] at hp2
      subst hp2
      exact congrArg₂ List.cons hbEq (ih htl1 htl2)

omit [DecidableEq F] in
theorem CodecValRel.stream_inv_bwd (fc : FieldCompatible F) {d : DataByteListDesc} {hS hD : Heap F}
    (hne : d.nilCtor ≠ d.consCtor)
    {bs : List UInt8} {vS vD : SourceValue F}
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (h : CodecValRel d hS hD vS vD) :
    ByteStreamRel hS bs vS := by
  cases h with
  | field _ => cases hd
  | tuple _ => cases hd
  | stream hs' hd' =>
    have hEq := dataByteListRel_det_sb fc hne hd hd'
    subst hEq; exact hs'

/-! ### 1.1 Heap-Free Expression & `UInt8`/`IxCodec::split_56_8_to_32_32` Transport Across Arbitrary Heaps -/

/-- Pure field/tuple-of-fields predicate on `SourceValue F`. -/
def valIsFieldOnly : SourceValue F → Bool
  | .field _ => true
  | .tuple xs => (xs.map valIsFieldOnly).all id
  | _ => false

omit [DecidableEq F] in
theorem codecValRel_of_fieldOnly {d : DataByteListDesc} {hS hD : Heap F} :
    ∀ {v : SourceValue F}, valIsFieldOnly v = true → CodecValRel d hS hD v v
  | .field x, _ => .field x
  | .tuple xs, h => .tuple (by
      have go : ∀ {l : List (SourceValue F)},
          (l.map valIsFieldOnly).all id = true →
          (∀ x ∈ l, valIsFieldOnly x = true → CodecValRel d hS hD x x) →
          List.Forall₂ (CodecValRel d hS hD) l l := by
        intro l hl ih
        induction l with
        | nil => exact .nil
        | cons a tl ihr =>
          simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hl
          exact .cons (ih a List.mem_cons_self hl.1)
            (ihr hl.2 fun b hb => ih b (List.mem_cons_of_mem _ hb))
      exact go (by simpa [valIsFieldOnly] using h) fun x _ hx => codecValRel_of_fieldOnly hx)
  | .ptr _ _, h => by simp [valIsFieldOnly] at h
  | .construct _ _ _, h => by simp [valIsFieldOnly] at h
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [DecidableEq F] in
theorem codecValRel_eq_of_fieldOnly_left {d : DataByteListDesc} {hS hD : Heap F} :
    ∀ {vS vD : SourceValue F}, valIsFieldOnly vS = true → CodecValRel d hS hD vS vD → vS = vD
  | _, _, _, .field _ => rfl
  | _, _, h, .tuple items => by
    congr 1
    have go : ∀ {xs ys : List (SourceValue F)},
        (xs.map valIsFieldOnly).all id = true →
        List.Forall₂ (CodecValRel d hS hD) xs ys →
        (∀ x ∈ xs, ∀ y, valIsFieldOnly x = true → CodecValRel d hS hD x y → x = y) →
        xs = ys := by
      intro xs ys hfo hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hfo
        exact congrArg₂ List.cons (ih _ List.mem_cons_self _ hfo.1 hd)
          (ihr hfo.2 fun a ha => ih a (List.mem_cons_of_mem _ ha))
    exact go (by simpa [valIsFieldOnly] using h) items fun _ _ _ hfo hr => codecValRel_eq_of_fieldOnly_left hfo hr
  | _, _, h, .stream hs _ => by cases hs <;> simp [valIsFieldOnly] at h
termination_by vS _ _ _ => sizeOf vS
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [DecidableEq F] in
theorem codecValRel_eq_of_fieldOnly_right {d : DataByteListDesc} {hS hD : Heap F} :
    ∀ {vS vD : SourceValue F}, valIsFieldOnly vD = true → CodecValRel d hS hD vS vD → vS = vD
  | _, _, _, .field _ => rfl
  | _, _, h, .tuple items => by
    congr 1
    have go : ∀ {xs ys : List (SourceValue F)},
        (ys.map valIsFieldOnly).all id = true →
        List.Forall₂ (CodecValRel d hS hD) xs ys →
        (∀ y ∈ ys, ∀ x, valIsFieldOnly y = true → CodecValRel d hS hD x y → x = y) →
        xs = ys := by
      intro xs ys hfo hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hfo
        exact congrArg₂ List.cons (ih _ List.mem_cons_self _ hfo.1 hd)
          (ihr hfo.2 fun a ha => ih a (List.mem_cons_of_mem _ ha))
    exact go (by simpa [valIsFieldOnly] using h) items fun _ _ _ hfo hr => codecValRel_eq_of_fieldOnly_right hfo hr
  | _, _, h, .stream _ hd => by cases hd <;> simp [valIsFieldOnly] at h
termination_by _ vD _ _ => sizeOf vD
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

/-- Predicate: `EvalFnN w1 d nm args h1 r h1'` is heap-free and transports to `w2` on any heap `h2`. -/
def HeapFreeCall (w1 w2 : World F) (nm : String) : Prop :=
  ∀ {d : Nat} {args : List (SourceValue F)} {h1 h1' h2 : Heap F} {r : SourceValue F},
    EvalFnN w1 d nm args h1 r h1' →
    h1' = h1 ∧ EvalFnN w2 d nm args h2 r h2

mutual

/-- Structural predicate: pattern uses no `.load` (hence `matchPattern` is heap-independent). -/
def patNoLoad : Aiur.Generic.Pattern F → Prop
  | .literal _ | .wildcard | .bind _ => True
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps => patNoLoadList ps
  | .load _ | .global _ _ | .orElse _ _ _ | .repeat _ _ | .record _ _ => False

def patNoLoadList : List (Aiur.Generic.Pattern F) → Prop
  | [] => True
  | p :: ps => patNoLoad p ∧ patNoLoadList ps

end

mutual

/-- Structural predicate: expression performs no `.load`/`.store`, no `.control`, no `ptrEq`,
only uses `patNoLoad` patterns, and every `.call` satisfies `pred`. -/
def exprHeapFree (pred : String → Prop) (types : Types) : Aiur.Generic.Expr F → Prop
  | .literal _ | .var _ => True
  | .tuple xs | .array xs => exprHeapFreeList pred types xs
  | .index e _ | .project e _ | .slice e _ _ | .repeat e _ | .neg e | .hint _ e _ =>
      exprHeapFree pred types e
  | .binary _ a b => exprHeapFree pred types a ∧ exprHeapFree pred types b
  | .builtin op xs =>
      (match op with | .ptrEq => False | _ => True) ∧ exprHeapFreeList pred types xs
  | .letValue p rhs body =>
      patNoLoad p ∧ exprHeapFree pred types rhs ∧ exprHeapFree pred types body
  | .matchValue s arms =>
      exprHeapFree pred types s ∧ exprHeapFreeArms pred types arms
  | .call nm targs xs =>
      pred (instanceName types nm targs) ∧ exprHeapFreeList pred types xs
  | _ => False

def exprHeapFreeList (pred : String → Prop) (types : Types) : List (Aiur.Generic.Expr F) → Prop
  | [] => True
  | e :: es => exprHeapFree pred types e ∧ exprHeapFreeList pred types es

def exprHeapFreeArms (pred : String → Prop) (types : Types) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → Prop
  | [] => True
  | (p, b) :: rest => patNoLoad p ∧ exprHeapFree pred types b ∧ exprHeapFreeArms pred types rest

end

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach_eq_sb {A : Type}
    (f : A → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith (fun p v => f p.val v) xs.attach vs = matchListWith f xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.attach_cons, matchListWith, bind, Except.bind, pure, Except.pure]
      cases f x v with
      | error _ => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some _ =>
          dsimp only
          have hmap : ∀ {α β : Type} (g : α → β)
              (f' : β → SourceValue F → Except EvalError (Option (Environment F Nat)))
              (as : List α) (ws : List (SourceValue F)),
              matchListWith f' (as.map g) ws = matchListWith (fun a w => f' (g a) w) as ws := by
            intro α β g f' as
            induction as with
            | nil => intro ws; cases ws <;> rfl
            | cons a as' iha =>
              intro ws; cases ws with
              | nil => rfl
              | cons w ws' =>
                simp only [List.map_cons, matchListWith, bind, Except.bind, pure, Except.pure]
                cases f' (g a) w with
                | error _ => rfl
                | ok o' => cases o' <;> simp [iha]
          rw [hmap, ih]

omit [Field F] in
mutual

private theorem matchPattern_patNoLoad_eq {w1 w2 : World F} {types : Types} {h1 h2 : Heap F} :
    ∀ {p : Aiur.Generic.Pattern F} {v : SourceValue F},
      patNoLoad p → w1.matchPattern types h1 p v = w2.matchPattern types h2 p v
  | .literal _, _, _ => by simp [World.matchPattern, matchPatternWith]
  | .wildcard, _, _ => by simp [World.matchPattern, matchPatternWith]
  | .bind _, _, _ => by simp [World.matchPattern, matchPatternWith]
  | .tuple ps, v, hp => by
    cases v with
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith]
      split
      · rfl
      · exact (matchListWith_attach_eq_sb (fun q u => w1.matchPattern types h1 q u) ps vs).trans
          ((matchListWith_patNoLoad_eq (w1 := w1) (w2 := w2) (h1 := h1) (h2 := h2) hp).trans
            (matchListWith_attach_eq_sb (fun q u => w2.matchPattern types h2 q u) ps vs).symm)
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith]
  | .array ps, v, hp => by
    cases v with
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith]
      split
      · rfl
      · exact (matchListWith_attach_eq_sb (fun q u => w1.matchPattern types h1 q u) ps vs).trans
          ((matchListWith_patNoLoad_eq (w1 := w1) (w2 := w2) (h1 := h1) (h2 := h2) hp).trans
            (matchListWith_attach_eq_sb (fun q u => w2.matchPattern types h2 q u) ps vs).symm)
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith]
  | .construct _ _ ps, v, hp => by
    cases v with
    | construct _ _ vs =>
      simp only [World.matchPattern, matchPatternWith]
      split
      · rfl
      · exact (matchListWith_attach_eq_sb (fun q u => w1.matchPattern types h1 q u) ps vs).trans
          ((matchListWith_patNoLoad_eq (w1 := w1) (w2 := w2) (h1 := h1) (h2 := h2) hp).trans
            (matchListWith_attach_eq_sb (fun q u => w2.matchPattern types h2 q u) ps vs).symm)
    | field _ | ptr _ _ | tuple _ => simp [World.matchPattern, matchPatternWith]
  | .constructAs _ _ _ ps, v, hp => by
    cases v with
    | construct _ _ vs =>
      simp only [World.matchPattern, matchPatternWith]
      split
      · rfl
      · exact (matchListWith_attach_eq_sb (fun q u => w1.matchPattern types h1 q u) ps vs).trans
          ((matchListWith_patNoLoad_eq (w1 := w1) (w2 := w2) (h1 := h1) (h2 := h2) hp).trans
            (matchListWith_attach_eq_sb (fun q u => w2.matchPattern types h2 q u) ps vs).symm)
    | field _ | ptr _ _ | tuple _ => simp [World.matchPattern, matchPatternWith]
  | .load _, _, hp | .global _ _, _, hp | .orElse _ _ _, _, hp
  | .repeat _ _, _, hp | .record _ _, _, hp => False.elim hp

private theorem matchListWith_patNoLoad_eq {w1 w2 : World F} {types : Types} {h1 h2 : Heap F} :
    ∀ {ps : List (Aiur.Generic.Pattern F)} {vs : List (SourceValue F)},
      patNoLoadList ps →
      matchListWith (fun p v => w1.matchPattern types h1 p v) ps vs =
      matchListWith (fun p v => w2.matchPattern types h2 p v) ps vs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, ⟨hp, hps⟩ => by
    simp only [matchListWith, bind, Except.bind]
    rw [matchPattern_patNoLoad_eq (w1 := w1) (w2 := w2) (h1 := h1) (h2 := h2) hp]
    cases w2.matchPattern types h2 p v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ =>
        dsimp only
        rw [matchListWith_patNoLoad_eq hps]

end

omit [Field F] in
private theorem selectArm_patNoLoad_eq {w1 w2 : World F} {types : Types} {h1 h2 : Heap F}
    {pred : String → Prop} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)} {v : SourceValue F},
      exprHeapFreeArms pred types arms →
      SourceSemantics.selectArm w1 types h1 v arms = SourceSemantics.selectArm w2 types h2 v arms
  | [], _, _ => rfl
  | (p, b) :: rest, v, ⟨hp, _, hrest⟩ => by
    simp only [SourceSemantics.selectArm, bind, Except.bind]
    rw [matchPattern_patNoLoad_eq (w1 := w1) (w2 := w2) (h1 := h1) (h2 := h2) hp]
    cases w2.matchPattern types h2 p v with
    | error _ => rfl
    | ok o =>
      cases o with
      | some _ => rfl
      | none => exact selectArm_patNoLoad_eq hrest

omit [Field F] in
private theorem exprHeapFreeArms_of_selectArm {w : World F} {types : Types} {h : Heap F}
    {pred : String → Prop} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)} {v : SourceValue F}
      {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      exprHeapFreeArms pred types arms →
      SourceSemantics.selectArm w types h v arms = .ok (some (bs, body)) →
      exprHeapFree pred types body
  | [], _, _, _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, v, bs, body, ⟨_, hb, hrest⟩, hsel => by
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : w.matchPattern types h p v with
    | error _ => rw [hm] at hsel; cases hsel
    | ok o =>
      rw [hm] at hsel
      cases o with
      | some bs' =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        exact hsel.2 ▸ hb
      | none => exact exprHeapFreeArms_of_selectArm hrest hsel

mutual

/-- Transport any heap-free `EvalExprN` from `(w1, h1)` to `(w2, h2)` at the exact same depth. -/
theorem evalExprN_heapFree_transport {w1 w2 : World F} {pred : String → Prop}
    (haux : InlineFuseProof.SameAuxWorld w1 w2)
    (hcal : ∀ nm, pred nm → HeapFreeCall w1 w2 nm)
    {d : Nat} {types : Types} :
    ∀ {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {h1 h1' h2 : Heap F}
      {r : SourceValue F},
      exprHeapFree pred types e →
      EvalExprN w1 d types locals e h1 r h1' →
      h1' = h1 ∧ EvalExprN w2 d types locals e h2 r h2
  | _, _, _, _, _, _, _, .literal => ⟨rfl, .literal⟩
  | _, _, _, _, _, _, _, .var hf => ⟨rfl, .var hf⟩
  | _, .tuple _, _, _, _, _, hf, .tuple ha => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, ha2⟩ := evalArgsN_heapFree_transport haux hcal hf ha
    exact ⟨rfl, .tuple ha2⟩
  | _, .array _, _, _, _, _, hf, .array ha => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, ha2⟩ := evalArgsN_heapFree_transport haux hcal hf ha
    exact ⟨rfl, .array ha2⟩
  | _, .repeat _ _, _, _, _, _, hf, .repeat hv => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hv2⟩ := evalExprN_heapFree_transport haux hcal hf hv
    exact ⟨rfl, .repeat hv2⟩
  | _, .index _ _, _, _, _, _, hf, .index hv hp => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hv2⟩ := evalExprN_heapFree_transport haux hcal hf hv
    exact ⟨rfl, .index hv2 hp⟩
  | _, .project _ _, _, _, _, _, hf, .project hv hp => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hv2⟩ := evalExprN_heapFree_transport haux hcal hf hv
    exact ⟨rfl, .project hv2 hp⟩
  | _, .slice _ _ _, _, _, _, _, hf, .slice hv hs => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hv2⟩ := evalExprN_heapFree_transport haux hcal hf hv
    exact ⟨rfl, .slice hv2 hs⟩
  | _, .neg _, _, _, _, _, hf, .neg hv ho => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hv2⟩ := evalExprN_heapFree_transport haux hcal hf hv
    exact ⟨rfl, .neg hv2 ho⟩
  | _, .binary _ _ _, _, _, _, _, hf, .binary hl hr ho => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hl2⟩ := evalExprN_heapFree_transport haux hcal hf.1 hl
    obtain ⟨rfl, hr2⟩ := evalExprN_heapFree_transport haux hcal hf.2 hr
    exact ⟨rfl, .binary hl2 hr2 ho⟩
  | _, .hint _ _ _, _, _, _, _, hf, .hint hk ht => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hk2⟩ := evalExprN_heapFree_transport haux hcal hf hk
    exact ⟨rfl, .hint hk2 (haux.typed_eq ▸ ht)⟩
  | _, .builtin op _, _, _, _, _, hf, .builtin ha hap => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, ha2⟩ := evalArgsN_heapFree_transport haux hcal hf.2 ha
    cases op with
    | ptrEq => exact False.elim hf.1
    | ascribe _ | debug _ | assertEq _ => exact ⟨rfl, .builtin ha2 hap⟩
  | _, .letValue _ _ _, _, _, h2, _, hf, .letValue hv hm hb => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hv2⟩ := evalExprN_heapFree_transport haux hcal (h2 := h2) hf.2.1 hv
    have hm2 := (matchPattern_patNoLoad_eq (w1 := w1) (w2 := w2) (h2 := h2) hf.1).symm.trans hm
    obtain ⟨rfl, hb2⟩ := evalExprN_heapFree_transport haux hcal (h2 := h2) hf.2.2 hb
    exact ⟨rfl, .letValue hv2 hm2 hb2⟩
  | _, .matchValue _ _, _, _, h2, _, hf, .matchValue hs hsel hb => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, hs2⟩ := evalExprN_heapFree_transport haux hcal (h2 := h2) hf.1 hs
    have hbF := exprHeapFreeArms_of_selectArm hf.2 hsel
    have hsel2 := (selectArm_patNoLoad_eq (w1 := w1) (w2 := w2) (h2 := h2) hf.2).symm.trans hsel
    obtain ⟨rfl, hb2⟩ := evalExprN_heapFree_transport haux hcal (h2 := h2) hbF hb
    exact ⟨rfl, .matchValue hs2 hsel2 hb2⟩
  | _, .call _ _ _, _, _, _, _, hf, .call hlt ha hc => by
    dsimp only [exprHeapFree] at hf
    obtain ⟨rfl, ha2⟩ := evalArgsN_heapFree_transport haux hcal hf.2 ha
    obtain ⟨rfl, hc2⟩ := hcal _ hf.1 hc
    exact ⟨rfl, .call hlt ha2 hc2⟩
  | _, .global _ _, _, _, _, _, hf, .global _ _ _ => False.elim hf
  | _, .update _ _, _, _, _, _, hf, .update _ _ => False.elim hf
  | _, .record _ _, _, _, _, _, hf, .record _ => False.elim hf
  | _, .member _ _, _, _, _, _, hf, .member _ _ => False.elim hf
  | _, .construct _ _ _ _, _, _, _, _, hf, .construct _ => False.elim hf
  | _, .constructAs _ _ _ _, _, _, _, _, hf, .constructAs _ => False.elim hf
  | _, .store _, _, _, _, _, hf, .store _ => False.elim hf
  | _, .load _, _, _, _, _, hf, .load _ _ => False.elim hf
  | _, .control _ _, _, _, _, _, hf, .block _ => False.elim hf
  | _, .control _ _, _, _, _, _, hf, .blockExit _ => False.elim hf

theorem evalArgsN_heapFree_transport {w1 w2 : World F} {pred : String → Prop}
    (haux : InlineFuseProof.SameAuxWorld w1 w2)
    (hcal : ∀ nm, pred nm → HeapFreeCall w1 w2 nm)
    {d : Nat} {types : Types} :
    ∀ {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)} {h1 h1' h2 : Heap F}
      {vs : List (SourceValue F)},
      exprHeapFreeList pred types es →
      EvalArgsN w1 d types locals es h1 vs h1' →
      h1' = h1 ∧ EvalArgsN w2 d types locals es h2 vs h2
  | _, [], _, _, _, _, _, .nil => ⟨rfl, .nil⟩
  | _, _ :: _, _, _, _, _, ⟨hhF, htF⟩, .cons hh ht => by
    obtain ⟨rfl, hh2⟩ := evalExprN_heapFree_transport haux hcal hhF hh
    obtain ⟨rfl, ht2⟩ := evalArgsN_heapFree_transport haux hcal htF ht
    exact ⟨rfl, .cons hh2 ht2⟩

end

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_constantExpr_sb : ∀ c : Constant F, isPlainExpr (constantExpr c) = true
  | .field _ => by rw [constantExpr]; rfl
  | .ptr _ a => Empty.elim a
  | .tuple xs => by
    rw [constantExpr]; simp only [isPlainExpr]
    exact aux xs fun x _ => isPlainExpr_constantExpr_sb x
  | .construct _ _ xs => by
    rw [constantExpr]; simp only [isPlainExpr]
    exact aux xs fun x _ => isPlainExpr_constantExpr_sb x
where
  aux : ∀ cs : List (Constant F), (∀ c ∈ cs, isPlainExpr (constantExpr c) = true) →
      isPlainList (cs.map constantExpr) = true
    | [], _ => rfl
    | c :: rest, ih => by
      simp [isPlainList, ih c List.mem_cons_self,
        aux rest fun z hz => ih z (List.mem_cons_of_mem _ hz)]

private theorem evalExprN_constantExpr_inv_sb {w : World F} {d : Nat} :
    ∀ (c : Constant F) {h0 h0' : Heap F} {r0 : SourceValue F},
      EvalExprN w d [] [] (constantExpr c) h0 r0 h0' → r0 = c.toValue ∧ h0' = h0
  | .field _, _, _, _, he => by
    rw [constantExpr] at he; cases he
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .ptr _ a, _, _, _, _ => Empty.elim a
  | .tuple cs, _, _, _, he => by
    rw [constantExpr] at he; cases he with | tuple ha =>
    obtain ⟨rfl, rfl⟩ := aux cs (fun c _ _ _ _ => evalExprN_constantExpr_inv_sb c) ha
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .construct _ _ cs, _, _, _, he => by
    rw [constantExpr] at he; cases he with | construct ha =>
    obtain ⟨rfl, rfl⟩ := aux cs (fun c _ _ _ _ => evalExprN_constantExpr_inv_sb c) ha
    exact ⟨by simp [Constant.toValue, Value.mapAddress, instanceName, Instance.symbol], rfl⟩
where
  aux : ∀ (cs : List (Constant F)),
      (∀ c ∈ cs, ∀ {h0 h0' : Heap F} {r0 : SourceValue F},
        EvalExprN w d [] [] (constantExpr c) h0 r0 h0' → r0 = c.toValue ∧ h0' = h0) →
      ∀ {h0 h0' : Heap F} {vs : List (SourceValue F)},
        EvalArgsN w d [] [] (cs.map constantExpr) h0 vs h0' →
        vs = cs.map Constant.toValue ∧ h0' = h0
    | [], _, _, _, _, .nil => ⟨rfl, rfl⟩
    | c :: rest, ih, _, _, _, .cons hh ht => by
      obtain ⟨rfl, rfl⟩ := ih c List.mem_cons_self hh
      obtain ⟨rfl, rfl⟩ := aux rest (fun z hz => ih z (List.mem_cons_of_mem _ hz)) ht
      exact ⟨rfl, rfl⟩

private theorem evalExprN_constantExpr_build_sb {w : World F} {d : Nat} :
    ∀ (c : Constant F) (h0 : Heap F), EvalExprN w d [] [] (constantExpr c) h0 c.toValue h0
  | .field x, h0 => by
    simpa [Constant.toValue, Value.mapAddress, constantExpr] using
      (EvalExprN.literal (world := w) (d := d) (types := []) (locals := []) (heap := h0) (x := x))
  | .ptr _ a, _ => Empty.elim a
  | .tuple cs, h0 => by
    rw [constantExpr]
    have hEq : Constant.toValue (Value.tuple cs : Constant F) =
        (Value.tuple (cs.map Constant.toValue) : SourceValue F) := by
      simp [Constant.toValue, Value.mapAddress]
    rw [hEq]
    exact EvalExprN.tuple (aux cs (fun c _ => evalExprN_constantExpr_build_sb c) h0)
  | .construct en ct cs, h0 => by
    rw [constantExpr]
    have hEq : Constant.toValue (Value.construct en ct cs : Constant F) =
        (Value.construct (instanceName [] en (some [])) ct (cs.map Constant.toValue) : SourceValue F) := by
      simp [Constant.toValue, Value.mapAddress, instanceName, Instance.symbol]
    rw [hEq]
    exact EvalExprN.construct (aux cs (fun c _ => evalExprN_constantExpr_build_sb c) h0)
where
  aux : ∀ (cs : List (Constant F)),
      (∀ c ∈ cs, ∀ h0 : Heap F, EvalExprN w d [] [] (constantExpr c) h0 c.toValue h0) →
      ∀ h0 : Heap F, EvalArgsN w d [] [] (cs.map constantExpr) h0 (cs.map Constant.toValue) h0
    | [], _, _ => .nil
    | c :: rest, ih, h0 =>
      .cons (ih c List.mem_cons_self h0) (aux rest (fun z hz => ih z (List.mem_cons_of_mem _ hz)) h0)

/-- Any precommitted map in `s.tables` (not a source function in `s.program`) is a `HeapFreeCall`
between any two worlds whose `prepare` on `nm` agrees with `s.world.prepare`. -/
theorem heapFreeCall_of_tableMap {s : Generic.Source F} {w1 w2 : World F} {nm : String}
    (hnoFn : s.program.sourceFunction? nm = none)
    (hprep1 : ∀ args, w1.prepare nm args = s.world.prepare nm args)
    (hprep2 : ∀ args, w2.prepare nm args = s.world.prepare nm args) :
    HeapFreeCall w1 w2 nm := by
  intro d args h1 h1' h2 r ev
  cases ev with
  | returned hprep hex =>
    rw [hprep1] at hprep
    simp only [Source.world, sourceWorld, hnoFn, bind, Except.bind, pure, Except.pure] at hprep
    cases hlk : Aiur.lookupMap s.tables nm args with
    | error _ => rw [hlk] at hprep; cases hprep
    | ok c =>
      rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨_, _, rfl⟩ := hprep
      exact False.elim (Gadgets.no_evalExit_of_plain (isPlainExpr_constantExpr_sb c) hex.toEvalExit)
  | intro hprep hbody =>
    have hprepS := hprep1 args ▸ hprep
    simp only [Source.world, sourceWorld, hnoFn, bind, Except.bind, pure, Except.pure] at hprepS
    cases hlk : Aiur.lookupMap s.tables nm args with
    | error _ => rw [hlk] at hprepS; cases hprepS
    | ok c =>
      rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
      obtain ⟨rfl, rfl, rfl⟩ := hprepS
      obtain ⟨rfl, rfl⟩ := evalExprN_constantExpr_inv_sb c hbody
      exact ⟨rfl, .intro (by rw [hprep2]; exact hprep1 args ▸ hprep) (evalExprN_constantExpr_build_sb c h2)⟩

/-- Any plain heap-free source function `nm` whose body is `exprHeapFree pred [] body` and agrees
on `w1`/`w2` is a `HeapFreeCall`. -/
theorem heapFreeCall_of_hasFn {w1 w2 : World F} {pred : String → Prop}
    (haux : InlineFuseProof.SameAuxWorld w1 w2)
    (hcal : ∀ m, pred m → HeapFreeCall w1 w2 m)
    {nm : String} {ps : List String} {body : Aiur.Generic.Expr F}
    (hplain : isPlainExpr body = true)
    (hhf : exprHeapFree pred [] body)
    (hprep1 : ∀ args, w1.prepare nm args = w2.prepare nm args)
    (hwf1 : WorldHasFn w1 nm ps body) :
    HeapFreeCall w1 w2 nm := by
  intro d args h1 h1' h2 r ev
  cases ev with
  | returned hprep hex =>
    obtain ⟨_, _, _, rfl⟩ := hwf1 args _ _ _ hprep
    exact False.elim (Gadgets.no_evalExit_of_plain hplain hex.toEvalExit)
  | intro hprep hbody =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hwf1 args _ _ _ hprep
    obtain ⟨rfl, hbody2⟩ := evalExprN_heapFree_transport haux hcal hhf hbody
    exact ⟨rfl, .intro (hprep1 args ▸ hprep) hbody2⟩

/-- Decidable check that `nm` is one of the 6 read-only `UInt8` helpers used by `IxCodec`. -/
def isCodecU8Helper (nm : String) : Bool :=
  nm == "UInt8::to_field" || nm == "UInt8::from_field" || nm == "UInt8::from_fields" ||
  nm == "UInt8::bit_decomposition" || nm == "UInt8::raw_lt" || nm == "UInt8::raw_add"

/-- `HeapFreeCall` bundle for all 6 `UInt8::*` helpers + `IxCodec::split_56_8_to_32_32`
between any two worlds agreeing with `s.world` on non-`Prog` library symbols not in `skip`
when `checkCodecPrimWorld s = true`. -/
structure CodecHelperHeapFree (w1 w2 : World F) : Prop where
  u8 : ∀ nm, isCodecU8Helper nm = true → HeapFreeCall w1 w2 nm
  split56 : HeapFreeCall w1 w2 "IxCodec::split_56_8_to_32_32"

/-- Decidable check that `skip` never skips any `UInt8::*`, `BytesPrim::*`, or `IxCodec::*` symbol. -/
def checkSkipNoStageBLib (skip : List String) : Bool :=
  skip.all fun nm =>
    !strHasPrefix "UInt8::" nm && !strHasPrefix "BytesPrim::" nm && !strHasPrefix "IxCodec::" nm

omit [Field F] [DecidableEq F] in
theorem checkSkipNoStageBLib_not_mem {skip : List String}
    (h : checkSkipNoStageBLib skip = true) {nm : String}
    (hpre : strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "BytesPrim::" nm = true ∨
      strHasPrefix "IxCodec::" nm = true) :
    skip.contains nm = false := by
  cases hc : skip.contains nm with
  | false => rfl
  | true =>
    have hmem : nm ∈ skip := List.contains_iff_mem.mp hc
    have hall := List.all_eq_true.mp h nm hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
    rcases hpre with h1 | h2 | h3
    · rw [h1] at hall; cases hall.1.1
    · rw [h2] at hall; cases hall.1.2
    · rw [h3] at hall; cases hall.2

mutual

private def patNoLoadB : Aiur.Generic.Pattern Nat → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps => patNoLoadBList ps
  | _ => false

private def patNoLoadBList : List (Aiur.Generic.Pattern Nat) → Bool
  | [] => true
  | p :: ps => patNoLoadB p && patNoLoadBList ps

end

mutual

private def exprHeapFreeB (pred : String → Bool) : Aiur.Generic.Expr Nat → Bool
  | .literal _ | .var _ => true
  | .tuple xs | .array xs => exprHeapFreeBList pred xs
  | .index e _ | .project e _ | .slice e _ _ | .repeat e _ | .neg e | .hint _ e _ =>
      exprHeapFreeB pred e
  | .binary _ a b => exprHeapFreeB pred a && exprHeapFreeB pred b
  | .builtin op xs =>
      (match op with | .ptrEq => false | _ => true) && exprHeapFreeBList pred xs
  | .letValue p rhs body =>
      patNoLoadB p && exprHeapFreeB pred rhs && exprHeapFreeB pred body
  | .matchValue s arms => exprHeapFreeB pred s && exprHeapFreeBArms pred arms
  | .call nm (some []) xs => pred nm && exprHeapFreeBList pred xs
  | _ => false

private def exprHeapFreeBList (pred : String → Bool) : List (Aiur.Generic.Expr Nat) → Bool
  | [] => true
  | e :: es => exprHeapFreeB pred e && exprHeapFreeBList pred es

private def exprHeapFreeBArms (pred : String → Bool) :
    List (Aiur.Generic.Pattern Nat × Aiur.Generic.Expr Nat) → Bool
  | [] => true
  | (p, b) :: rest => patNoLoadB p && exprHeapFreeB pred b && exprHeapFreeBArms pred rest

end

omit [DecidableEq F] in
mutual

private theorem patNoLoad_of_bool :
    ∀ {p : Aiur.Generic.Pattern Nat}, patNoLoadB p = true → patNoLoad (p.map (Nat.cast : Nat → F))
  | .literal _, _ => by simp [Aiur.Generic.Pattern.map, patNoLoad]
  | .wildcard, _ => by simp [Aiur.Generic.Pattern.map, patNoLoad]
  | .bind _, _ => by simp [Aiur.Generic.Pattern.map, patNoLoad]
  | .tuple ps, h => by simp only [Aiur.Generic.Pattern.map, patNoLoad]; exact patNoLoadList_of_bool h
  | .array ps, h => by simp only [Aiur.Generic.Pattern.map, patNoLoad]; exact patNoLoadList_of_bool h
  | .construct _ _ ps, h => by simp only [Aiur.Generic.Pattern.map, patNoLoad]; exact patNoLoadList_of_bool h
  | .constructAs _ _ _ ps, h => by simp only [Aiur.Generic.Pattern.map, patNoLoad]; exact patNoLoadList_of_bool h
  | .load _, h | .global _ _, h | .orElse _ _ _, h | .«repeat» _ _, h | .record _ _, h => by
    simp [patNoLoadB] at h

private theorem patNoLoadList_of_bool :
    ∀ {ps : List (Aiur.Generic.Pattern Nat)}, patNoLoadBList ps = true →
      patNoLoadList (ps.map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)))
  | [], _ => trivial
  | p :: ps, h => by
    simp only [patNoLoadBList, Bool.and_eq_true] at h
    exact ⟨patNoLoad_of_bool h.1, patNoLoadList_of_bool h.2⟩

end

omit [DecidableEq F] in
mutual

private theorem exprHeapFree_of_bool {pred : String → Bool} :
    ∀ {e : Aiur.Generic.Expr Nat}, exprHeapFreeB pred e = true →
      exprHeapFree (fun m => pred m = true) [] (e.map (Nat.cast : Nat → F))
  | .literal _, _ => by simp [Aiur.Generic.Expr.map, exprHeapFree]
  | .var _, _ => by simp [Aiur.Generic.Expr.map, exprHeapFree]
  | .tuple xs, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFreeList_of_bool h
  | .array xs, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFreeList_of_bool h
  | .index e _, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFree_of_bool h
  | .project e _, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFree_of_bool h
  | .slice e _ _, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFree_of_bool h
  | .«repeat» e _, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFree_of_bool h
  | .neg e, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFree_of_bool h
  | .hint _ e _, h => by simp only [Aiur.Generic.Expr.map, exprHeapFree]; exact exprHeapFree_of_bool h
  | .binary _ a b, h => by
    simp only [exprHeapFreeB, Bool.and_eq_true] at h
    simp only [Aiur.Generic.Expr.map, exprHeapFree]
    exact ⟨exprHeapFree_of_bool h.1, exprHeapFree_of_bool h.2⟩
  | .builtin op xs, h => by
    simp only [exprHeapFreeB, Bool.and_eq_true] at h
    simp only [Aiur.Generic.Expr.map, exprHeapFree]
    cases op with
    | ptrEq => simp at h
    | ascribe _ | debug _ | assertEq _ => exact ⟨trivial, exprHeapFreeList_of_bool h.2⟩
  | .letValue p rhs body, h => by
    simp only [exprHeapFreeB, Bool.and_eq_true] at h
    simp only [Aiur.Generic.Expr.map, exprHeapFree]
    exact ⟨patNoLoad_of_bool h.1.1, exprHeapFree_of_bool h.1.2, exprHeapFree_of_bool h.2⟩
  | .matchValue s arms, h => by
    simp only [exprHeapFreeB, Bool.and_eq_true] at h
    simp only [Aiur.Generic.Expr.map, exprHeapFree]
    exact ⟨exprHeapFree_of_bool h.1, exprHeapFreeArms_of_bool h.2⟩
  | .call nm (some []) xs, h => by
    simp only [exprHeapFreeB, Bool.and_eq_true] at h
    simp only [Aiur.Generic.Expr.map, exprHeapFree]
    exact ⟨by simpa [instanceName, Instance.symbol] using h.1, exprHeapFreeList_of_bool h.2⟩
  | .call _ none _, h | .call _ (some (_ :: _)) _, h | .global _ _, h | .update _ _, h
  | .record _ _, h | .member _ _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .store _, h | .load _, h | .control _ _, h => by simp [exprHeapFreeB] at h

private theorem exprHeapFreeList_of_bool {pred : String → Bool} :
    ∀ {es : List (Aiur.Generic.Expr Nat)}, exprHeapFreeBList pred es = true →
      exprHeapFreeList (fun m => pred m = true) [] (es.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)))
  | [], _ => trivial
  | e :: es, h => by
    simp only [exprHeapFreeBList, Bool.and_eq_true] at h
    exact ⟨exprHeapFree_of_bool h.1, exprHeapFreeList_of_bool h.2⟩

private theorem exprHeapFreeArms_of_bool {pred : String → Bool} :
    ∀ {arms : List (Aiur.Generic.Pattern Nat × Aiur.Generic.Expr Nat)},
      exprHeapFreeBArms pred arms = true →
      exprHeapFreeArms (fun m => pred m = true) []
        (arms.map fun (p, b) => (p.map (Nat.cast : Nat → F), b.map (Nat.cast : Nat → F)))
  | [], _ => trivial
  | (p, b) :: rest, h => by
    simp only [exprHeapFreeBArms, Bool.and_eq_true] at h
    exact ⟨patNoLoad_of_bool h.1.1, exprHeapFree_of_bool h.1.2, exprHeapFreeArms_of_bool h.2⟩

end

/-- Discharge `CodecHelperHeapFree w1 w2` from `CodecPrimSpec.checkCodecPrimWorld s = true`
whenever `w1` and `w2` share auxiliary fields and agree with `s.world` on all `UInt8::*` and
`IxCodec::*` symbols. -/
theorem codecHelperHeapFree_of_check {s : Generic.Source F} {w1 w2 : World F}
    (haux : InlineFuseProof.SameAuxWorld w1 w2)
    (hprep1 : ∀ nm args, (strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "IxCodec::" nm = true) →
      w1.prepare nm args = s.world.prepare nm args)
    (hprep2 : ∀ nm args, (strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "IxCodec::" nm = true) →
      w2.prepare nm args = s.world.prepare nm args)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    CodecHelperHeapFree w1 w2 := by
  have hcw := CodecPrimSpec.codecPrimWorld_of_check hchk
  simp only [CodecPrimSpec.checkCodecPrimWorld, CodecPrimSpec.checkCodecPrimBaseTables,
    CodecPrimSpec.checkCodecPrimBaseFns, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoFF, hNoRBD⟩, hNoRP⟩, hNoAdd⟩, hNoSub⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    ⟨⟨⟨hToF, hFFs⟩, hBD⟩, hRLt⟩⟩, _⟩ := hchk
  have hMap : ∀ nm, (strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "IxCodec::" nm = true) →
      World.checkNoFunction s nm = true → HeapFreeCall w1 w2 nm :=
    fun nm hpre hno =>
      heapFreeCall_of_tableMap (World.checkNoFunction_sound hno)
        (fun a => hprep1 nm a hpre) (fun a => hprep2 nm a hpre)
  have hFF : HeapFreeCall w1 w2 "UInt8::from_field" :=
    hMap "UInt8::from_field" (Or.inl (by decide)) hNoFF
  have hRBD : HeapFreeCall w1 w2 "UInt8::raw_bit_decomposition" :=
    hMap "UInt8::raw_bit_decomposition" (Or.inl (by decide)) hNoRBD
  have hRP : HeapFreeCall w1 w2 "UInt8::range_pair" :=
    hMap "UInt8::range_pair" (Or.inl (by decide)) hNoRP
  have hAdd : HeapFreeCall w1 w2 "UInt8::raw_add" :=
    hMap "UInt8::raw_add" (Or.inl (by decide)) hNoAdd
  have hSub : HeapFreeCall w1 w2 "UInt8::raw_sub" :=
    hMap "UInt8::raw_sub" (Or.inl (by decide)) hNoSub
  have hW1 : ∀ nm ps body, WorldHasFn s.world nm ps body →
      (strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "IxCodec::" nm = true) → WorldHasFn w1 nm ps body :=
    fun nm _ _ hw hpre a _ _ _ hp => hw a _ _ _ (hprep1 nm a hpre ▸ hp)
  have hToFCall : HeapFreeCall w1 w2 "UInt8::to_field" :=
    heapFreeCall_of_hasFn (pred := fun _ => False) haux (fun _ hf => False.elim hf)
      (by simp [CodecPrimSpec.u8ToFieldBody, isPlainExpr])
      (by simp [CodecPrimSpec.u8ToFieldBody, exprHeapFree])
      (fun a => (hprep1 _ a (Or.inl (by decide))).trans (hprep2 _ a (Or.inl (by decide))).symm)
      (hW1 _ _ _ (World.worldHasFn_of_check s (by decide) hToF) (Or.inl (by decide)))
  have hFFsCall : HeapFreeCall w1 w2 "UInt8::from_fields" :=
    heapFreeCall_of_hasFn (pred := fun m => m = "UInt8::range_pair") haux
      (fun _ hm => hm ▸ hRP)
      (by simp [CodecPrimSpec.u8FromFieldsBody, isPlainExpr, isPlainList])
      (by simp [CodecPrimSpec.u8FromFieldsBody, exprHeapFree, exprHeapFreeList, patNoLoad,
            instanceName, Instance.symbol])
      (fun a => (hprep1 _ a (Or.inl (by decide))).trans (hprep2 _ a (Or.inl (by decide))).symm)
      (hW1 _ _ _ (World.worldHasFn_of_check s (by decide) hFFs) (Or.inl (by decide)))
  have hBDCall : HeapFreeCall w1 w2 "UInt8::bit_decomposition" :=
    heapFreeCall_of_hasFn (pred := fun m => m = "UInt8::raw_bit_decomposition") haux
      (fun _ hm => hm ▸ hRBD)
      (by simp [CodecPrimSpec.u8BitDecompBody, isPlainExpr, isPlainList])
      (by simp [CodecPrimSpec.u8BitDecompBody, exprHeapFree, exprHeapFreeList,
            instanceName, Instance.symbol])
      (fun a => (hprep1 _ a (Or.inl (by decide))).trans (hprep2 _ a (Or.inl (by decide))).symm)
      (hW1 _ _ _ (World.worldHasFn_of_check s (by decide) hBD) (Or.inl (by decide)))
  have hRLtCall : HeapFreeCall w1 w2 "UInt8::raw_lt" :=
    heapFreeCall_of_hasFn (pred := fun m => m = "UInt8::raw_sub") haux
      (fun _ hm => hm ▸ hSub)
      (by simp [CodecPrimSpec.u8RawLtBody, isPlainExpr, isPlainList])
      (by simp [CodecPrimSpec.u8RawLtBody, exprHeapFree, exprHeapFreeList, patNoLoad,
            patNoLoadList, instanceName, Instance.symbol])
      (fun a => (hprep1 _ a (Or.inl (by decide))).trans (hprep2 _ a (Or.inl (by decide))).symm)
      (hW1 _ _ _ (World.worldHasFn_of_check s (by decide) hRLt) (Or.inl (by decide)))
  have hSplitFn : WorldHasFn s.world "IxCodec::split_56_8_to_32_32" ["lo56", "hi8"]
      (CodecPrimSpec.codecSplit568To3232Body.map (Nat.cast : Nat → F)) := by
    have hmem : ("IxCodec::split_56_8_to_32_32", ["lo56", "hi8"],
        CodecPrimSpec.codecSplit568To3232Body.map (Nat.cast : Nat → F)) ∈
        CodecPrimSpec.expectedCodecPrimFns (F := F) := by
      simp [CodecPrimSpec.expectedCodecPrimFns, CodecPrimSpec.expectedCodecPrimFnsNat]
    exact hcw.hasFn _ hmem
  have hSplitPlain : isPlainExpr
      (CodecPrimSpec.codecSplit568To3232Body.map (Nat.cast : Nat → F)) = true := by
    rw [Lower.isPlainExpr_map]; rfl
  have hSplitHF : exprHeapFree (fun m => (m == "UInt8::from_fields") = true) []
      (CodecPrimSpec.codecSplit568To3232Body.map (Nat.cast : Nat → F)) :=
    exprHeapFree_of_bool (pred := fun m => m == "UInt8::from_fields") (by decide)
  have hSplitCall : HeapFreeCall w1 w2 "IxCodec::split_56_8_to_32_32" :=
    heapFreeCall_of_hasFn (pred := fun m => (m == "UInt8::from_fields") = true) haux
      (fun _ hm => (beq_iff_eq.mp hm) ▸ hFFsCall) hSplitPlain hSplitHF
      (fun a => (hprep1 _ a (Or.inr (by decide))).trans (hprep2 _ a (Or.inr (by decide))).symm)
      (hW1 _ _ _ hSplitFn (Or.inr (by decide)))
  refine ⟨fun nm hnm => ?_, hSplitCall⟩
  simp only [isCodecU8Helper, Bool.or_eq_true, beq_iff_eq] at hnm
  rcases hnm with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact hToFCall
  · exact hFF
  · exact hFFsCall
  · exact hBDCall
  · exact hRLtCall
  · exact hAdd


/-! ### 1.2 Generic Bidirectional `isFieldExpr` / `isCodecPure` Simulation, `popDBytesE`, `consDVarsE`, & `vPrependWord4E`/`vPrependDigest8E` -/

/-- Exact arity of the 6 read-only `UInt8::*` helpers used by `IxCodec`. -/
def codecU8HelperArity? : String → Option Nat
  | "UInt8::to_field" => some 1
  | "UInt8::from_field" => some 1
  | "UInt8::from_fields" => some 2
  | "UInt8::bit_decomposition" => some 1
  | "UInt8::raw_lt" => some 2
  | "UInt8::raw_add" => some 2
  | _ => none

/-- Decidable check that a pattern is `.wildcard` or `.bind x` (or tuple/array thereof), returning
all bound variable names in pattern order. -/
def patSimpleBinds? {α : Type} : Aiur.Generic.Pattern α → Option (List String)
  | .wildcard => some []
  | .bind x => some [x]
  | .tuple ps => go ps
  | .array ps => go ps
  | _ => none
where
  go {α : Type} : List (Aiur.Generic.Pattern α) → Option (List String)
    | [] => some []
    | .wildcard :: rest => go rest
    | .bind x :: rest => (go rest).map (x :: ·)
    | _ :: _ => none

/-- Decidable check that a pattern is `.literal _` or `.wildcard`. -/
def patLitOrWild {α : Type} : Aiur.Generic.Pattern α → Bool
  | .literal _ => true
  | .wildcard => true
  | _ => false

mutual

/-- Check that `e` only uses field-typed variables in `fv`, field arithmetic, tuples/arrays,
and `UInt8::*` helpers — hence is completely heap-free and evaluates to a `valIsFieldOnly` value. -/
def isFieldExpr {α : Type} (fv : List String) : Aiur.Generic.Expr α → Bool
  | .literal _ => true
  | .var x => !strHasPrefix "_v_" x && fv.contains x
  | .binary _ a b => isFieldExpr fv a && isFieldExpr fv b
  | .tuple xs => isFieldExprList fv xs
  | .array xs => isFieldExprList fv xs
  | .index a _ => isFieldExpr fv a
  | .call nm (some []) args =>
    (codecU8HelperArity? nm == some args.length) && isFieldExprList fv args
  | .letValue p rhs body =>
    match patSimpleBinds? p with
    | some bs => isFieldExpr fv rhs && isFieldExpr (bs ++ fv) body
    | none => false
  | .matchValue scr arms => isFieldExpr fv scr && isFieldExprArms fv arms
  | _ => false

def isFieldExprList {α : Type} (fv : List String) : List (Aiur.Generic.Expr α) → Bool
  | [] => true
  | x :: xs => isFieldExpr fv x && isFieldExprList fv xs

def isFieldExprArms {α : Type} (fv : List String) :
    List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
  | [] => true
  | (p, b) :: rest => patLitOrWild p && isFieldExpr fv b && isFieldExprArms fv rest

end

mutual

/-- Check that `e` is a heap-free `IxCodec` expression whose non-field values (such as streams)
only pass through `.var`, `.tuple`, `.array`, `.letValue` on field-only RHSs, and `.matchValue`
on field-only scrutinees. -/
def isCodecPure {α : Type} (fv : List String) : Aiur.Generic.Expr α → Bool
  | .literal _ => true
  | .var x => !strHasPrefix "_v_" x
  | .binary _ a b => isFieldExpr fv a && isFieldExpr fv b
  | .tuple xs => isCodecPureList fv xs
  | .array xs => isCodecPureList fv xs
  | .index a _ => isFieldExpr fv a
  | .call nm (some []) args =>
    (codecU8HelperArity? nm == some args.length) && isFieldExprList fv args
  | .letValue p rhs body =>
    match patSimpleBinds? p with
    | some bs => isFieldExpr fv rhs && isCodecPure (bs ++ fv) body
    | none => false
  | .matchValue scr arms => isFieldExpr fv scr && isCodecPureArms fv arms
  | _ => false

def isCodecPureList {α : Type} (fv : List String) : List (Aiur.Generic.Expr α) → Bool
  | [] => true
  | x :: xs => isCodecPure fv x && isCodecPureList fv xs

def isCodecPureArms {α : Type} (fv : List String) :
    List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
  | [] => true
  | (p, b) :: rest => patLitOrWild p && isCodecPure fv b && isCodecPureArms fv rest

end

private theorem patSimpleBinds?_go_map {α β : Type} (f : α → β) :
    ∀ ps : List (Aiur.Generic.Pattern α),
      patSimpleBinds?.go (ps.map (Aiur.Generic.Pattern.map f)) = patSimpleBinds?.go ps
  | [] => rfl
  | .wildcard :: rest => by
    simp only [List.map_cons, Aiur.Generic.Pattern.map, patSimpleBinds?.go, patSimpleBinds?_go_map f rest]
  | .bind x :: rest => by
    simp only [List.map_cons, Aiur.Generic.Pattern.map, patSimpleBinds?.go, patSimpleBinds?_go_map f rest]
  | .literal _ :: _ | .global _ _ :: _ | .orElse _ _ _ :: _ | .load _ :: _
  | .tuple _ :: _ | .array _ :: _ | .repeat _ _ :: _ | .record _ _ :: _
  | .construct _ _ _ :: _ | .constructAs _ _ _ _ :: _ => by
    simp only [List.map_cons, Aiur.Generic.Pattern.map, patSimpleBinds?.go]

private theorem patSimpleBinds?_map {α β : Type} (f : α → β) :
    ∀ p : Aiur.Generic.Pattern α, patSimpleBinds? (p.map f) = patSimpleBinds? p
  | .wildcard | .bind _ | .literal _ | .global _ _ | .orElse _ _ _ | .load _
  | .repeat _ _ | .record _ _ | .construct _ _ _ | .constructAs _ _ _ _ => by
    simp only [Aiur.Generic.Pattern.map, patSimpleBinds?]
  | .tuple ps => by
    simp only [Aiur.Generic.Pattern.map, patSimpleBinds?, patSimpleBinds?_go_map f ps]
  | .array ps => by
    simp only [Aiur.Generic.Pattern.map, patSimpleBinds?, patSimpleBinds?_go_map f ps]

private theorem patLitOrWild_map {α β : Type} (f : α → β) :
    ∀ p : Aiur.Generic.Pattern α, patLitOrWild (p.map f) = patLitOrWild p
  | .literal _ | .wildcard | .bind _ | .global _ _ | .orElse _ _ _ | .load _
  | .tuple _ | .array _ | .repeat _ _ | .record _ _ | .construct _ _ _ | .constructAs _ _ _ _ => by
    simp only [Aiur.Generic.Pattern.map, patLitOrWild]

mutual

private theorem isFieldExpr_map {α β : Type} (f : α → β) :
    ∀ (fv : List String) (e : Aiur.Generic.Expr α), isFieldExpr fv (e.map f) = isFieldExpr fv e
  | _, .literal _ | _, .var _ | _, .global _ _ | _, .repeat _ _ | _, .slice _ _ _
  | _, .builtin _ _ | _, .update _ _ | _, .record _ _ | _, .member _ _
  | _, .construct _ _ _ _ | _, .constructAs _ _ _ _ | _, .project _ _
  | _, .store _ | _, .load _ | _, .hint _ _ _ | _, .neg _ | _, .control _ _
  | _, .call _ none _ | _, .call _ (some (_ :: _)) _ => by
    simp only [Aiur.Generic.Expr.map, isFieldExpr]
  | fv, .binary _ a b => by simp only [Aiur.Generic.Expr.map, isFieldExpr, isFieldExpr_map f fv a, isFieldExpr_map f fv b]
  | fv, .tuple xs => by simp only [Aiur.Generic.Expr.map, isFieldExpr, isFieldExprList_map f fv xs]
  | fv, .array xs => by simp only [Aiur.Generic.Expr.map, isFieldExpr, isFieldExprList_map f fv xs]
  | fv, .index a _ => by simp only [Aiur.Generic.Expr.map, isFieldExpr, isFieldExpr_map f fv a]
  | fv, .call nm (some []) args => by
    simp only [Aiur.Generic.Expr.map, isFieldExpr, List.length_map, isFieldExprList_map f fv args]
  | fv, .letValue p rhs body => by
    simp only [Aiur.Generic.Expr.map, isFieldExpr, patSimpleBinds?_map]
    cases patSimpleBinds? p with
    | none => rfl
    | some bs => simp only [isFieldExpr_map f fv rhs, isFieldExpr_map f (bs ++ fv) body]
  | fv, .matchValue scr arms => by
    simp only [Aiur.Generic.Expr.map, isFieldExpr, isFieldExpr_map f fv scr, isFieldExprArms_map f fv arms]

private theorem isFieldExprList_map {α β : Type} (f : α → β) :
    ∀ (fv : List String) (es : List (Aiur.Generic.Expr α)),
      isFieldExprList fv (es.map (Aiur.Generic.Expr.map f)) = isFieldExprList fv es
  | _, [] => rfl
  | fv, x :: xs => by
    simp only [List.map_cons, isFieldExprList, isFieldExpr_map f fv x, isFieldExprList_map f fv xs]

private theorem isFieldExprArms_map {α β : Type} (f : α → β) :
    ∀ (fv : List String) (arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)),
      isFieldExprArms fv (arms.map fun (p, b) => (p.map f, b.map f)) = isFieldExprArms fv arms
  | _, [] => rfl
  | fv, (p, b) :: rest => by
    simp only [List.map_cons, isFieldExprArms, patLitOrWild_map, isFieldExpr_map f fv b,
      isFieldExprArms_map f fv rest]

end

mutual

private theorem isCodecPure_map {α β : Type} (f : α → β) :
    ∀ (fv : List String) (e : Aiur.Generic.Expr α), isCodecPure fv (e.map f) = isCodecPure fv e
  | _, .literal _ | _, .var _ | _, .global _ _ | _, .repeat _ _ | _, .slice _ _ _
  | _, .builtin _ _ | _, .update _ _ | _, .record _ _ | _, .member _ _
  | _, .construct _ _ _ _ | _, .constructAs _ _ _ _ | _, .project _ _
  | _, .store _ | _, .load _ | _, .hint _ _ _ | _, .neg _ | _, .control _ _
  | _, .call _ none _ | _, .call _ (some (_ :: _)) _ => by
    simp only [Aiur.Generic.Expr.map, isCodecPure]
  | fv, .binary _ a b => by simp only [Aiur.Generic.Expr.map, isCodecPure, isFieldExpr_map f fv a, isFieldExpr_map f fv b]
  | fv, .tuple xs => by simp only [Aiur.Generic.Expr.map, isCodecPure, isCodecPureList_map f fv xs]
  | fv, .array xs => by simp only [Aiur.Generic.Expr.map, isCodecPure, isCodecPureList_map f fv xs]
  | fv, .index a _ => by simp only [Aiur.Generic.Expr.map, isCodecPure, isFieldExpr_map f fv a]
  | fv, .call nm (some []) args => by
    simp only [Aiur.Generic.Expr.map, isCodecPure, List.length_map, isFieldExprList_map f fv args]
  | fv, .letValue p rhs body => by
    simp only [Aiur.Generic.Expr.map, isCodecPure, patSimpleBinds?_map]
    cases patSimpleBinds? p with
    | none => rfl
    | some bs => simp only [isFieldExpr_map f fv rhs, isCodecPure_map f (bs ++ fv) body]
  | fv, .matchValue scr arms => by
    simp only [Aiur.Generic.Expr.map, isCodecPure, isFieldExpr_map f fv scr, isCodecPureArms_map f fv arms]

private theorem isCodecPureList_map {α β : Type} (f : α → β) :
    ∀ (fv : List String) (es : List (Aiur.Generic.Expr α)),
      isCodecPureList fv (es.map (Aiur.Generic.Expr.map f)) = isCodecPureList fv es
  | _, [] => rfl
  | fv, x :: xs => by
    simp only [List.map_cons, isCodecPureList, isCodecPure_map f fv x, isCodecPureList_map f fv xs]

private theorem isCodecPureArms_map {α β : Type} (f : α → β) :
    ∀ (fv : List String) (arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)),
      isCodecPureArms fv (arms.map fun (p, b) => (p.map f, b.map f)) = isCodecPureArms fv arms
  | _, [] => rfl
  | fv, (p, b) :: rest => by
    simp only [List.map_cons, isCodecPureArms, patLitOrWild_map, isCodecPure_map f fv b,
      isCodecPureArms_map f fv rest]

end

/-- Field-only output preservation for all 6 `codecU8HelperArity?` helpers. -/
def CodecHelperFieldOnly (w : World F) : Prop :=
  ∀ nm n d args h r h', codecU8HelperArity? nm = some n → args.length = n →
    (∀ a ∈ args, valIsFieldOnly a = true) →
    EvalFnN w d nm args h r h' → h' = h ∧ valIsFieldOnly r = true

theorem codecHelperFieldOnly_of_base {w : World F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts w) :
    CodecHelperFieldOnly w := by
  intro nm n d args h r h' har hlen hargs evN
  have ev := evN.toEvalFn
  unfold codecU8HelperArity? at har
  split at har
  · cases har
    rcases args with _ | ⟨v0, _ | _⟩
    · cases hlen
    · obtain ⟨rfl, rfl⟩ := hbase.u8_to_field v0 h r h' ev
      exact ⟨rfl, hargs _ List.mem_cons_self⟩
    · cases hlen
  · cases har
    rcases args with _ | ⟨v0, _ | _⟩
    · cases hlen
    · obtain ⟨rfl, rfl, _, _, rfl⟩ := hbase.u8_from_field v0 h r h' ev
      exact ⟨rfl, by simp [valIsFieldOnly]⟩
    · cases hlen
  · cases har
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hlen
    · cases hlen
    · obtain ⟨rfl, rfl, _, _, _, _, rfl, rfl⟩ := hbase.u8_from_fields v0 v1 h r h' ev
      exact ⟨rfl, by simp [valIsFieldOnly]⟩
    · cases hlen
  · cases har
    rcases args with _ | ⟨v0, _ | _⟩
    · cases hlen
    · obtain ⟨rfl, _, _, _, rfl⟩ := hbase.u8_bit_decomposition v0 h r h' ev
      exact ⟨rfl, by simp [valIsFieldOnly]⟩
    · cases hlen
  · cases har
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hlen
    · cases hlen
    · obtain ⟨rfl, _, _, _, _, _, _, rfl⟩ := hbase.u8_raw_lt v0 v1 h r h' ev
      exact ⟨rfl, by simp [valIsFieldOnly]⟩
    · cases hlen
  · cases har
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hlen
    · cases hlen
    · obtain ⟨rfl, _, _, _, _, _, _, rfl⟩ := hbase.u8_raw_add v0 v1 h r h' ev
      exact ⟨rfl, by simp [valIsFieldOnly]⟩
    · cases hlen
  · cases har

theorem codecU8HelperArity_implies_isCodecU8Helper {nm : String} {n : Nat}
    (h : codecU8HelperArity? nm = some n) : isCodecU8Helper nm = true := by
  unfold codecU8HelperArity? at h
  split at h <;> simp [isCodecU8Helper] at *

omit [Field F] [DecidableEq F] in
private theorem patNoLoad_of_patSimpleBinds? {p : Aiur.Generic.Pattern F} {bs : List String}
    (h : patSimpleBinds? p = some bs) : patNoLoad p := by
  have hgo : ∀ (ps : List (Aiur.Generic.Pattern F)) (bs' : List String),
      patSimpleBinds?.go ps = some bs' → patNoLoadList ps := by
    intro ps
    induction ps with
    | nil => intro _ _; trivial
    | cons q rest ih =>
      intro bs' hg
      cases q with
      | wildcard => exact ⟨trivial, ih _ hg⟩
      | bind _ =>
        simp only [patSimpleBinds?.go] at hg
        cases h' : patSimpleBinds?.go rest with
        | none => rw [h'] at hg; cases hg
        | some rs => exact ⟨trivial, ih _ h'⟩
      | literal _ | tuple _ | array _ | record _ _ | construct _ _ _ | constructAs _ _ _ _
      | load _ | global _ _ | orElse _ _ _ | «repeat» _ _ =>
        simp only [patSimpleBinds?.go] at hg; cases hg
  cases p with
  | wildcard => trivial
  | bind _ => trivial
  | tuple ps => exact hgo ps bs h
  | array ps => exact hgo ps bs h
  | literal _ | record _ _ | construct _ _ _ | constructAs _ _ _ _
  | load _ | global _ _ | orElse _ _ _ | «repeat» _ _ =>
    simp only [patSimpleBinds?] at h; cases h

omit [Field F] [DecidableEq F] in
private theorem patNoLoad_of_patLitOrWild {p : Aiur.Generic.Pattern F}
    (h : patLitOrWild p = true) : patNoLoad p := by
  cases p with
  | literal _ => trivial
  | wildcard => trivial
  | _ => simp [patLitOrWild] at h

omit [Field F] in
private theorem matchPattern_patSimpleBinds_spec {w : World F} {h : Heap F}
    {p : Aiur.Generic.Pattern F} {bs : List String} {v : SourceValue F} {binds : Environment F Nat}
    (hp : patSimpleBinds? p = some bs) (hfo : valIsFieldOnly v = true)
    (hm : w.matchPattern [] h p v = .ok (some binds)) :
    binds.map Prod.fst = bs ∧ ∀ b ∈ binds, valIsFieldOnly b.2 = true := by
  have hgo : ∀ {ps : List (Aiur.Generic.Pattern F)} {bs' : List String}
      {vs : List (SourceValue F)} {binds' : Environment F Nat},
      patSimpleBinds?.go ps = some bs' →
      (∀ u ∈ vs, valIsFieldOnly u = true) →
      matchListWith (fun q u => w.matchPattern [] h q u) ps vs = .ok (some binds') →
      binds'.map Prod.fst = bs' ∧ ∀ b ∈ binds', valIsFieldOnly b.2 = true := by
    intro ps
    induction ps with
    | nil =>
      intro bs' vs binds' hg _ hml
      cases vs with
      | nil =>
        simp [patSimpleBinds?.go] at hg; subst hg
        simp [matchListWith, pure, Except.pure] at hml; subst hml
        exact ⟨rfl, fun _ h => by cases h⟩
      | cons _ _ => simp [matchListWith, pure, Except.pure] at hml
    | cons q rest ih =>
      intro bs' vs binds' hg hvs hml
      cases vs with
      | nil => simp [matchListWith, pure, Except.pure] at hml
      | cons u us =>
        cases q with
        | wildcard =>
          simp only [patSimpleBinds?.go] at hg
          simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
          have hq : w.matchPattern [] h .wildcard u = .ok (some []) := by
            simp [World.matchPattern, matchPatternWith, pure, Except.pure]
          rw [hq] at hml
          cases hmR : matchListWith (fun q u => w.matchPattern [] h q u) rest us with
          | error _ => rw [hmR] at hml; cases hml
          | ok oR =>
            rw [hmR] at hml
            cases oR with
            | none => simp at hml
            | some bR =>
              simp only [List.nil_append, Except.ok.injEq, Option.some.injEq] at hml; subst hml
              exact ih hg (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) hmR
        | bind x =>
          simp only [patSimpleBinds?.go] at hg
          cases hgR : patSimpleBinds?.go rest with
          | none => rw [hgR] at hg; cases hg
          | some rs =>
            rw [hgR] at hg; simp only [Option.map_some, Option.some.injEq] at hg; subst hg
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
            have hq : w.matchPattern [] h (.bind x) u = .ok (some [(x, u)]) := by
              simp [World.matchPattern, matchPatternWith, pure, Except.pure]
            rw [hq] at hml
            cases hmR : matchListWith (fun q u => w.matchPattern [] h q u) rest us with
            | error _ => rw [hmR] at hml; cases hml
            | ok oR =>
              rw [hmR] at hml
              cases oR with
              | none => simp at hml
              | some bR =>
                simp only [List.cons_append, List.nil_append, Except.ok.injEq, Option.some.injEq] at hml
                subst hml
                obtain ⟨hmapR, hfoR⟩ := ih hgR (fun z hz => hvs z (List.mem_cons_of_mem _ hz)) hmR
                refine ⟨by simp [hmapR], fun b hb => ?_⟩
                rcases List.mem_cons.mp hb with rfl | hbR
                · exact hvs u List.mem_cons_self
                · exact hfoR b hbR
        | literal _ | tuple _ | array _ | record _ _ | construct _ _ _ | constructAs _ _ _ _
        | load _ | global _ _ | orElse _ _ _ | «repeat» _ _ =>
          simp only [patSimpleBinds?.go] at hg; cases hg
  cases p with
  | wildcard =>
    simp only [patSimpleBinds?, Option.some.injEq] at hp; subst hp
    simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hm
    subst hm
    exact ⟨rfl, fun _ h => by cases h⟩
  | bind x =>
    simp only [patSimpleBinds?, Option.some.injEq] at hp; subst hp
    simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hm
    subst hm
    exact ⟨rfl, fun b hb => by simp at hb; subst hb; exact hfo⟩
  | tuple ps =>
    simp only [patSimpleBinds?] at hp
    cases v with
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · have hml : matchListWith (fun q u => w.matchPattern [] h q u) ps vs = .ok (some binds) :=
          (matchListWith_attach_eq_sb (fun q u => w.matchPattern [] h q u) ps vs).symm.trans hm
        have hvs : ∀ u ∈ vs, valIsFieldOnly u = true := by
          simp only [valIsFieldOnly, List.all_eq_true, List.mem_map, id_eq] at hfo
          intro u hu; exact hfo (valIsFieldOnly u) ⟨u, hu, rfl⟩
        exact hgo hp hvs hml
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
  | array ps =>
    simp only [patSimpleBinds?] at hp
    cases v with
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · have hml : matchListWith (fun q u => w.matchPattern [] h q u) ps vs = .ok (some binds) :=
          (matchListWith_attach_eq_sb (fun q u => w.matchPattern [] h q u) ps vs).symm.trans hm
        have hvs : ∀ u ∈ vs, valIsFieldOnly u = true := by
          simp only [valIsFieldOnly, List.all_eq_true, List.mem_map, id_eq] at hfo
          intro u hu; exact hfo (valIsFieldOnly u) ⟨u, hu, rfl⟩
        exact hgo hp hvs hml
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
  | literal _ | record _ _ | construct _ _ _ | constructAs _ _ _ _
  | load _ | global _ _ | orElse _ _ _ | «repeat» _ _ =>
    simp only [patSimpleBinds?] at hp; cases hp

/-- Local environment condition for `isFieldExpr`: every non-`"_v_"` variable in `fv` maps to the
exact same `valIsFieldOnly` value in `loc1` and `loc2`. -/
def FieldVarsAgree (fv : List String) (loc1 loc2 : Environment F Nat) : Prop :=
  ∀ x ∈ fv, (!strHasPrefix "_v_" x) = true → ∀ v, loc1.find? (·.1 == x) = some (x, v) →
    loc2.find? (·.1 == x) = some (x, v) ∧ valIsFieldOnly v = true

omit [Field F] [DecidableEq F] in
private theorem fieldVarsAgree_prepend {fv : List String} {binds loc1 loc2 : Environment F Nat}
    (h : FieldVarsAgree fv loc1 loc2) (hfo : ∀ b ∈ binds, valIsFieldOnly b.2 = true) :
    FieldVarsAgree (binds.map Prod.fst ++ fv) (binds ++ loc1) (binds ++ loc2) := by
  intro x hx hnv v hfind
  induction binds with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hx hfind ⊢
    exact h x hx hnv v hfind
  | cons b rest ih =>
    rcases b with ⟨bn, bv⟩
    simp only [List.cons_append, List.find?_cons] at hfind ⊢
    by_cases hbx : (bn == x) = true
    · rw [hbx] at hfind ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨rfl, rfl⟩ := hfind
      exact ⟨rfl, hfo (bn, bv) List.mem_cons_self⟩
    · have hbf : (bn == x) = false := Bool.eq_false_iff.mpr hbx
      rw [hbf] at hfind ⊢
      have hne : x ≠ bn := fun heq => by subst heq; simp at hbf
      have hx' : x ∈ rest.map Prod.fst ++ fv := by
        simp only [List.map_cons, List.cons_append, List.mem_cons] at hx
        exact hx.resolve_left hne
      exact ih (fun c hc => hfo c (List.mem_cons_of_mem _ hc)) hx' hfind

omit [Field F] in
private theorem selectArm_patLitOrWild_eq {w1 w2 : World F} {h1 h2 : Heap F}
    {v : SourceValue F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      (∀ ab ∈ arms, patLitOrWild ab.1 = true) →
      SourceSemantics.selectArm w1 [] h1 v arms = SourceSemantics.selectArm w2 [] h2 v arms
  | [], _ => rfl
  | (p, b) :: rest, hall => by
    have hp := patNoLoad_of_patLitOrWild (hall (p, b) List.mem_cons_self)
    simp only [SourceSemantics.selectArm, bind, Except.bind]
    rw [matchPattern_patNoLoad_eq (w1 := w1) (w2 := w2) (h1 := h1) (h2 := h2) hp]
    cases w2.matchPattern [] h2 p v with
    | error _ => rfl
    | ok o =>
      cases o with
      | some _ => rfl
      | none => exact selectArm_patLitOrWild_eq (fun ab hab => hall ab (List.mem_cons_of_mem _ hab))

omit [Field F] in
private theorem selectArm_patLitOrWild_binds_nil {w : World F} {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      (∀ ab ∈ arms, patLitOrWild ab.1 = true) →
      SourceSemantics.selectArm w [] h v arms = .ok (some (bs, body)) →
      bs = [] ∧ ∃ p, (p, body) ∈ arms
  | [], _, _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, bs, body, hall, hsel => by
    have hp := hall (p, b) List.mem_cons_self
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : w.matchPattern [] h p v with
    | error _ => rw [hm] at hsel; cases hsel
    | ok o =>
      rw [hm] at hsel
      cases o with
      | some bs' =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        have hbsNil : bs' = [] := by
          cases p with
          | wildcard =>
            simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hm
            exact hm.symm
          | literal _ =>
            simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
            cases v with
            | field _ =>
              simp only [Aiur.Pattern.bindings] at hm
              split at hm
              · simp only [Option.some.injEq] at hm; exact hm.symm
              · cases hm
            | ptr _ _ | tuple _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
          | _ => simp [patLitOrWild] at hp
        exact ⟨hbsNil, p, List.mem_cons_self⟩
      | none =>
        obtain ⟨rfl, p', hp'⟩ :=
          selectArm_patLitOrWild_binds_nil (fun ab hab => hall ab (List.mem_cons_of_mem _ hab)) hsel
        exact ⟨rfl, p', List.mem_cons_of_mem _ hp'⟩

omit [Field F] [DecidableEq F] in
private theorem valIsFieldOnly_project {v r : SourceValue F} {i : Nat}
    (hfo : valIsFieldOnly v = true) (hp : projectValue v i = .ok r) : valIsFieldOnly r = true := by
  cases v with
  | tuple xs =>
    simp only [projectValue] at hp
    cases hg : xs[i]? with
    | none => rw [hg] at hp; cases hp
    | some u =>
      rw [hg] at hp; simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp
      simp only [valIsFieldOnly, List.all_eq_true, List.mem_map, id_eq] at hfo
      exact hfo (valIsFieldOnly u) ⟨u, List.mem_of_getElem? hg, rfl⟩
  | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hp

private theorem valIsFieldOnly_binop {op : Aiur.BinOp} {v1 v2 r : SourceValue F}
    (ho : evalBinOp op v1 v2 = .ok r) : valIsFieldOnly r = true := by
  rcases v1 with x | _ | _ | _ <;> rcases v2 with y | _ | _ | _ <;> try (simp [evalBinOp] at ho)
  cases op with
  | add | sub | mul =>
    simp only [Except.ok.injEq] at ho; subst ho; simp [valIsFieldOnly]
  | div =>
    by_cases hy : y = 0
    · simp [hy] at ho
    · simp only [hy, ↓reduceIte, Except.ok.injEq] at ho; subst ho; simp [valIsFieldOnly]

private theorem evalArgsN_length_eq_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} :
    ∀ {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN w d types loc es h vs h' → es.length = vs.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ ht => congrArg Nat.succ (evalArgsN_length_eq_sb ht)

private theorem isFieldExpr_call_inv {α : Type} {fv : List String} {nm : String}
    {ta : Option (List Generic.Ty)} {args : List (Generic.Expr α)}
    (h : isFieldExpr fv (.call nm ta args) = true) :
    ta = some [] ∧ codecU8HelperArity? nm = some args.length ∧ isFieldExprList fv args = true := by
  cases ta with
  | none => simp [isFieldExpr] at h
  | some ts =>
    cases ts with
    | cons _ _ => simp [isFieldExpr] at h
    | nil => simpa [isFieldExpr, Bool.and_eq_true, beq_iff_eq] using h

private theorem isFieldExpr_letValue_inv {α : Type} {fv : List String} {p : Generic.Pattern α}
    {e1 e2 : Generic.Expr α} (h : isFieldExpr fv (.letValue p e1 e2) = true) :
    ∃ bs, patSimpleBinds? p = some bs ∧ isFieldExpr fv e1 = true ∧ isFieldExpr (bs ++ fv) e2 = true := by
  simp only [isFieldExpr] at h
  cases hp : patSimpleBinds? p with
  | none => rw [hp] at h; cases h
  | some bs => rw [hp] at h; simp only [Bool.and_eq_true] at h; exact ⟨bs, rfl, h.1, h.2⟩

private theorem isFieldExpr_matchValue_inv {α : Type} {fv : List String} {e : Generic.Expr α}
    {arms : List (Generic.Pattern α × Generic.Expr α)}
    (h : isFieldExpr fv (.matchValue e arms) = true) :
    isFieldExpr fv e = true ∧ ∀ ab ∈ arms, patLitOrWild ab.1 = true ∧ isFieldExpr fv ab.2 = true := by
  simp only [isFieldExpr, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have go : ∀ as : List (Generic.Pattern α × Generic.Expr α),
      isFieldExprArms fv as = true → ∀ ab ∈ as, patLitOrWild ab.1 = true ∧ isFieldExpr fv ab.2 = true := by
    intro as; induction as with
    | nil => intro _ _ hm; cases hm
    | cons x xs ih =>
      intro h1 ab hab
      simp only [isFieldExprArms, Bool.and_eq_true] at h1
      rcases List.mem_cons.mp hab with rfl | hmem
      · exact h1.1
      · exact ih h1.2 ab hmem
  exact go arms h.2

private theorem isCodecPure_call_inv {α : Type} {fv : List String} {nm : String}
    {ta : Option (List Generic.Ty)} {args : List (Generic.Expr α)}
    (h : isCodecPure fv (.call nm ta args) = true) :
    isFieldExpr fv (.call nm ta args) = true := by
  cases ta with
  | none => simp [isCodecPure] at h
  | some ts =>
    cases ts with
    | cons _ _ => simp [isCodecPure] at h
    | nil => simpa [isCodecPure, isFieldExpr] using h

private theorem isCodecPure_letValue_inv {α : Type} {fv : List String} {p : Generic.Pattern α}
    {e1 e2 : Generic.Expr α} (h : isCodecPure fv (.letValue p e1 e2) = true) :
    ∃ bs, patSimpleBinds? p = some bs ∧ isFieldExpr fv e1 = true ∧ isCodecPure (bs ++ fv) e2 = true := by
  simp only [isCodecPure] at h
  cases hp : patSimpleBinds? p with
  | none => rw [hp] at h; cases h
  | some bs => rw [hp] at h; simp only [Bool.and_eq_true] at h; exact ⟨bs, rfl, h.1, h.2⟩

private theorem isCodecPure_matchValue_inv {α : Type} {fv : List String} {e : Generic.Expr α}
    {arms : List (Generic.Pattern α × Generic.Expr α)}
    (h : isCodecPure fv (.matchValue e arms) = true) :
    isFieldExpr fv e = true ∧ ∀ ab ∈ arms, patLitOrWild ab.1 = true ∧ isCodecPure fv ab.2 = true := by
  simp only [isCodecPure, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have go : ∀ as : List (Generic.Pattern α × Generic.Expr α),
      isCodecPureArms fv as = true → ∀ ab ∈ as, patLitOrWild ab.1 = true ∧ isCodecPure fv ab.2 = true := by
    intro as; induction as with
    | nil => intro _ _ hm; cases hm
    | cons x xs ih =>
      intro h1 ab hab
      simp only [isCodecPureArms, Bool.and_eq_true] at h1
      rcases List.mem_cons.mp hab with rfl | hmem
      · exact h1.1
      · exact ih h1.2 ab hmem
  exact go arms h.2

mutual

/-- **Bidirectional heap-free `isFieldExpr` transport**: any `isFieldExpr fv e = true` expression
evaluates identically in `w1` and `w2` (with zero heap writes, exact depth `d`, and `valIsFieldOnly`
output) — usable in BOTH `wOpt → wOrig` and `wOrig → wOpt`! -/
theorem evalExprN_isFieldExpr {w1 w2 : World F}
    (hcal : ∀ nm, isCodecU8Helper nm = true → HeapFreeCall w1 w2 nm)
    (hfoC : CodecHelperFieldOnly w1)
    {d : Nat} :
    ∀ {fv : List String} {loc1 loc2 : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h1 h1' h2 : Heap F} {r : SourceValue F},
      isFieldExpr fv e = true →
      FieldVarsAgree fv loc1 loc2 →
      EvalExprN w1 d [] loc1 e h1 r h1' →
      h1' = h1 ∧ valIsFieldOnly r = true ∧ EvalExprN w2 d [] loc2 e h2 r h2
  | _, _, _, _, _, _, _, _, _, _, .literal => ⟨rfl, by simp [valIsFieldOnly], .literal⟩
  | fv, _, _, _, _, _, _, _, he, hfv, .var hf => by
    simp only [isFieldExpr, Bool.and_eq_true] at he
    obtain ⟨hf2, hfo⟩ := hfv _ (List.contains_iff_mem.mp he.2) he.1 _ hf
    exact ⟨rfl, hfo, .var hf2⟩
  | _, _, _, _, _, _, h2, _, he, hfv, .binary hl hr ho => by
    simp only [isFieldExpr, Bool.and_eq_true] at he
    obtain ⟨rfl, _, hl2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) he.1 hfv hl
    obtain ⟨rfl, _, hr2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) he.2 hfv hr
    exact ⟨rfl, valIsFieldOnly_binop ho, .binary hl2 hr2 ho⟩
  | _, _, _, _, _, _, h2, _, he, hfv, .tuple ha => by
    simp only [isFieldExpr] at he
    obtain ⟨rfl, hfo, ha2⟩ := evalArgsN_isFieldExpr hcal hfoC (h2 := h2) he hfv ha
    refine ⟨rfl, ?_, .tuple ha2⟩
    simp only [valIsFieldOnly, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨v, hv, rfl⟩; exact hfo v hv
  | _, _, _, _, _, _, h2, _, he, hfv, .array ha => by
    simp only [isFieldExpr] at he
    obtain ⟨rfl, hfo, ha2⟩ := evalArgsN_isFieldExpr hcal hfoC (h2 := h2) he hfv ha
    refine ⟨rfl, ?_, .array ha2⟩
    simp only [valIsFieldOnly, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨v, hv, rfl⟩; exact hfo v hv
  | _, _, _, _, _, _, h2, _, he, hfv, .index hv hp => by
    simp only [isFieldExpr] at he
    obtain ⟨rfl, hfo, hv2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) he hfv hv
    exact ⟨rfl, valIsFieldOnly_project hfo hp, .index hv2 hp⟩
  | _, _, _, _, _, _, h2, _, he, hfv, .call hlt ha hc => by
    obtain ⟨rfl, har, haF⟩ := isFieldExpr_call_inv he
    obtain ⟨rfl, hfoA, ha2⟩ := evalArgsN_isFieldExpr hcal hfoC (h2 := h2) haF hfv ha
    have hlen := (evalArgsN_length_eq_sb ha).symm
    have his := codecU8HelperArity_implies_isCodecU8Helper har
    have hInst : ∀ s : String, instanceName [] s (some []) = s := fun s => by
      simp [instanceName, Instance.symbol]
    rw [hInst] at hc
    obtain ⟨rfl, hfoR⟩ := hfoC _ _ _ _ _ _ _ har hlen hfoA hc
    obtain ⟨_, hc2⟩ := hcal _ his hc
    exact ⟨rfl, hfoR, .call hlt ha2 (by rw [hInst]; exact hc2)⟩
  | fv, loc1, loc2, _, _, _, h2, _, he, hfv, .letValue hv hm hb => by
    obtain ⟨bs, hp, he1, he2⟩ := isFieldExpr_letValue_inv he
    obtain ⟨rfl, hfoV, hv2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) he1 hfv hv
    obtain ⟨hmap, hfoB⟩ := matchPattern_patSimpleBinds_spec hp hfoV hm
    have hm2 := (matchPattern_patNoLoad_eq (w1 := w1) (w2 := w2) (h2 := h2)
      (patNoLoad_of_patSimpleBinds? hp)).symm.trans hm
    have hfv' : FieldVarsAgree (bs ++ fv) (_ ++ loc1) (_ ++ loc2) :=
      hmap ▸ fieldVarsAgree_prepend hfv hfoB
    obtain ⟨rfl, hfoR, hb2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) he2 hfv' hb
    exact ⟨rfl, hfoR, .letValue hv2 hm2 hb2⟩
  | fv, _, _, _, _, _, h2, _, he, hfv, .matchValue hs hsel hb => by
    obtain ⟨heS, hArmsP⟩ := isFieldExpr_matchValue_inv he
    obtain ⟨rfl, _, hs2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) heS hfv hs
    obtain ⟨hbsNil, p, hpMem⟩ := selectArm_patLitOrWild_binds_nil (fun ab h => (hArmsP ab h).1) hsel
    subst hbsNil
    have hsel2 := (selectArm_patLitOrWild_eq (w1 := w1) (w2 := w2) (h2 := h2)
      (fun ab h => (hArmsP ab h).1)).symm.trans hsel
    obtain ⟨rfl, hfoR, hb2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) (hArmsP (p, _) hpMem).2 hfv hb
    exact ⟨rfl, hfoR, .matchValue hs2 hsel2 hb2⟩
  | _, _, _, _, _, _, _, _, he, _, .global _ _ _ | _, _, _, _, _, _, _, _, he, _, .repeat _
  | _, _, _, _, _, _, _, _, he, _, .slice _ _ | _, _, _, _, _, _, _, _, he, _, .builtin _ _
  | _, _, _, _, _, _, _, _, he, _, .update _ _ | _, _, _, _, _, _, _, _, he, _, .record _
  | _, _, _, _, _, _, _, _, he, _, .member _ _ | _, _, _, _, _, _, _, _, he, _, .construct _
  | _, _, _, _, _, _, _, _, he, _, .constructAs _ | _, _, _, _, _, _, _, _, he, _, .project _ _
  | _, _, _, _, _, _, _, _, he, _, .store _ | _, _, _, _, _, _, _, _, he, _, .load _ _
  | _, _, _, _, _, _, _, _, he, _, .hint _ _ | _, _, _, _, _, _, _, _, he, _, .neg _ _
  | _, _, _, _, _, _, _, _, he, _, .block _ | _, _, _, _, _, _, _, _, he, _, .blockExit _ => by
    simp [isFieldExpr] at he
termination_by _ _ _ e _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try (have hmem := List.sizeOf_lt_of_mem ‹(_, _) ∈ _›; simp only [Prod.mk.sizeOf_spec] at hmem)
  all_goals omega

theorem evalArgsN_isFieldExpr {w1 w2 : World F}
    (hcal : ∀ nm, isCodecU8Helper nm = true → HeapFreeCall w1 w2 nm)
    (hfoC : CodecHelperFieldOnly w1)
    {d : Nat} :
    ∀ {fv : List String} {loc1 loc2 : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h1 h1' h2 : Heap F} {vs : List (SourceValue F)},
      isFieldExprList fv es = true →
      FieldVarsAgree fv loc1 loc2 →
      EvalArgsN w1 d [] loc1 es h1 vs h1' →
      h1' = h1 ∧ (∀ v ∈ vs, valIsFieldOnly v = true) ∧ EvalArgsN w2 d [] loc2 es h2 vs h2
  | _, _, _, _, _, _, _, _, _, _, .nil => ⟨rfl, (fun _ h => by cases h), .nil⟩
  | _, _, _, _, _, _, h2, _, he, hfv, .cons hh ht => by
    simp only [isFieldExprList, Bool.and_eq_true] at he
    obtain ⟨rfl, hfoH, hh2⟩ := evalExprN_isFieldExpr hcal hfoC (h2 := h2) he.1 hfv hh
    obtain ⟨rfl, hfoT, ht2⟩ := evalArgsN_isFieldExpr hcal hfoC (h2 := h2) he.2 hfv ht
    refine ⟨rfl, fun v hv => ?_, .cons hh2 ht2⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact hfoH
    · exact hfoT v hmem
termination_by _ _ _ es _ _ _ _ _ _ _ => sizeOf es
decreasing_by all_goals (simp_wf; try omega)

end

/-- Minimal abstract interface on a value relation `VRel` needed for bidirectional `isCodecPure`
transport (instantiated identically for BOTH `wOpt → wOrig` and `wOrig → wOpt`!). -/
structure PureValRelSpec (VRel : SourceValue F → SourceValue F → Prop) : Prop where
  ofFieldOnly : ∀ {v}, valIsFieldOnly v = true → VRel v v
  tuple : ∀ {xs ys}, List.Forall₂ VRel xs ys → VRel (.tuple xs) (.tuple ys)

omit [DecidableEq F] in
theorem pureValRelSpec_fwd (d : DataByteListDesc) (hS hD : Heap F) :
    PureValRelSpec (CodecValRel d hS hD) where
  ofFieldOnly h := codecValRel_of_fieldOnly h
  tuple h := .tuple h

omit [DecidableEq F] in
theorem pureValRelSpec_bwd (d : DataByteListDesc) (hS hD : Heap F) :
    PureValRelSpec (fun vD vS => CodecValRel d hS hD vS vD) where
  ofFieldOnly h := codecValRel_of_fieldOnly h
  tuple h := .tuple (List.forall₂_iff_get.mpr ⟨h.length_eq.symm, fun i hi1 hi2 =>
    (List.forall₂_iff_get.mp h).2 i hi2 hi1⟩)

/-- Pointwise non-`"_v_"` lookup relation between two environments under `VRel`. -/
def EnvLookupRel (VRel : SourceValue F → SourceValue F → Prop)
    (loc1 loc2 : Environment F Nat) : Prop :=
  ∀ x v1, (!strHasPrefix "_v_" x) = true →
    loc1.find? (·.1 == x) = some (x, v1) →
    ∃ v2, loc2.find? (·.1 == x) = some (x, v2) ∧ VRel v1 v2

omit [DecidableEq F] in
theorem CodecEnvRel.toLookup_fwd {d : DataByteListDesc} {hS hD : Heap F}
    {locS locD : Environment F Nat} (h : CodecEnvRel d hS hD locS locD) :
    EnvLookupRel (CodecValRel d hS hD) locS locD :=
  fun x _ hnv hf => (h x hnv).1 _ hf

omit [DecidableEq F] in
theorem CodecEnvRel.toLookup_bwd {d : DataByteListDesc} {hS hD : Heap F}
    {locS locD : Environment F Nat} (h : CodecEnvRel d hS hD locS locD) :
    EnvLookupRel (fun vD vS => CodecValRel d hS hD vS vD) locD locS :=
  fun x _ hnv hf => (h x hnv).2 _ hf

omit [DecidableEq F] in
private theorem fieldVarsAgree_of_codecEnvRel_fwd {d : DataByteListDesc} {hS hD : Heap F}
    {fv : List String} {locS locD : Environment F Nat}
    (henv : CodecEnvRel d hS hD locS locD)
    (hfo : ∀ x ∈ fv, (!strHasPrefix "_v_" x) = true →
      ∀ v, locS.find? (·.1 == x) = some (x, v) → valIsFieldOnly v = true) :
    FieldVarsAgree fv locS locD := by
  intro x hx hnv v hf1
  have hfv := hfo x hx hnv v hf1
  obtain ⟨v2, hf2, hrel⟩ := (henv x hnv).1 v hf1
  rw [(codecValRel_eq_of_fieldOnly_left hfv hrel).symm] at hf2
  exact ⟨hf2, hfv⟩

omit [Field F] [DecidableEq F] in
private theorem envLookupRel_prepend_fieldOnly {VRel : SourceValue F → SourceValue F → Prop}
    (hspec : PureValRelSpec VRel) {binds loc1 loc2 : Environment F Nat}
    (henv : EnvLookupRel VRel loc1 loc2)
    (hfo : ∀ b ∈ binds, valIsFieldOnly b.2 = true) :
    EnvLookupRel VRel (binds ++ loc1) (binds ++ loc2) := by
  intro x v1 hnv hf
  induction binds with
  | nil => exact henv x v1 hnv hf
  | cons b rest ih =>
    rcases b with ⟨bn, bv⟩
    simp only [List.cons_append, List.find?_cons] at hf ⊢
    by_cases hbx : (bn == x) = true
    · rw [hbx] at hf ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hf ⊢
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨bv, ⟨rfl, rfl⟩, hspec.ofFieldOnly (hfo (bn, bv) List.mem_cons_self)⟩
    · have hbf : (bn == x) = false := Bool.eq_false_iff.mpr hbx
      rw [hbf] at hf ⊢
      exact ih (fun c hc => hfo c (List.mem_cons_of_mem _ hc)) hf

mutual

/-- **Bidirectional heap-free `isCodecPure` transport** for ANY `PureValRelSpec VRel`:
handles BOTH `wOpt → wOrig` and `wOrig → wOpt` at exact depth `d` with zero heap mutation! -/
theorem evalExprN_isCodecPure {w1 w2 : World F} {VRel : SourceValue F → SourceValue F → Prop}
    (hspec : PureValRelSpec VRel)
    (hcal : ∀ nm, isCodecU8Helper nm = true → HeapFreeCall w1 w2 nm)
    (hfoC : CodecHelperFieldOnly w1)
    {d : Nat} :
    ∀ {fv : List String} {loc1 loc2 : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h1 h1' h2 : Heap F} {r1 : SourceValue F},
      isCodecPure fv e = true →
      EnvLookupRel VRel loc1 loc2 →
      FieldVarsAgree fv loc1 loc2 →
      EvalExprN w1 d [] loc1 e h1 r1 h1' →
      h1' = h1 ∧ ∃ r2, VRel r1 r2 ∧ EvalExprN w2 d [] loc2 e h2 r2 h2
  | _, _, _, _, _, _, _, _, _, _, _, .literal =>
    ⟨rfl, _, hspec.ofFieldOnly (by simp [valIsFieldOnly]), .literal⟩
  | _, _, _, _, _, _, _, _, he, henv, _, .var hf => by
    simp only [isCodecPure] at he
    obtain ⟨v2, hf2, hr⟩ := henv _ _ he hf
    exact ⟨rfl, v2, hr, .var hf2⟩
  | _, _, _, _, _, _, h2, _, he, _, hfva, .binary hl hr ho => by
    obtain ⟨rfl, hfoR, ev2⟩ :=
      evalExprN_isFieldExpr hcal hfoC (h2 := h2)
        (by simpa only [isCodecPure, isFieldExpr] using he) hfva (.binary hl hr ho)
    exact ⟨rfl, _, hspec.ofFieldOnly hfoR, ev2⟩
  | _, _, _, _, _, _, h2, _, he, _, hfva, .index hv hp => by
    obtain ⟨rfl, hfoR, ev2⟩ :=
      evalExprN_isFieldExpr hcal hfoC (h2 := h2)
        (by simpa only [isCodecPure, isFieldExpr] using he) hfva (.index hv hp)
    exact ⟨rfl, _, hspec.ofFieldOnly hfoR, ev2⟩
  | _, _, _, _, _, _, h2, _, he, _, hfva, .call hlt ha hc => by
    obtain ⟨rfl, hfoR, ev2⟩ :=
      evalExprN_isFieldExpr hcal hfoC (h2 := h2) (isCodecPure_call_inv he) hfva (.call hlt ha hc)
    exact ⟨rfl, _, hspec.ofFieldOnly hfoR, ev2⟩
  | _, _, _, _, _, _, h2, _, he, henv, hfva, .tuple ha => by
    simp only [isCodecPure] at he
    obtain ⟨rfl, ys, hr, ha2⟩ := evalArgsN_isCodecPure hspec hcal hfoC (h2 := h2) he henv hfva ha
    exact ⟨rfl, .tuple ys, hspec.tuple hr, .tuple ha2⟩
  | _, _, _, _, _, _, h2, _, he, henv, hfva, .array ha => by
    simp only [isCodecPure] at he
    obtain ⟨rfl, ys, hr, ha2⟩ := evalArgsN_isCodecPure hspec hcal hfoC (h2 := h2) he henv hfva ha
    exact ⟨rfl, .tuple ys, hspec.tuple hr, .array ha2⟩
  | fv, loc1, loc2, _, _, _, h2, _, he, henv, hfva, .letValue hv hm hb => by
    obtain ⟨bs, hp, he1, he2⟩ := isCodecPure_letValue_inv he
    obtain ⟨rfl, hfoV, hv2⟩ :=
      evalExprN_isFieldExpr hcal hfoC (h2 := h2) he1 hfva hv
    obtain ⟨hmap, hfoB⟩ := matchPattern_patSimpleBinds_spec hp hfoV hm
    have hm2 := (matchPattern_patNoLoad_eq (w1 := w1) (w2 := w2) (h2 := h2)
      (patNoLoad_of_patSimpleBinds? hp)).symm.trans hm
    have henv' := envLookupRel_prepend_fieldOnly hspec henv hfoB
    have hfva' : FieldVarsAgree (bs ++ fv) (_ ++ loc1) (_ ++ loc2) :=
      hmap ▸ fieldVarsAgree_prepend hfva hfoB
    obtain ⟨rfl, r2, hr2, hb2⟩ := evalExprN_isCodecPure hspec hcal hfoC (h2 := h2) he2 henv' hfva' hb
    exact ⟨rfl, r2, hr2, .letValue hv2 hm2 hb2⟩
  | fv, _, _, _, _, _, h2, _, he, henv, hfva, .matchValue hs hsel hb => by
    obtain ⟨heS, hArmsP⟩ := isCodecPure_matchValue_inv he
    obtain ⟨rfl, _, hs2⟩ :=
      evalExprN_isFieldExpr hcal hfoC (h2 := h2) heS hfva hs
    obtain ⟨hbsNil, p, hpMem⟩ := selectArm_patLitOrWild_binds_nil (fun ab h => (hArmsP ab h).1) hsel
    subst hbsNil
    have hsel2 := (selectArm_patLitOrWild_eq (w1 := w1) (w2 := w2) (h2 := h2)
      (fun ab h => (hArmsP ab h).1)).symm.trans hsel
    obtain ⟨rfl, r2, hr2, hb2⟩ :=
      evalExprN_isCodecPure hspec hcal hfoC (h2 := h2) (hArmsP (p, _) hpMem).2 henv hfva hb
    exact ⟨rfl, r2, hr2, .matchValue hs2 hsel2 hb2⟩
  | _, _, _, _, _, _, _, _, he, _, _, .global _ _ _ | _, _, _, _, _, _, _, _, he, _, _, .repeat _
  | _, _, _, _, _, _, _, _, he, _, _, .slice _ _ | _, _, _, _, _, _, _, _, he, _, _, .builtin _ _
  | _, _, _, _, _, _, _, _, he, _, _, .update _ _ | _, _, _, _, _, _, _, _, he, _, _, .record _
  | _, _, _, _, _, _, _, _, he, _, _, .member _ _ | _, _, _, _, _, _, _, _, he, _, _, .construct _
  | _, _, _, _, _, _, _, _, he, _, _, .constructAs _ | _, _, _, _, _, _, _, _, he, _, _, .project _ _
  | _, _, _, _, _, _, _, _, he, _, _, .store _ | _, _, _, _, _, _, _, _, he, _, _, .load _ _
  | _, _, _, _, _, _, _, _, he, _, _, .hint _ _ | _, _, _, _, _, _, _, _, he, _, _, .neg _ _
  | _, _, _, _, _, _, _, _, he, _, _, .block _ | _, _, _, _, _, _, _, _, he, _, _, .blockExit _ => by
    simp [isCodecPure] at he
termination_by _ _ _ e _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try (have hmem := List.sizeOf_lt_of_mem ‹(_, _) ∈ _›; simp only [Prod.mk.sizeOf_spec] at hmem)
  all_goals omega

theorem evalArgsN_isCodecPure {w1 w2 : World F} {VRel : SourceValue F → SourceValue F → Prop}
    (hspec : PureValRelSpec VRel)
    (hcal : ∀ nm, isCodecU8Helper nm = true → HeapFreeCall w1 w2 nm)
    (hfoC : CodecHelperFieldOnly w1)
    {d : Nat} :
    ∀ {fv : List String} {loc1 loc2 : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h1 h1' h2 : Heap F} {vs1 : List (SourceValue F)},
      isCodecPureList fv es = true →
      EnvLookupRel VRel loc1 loc2 →
      FieldVarsAgree fv loc1 loc2 →
      EvalArgsN w1 d [] loc1 es h1 vs1 h1' →
      h1' = h1 ∧ ∃ vs2, List.Forall₂ VRel vs1 vs2 ∧ EvalArgsN w2 d [] loc2 es h2 vs2 h2
  | _, _, _, _, _, _, _, _, _, _, _, .nil => ⟨rfl, [], .nil, .nil⟩
  | _, _, _, _, _, _, h2, _, he, henv, hfva, .cons hh ht => by
    simp only [isCodecPureList, Bool.and_eq_true] at he
    obtain ⟨rfl, v2, hrH, hh2⟩ := evalExprN_isCodecPure hspec hcal hfoC (h2 := h2) he.1 henv hfva hh
    obtain ⟨rfl, vs2, hrT, ht2⟩ := evalArgsN_isCodecPure hspec hcal hfoC (h2 := h2) he.2 henv hfva ht
    exact ⟨rfl, v2 :: vs2, .cons hrH hrT, .cons hh2 ht2⟩
termination_by _ _ _ es _ _ _ _ _ _ _ _ => sizeOf es
decreasing_by all_goals (simp_wf; try omega)

end

/-! ### 1.3 `popSBytesE` ↔ `popDBytesF` Bidirectional Lockstep, `consDVarsF`, & `vPrependWord4F`/`vPrependDigest8F` -/

/-- Stream-side mirrors of `CodecPrimSpec.{listNilE, listConsE, consVarsE, popOneE, popBytesE}`
at `byteTy = .field` (definitionally identical to `CodecPrimSpec`'s elaborated bodies!). -/
def streamNilE : Expr :=
  .store (.construct "Lists::Node" (some [.field]) "Nil" [])

def streamConsE (hd tl : Expr) : Expr :=
  .store (.construct "Lists::Node" (some [.field]) "Cons" [hd, tl])

def consSVarsE : List String → Expr → Expr
  | [], tail => tail
  | b :: more, tail => streamConsE (vE b) (consSVarsE more tail)

def popSOneE (cur : Expr) (bVar rVar : String) (failExpr contExpr : Expr) : Expr :=
  matchE (.load cur)
    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar], contExpr)]

def popSBytesE (failExpr : Expr) : List String → Expr → String → Expr → Expr
  | [], cur, restVar, cont => letE restVar cur cont
  | [bVar], cur, restVar, cont => popSOneE cur bVar restVar failExpr cont
  | bVar :: b2 :: more, cur, restVar, cont =>
    let rTmp := bVar ++ "_r"
    popSOneE cur bVar rTmp failExpr (popSBytesE failExpr (b2 :: more) (vE rTmp) restVar cont)

/-- Elaborate a `Lower.Expr` (`Nat`) to `Aiur.Generic.Expr F` via `Nat.cast` (matching `CodecPrimSpec`). -/
abbrev elabNatExpr (e : Expr) : Aiur.Generic.Expr F :=
  e.map (Nat.cast : Nat → F)

/-- Elaborated `DataByteList` `popDOneF` using internal pointer temporary `"_v_p"` (zero `.store`). -/
def popDOneF (d : DataByteListDesc) (cur : Aiur.Generic.Expr F) (bVar rVar : String)
    (failExpr contExpr : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .matchValue cur
    [(.construct (.named (qualified d.enumName) []) d.nilCtor [], failExpr),
     (.construct (.named (qualified d.enumName) []) d.consCtor [.bind bVar, .bind "_v_p"],
      .letValue (.bind rVar) (.load (.var "_v_p")) contExpr)]

def popDBytesF (d : DataByteListDesc) (failExpr : Aiur.Generic.Expr F) :
    List String → Aiur.Generic.Expr F → String → Aiur.Generic.Expr F → Aiur.Generic.Expr F
  | [], cur, restVar, cont => .letValue (.bind restVar) cur cont
  | [bVar], cur, restVar, cont => popDOneF d cur bVar restVar failExpr cont
  | bVar :: b2 :: more, cur, restVar, cont =>
    let rTmp := bVar ++ "_r"
    popDOneF d cur bVar rTmp failExpr
      (popDBytesF d failExpr (b2 :: more) (.var rTmp) restVar cont)

def dataNilF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  .construct (qualified d.enumName) (some []) d.nilCtor []

def consDVarsF (d : DataByteListDesc) : List String → Aiur.Generic.Expr F → Aiur.Generic.Expr F
  | [], tailExpr => tailExpr
  | b :: bs, tailExpr =>
    .construct (qualified d.enumName) (some []) d.consCtor
      [.var b, .store (consDVarsF d bs tailExpr)]

private theorem popDOneF_build_nil {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {curVar bVar rVar : String}
    {failD contD : Aiur.Generic.Expr F} {hD hD' : Heap F} {rD : SourceValue F}
    (hcur : locD.find? (·.1 == curVar) = some (curVar, .construct (qualified d.enumName) d.nilCtor []))
    (hNil : EvalExprN wD depth [] locD failD hD rD hD') :
    EvalExprN wD depth [] locD (popDOneF d (.var curVar) bVar rVar failD contD) hD rD hD' := by
  have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  have hsel : SourceSemantics.selectArm wD [] hD (.construct (qualified d.enumName) d.nilCtor [])
      [(.construct (.named (qualified d.enumName) []) d.nilCtor [], failD),
       (.construct (.named (qualified d.enumName) []) d.consCtor [.bind bVar, .bind "_v_p"],
        .letValue (.bind rVar) (.load (.var "_v_p")) contD)] = .ok (some ([], failD)) := by
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor, matchListWith,
      bind, Except.bind, pure, Except.pure]
  exact .matchValue (.var hcur) hsel (by simpa using hNil)

private theorem popDOneF_build_cons {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {curVar bVar rVar : String}
    {failD contD : Aiur.Generic.Expr F} {hD hD' : Heap F}
    {b : UInt8} {tl : List UInt8} {addr : Nat} {vTl rD : SourceValue F}
    (hneCtor : d.nilCtor ≠ d.consCtor)
    (hbNotV : (!strHasPrefix "_v_" bVar) = true)
    (hcur : locD.find? (·.1 == curVar) = some (curVar,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) addr]))
    (hget : hD[addr]? = some vTl)
    (htl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD tl vTl)
    (hCons : EvalExprN wD depth []
      ((rVar, vTl) :: (bVar, .field (b.toNat : F)) ::
       ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD)
      contD hD rD hD') :
    EvalExprN wD depth [] locD (popDOneF d (.var curVar) bVar rVar failD contD) hD rD hD' := by
  have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  have hsel : SourceSemantics.selectArm wD [] hD
      (.construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) addr])
      [(.construct (.named (qualified d.enumName) []) d.nilCtor [], failD),
       (.construct (.named (qualified d.enumName) []) d.consCtor [.bind bVar, .bind "_v_p"],
        .letValue (.bind rVar) (.load (.var "_v_p")) contD)] =
      .ok (some ([(bVar, .field (b.toNat : F)),
        ("_v_p", .ptr (.enum (qualified d.enumName)) addr)],
        .letValue (.bind rVar) (.load (.var "_v_p")) contD)) := by
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor, matchListWith,
      bne_iff_ne.mpr hneCtor.symm, bind, Except.bind, pure, Except.pure]
  have hbNeVP : (bVar == "_v_p") = false := by
    rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hbNotV
  have hfindP : ((bVar, .field (b.toNat : F)) ::
      ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD).find? (·.1 == "_v_p") =
      some ("_v_p", .ptr (.enum (qualified d.enumName)) addr) := by
    simp [hbNeVP]
  have htyTl : vTl.type = .enum (qualified d.enumName) := by cases htl <;> simp
  have hld : loadValue hD (.ptr (.enum (qualified d.enumName)) addr) = .ok vTl := by
    simp [loadValue, hget, htyTl, bind, Except.bind, pure, Except.pure]
  have hmatchBind : wD.matchPattern [] hD (.bind rVar) vTl = .ok (some [(rVar, vTl)]) := by
    simp [World.matchPattern, matchPatternWith, pure, Except.pure]
  exact .matchValue (.var hcur) hsel
    (.letValue (.load (.var hfindP) hld) hmatchBind (by simpa using hCons))

private theorem popDOneF_inv {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {curVar bVar rVar : String}
    {failD contD : Aiur.Generic.Expr F} {hD hD' : Heap F} {bs : List UInt8}
    {vD rD : SourceValue F}
    (hneCtor : d.nilCtor ≠ d.consCtor)
    (hbNotV : (!strHasPrefix "_v_" bVar) = true)
    (hcur : locD.find? (·.1 == curVar) = some (curVar, vD))
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalExprN wD depth [] locD (popDOneF d (.var curVar) bVar rVar failD contD) hD rD hD') :
    (bs = [] ∧ EvalExprN wD depth [] locD failD hD rD hD') ∨
    (∃ b tl addr vTl, bs = b :: tl ∧ hD[addr]? = some vTl ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD tl vTl ∧
      EvalExprN wD depth []
        ((rVar, vTl) :: (bVar, .field (b.toNat : F)) ::
         ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD)
        contD hD rD hD') := by
  have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  obtain ⟨vx, _, _, _, evX, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hcur evX
  cases hd with
  | nil =>
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, _⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
        bind, Except.bind, pure, Except.pure] at hm
      subst hm
      exact Or.inl ⟨rfl, by simpa using evArm⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
        bind, Except.bind, pure, Except.pure] at hno
  | @cons b tl addr vTl hget htl =>
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, hctor, bne_iff_ne.mpr hneCtor.symm,
        pure, Except.pure] at hm1
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
          bind, Except.bind, pure, Except.pure] at hm2
        subst hm2
        obtain ⟨vr, hm, evLd, evCont⟩ := Backward.evalExprN_let_bind_inv (by simpa using evArm)
        obtain ⟨vp, evP, hld⟩ := Backward.evalExprN_load_inv evLd
        have hbNeVP : (bVar == "_v_p") = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hbNotV
        have hfVP : ((bVar, Value.field (b.toNat : F)) ::
            ("_v_p", Value.ptr (.enum (qualified d.enumName)) addr) :: locD).find? (·.1 == "_v_p") =
            some ("_v_p", Value.ptr (.enum (qualified d.enumName)) addr) := by
          simp [hbNeVP]
        obtain ⟨hvp, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfVP evP
        rw [← hvp] at hld
        have htyTl : vTl.type = .enum (qualified d.enumName) := by cases htl <;> simp
        simp [loadValue, hget, htyTl, bind, Except.bind, pure, Except.pure] at hld
        rw [← hld] at evCont
        exact Or.inr ⟨b, tl, addr, vTl, rfl, hget, htl, evCont⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
          bind, Except.bind, pure, Except.pure] at hno2

private theorem popSOneE_build_nil {wS : World F} {depth : Nat}
    {locS : Environment F Nat} {curVar bVar rVar : String}
    {failS contS : Aiur.Generic.Expr F} {hS hS' : Heap F} {a : Nat} {rS : SourceValue F}
    (hcur : locS.find? (·.1 == curVar) = some (curVar, .ptr (.enum byteStreamEnum) a))
    (hget : hS[a]? = some (.construct byteStreamEnum "Nil" []))
    (hNil : EvalExprN wS depth [] locS failS hS rS hS') :
    EvalExprN wS depth [] locS
      (.matchValue (.load (.var curVar))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failS),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar], contS)])
      hS rS hS' := by
  have hctor : constructorName [] (.named "Lists::Node" [.field]) = byteStreamEnum :=
    Blake3Spec.byteStreamEnum_ctor
  have hld : loadValue hS (.ptr (.enum byteStreamEnum) a) =
      .ok (.construct byteStreamEnum "Nil" []) := by
    simp [loadValue, hget, bind, Except.bind, pure, Except.pure]
  have hsel : SourceSemantics.selectArm wS [] hS (.construct byteStreamEnum "Nil" [])
      [(.construct (.named "Lists::Node" [.field]) "Nil" [], failS),
       (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar], contS)] =
      .ok (some ([], failS)) := by
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor, matchListWith,
      bind, Except.bind, pure, Except.pure]
  exact .matchValue (.load (.var hcur) hld) hsel (by simpa using hNil)

private theorem popSOneE_build_cons {wS : World F} {depth : Nat}
    {locS : Environment F Nat} {curVar bVar rVar : String}
    {failS contS : Aiur.Generic.Expr F} {hS hS' : Heap F} {a : Nat} {b : UInt8}
    {sTl rS : SourceValue F}
    (hcur : locS.find? (·.1 == curVar) = some (curVar, .ptr (.enum byteStreamEnum) a))
    (hget : hS[a]? = some (.construct byteStreamEnum "Cons" [.field (b.toNat : F), sTl]))
    (hCons : EvalExprN wS depth [] ((bVar, .field (b.toNat : F)) :: (rVar, sTl) :: locS)
      contS hS rS hS') :
    EvalExprN wS depth [] locS
      (.matchValue (.load (.var curVar))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failS),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar], contS)])
      hS rS hS' := by
  have hctor : constructorName [] (.named "Lists::Node" [.field]) = byteStreamEnum :=
    Blake3Spec.byteStreamEnum_ctor
  have hld : loadValue hS (.ptr (.enum byteStreamEnum) a) =
      .ok (.construct byteStreamEnum "Cons" [.field (b.toNat : F), sTl]) := by
    simp [loadValue, hget, bind, Except.bind, pure, Except.pure]
  have hsel : SourceSemantics.selectArm wS [] hS
      (.construct byteStreamEnum "Cons" [.field (b.toNat : F), sTl])
      [(.construct (.named "Lists::Node" [.field]) "Nil" [], failS),
       (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar], contS)] =
      .ok (some ([(bVar, .field (b.toNat : F)), (rVar, sTl)], contS)) := by
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor, matchListWith,
      bind, Except.bind, pure, Except.pure]
  exact .matchValue (.load (.var hcur) hld) hsel (by simpa using hCons)

/-- Freshness predicate for `popSBytesE`/`popDBytesF` variable lists (`bVars`, `restVar`). -/
def popVarsOk (bVars : List String) (restVar : String) : Bool :=
  !strHasPrefix "_v_" restVar &&
  decide bVars.Nodup &&
  bVars.all fun b =>
    !strHasPrefix "_v_" b &&
    !strHasPrefix "_v_" (b ++ "_r") &&
    b != restVar &&
    !bVars.contains (b ++ "_r") &&
    (b ++ "_r" != restVar)

private theorem list_contains_eq_false_iff {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} {a : α} : l.contains a = false ↔ a ∉ l := by
  rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]

private theorem popVarsOk_cons {b : String} {bs : List String} {restVar : String}
    (h : popVarsOk (b :: bs) restVar = true) :
    (!strHasPrefix "_v_" b) = true ∧
    (!strHasPrefix "_v_" (b ++ "_r")) = true ∧
    b ≠ restVar ∧
    b ++ "_r" ≠ restVar ∧
    b ≠ b ++ "_r" ∧
    b ∉ bs ∧
    (b ++ "_r") ∉ bs ∧
    (∀ x ∈ bs, x ++ "_r" ≠ b) ∧
    popVarsOk bs restVar = true := by
  simp only [popVarsOk, Bool.and_eq_true, decide_eq_true_eq, List.nodup_cons, List.all_cons,
    bne_iff_ne, Bool.not_eq_true', list_contains_eq_false_iff, List.mem_cons,
    not_or] at h
  obtain ⟨⟨hrestNV, hbNotMem, hnd⟩, ⟨⟨⟨⟨⟨hbNV, hbrNV⟩, hbNeR⟩, hbNeBr, hbrNotMem⟩, hbrNeR⟩, hall⟩⟩ := h
  refine ⟨by simp [hbNV], by simp [hbrNV], hbNeR, hbrNeR, Ne.symm hbNeBr, hbNotMem, hbrNotMem, ?_, ?_⟩
  · intro x hx
    have hax := List.all_eq_true.mp hall x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', list_contains_eq_false_iff,
      List.mem_cons, not_or] at hax
    exact hax.1.2.1
  · simp only [popVarsOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      hrestNV, hnd, true_and]
    refine List.all_eq_true.mpr fun x hx => ?_
    have hax := List.all_eq_true.mp hall x hx
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      list_contains_eq_false_iff, List.mem_cons, not_or] at hax ⊢
    exact ⟨⟨⟨⟨hax.1.1.1.1, hax.1.1.1.2⟩, hax.1.1.2⟩, hax.1.2.2⟩, hax.2⟩

omit [DecidableEq F] in
theorem dataByteListRel_det_bs_sb (fc : FieldCompatible F) {d : DataByteListDesc} {h : Heap F}
    (hne : d.nilCtor ≠ d.consCtor)
    {bs1 bs2 : List UInt8} {v : SourceValue F}
    (h1 : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs1 v)
    (h2 : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs2 v) :
    bs1 = bs2 :=
  dataByteListRel_det_sb fc hne h1 h2

/-- **Forward `popSBytesE` → `popDBytesF` lockstep step** (0 `.store` on `hD`, exact depth,
exposing exact popped byte bindings for BOTH `isCodecPure` and `consDVarsF`!). -/
theorem evalExprN_popBytes_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} {depth : Nat}
    (hneCtor : d.nilCtor ≠ d.consCtor)
    {failS : Expr} {failD : Aiur.Generic.Expr F}
    {contS : Expr} {contD : Aiur.Generic.Expr F}
    {P : Heap F → Heap F → SourceValue F → SourceValue F → Prop} :
    ∀ {bVars : List String} {curVar restVar : String}
      {locS locD : Environment F Nat} {hS hS' hD : Heap F} {bs : List UInt8}
      {sPtr vD rS : SourceValue F},
      (!strHasPrefix "_v_" curVar) = true →
      popVarsOk bVars restVar = true →
      locS.find? (·.1 == curVar) = some (curVar, sPtr) →
      CodecEnvRel d hS hD locS locD →
      ByteStreamRel hS bs sPtr →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
      (∀ locS' locD', CodecEnvRel d hS hD locS' locD' →
        (∀ x, x ∉ bVars → (∀ b ∈ bVars, x ≠ b ++ "_r") → x ≠ restVar →
          locS'.find? (·.1 == x) = locS.find? (·.1 == x)) →
        EvalExprN wS depth [] locS' (elabNatExpr failS) hS rS hS' →
        ∃ rD hD', P hS' hD' rS rD ∧ EvalExprN wD depth [] locD' failD hD rD hD') →
      (∀ locS' locD' (popped restBs : List UInt8) sRest vRest,
        bs = popped ++ restBs →
        CodecEnvRel d hS hD locS' locD' →
        List.Forall₂ (fun nm b =>
          locS'.find? (·.1 == nm) = some (nm, .field (b.toNat : F)) ∧
          locD'.find? (·.1 == nm) = some (nm, .field (b.toNat : F))) bVars popped →
        (∀ x, x ∉ bVars → (∀ b ∈ bVars, x ≠ b ++ "_r") → x ≠ restVar →
          locS'.find? (·.1 == x) = locS.find? (·.1 == x)) →
        locS'.find? (·.1 == restVar) = some (restVar, sRest) →
        locD'.find? (·.1 == restVar) = some (restVar, vRest) →
        ByteStreamRel hS restBs sRest →
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD restBs vRest →
        EvalExprN wS depth [] locS' (elabNatExpr contS) hS rS hS' →
        ∃ rD hD', P hS' hD' rS rD ∧ EvalExprN wD depth [] locD' contD hD rD hD') →
      EvalExprN wS depth [] locS
        (elabNatExpr (popSBytesE failS bVars (vE curVar) restVar contS)) hS rS hS' →
      ∃ rD hD', P hS' hD' rS rD ∧
        EvalExprN wD depth [] locD (popDBytesF d failD bVars (.var curVar) restVar contD) hD rD hD'
  | [], curVar, restVar, locS, locD, hS, hS', hD, bs, sPtr, _, rS,
    hcurNV, _, hcurS, henv, hs, _, _, hCont, ev => by
    simp only [popSBytesE, letE, vE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
    obtain ⟨vc, _, evC, evBody⟩ := Backward.evalExprN_let_bind_inv ev
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hcurS evC
    obtain ⟨vD', hcurD, hrCur⟩ := henv.find?_fwd hcurNV hcurS
    have hd' := hrCur.stream_inv_fwd fc hs
    have henv' := henv.cons (nm := restVar) (.stream hs hd')
    obtain ⟨rD, hD', hP, evD⟩ := hCont _ _ [] bs sPtr vD' rfl henv' .nil
      (fun x _ _ hxR => by simp [beq_eq_false_iff_ne.mpr hxR.symm])
      (by simp) (by simp) hs hd' evBody
    have hmb : wD.matchPattern [] hD (.bind restVar) vD' = .ok (some [(restVar, vD')]) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    exact ⟨rD, hD', hP, .letValue (.var hcurD) hmb (by simpa using evD)⟩
  | [bVar], curVar, restVar, locS, locD, hS, hS', hD, bs, sPtr, _, rS,
    hcurNV, hvars, hcurS, henv, hs, _, hFail, hCont, ev => by
    obtain ⟨hbNV, _, hbNeRest, _, _, _, _, _, _⟩ := popVarsOk_cons hvars
    simp only [popSBytesE, popSOneE, matchE, vE, elabNatExpr, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨vD', hcurD, hrCur⟩ := henv.find?_fwd hcurNV hcurS
    have hd' := hrCur.stream_inv_fwd fc hs
    rcases KernelPrimSpec.evalExprN_match_list_var_inv hcurS hs ev with
      ⟨rfl, evF⟩ | ⟨b, tl, _, sTl, rfl, hvb, htl, evC⟩
    · cases hd'
      obtain ⟨rD, hD', hP, evDF⟩ := hFail locS locD henv (fun _ _ _ _ => rfl) evF
      exact ⟨rD, hD', hP, popDOneF_build_nil hcurD evDF⟩
    · subst hvb
      cases hd' with | @cons _ _ addr vTl hget htlD =>
      have henv' := henv.popStep (b := b) (ptrV := .ptr (.enum (qualified d.enumName)) addr)
        hbNeRest (.stream htl htlD)
      have hBinds : List.Forall₂ (fun nm b' =>
          ((bVar, .field (b.toNat : F)) :: (restVar, sTl) :: locS).find? (·.1 == nm) =
            some (nm, .field (b'.toNat : F)) ∧
          ((restVar, vTl) :: (bVar, .field (b.toNat : F)) ::
           ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD).find? (·.1 == nm) =
            some (nm, .field (b'.toNat : F))) [bVar] [b] :=
        .cons ⟨by simp, by simp [beq_eq_false_iff_ne.mpr hbNeRest.symm]⟩ .nil
      have hPres : ∀ x, x ∉ [bVar] → (∀ b ∈ [bVar], x ≠ b ++ "_r") → x ≠ restVar →
          ((bVar, .field (b.toNat : F)) :: (restVar, sTl) :: locS).find? (·.1 == x) =
            locS.find? (·.1 == x) := by
        intro x hxB _ hxR
        have h1 : bVar ≠ x := fun h => hxB (by simp [h])
        simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hxR.symm]
      obtain ⟨rD, hD', hP, evDC⟩ := hCont _ _ [b] tl sTl vTl rfl henv' hBinds hPres
        (by simp [beq_eq_false_iff_ne.mpr hbNeRest]) (by simp) htl htlD evC
      exact ⟨rD, hD', hP, popDOneF_build_cons hneCtor hbNV hcurD hget htlD evDC⟩
  | bVar :: b2 :: more, curVar, restVar, locS, locD, hS, hS', hD, bs, sPtr, _, rS,
    hcurNV, hvars, hcurS, henv, hs, _, hFail, hCont, ev => by
    obtain ⟨hbNV, hbrNV, hbNeRest, hbrNeRest, hbNeTmp, hbNotMore, hbrNotMore, hMoreRNeB, hvarsRest⟩ :=
      popVarsOk_cons hvars
    simp only [popSBytesE, popSOneE, matchE, vE, elabNatExpr, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨vD', hcurD, hrCur⟩ := henv.find?_fwd hcurNV hcurS
    have hd' := hrCur.stream_inv_fwd fc hs
    rcases KernelPrimSpec.evalExprN_match_list_var_inv hcurS hs ev with
      ⟨rfl, evF⟩ | ⟨b, tl, _, sTl, rfl, hvb, htl, evC⟩
    · cases hd'
      obtain ⟨rD, hD', hP, evDF⟩ := hFail locS locD henv (fun _ _ _ _ => rfl) evF
      exact ⟨rD, hD', hP, popDOneF_build_nil hcurD evDF⟩
    · subst hvb
      cases hd' with | @cons _ _ addr vTl hget htlD =>
      have henv1 := henv.popStep (b := b) (ptrV := .ptr (.enum (qualified d.enumName)) addr)
        hbNeTmp (.stream htl htlD)
      have hfindTmpS : ((bVar, .field (b.toNat : F)) :: (bVar ++ "_r", sTl) :: locS).find?
          (·.1 == bVar ++ "_r") = some (bVar ++ "_r", sTl) := by
        simp [beq_eq_false_iff_ne.mpr hbNeTmp]
      have hFail' : ∀ locS' locD', CodecEnvRel d hS hD locS' locD' →
          (∀ x, x ∉ (b2 :: more) → (∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r") → x ≠ restVar →
            locS'.find? (·.1 == x) =
              ((bVar, .field (b.toNat : F)) :: (bVar ++ "_r", sTl) :: locS).find? (·.1 == x)) →
          EvalExprN wS depth [] locS' (elabNatExpr failS) hS rS hS' →
          ∃ rD hD', P hS' hD' rS rD ∧ EvalExprN wD depth [] locD' failD hD rD hD' := by
        intro locS' locD' henv' hpres' evF'
        refine hFail locS' locD' henv' (fun x hxB hxR hxRest => ?_) evF'
        have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
        have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
        have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar List.mem_cons_self).symm
        have hxNotMoreR : ∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r" :=
          fun bm hbm => hxR bm (List.mem_cons_of_mem _ hbm)
        rw [hpres' x hxNotMore hxNotMoreR hxRest]
        simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR]
      have hCont' : ∀ locS' locD' (popped restBs : List UInt8) sRest vRest,
          tl = popped ++ restBs →
          CodecEnvRel d hS hD locS' locD' →
          List.Forall₂ (fun nm b' =>
            locS'.find? (·.1 == nm) = some (nm, .field (b'.toNat : F)) ∧
            locD'.find? (·.1 == nm) = some (nm, .field (b'.toNat : F))) (b2 :: more) popped →
          (∀ x, x ∉ (b2 :: more) → (∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r") → x ≠ restVar →
            locS'.find? (·.1 == x) =
              ((bVar, .field (b.toNat : F)) :: (bVar ++ "_r", sTl) :: locS).find? (·.1 == x)) →
          locS'.find? (·.1 == restVar) = some (restVar, sRest) →
          locD'.find? (·.1 == restVar) = some (restVar, vRest) →
          ByteStreamRel hS restBs sRest →
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD restBs vRest →
          EvalExprN wS depth [] locS' (elabNatExpr contS) hS rS hS' →
          ∃ rD hD', P hS' hD' rS rD ∧ EvalExprN wD depth [] locD' contD hD rD hD' := by
        intro locS' locD' popped restBs sRest vRest htlEq henv' hBinds' hpres' hRS hRD hsR hdR evC'
        have hbPresS : locS'.find? (·.1 == bVar) = some (bVar, .field (b.toNat : F)) := by
          rw [hpres' bVar hbNotMore (fun bm hbm => (hMoreRNeB bm hbm).symm) hbNeRest]
          simp
        have hbPresD : locD'.find? (·.1 == bVar) = some (bVar, .field (b.toNat : F)) := by
          obtain ⟨vB, hfB, hrB⟩ := henv'.find?_fwd hbNV hbPresS
          rw [hrB.field_inv_fwd] at hfB; exact hfB
        refine hCont locS' locD' (b :: popped) restBs sRest vRest (by simp [htlEq]) henv'
          (.cons ⟨hbPresS, hbPresD⟩ hBinds') (fun x hxB hxR hxRest => ?_) hRS hRD hsR hdR evC'
        have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
        have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
        have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar List.mem_cons_self).symm
        have hxNotMoreR : ∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r" :=
          fun bm hbm => hxR bm (List.mem_cons_of_mem _ hbm)
        rw [hpres' x hxNotMore hxNotMoreR hxRest]
        simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR]
      obtain ⟨rD, hD', hP, evDRest⟩ := evalExprN_popBytes_fwd fc hneCtor
        (bVars := b2 :: more) (curVar := bVar ++ "_r") (restVar := restVar)
        hbrNV hvarsRest hfindTmpS henv1 htl htlD hFail' hCont' evC
      exact ⟨rD, hD', hP, popDOneF_build_cons hneCtor hbNV hcurD hget htlD evDRest⟩

/-- **Backward `popDBytesF` → `popSBytesE` lockstep step** (exact depth, mirror of
`evalExprN_popBytes_fwd`, used to transport virtual `DataByteList` executions directly into
`CodecPrimContracts` and `eval_*_N_bound`!). -/
theorem evalExprN_popBytes_bwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} {depth : Nat}
    (hneCtor : d.nilCtor ≠ d.consCtor)
    {failS : Expr} {failD : Aiur.Generic.Expr F}
    {contS : Expr} {contD : Aiur.Generic.Expr F}
    {P : Heap F → Heap F → SourceValue F → SourceValue F → Prop} :
    ∀ {bVars : List String} {curVar restVar : String}
      {locS locD : Environment F Nat} {hS hD hD' : Heap F} {bs : List UInt8}
      {sPtr vD rD : SourceValue F},
      (!strHasPrefix "_v_" curVar) = true →
      popVarsOk bVars restVar = true →
      locD.find? (·.1 == curVar) = some (curVar, vD) →
      CodecEnvRel d hS hD locS locD →
      ByteStreamRel hS bs sPtr →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
      (∀ locS' locD', CodecEnvRel d hS hD locS' locD' →
        (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ bVars →
          (∀ b ∈ bVars, x ≠ b ++ "_r") → x ≠ restVar →
          locD'.find? (·.1 == x) = locD.find? (·.1 == x)) →
        EvalExprN wD depth [] locD' failD hD rD hD' →
        ∃ rS hS', P hS' hD' rS rD ∧ EvalExprN wS depth [] locS' (elabNatExpr failS) hS rS hS') →
      (∀ locS' locD' (popped restBs : List UInt8) sRest vRest,
        bs = popped ++ restBs →
        CodecEnvRel d hS hD locS' locD' →
        List.Forall₂ (fun nm b =>
          locS'.find? (·.1 == nm) = some (nm, .field (b.toNat : F)) ∧
          locD'.find? (·.1 == nm) = some (nm, .field (b.toNat : F))) bVars popped →
        (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ bVars →
          (∀ b ∈ bVars, x ≠ b ++ "_r") → x ≠ restVar →
          locD'.find? (·.1 == x) = locD.find? (·.1 == x)) →
        locS'.find? (·.1 == restVar) = some (restVar, sRest) →
        locD'.find? (·.1 == restVar) = some (restVar, vRest) →
        ByteStreamRel hS restBs sRest →
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD restBs vRest →
        EvalExprN wD depth [] locD' contD hD rD hD' →
        ∃ rS hS', P hS' hD' rS rD ∧ EvalExprN wS depth [] locS' (elabNatExpr contS) hS rS hS') →
      EvalExprN wD depth [] locD (popDBytesF d failD bVars (.var curVar) restVar contD) hD rD hD' →
      ∃ rS hS', P hS' hD' rS rD ∧
        EvalExprN wS depth [] locS
          (elabNatExpr (popSBytesE failS bVars (vE curVar) restVar contS)) hS rS hS'
  | [], curVar, restVar, locS, locD, hS, hD, hD', bs, _, vD, rD,
    hcurNV, _, hcurD, henv, _, hd, _, hCont, ev => by
    simp only [popDBytesF] at ev
    obtain ⟨vc, _, evC, evBody⟩ := Backward.evalExprN_let_bind_inv ev
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hcurD evC
    obtain ⟨sPtr', hcurS, hrCur⟩ := henv.find?_bwd hcurNV hcurD
    have hs' := hrCur.stream_inv_bwd fc hneCtor hd
    have henv' := henv.cons (nm := restVar) (.stream hs' hd)
    obtain ⟨rS, hS', hP, evS⟩ := hCont _ _ [] bs sPtr' vD rfl henv' .nil
      (fun x _ _ _ hxR => by simp [beq_eq_false_iff_ne.mpr hxR.symm])
      (by simp) (by simp) hs' hd evBody
    have hmb : wS.matchPattern [] hS (.bind restVar) sPtr' = .ok (some [(restVar, sPtr')]) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [popSBytesE, letE, vE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
    exact ⟨rS, hS', hP, .letValue (.var hcurS) hmb (by simpa using evS)⟩
  | [bVar], curVar, restVar, locS, locD, hS, hD, hD', bs, _, vD, rD,
    hcurNV, hvars, hcurD, henv, _, hd, hFail, hCont, ev => by
    obtain ⟨hbNV, _, hbNeRest, _, _, _, _, _, _⟩ := popVarsOk_cons hvars
    simp only [popDBytesF] at ev
    obtain ⟨sPtr', hcurS, hrCur⟩ := henv.find?_bwd hcurNV hcurD
    have hs' := hrCur.stream_inv_bwd fc hneCtor hd
    rcases popDOneF_inv hneCtor hbNV hcurD hd ev with
      ⟨rfl, evF⟩ | ⟨b, tl, addr, vTl, rfl, hget, htlD, evC⟩
    · cases hs' with | nil hgetS =>
      obtain ⟨rS, hS', hP, evSF⟩ := hFail locS locD henv (fun _ _ _ _ _ => rfl) evF
      simp only [popSBytesE, popSOneE, matchE, vE, elabNatExpr, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map]
      exact ⟨rS, hS', hP, popSOneE_build_nil hcurS hgetS evSF⟩
    · cases hs' with | @cons _ _ aS vb sTl hgetS hvb htlS =>
      subst hvb
      have henv' := henv.popStep (b := b) (ptrV := .ptr (.enum (qualified d.enumName)) addr)
        hbNeRest (.stream htlS htlD)
      have hBinds : List.Forall₂ (fun nm b' =>
          ((bVar, .field (b.toNat : F)) :: (restVar, sTl) :: locS).find? (·.1 == nm) =
            some (nm, .field (b'.toNat : F)) ∧
          ((restVar, vTl) :: (bVar, .field (b.toNat : F)) ::
           ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD).find? (·.1 == nm) =
            some (nm, .field (b'.toNat : F))) [bVar] [b] :=
        .cons ⟨by simp, by simp [beq_eq_false_iff_ne.mpr hbNeRest.symm]⟩ .nil
      have hPres : ∀ x, (!strHasPrefix "_v_" x) = true → x ∉ [bVar] →
          (∀ b' ∈ [bVar], x ≠ b' ++ "_r") → x ≠ restVar →
          ((restVar, vTl) :: (bVar, .field (b.toNat : F)) ::
           ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD).find? (·.1 == x) =
            locD.find? (·.1 == x) := by
        intro x hxNV hxB _ hxR
        have h1 : bVar ≠ x := fun h => hxB (by simp [h])
        have hvp : ("_v_p" == x) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
        simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hxR.symm, hvp]
      obtain ⟨rS, hS', hP, evSC⟩ := hCont _ _ [b] tl sTl vTl rfl henv' hBinds hPres
        (by simp [beq_eq_false_iff_ne.mpr hbNeRest]) (by simp) htlS htlD evC
      simp only [popSBytesE, popSOneE, matchE, vE, elabNatExpr, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map]
      exact ⟨rS, hS', hP, popSOneE_build_cons hcurS hgetS evSC⟩
  | bVar :: b2 :: more, curVar, restVar, locS, locD, hS, hD, hD', bs, _, vD, rD,
    hcurNV, hvars, hcurD, henv, _, hd, hFail, hCont, ev => by
    obtain ⟨hbNV, hbrNV, hbNeRest, hbrNeRest, hbNeTmp, hbNotMore, hbrNotMore, hMoreRNeB, hvarsRest⟩ :=
      popVarsOk_cons hvars
    simp only [popDBytesF] at ev
    obtain ⟨sPtr', hcurS, hrCur⟩ := henv.find?_bwd hcurNV hcurD
    have hs' := hrCur.stream_inv_bwd fc hneCtor hd
    rcases popDOneF_inv hneCtor hbNV hcurD hd ev with
      ⟨rfl, evF⟩ | ⟨b, tl, addr, vTl, rfl, hget, htlD, evC⟩
    · cases hs' with | nil hgetS =>
      obtain ⟨rS, hS', hP, evSF⟩ := hFail locS locD henv (fun _ _ _ _ _ => rfl) evF
      simp only [popSBytesE, popSOneE, matchE, vE, elabNatExpr, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map]
      exact ⟨rS, hS', hP, popSOneE_build_nil hcurS hgetS evSF⟩
    · cases hs' with | @cons _ _ aS vb sTl hgetS hvb htlS =>
      subst hvb
      have henv1 := henv.popStep (b := b) (ptrV := .ptr (.enum (qualified d.enumName)) addr)
        hbNeTmp (.stream htlS htlD)
      have hFail' : ∀ locS' locD', CodecEnvRel d hS hD locS' locD' →
          (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ (b2 :: more) →
            (∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r") → x ≠ restVar →
            locD'.find? (·.1 == x) =
              ((bVar ++ "_r", vTl) :: (bVar, .field (b.toNat : F)) ::
               ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD).find? (·.1 == x)) →
          EvalExprN wD depth [] locD' failD hD rD hD' →
          ∃ rS hS', P hS' hD' rS rD ∧ EvalExprN wS depth [] locS' (elabNatExpr failS) hS rS hS' := by
        intro locS' locD' henv' hpres' evF'
        refine hFail locS' locD' henv' (fun x hxNV hxB hxR hxRest => ?_) evF'
        have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
        have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
        have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar List.mem_cons_self).symm
        have hxNotMoreR : ∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r" :=
          fun bm hbm => hxR bm (List.mem_cons_of_mem _ hbm)
        have hvp : ("_v_p" == x) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
        rw [hpres' x hxNV hxNotMore hxNotMoreR hxRest]
        simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR, hvp]
      have hCont' : ∀ locS' locD' (popped restBs : List UInt8) sRest vRest,
          tl = popped ++ restBs →
          CodecEnvRel d hS hD locS' locD' →
          List.Forall₂ (fun nm b' =>
            locS'.find? (·.1 == nm) = some (nm, .field (b'.toNat : F)) ∧
            locD'.find? (·.1 == nm) = some (nm, .field (b'.toNat : F))) (b2 :: more) popped →
          (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ (b2 :: more) →
            (∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r") → x ≠ restVar →
            locD'.find? (·.1 == x) =
              ((bVar ++ "_r", vTl) :: (bVar, .field (b.toNat : F)) ::
               ("_v_p", .ptr (.enum (qualified d.enumName)) addr) :: locD).find? (·.1 == x)) →
          locS'.find? (·.1 == restVar) = some (restVar, sRest) →
          locD'.find? (·.1 == restVar) = some (restVar, vRest) →
          ByteStreamRel hS restBs sRest →
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD restBs vRest →
          EvalExprN wD depth [] locD' contD hD rD hD' →
          ∃ rS hS', P hS' hD' rS rD ∧ EvalExprN wS depth [] locS' (elabNatExpr contS) hS rS hS' := by
        intro locS' locD' popped restBs sRest vRest htlEq henv' hBinds' hpres' hRS hRD hsR hdR evC'
        have hbPresD : locD'.find? (·.1 == bVar) = some (bVar, .field (b.toNat : F)) := by
          rw [hpres' bVar hbNV hbNotMore (fun bm hbm => (hMoreRNeB bm hbm).symm) hbNeRest]
          simp [beq_eq_false_iff_ne.mpr hbNeTmp.symm]
        have hbPresS : locS'.find? (·.1 == bVar) = some (bVar, .field (b.toNat : F)) := by
          obtain ⟨vB, hfB, hrB⟩ := henv'.find?_bwd hbNV hbPresD
          rw [hrB.field_inv_bwd] at hfB; exact hfB
        refine hCont locS' locD' (b :: popped) restBs sRest vRest (by simp [htlEq]) henv'
          (.cons ⟨hbPresS, hbPresD⟩ hBinds') (fun x hxNV hxB hxR hxRest => ?_) hRS hRD hsR hdR evC'
        have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
        have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
        have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar List.mem_cons_self).symm
        have hxNotMoreR : ∀ bm ∈ (b2 :: more), x ≠ bm ++ "_r" :=
          fun bm hbm => hxR bm (List.mem_cons_of_mem _ hbm)
        have hvp : ("_v_p" == x) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
        rw [hpres' x hxNV hxNotMore hxNotMoreR hxRest]
        simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR, hvp]
      obtain ⟨rS, hS', hP, evSRest⟩ := evalExprN_popBytes_bwd fc hneCtor
        (bVars := b2 :: more) (curVar := bVar ++ "_r") (restVar := restVar)
        hbrNV hvarsRest (by simp) henv1 htlS htlD hFail' hCont' evC
      simp only [popSBytesE, popSOneE, matchE, vE, elabNatExpr, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map]
      exact ⟨rS, hS', hP, popSOneE_build_cons hcurS hgetS evSRest⟩

/-! ### 1.4 `consSVarsE` / `consDVarsF` (`ShadowHeap`-Preserving) & `vPrependWord4F` / `vPrependDigest8F` -/

omit [DecidableEq F] in
theorem byteStreamRel_tail_of_append {h : Heap F} :
    ∀ {bs tailBs : List UInt8} {sPtr : SourceValue F},
      ByteStreamRel h (bs ++ tailBs) sPtr →
      ∃ sTail, ByteStreamRel h tailBs sTail
  | [], _, sPtr, hs => ⟨sPtr, hs⟩
  | _ :: rest, tailBs, _, hs => by
    cases hs with | cons _ _ htl =>
    exact byteStreamRel_tail_of_append htl

/-- Invert `EvalExprN` of `elabNatExpr (consSVarsE bVars tailS)` into `tailS` + prepended `ByteStreamRel`. -/
theorem evalExprN_consSVarsE_inv {wS : World F} {depth : Nat} {locS : Environment F Nat}
    {tailS : Expr} :
    ∀ {bVars : List String} {bs tailBs : List UInt8} {hS hS' : Heap F} {sOut : SourceValue F},
      List.Forall₂ (fun nm b => locS.find? (·.1 == nm) = some (nm, .field (b.toNat : F))) bVars bs →
      EvalExprN wS depth [] locS (elabNatExpr (consSVarsE bVars tailS)) hS sOut hS' →
      ∃ hTail sTail,
        EvalExprN wS depth [] locS (elabNatExpr tailS) hS sTail hTail ∧
        Heap.Extends hTail hS' ∧
        (ByteStreamRel hTail tailBs sTail → ByteStreamRel hS' (bs ++ tailBs) sOut)
  | [], [], _, _, _, _, .nil, ev =>
    ⟨_, _, ev, Heap.Extends.refl _, fun h => h⟩
  | bVar :: more, b :: rest, tailBs, hS, hS', sOut, .cons hfb hfl, ev => by
    simp only [consSVarsE, streamConsE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vNode, h1, evC, rfl, rfl⟩ := Backward.evalExprN_store_inv ev
    cases evC with
    | construct ha =>
      cases ha with | cons eHd t1 =>
      cases t1 with | cons eTl t2 =>
      cases t2
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfb eHd
      obtain ⟨hTail, sTail, evTail, ext1, hBS⟩ :=
        evalExprN_consSVarsE_inv (tailBs := tailBs) hfl eTl
      refine ⟨hTail, sTail, evTail, ext1.trans (Heap.Extends.snoc _ _), fun hT => ?_⟩
      have hRest := hBS hT
      have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum :=
        Blake3Spec.byteStreamEnum_inst
      simp only [Value.type, hinst]
      exact Aiur.RepLinkedList.cons (by simp) rfl
        (hRest.mono (Heap.Extends.snoc _ _))

/-- Build `EvalExprN` of `elabNatExpr (consSVarsE bVars tailS)` from `tailS` + byte bindings. -/
theorem evalExprN_consSVarsE_build {wS : World F} {depth : Nat} {locS : Environment F Nat}
    {tailS : Expr} :
    ∀ {bVars : List String} {bs tailBs : List UInt8} {hS hTail : Heap F} {sTail : SourceValue F},
      List.Forall₂ (fun nm b => locS.find? (·.1 == nm) = some (nm, .field (b.toNat : F))) bVars bs →
      EvalExprN wS depth [] locS (elabNatExpr tailS) hS sTail hTail →
      ByteStreamRel hTail tailBs sTail →
      ∃ sOut hS',
        Heap.Extends hTail hS' ∧
        ByteStreamRel hS' (bs ++ tailBs) sOut ∧
        EvalExprN wS depth [] locS (elabNatExpr (consSVarsE bVars tailS)) hS sOut hS'
  | [], [], _, _, _, _, .nil, evT, hT =>
    ⟨_, _, Heap.Extends.refl _, hT, evT⟩
  | bVar :: more, b :: rest, tailBs, hS, hTail, sTail, .cons hfb hfl, evT, hT => by
    obtain ⟨sMid, hMid, extMid, hMidBS, evMid⟩ :=
      evalExprN_consSVarsE_build hfl evT hT
    have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum :=
      Blake3Spec.byteStreamEnum_inst
    have evC : EvalExprN wS depth [] locS
        (.construct "Lists::Node" (some [.field]) "Cons"
          [.var bVar, elabNatExpr (consSVarsE more tailS)])
        hS (.construct byteStreamEnum "Cons" [.field (b.toNat : F), sMid]) hMid := by
      rw [← hinst]
      exact .construct (.cons (.var hfb) (.cons evMid .nil))
    let vCons : SourceValue F := .construct byteStreamEnum "Cons" [.field (b.toNat : F), sMid]
    refine ⟨.ptr (.enum byteStreamEnum) hMid.length, hMid ++ [vCons],
      extMid.trans (Heap.Extends.snoc hMid vCons), ?_, ?_⟩
    · exact Aiur.RepLinkedList.cons (by simp [vCons]) rfl
        (hMidBS.mono (Heap.Extends.snoc hMid vCons))
    · simp only [consSVarsE, streamConsE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map]
      simpa [vCons] using EvalExprN.store evC

omit [DecidableEq F] in
private theorem dataByteListRel_type_eq_sb {en nilC consC : String} {h : Heap F}
    {bs : List UInt8} {v : SourceValue F}
    (hd : DataByteListRel en nilC consC h bs v) : v.type = .enum en := by
  cases hd <;> simp

omit [DecidableEq F] in
private theorem byteStreamRel_is_ptr_sb {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hv : ByteStreamRel h bs v) : ∃ a, v = .ptr (.enum byteStreamEnum) a := by
  cases hv <;> exact ⟨_, rfl⟩

/-- **Forward `consDVarsF` builder preserving `ShadowHeap`** via `ShadowHeap.snoc_orig_byteList`:
never traverses `tailBs`, allocates exactly `bVars.length` cells onto `hOrig1`! -/
theorem evalExprN_consDVarsF_shadow {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {tailExpr : Aiur.Generic.Expr F} {hOpt : Heap F} :
    ∀ {bVars : List String} {bs tailBs : List UInt8}
      {hD hD1 : Heap F} {vTailD sOutPtr : SourceValue F},
      List.Forall₂ (fun nm b => locD.find? (·.1 == nm) = some (nm, .field (b.toNat : F))) bVars bs →
      ByteStreamRel hOpt (bs ++ tailBs) sOutPtr →
      EvalExprN wD depth [] locD tailExpr hD vTailD hD1 →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD1 tailBs vTailD →
      ShadowHeap d hOpt hD1 →
      ∃ vOutD hD',
        Heap.Extends hD1 hD' ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' (bs ++ tailBs) vOutD ∧
        ShadowHeap d hOpt hD' ∧
        EvalExprN wD depth [] locD (consDVarsF d bVars tailExpr) hD vOutD hD'
  | [], [], _, _, _, _, _, .nil, _, evT, hTailD, hsh =>
    ⟨_, _, Heap.Extends.refl _, hTailD, hsh, evT⟩
  | bVar :: more, b :: rest, tailBs, hD, hD1, vTailD, sOutPtr, .cons hfb hfl, hBS, evT, hTailD, hsh => by
    cases hBS with | @cons _ _ _ _ sTlPtr _ _ hBSRest =>
    obtain ⟨vMidD, hMidD, extMid, hMidDL, hshMid, evMid⟩ :=
      evalExprN_consDVarsF_shadow hfl hBSRest evT hTailD hsh
    obtain ⟨aOpt, rfl⟩ := byteStreamRel_is_ptr_sb hBSRest
    have hsh' : ShadowHeap d hOpt (hMidD ++ [vMidD]) :=
      hshMid.snoc_orig_byteList hBSRest hMidDL
    have htyMid : vMidD.type = .enum (qualified d.enumName) := dataByteListRel_type_eq_sb hMidDL
    have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
      simp [instanceName, Instance.symbol]
    have evOut : EvalExprN wD depth [] locD (consDVarsF d (bVar :: more) tailExpr) hD
        (.construct (qualified d.enumName) d.consCtor
          [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hMidD.length])
        (hMidD ++ [vMidD]) := by
      simp only [consDVarsF]
      have h1 : EvalExprN wD depth [] locD
          (.construct (qualified d.enumName) (some []) d.consCtor
            [.var bVar, .store (consDVarsF d more tailExpr)])
          hD (.construct (instanceName [] (qualified d.enumName) (some [])) d.consCtor
            [.field (b.toNat : F), .ptr vMidD.type hMidD.length])
          (hMidD ++ [vMidD]) :=
        .construct (.cons (.var hfb) (.cons (.store evMid) .nil))
      simpa [hinstD, htyMid] using h1
    refine ⟨_, _, extMid.trans (Heap.Extends.snoc _ _),
      .cons (by simp) (hMidDL.mono (Heap.Extends.snoc _ _)), hsh', evOut⟩

/-- Prepend a list of `UInt8` bytes onto an arbitrary `Fir.Val` tail using constructor `cCons`. -/
def firPrependBytes (cCons : CtorInfo) : List UInt8 → Val → Val
  | [], vTail => vTail
  | b :: rest, vTail => .ctor cCons [.lit (.nat b.toNat), firPrependBytes cCons rest vTail]

theorem firPrependBytes_append (cCons : CtorInfo) (xs ys : List UInt8) (vTail : Val) :
    firPrependBytes cCons (xs ++ ys) vTail =
      firPrependBytes cCons xs (firPrependBytes cCons ys vTail) := by
  induction xs with
  | nil => rfl
  | cons b rest ih => simp [firPrependBytes, ih]

theorem firPrependBytes_firByteList (cNil cCons : CtorInfo) (xs ys : List UInt8) :
    firPrependBytes cCons xs (CodecBytesBoundSound.firByteList cNil cCons ys) =
      CodecBytesBoundSound.firByteList cNil cCons (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons b rest ih => simp [firPrependBytes, CodecBytesBoundSound.firByteList, ih]

omit [DecidableEq F] in
/-- Single-byte `TVR` cons lemma for any `DataByteListLayout` (works on ANY `TVR` tail without
inspecting the tail!). -/
theorem TVR_dataByteList_cons_byte {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    {h : Heap F} {b : UInt8} {addr : Nat} {vTailFir : Val} {wTail : SourceValue F}
    (hat : h[addr]? = some wTail)
    (htl : TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) vTailFir wTail) :
    TypedBackward.TVR P cert (scanFeatures P) h (.data dByte)
      (.ctor cCons [.lit (.nat b.toNat), vTailFir])
      (.construct (dataQName dByte) (Lower.ctorNameOf idxCons cCons.key)
        [.field (b.toNat : F), .ptr (.enum (dataQName dByte)) addr]) := by
  have hHeadTVR : TypedBackward.TVR P cert (scanFeatures P) h
      (TypedRep.repOf P cert (scanFeatures P) L.shHead)
      (.lit (.nat b.toNat)) (.field (b.toNat : F)) := by
    rcases L.hHeadRep with h8 | ⟨bB, hbB, hNat⟩
    · rw [h8]; exact .w8 b.toNat_lt
    · rw [hNat]
      have hlt : b.toNat < min bB natLimit := by
        have := b.toNat_lt; unfold natLimit; omega
      exact .nat hlt
  have hHeadNoPtr : TypedRep.dataFieldNeedsPtr P cert (scanFeatures P) dByte
      (TypedRep.repOf P cert (scanFeatures P) L.shHead) = false := by
    rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
    · rw [h8]; rfl
    · rw [hNat]; rfl
  have hTailTy : wTail.type = .enum (dataQName dByte) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      TypedBackward.TVR_data_noPtr_inv L.hnoPtr htl
    simp
  have hFields : TypedBackward.TVRDataFields P cert (scanFeatures P) h dByte [L.shHead, L.shTail]
      [.lit (.nat b.toNat), vTailFir]
      [.field (b.toNat : F), .ptr (.enum (dataQName dByte)) addr] := by
    refine .consInline hHeadNoPtr hHeadTVR ?_
    rw [← hTailTy]
    exact .consPtr (by rw [L.hTailRep]; exact L.hTailPtr) hat (by rw [L.hTailRep]; exact htl) .nil
  exact .dataVal L.hnoPtr L.hdata L.hConsCtor L.atCons L.keyCons
    (by simp [L.arityCons]) (by simp [L.arityCons]) hFields

omit [DecidableEq F] in
/-- General `TVR` cons lemma for any `DataByteListLayout` and any head satisfying `TVR` on `L.shHead`
(used by `read_bytes_slice` on arbitrary `List Nat` tails!). -/
theorem TVR_dataByteList_cons_head {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    {h : Heap F} {n : Nat} {addr : Nat} {vTailFir : Val} {wTail : SourceValue F}
    (hHeadTVR : TypedBackward.TVR P cert (scanFeatures P) h
      (TypedRep.repOf P cert (scanFeatures P) L.shHead)
      (.lit (.nat n)) (.field (n : F)))
    (hat : h[addr]? = some wTail)
    (htl : TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) vTailFir wTail) :
    TypedBackward.TVR P cert (scanFeatures P) h (.data dByte)
      (.ctor cCons [.lit (.nat n), vTailFir])
      (.construct (dataQName dByte) (Lower.ctorNameOf idxCons cCons.key)
        [.field (n : F), .ptr (.enum (dataQName dByte)) addr]) := by
  have hHeadNoPtr : TypedRep.dataFieldNeedsPtr P cert (scanFeatures P) dByte
      (TypedRep.repOf P cert (scanFeatures P) L.shHead) = false := by
    rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
    · rw [h8]; rfl
    · rw [hNat]; rfl
  have hTailTy : wTail.type = .enum (dataQName dByte) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      TypedBackward.TVR_data_noPtr_inv L.hnoPtr htl
    simp
  have hFields : TypedBackward.TVRDataFields P cert (scanFeatures P) h dByte [L.shHead, L.shTail]
      [.lit (.nat n), vTailFir]
      [.field (n : F), .ptr (.enum (dataQName dByte)) addr] := by
    refine .consInline hHeadNoPtr hHeadTVR ?_
    rw [← hTailTy]
    exact .consPtr (by rw [L.hTailRep]; exact L.hTailPtr) hat (by rw [L.hTailRep]; exact htl) .nil
  exact .dataVal L.hnoPtr L.hdata L.hConsCtor L.atCons L.keyCons
    (by simp [L.arityCons]) (by simp [L.arityCons]) hFields

omit [DecidableEq F] in
/-- Empty `TVR` nil lemma for any `DataByteListLayout`. -/
theorem TVR_dataByteList_nil {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (h : Heap F) :
    TypedBackward.TVR P cert (scanFeatures P) h (.data dByte)
      (.ctor cNil []) (.construct (dataQName dByte) (Lower.ctorNameOf idxNil cNil.key) []) :=
  .dataVal L.hnoPtr L.hdata L.hNilCtor L.atNil L.keyNil
    (by simp [L.arityNil]) (by simp [L.arityNil]) .nil

/-- Backward inversion of `consDVarsF d bVars tailExpr` into `tailExpr`, preserving BOTH
`DataByteListRel` AND `TVR` on arbitrary `DataByteListLayout` tails! -/
theorem evalExprN_consDVarsF_bwd {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {tailExpr : Aiur.Generic.Expr F} :
    ∀ {bVars : List String} {bs : List UInt8} {hD hD' : Heap F} {vOutD : SourceValue F},
      List.Forall₂ (fun nm b => locD.find? (·.1 == nm) = some (nm, .field (b.toNat : F))) bVars bs →
      EvalExprN wD depth [] locD (consDVarsF d bVars tailExpr) hD vOutD hD' →
      ∃ hTail vTailD,
        EvalExprN wD depth [] locD tailExpr hD vTailD hTail ∧
        Heap.Extends hTail hD' ∧
        (∀ {tailBs : List UInt8},
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hTail tailBs vTailD →
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' (bs ++ tailBs) vOutD) ∧
        (∀ {P : Program} {cert : ShapeCert} {dByte idxNil idxCons : Nat}
           {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
           (_L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
           {vTailFir : Val},
           qualified d.enumName = dataQName dByte →
           d.consCtor = Lower.ctorNameOf idxCons cCons.key →
           TypedBackward.TVR P cert (scanFeatures P) hTail (.data dByte) vTailFir vTailD →
           TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte)
             (firPrependBytes cCons bs vTailFir) vOutD)
  | [], [], _, _, _, .nil, ev =>
    ⟨_, _, ev, Heap.Extends.refl _, fun h => h, fun {_ _ _ _ _ _ _ _ _} _ {_} _ _ h => h⟩
  | bVar :: more, b :: rest, hD, hD', vOutD, .cons hfb hfl, ev => by
    simp only [consDVarsF] at ev
    cases ev with
    | construct ha =>
      cases ha with | cons eHd t1 =>
      cases t1 with | cons eTl t2 =>
      cases t2
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfb eHd
      obtain ⟨vMid, hMid, evMid, rfl, rfl⟩ := Backward.evalExprN_store_inv eTl
      obtain ⟨hTail, vTailD, evTail, ext1, hDL, hTVR⟩ :=
        evalExprN_consDVarsF_bwd hfl evMid
      have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
        simp [instanceName, Instance.symbol]
      refine ⟨hTail, vTailD, evTail, ext1.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
      · intro tailBs hT
        have hMidDL := hDL hT
        have htyMid : vMid.type = .enum (qualified d.enumName) := dataByteListRel_type_eq_sb hMidDL
        rw [hinstD, htyMid]
        exact .cons (by simp) (hMidDL.mono (Heap.Extends.snoc _ _))
      · intro P cert dByte idxNil idxCons cNil cCons eNil eCons L vTailFir hqD hcD hT
        have hMidTVR := hTVR L hqD hcD hT
        have htyMid : vMid.type = .enum (dataQName dByte) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
            TypedBackward.TVR_data_noPtr_inv L.hnoPtr hMidTVR
          simp
        rw [hinstD, hqD, hcD, htyMid]
        exact TVR_dataByteList_cons_byte L (by simp)
          (hMidTVR.extend (Heap.Extends.snoc _ _))

/-- Elaborated `pack4FF` over `Aiur.Generic.Expr F`. -/
def pack4FF (b0 b1 b2 b3 : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add b0 (.binary .mul (.literal ((256 : Nat) : F)) b1))
      (.binary .mul (.literal ((65536 : Nat) : F)) b2))
    (.binary .mul (.literal ((16777216 : Nat) : F)) b3)

/-- Elaborated depth-1 `DataByteList` 4-byte LE word prepender: binds `wExpr` once into
`pfx ++ "_w"`, hints 4 byte fields, range-checks each via depth-0 `UInt8::from_field`, asserts
`pack4FF = pfx ++ "_w"`, and prepends 4 `DataByteList` cells onto `tailExpr` (never traversing
`tailExpr`!). -/
def vPrependWord4F (d : DataByteListDesc) (pfx : String)
    (wExpr tailExpr : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  let bw := pfx ++ "_w"
  let b0 := pfx ++ "_0"
  let b1 := pfx ++ "_1"
  let b2 := pfx ++ "_2"
  let b3 := pfx ++ "_3"
  .letValue (.bind bw) wExpr <|
  .letValue (.tuple [.bind b0, .bind b1, .bind b2, .bind b3])
    (.hint (.tuple [.field, .field, .field, .field]) (.var bw) "bytes_le") <|
  .letValue .wildcard (.call "UInt8::from_field" (some []) [.var b0]) <|
  .letValue .wildcard (.call "UInt8::from_field" (some []) [.var b1]) <|
  .letValue .wildcard (.call "UInt8::from_field" (some []) [.var b2]) <|
  .letValue .wildcard (.call "UInt8::from_field" (some []) [.var b3]) <|
  .letValue .wildcard (.builtin (.assertEq (Lower.assertion "stageB.word4: recompose"))
    [pack4FF (.var b0) (.var b1) (.var b2) (.var b3), .var bw]) <|
  consDVarsF d [b0, b1, b2, b3] tailExpr

/-- Elaborated depth-1 `DataByteList` 32-byte digest prepender from `[Field; 8]` expression
`arrExpr` onto `tailExpr` (never traversing `tailExpr`!). -/
def vPrependDigest8F (d : DataByteListDesc)
    (arrExpr tailExpr : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .letValue (.bind "_sb_arr") arrExpr <|
  vPrependWord4F d "_sb_w0" (.index (.var "_sb_arr") 0) <|
  vPrependWord4F d "_sb_w1" (.index (.var "_sb_arr") 1) <|
  vPrependWord4F d "_sb_w2" (.index (.var "_sb_arr") 2) <|
  vPrependWord4F d "_sb_w3" (.index (.var "_sb_arr") 3) <|
  vPrependWord4F d "_sb_w4" (.index (.var "_sb_arr") 4) <|
  vPrependWord4F d "_sb_w5" (.index (.var "_sb_arr") 5) <|
  vPrependWord4F d "_sb_w6" (.index (.var "_sb_arr") 6) <|
  vPrependWord4F d "_sb_w7" (.index (.var "_sb_arr") 7) tailExpr

omit [Field F] in
private theorem typed_tuple4_field_sb (s : Generic.Source F) (x0 x1 x2 x3 : F) :
    s.world.typed (Generic.Ty.toCore (.tuple [.field, .field, .field, .field]))
      (.tuple [.field x0, .field x1, .field x2, .field x3]) = true := by
  simp [Source.world, sourceWorld, Generic.hasType, Generic.wellFormed, Generic.Ty.toCore,
    Value.type]

omit [DecidableEq F] in
private theorem pack4_encodeU32LE_eq_sb (n : Nat) (hn : n < 4294967296) :
    let b0 := UInt8.ofNat (n % 256)
    let b1 := UInt8.ofNat ((n / 256) % 256)
    let b2 := UInt8.ofNat ((n / 65536) % 256)
    let b3 := UInt8.ofNat ((n / 16777216) % 256)
    (((b0.toNat : F) + ((256 : Nat) : F) * (b1.toNat : F)) +
      ((65536 : Nat) : F) * (b2.toNat : F)) +
      ((16777216 : Nat) : F) * (b3.toNat : F) = (n : F) := by
  dsimp only
  have h0 : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have h1 : (UInt8.ofNat ((n / 256) % 256)).toNat = (n / 256) % 256 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have h2 : (UInt8.ofNat ((n / 65536) % 256)).toNat = (n / 65536) % 256 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have h3 : (UInt8.ofNat ((n / 16777216) % 256)).toNat = (n / 16777216) % 256 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  rw [h0, h1, h2, h3]
  have hnat : ((n % 256 + 256 * ((n / 256) % 256)) + 65536 * ((n / 65536) % 256)) +
      16777216 * ((n / 16777216) % 256) = n := by omega
  calc (((n % 256 : Nat) : F) + ((256 : Nat) : F) * (((n / 256) % 256 : Nat) : F)) +
        ((65536 : Nat) : F) * (((n / 65536) % 256 : Nat) : F) +
        ((16777216 : Nat) : F) * (((n / 16777216) % 256 : Nat) : F)
      = ((((n % 256 + 256 * ((n / 256) % 256)) + 65536 * ((n / 65536) % 256)) +
          16777216 * ((n / 16777216) % 256) : Nat) : F) := by push_cast; rfl
    _ = (n : F) := by rw [hnat]

private theorem pfx_suffix_ne_sb (pfx s1 s2 : String) (h : s1 ≠ s2) :
    pfx ++ s1 ≠ pfx ++ s2 := by
  intro heq
  have hL := congrArg String.toList heq
  rw [String.toList_append, String.toList_append] at hL
  exact h (String.ext (List.append_cancel_left hL))

/-- **Forward `vPrependWord4F` builder preserving `ShadowHeap`** at any `0 < depth` (requires
ONLY `U8FromFieldSpec wD` and `wD.typed = s.world.typed` — never traverses `tailBs`!). -/
theorem evalExprN_vPrependWord4F_fwd_shadow {s : Generic.Source F} {wD : World F}
    {d : DataByteListDesc} {depth : Nat} {pfx : String}
    {locD : Environment F Nat} {wExpr tailExpr : Aiur.Generic.Expr F}
    {hOpt hD hD1 : Heap F} {n : Nat} {tailBs : List UInt8}
    {vTailD sOutPtr : SourceValue F}
    (hDepth : 0 < depth)
    (hTyped : wD.typed = s.world.typed)
    (hu8 : U8FromFieldSpec wD)
    (hn : n < 4294967296)
    (evW : EvalExprN wD depth [] locD wExpr hD (.field (n : F)) hD)
    (hBS : ByteStreamRel hOpt (CodecPrimSpec.encodeU32LE n ++ tailBs) sOutPtr)
    (evTail : EvalExprN wD depth []
      ((pfx ++ "_0", .field ((UInt8.ofNat (n % 256)).toNat : F)) ::
       (pfx ++ "_1", .field ((UInt8.ofNat ((n / 256) % 256)).toNat : F)) ::
       (pfx ++ "_2", .field ((UInt8.ofNat ((n / 65536) % 256)).toNat : F)) ::
       (pfx ++ "_3", .field ((UInt8.ofNat ((n / 16777216) % 256)).toNat : F)) ::
       (pfx ++ "_w", .field (n : F)) :: locD) tailExpr hD vTailD hD1)
    (hTailD : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD1 tailBs vTailD)
    (hsh1 : ShadowHeap d hOpt hD1) :
    ∃ vOutD hD',
      Heap.Extends hD1 hD' ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD'
        (CodecPrimSpec.encodeU32LE n ++ tailBs) vOutD ∧
      ShadowHeap d hOpt hD' ∧
      EvalExprN wD depth [] locD (vPrependWord4F d pfx wExpr tailExpr) hD vOutD hD' := by
  set b0 := UInt8.ofNat (n % 256)
  set b1 := UInt8.ofNat ((n / 256) % 256)
  set b2 := UInt8.ofNat ((n / 65536) % 256)
  set b3 := UInt8.ofNat ((n / 16777216) % 256)
  set loc1 : Environment F Nat := (pfx ++ "_w", .field (n : F)) :: locD
  set loc2 : Environment F Nat :=
    (pfx ++ "_0", .field (b0.toNat : F)) ::
    (pfx ++ "_1", .field (b1.toNat : F)) ::
    (pfx ++ "_2", .field (b2.toNat : F)) ::
    (pfx ++ "_3", .field (b3.toNat : F)) :: loc1
  have h01 : (pfx ++ "_0" == pfx ++ "_1") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_1" (by decide))
  have h02 : (pfx ++ "_0" == pfx ++ "_2") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_2" (by decide))
  have h03 : (pfx ++ "_0" == pfx ++ "_3") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_3" (by decide))
  have h0w : (pfx ++ "_0" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_w" (by decide))
  have h12 : (pfx ++ "_1" == pfx ++ "_2") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_1" "_2" (by decide))
  have h13 : (pfx ++ "_1" == pfx ++ "_3") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_1" "_3" (by decide))
  have h1w : (pfx ++ "_1" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_1" "_w" (by decide))
  have h23 : (pfx ++ "_2" == pfx ++ "_3") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_2" "_3" (by decide))
  have h2w : (pfx ++ "_2" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_2" "_w" (by decide))
  have h3w : (pfx ++ "_3" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_3" "_w" (by decide))
  have hf0 : loc2.find? (·.1 == pfx ++ "_0") = some (pfx ++ "_0", .field (b0.toNat : F)) := by simp [loc2]
  have hf1 : loc2.find? (·.1 == pfx ++ "_1") = some (pfx ++ "_1", .field (b1.toNat : F)) := by simp [loc2, h01]
  have hf2 : loc2.find? (·.1 == pfx ++ "_2") = some (pfx ++ "_2", .field (b2.toNat : F)) := by simp [loc2, h02, h12]
  have hf3 : loc2.find? (·.1 == pfx ++ "_3") = some (pfx ++ "_3", .field (b3.toNat : F)) := by simp [loc2, h03, h13, h23]
  have hfw : loc2.find? (·.1 == pfx ++ "_w") = some (pfx ++ "_w", .field (n : F)) := by simp [loc2, loc1, h0w, h1w, h2w, h3w]
  have hBinds : List.Forall₂ (fun nm b => loc2.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
      [pfx ++ "_0", pfx ++ "_1", pfx ++ "_2", pfx ++ "_3"] (CodecPrimSpec.encodeU32LE n) :=
    .cons hf0 (.cons hf1 (.cons hf2 (.cons hf3 .nil)))
  obtain ⟨vOutD, hD', extD, hOutDL, hsh', evCons⟩ :=
    evalExprN_consDVarsF_shadow hBinds hBS evTail hTailD hsh1
  have hPack : EvalExprN wD depth [] loc2
      (pack4FF (.var (pfx ++ "_0")) (.var (pfx ++ "_1")) (.var (pfx ++ "_2")) (.var (pfx ++ "_3")))
      hD (.field (n : F)) hD := by
    have heq := pack4_encodeU32LE_eq_sb (F := F) n hn
    dsimp only [pack4FF]
    rw [← heq]
    refine .binary (.binary (.binary (.var hf0) (.binary .literal (.var hf1) rfl) rfl)
      (.binary .literal (.var hf2) rfl) rfl) (.binary .literal (.var hf3) rfl) rfl
  have evAssert : EvalExprN wD depth [] loc2
      (.builtin (.assertEq (Lower.assertion "stageB.word4: recompose"))
        [pack4FF (.var (pfx ++ "_0")) (.var (pfx ++ "_1")) (.var (pfx ++ "_2")) (.var (pfx ++ "_3")),
         .var (pfx ++ "_w")]) hD (.tuple []) hD := by
    refine .builtin (.cons hPack (.cons (.var hfw) .nil)) ?_
    simp [Aiur.Generic.Builtin.apply, evalAssertEq_ok, Value.pointerFree]
  have hmWild : ∀ v, wD.matchPattern [] hD .wildcard v = .ok (some []) := by
    intro v; simp [World.matchPattern, matchPatternWith, pure, Except.pure]
  have hmBindW : wD.matchPattern [] hD (.bind (pfx ++ "_w")) (.field (n : F)) =
      .ok (some [(pfx ++ "_w", .field (n : F))]) := by
    simp [World.matchPattern, matchPatternWith, pure, Except.pure]
  have hmTup4 : wD.matchPattern [] hD
      (.tuple [.bind (pfx ++ "_0"), .bind (pfx ++ "_1"), .bind (pfx ++ "_2"), .bind (pfx ++ "_3")])
      (.tuple [.field (b0.toNat : F), .field (b1.toNat : F),
               .field (b2.toNat : F), .field (b3.toNat : F)]) =
      .ok (some [(pfx ++ "_0", .field (b0.toNat : F)), (pfx ++ "_1", .field (b1.toNat : F)),
                 (pfx ++ "_2", .field (b2.toNat : F)), (pfx ++ "_3", .field (b3.toNat : F))]) := by
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
  have htyHint : wD.typed (Generic.Ty.toCore (.tuple [.field, .field, .field, .field]))
      (.tuple [.field (b0.toNat : F), .field (b1.toNat : F),
               .field (b2.toNat : F), .field (b3.toNat : F)]) = true := by
    rw [hTyped]; exact typed_tuple4_field_sb s _ _ _ _
  have hsubstTup4 : (Generic.Ty.tuple [.field, .field, .field, .field]).subst [] =
      .tuple [.field, .field, .field, .field] := by
    rw [Generic.Ty.subst.eq_def]; simp [Generic.Ty.subst.eq_def]
  have evHint : EvalExprN wD depth [] loc1
      (.hint (.tuple [.field, .field, .field, .field]) (.var (pfx ++ "_w")) "bytes_le") hD
      (.tuple [.field (b0.toNat : F), .field (b1.toNat : F),
               .field (b2.toNat : F), .field (b3.toNat : F)]) hD := by
    have h1 : EvalExprN wD depth [] loc1
        (.hint (.tuple [.field, .field, .field, .field]) (.var (pfx ++ "_w")) "bytes_le") hD
        (Constant.toValue (.tuple [.field (b0.toNat : F), .field (b1.toNat : F),
          .field (b2.toNat : F), .field (b3.toNat : F)])) hD :=
      .hint (.var (by simp [loc1] : loc1.find? (·.1 == pfx ++ "_w") = some (pfx ++ "_w", .field (n : F))))
        (by rw [hsubstTup4]; exact htyHint)
    simpa [Constant.toValue, Value.mapAddress] using h1
  have evU0 : EvalExprN wD depth [] loc2 (.call "UInt8::from_field" (some []) [.var (pfx ++ "_0")])
      hD (.field (b0.toNat : F)) hD :=
    .call hDepth (.cons (.var hf0) .nil) (hu8.eval_depth0 b0 hD)
  have evU1 : EvalExprN wD depth [] loc2 (.call "UInt8::from_field" (some []) [.var (pfx ++ "_1")])
      hD (.field (b1.toNat : F)) hD :=
    .call hDepth (.cons (.var hf1) .nil) (hu8.eval_depth0 b1 hD)
  have evU2 : EvalExprN wD depth [] loc2 (.call "UInt8::from_field" (some []) [.var (pfx ++ "_2")])
      hD (.field (b2.toNat : F)) hD :=
    .call hDepth (.cons (.var hf2) .nil) (hu8.eval_depth0 b2 hD)
  have evU3 : EvalExprN wD depth [] loc2 (.call "UInt8::from_field" (some []) [.var (pfx ++ "_3")])
      hD (.field (b3.toNat : F)) hD :=
    .call hDepth (.cons (.var hf3) .nil) (hu8.eval_depth0 b3 hD)
  refine ⟨vOutD, hD', extD, hOutDL, hsh', ?_⟩
  unfold vPrependWord4F
  exact .letValue evW hmBindW <|
    .letValue evHint hmTup4 <|
    .letValue evU0 (hmWild _) <|
    .letValue evU1 (hmWild _) <|
    .letValue evU2 (hmWild _) <|
    .letValue evU3 (hmWild _) <|
    .letValue evAssert (hmWild _) (by simpa [loc2, loc1] using evCons)

/-- Helper: inverting `EvalExprN` of `pack4FF` on 4 checked `UInt8` bindings recovers the packed
`< 2^32` natural number `n`. -/
private theorem evalExprN_pack4FF_inv {wD : World F} {depth : Nat} {loc : Environment F Nat}
    {s0 s1 s2 s3 : String} {b0 b1 b2 b3 : Nat} {h h' : Heap F} {r : SourceValue F}
    (hf0 : loc.find? (·.1 == s0) = some (s0, .field (b0 : F)))
    (hf1 : loc.find? (·.1 == s1) = some (s1, .field (b1 : F)))
    (hf2 : loc.find? (·.1 == s2) = some (s2, .field (b2 : F)))
    (hf3 : loc.find? (·.1 == s3) = some (s3, .field (b3 : F)))
    (ev : EvalExprN wD depth [] loc (pack4FF (.var s0) (.var s1) (.var s2) (.var s3)) h r h') :
    h' = h ∧ r = .field (((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 : Nat) : F)) := by
  dsimp only [pack4FF] at ev
  obtain ⟨v012, v3, _, ev012, ev3, hop3⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨v01, v2, _, ev01, ev2, hop2⟩ := Backward.evalExprN_binary_inv ev012
  obtain ⟨v0, v1, _, ev0, ev1, hop1⟩ := Backward.evalExprN_binary_inv ev01
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf0 ev0
  obtain ⟨vc1, vb1, _, ec1, eb1, hm1⟩ := Backward.evalExprN_binary_inv ev1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf1 eb1
  simp only [evalBinOp, Except.ok.injEq] at hm1; subst hm1
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨vc2, vb2, _, ec2, eb2, hm2⟩ := Backward.evalExprN_binary_inv ev2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf2 eb2
  simp only [evalBinOp, Except.ok.injEq] at hm2; subst hm2
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  obtain ⟨vc3, vb3, _, ec3, eb3, hm3⟩ := Backward.evalExprN_binary_inv ev3
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec3
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf3 eb3
  simp only [evalBinOp, Except.ok.injEq] at hm3; subst hm3
  simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
  refine ⟨rfl, ?_⟩
  congr 1; push_cast; rfl

private theorem evalExprN_hint_inv_sb {w : World F} {d : Nat} {types : Types}
    {loc : Environment F Nat} {t : Generic.Ty} {e : Generic.Expr F} {ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d types loc (.hint t e ch) h r h') :
    ∃ (vIn : SourceValue F) (cw : Constant F), EvalExprN w d types loc e h vIn h' ∧
      w.typed (t.subst types).toCore cw = true ∧ r = cw.toValue := by
  cases ev with | hint evK hty => exact ⟨_, _, evK, hty, rfl⟩

/-- **Backward inversion of `vPrependWord4F`** (using `U8FromFieldSpec.backward`, works for ANY
`tailExpr` without traversing `tailExpr`!): recovers `n < 2^32`, `wVal = .field (n : F)`, the
4 checked bytes `encodeU32LE n`, and the exact `consDVarsF` continuation! -/
theorem evalExprN_vPrependWord4F_bwd {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {pfx : String} {locD : Environment F Nat} {wExpr tailExpr : Aiur.Generic.Expr F}
    {hD hD' : Heap F} {vOutD : SourceValue F}
    (hu8 : U8FromFieldSpec wD)
    (ev : EvalExprN wD depth [] locD (vPrependWord4F d pfx wExpr tailExpr) hD vOutD hD') :
    ∃ (n : Nat) (hW hTail : Heap F) (vTailD : SourceValue F),
      n < 4294967296 ∧
      EvalExprN wD depth [] locD wExpr hD (.field (n : F)) hW ∧
      let loc2 :=
        (pfx ++ "_0", .field ((UInt8.ofNat (n % 256)).toNat : F)) ::
        (pfx ++ "_1", .field ((UInt8.ofNat ((n / 256) % 256)).toNat : F)) ::
        (pfx ++ "_2", .field ((UInt8.ofNat ((n / 65536) % 256)).toNat : F)) ::
        (pfx ++ "_3", .field ((UInt8.ofNat ((n / 16777216) % 256)).toNat : F)) ::
        (pfx ++ "_w", .field (n : F)) :: locD
      EvalExprN wD depth [] loc2 tailExpr hW vTailD hTail ∧
      Heap.Extends hTail hD' ∧
      (∀ {tailBs : List UInt8},
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hTail tailBs vTailD →
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD'
          (CodecPrimSpec.encodeU32LE n ++ tailBs) vOutD) ∧
      (∀ {P : Program} {cert : ShapeCert} {dByte idxNil idxCons : Nat}
         {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
         (_L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
         {vTailFir : Val},
         qualified d.enumName = dataQName dByte →
         d.consCtor = Lower.ctorNameOf idxCons cCons.key →
         TypedBackward.TVR P cert (scanFeatures P) hTail (.data dByte) vTailFir vTailD →
         TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte)
           (firPrependBytes cCons (CodecPrimSpec.encodeU32LE n) vTailFir) vOutD) := by
  unfold vPrependWord4F at ev
  obtain ⟨vw, hW, evW, ev1⟩ := Backward.evalExprN_let_bind_inv ev
  -- Invert tuple-4 hint let
  cases ev1 with
  | letValue evHint hmTup ev2 =>
    obtain ⟨_, cw, evVarW, _, rfl⟩ := evalExprN_hint_inv_sb evHint
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evVarW (by simp; rfl)
    cases cw with
      | field _ | construct _ _ _ =>
        simp [Constant.toValue, Value.mapAddress, World.matchPattern, matchPatternWith] at hmTup
      | ptr _ a => exact Empty.elim a
      | tuple cws =>
        rcases cws with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩
        all_goals try (simp [Constant.toValue, Value.mapAddress, World.matchPattern, matchPatternWith, matchListWith] at hmTup)
        subst hmTup
        set loc2 : Environment F Nat :=
          (pfx ++ "_0", Constant.toValue c0) :: (pfx ++ "_1", Constant.toValue c1) ::
          (pfx ++ "_2", Constant.toValue c2) :: (pfx ++ "_3", Constant.toValue c3) :: (pfx ++ "_w", vw) :: locD
        have h01 : (pfx ++ "_0" == pfx ++ "_1") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_1" (by decide))
        have h02 : (pfx ++ "_0" == pfx ++ "_2") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_2" (by decide))
        have h03 : (pfx ++ "_0" == pfx ++ "_3") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_3" (by decide))
        have h0w : (pfx ++ "_0" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_0" "_w" (by decide))
        have h12 : (pfx ++ "_1" == pfx ++ "_2") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_1" "_2" (by decide))
        have h13 : (pfx ++ "_1" == pfx ++ "_3") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_1" "_3" (by decide))
        have h1w : (pfx ++ "_1" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_1" "_w" (by decide))
        have h23 : (pfx ++ "_2" == pfx ++ "_3") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_2" "_3" (by decide))
        have h2w : (pfx ++ "_2" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_2" "_w" (by decide))
        have h3w : (pfx ++ "_3" == pfx ++ "_w") = false := beq_eq_false_iff_ne.mpr (pfx_suffix_ne_sb pfx "_3" "_w" (by decide))
        have hf0 : loc2.find? (·.1 == pfx ++ "_0") = some (pfx ++ "_0", Constant.toValue c0) := by simp [loc2]
        have hf1 : loc2.find? (·.1 == pfx ++ "_1") = some (pfx ++ "_1", Constant.toValue c1) := by simp [loc2, h01]
        have hf2 : loc2.find? (·.1 == pfx ++ "_2") = some (pfx ++ "_2", Constant.toValue c2) := by simp [loc2, h02, h12]
        have hf3 : loc2.find? (·.1 == pfx ++ "_3") = some (pfx ++ "_3", Constant.toValue c3) := by simp [loc2, h03, h13, h23]
        have hfw : loc2.find? (·.1 == pfx ++ "_w") = some (pfx ++ "_w", vw) := by simp [loc2, h0w, h1w, h2w, h3w]
        change EvalExprN wD depth [] loc2 _ hW vOutD hD' at ev2
        obtain ⟨_, _, evU0, ev3⟩ := evalExprN_let_wild_inv_sb ev2
        obtain ⟨_, _, _, _, evB0, cal0⟩ := KernelPrimSpec.evalExprN_call1_inv evU0
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf0 evB0
        obtain ⟨rfl, rfl, x0, hx0, hc0Eq⟩ := hu8.backward cal0.toEvalFn
        obtain ⟨_, _, evU1, ev4⟩ := evalExprN_let_wild_inv_sb ev3
        obtain ⟨_, _, _, _, evB1, cal1⟩ := KernelPrimSpec.evalExprN_call1_inv evU1
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf1 evB1
        obtain ⟨rfl, rfl, x1, hx1, hc1Eq⟩ := hu8.backward cal1.toEvalFn
        obtain ⟨_, _, evU2, ev5⟩ := evalExprN_let_wild_inv_sb ev4
        obtain ⟨_, _, _, _, evB2, cal2⟩ := KernelPrimSpec.evalExprN_call1_inv evU2
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf2 evB2
        obtain ⟨rfl, rfl, x2, hx2, hc2Eq⟩ := hu8.backward cal2.toEvalFn
        obtain ⟨_, _, evU3, ev6⟩ := evalExprN_let_wild_inv_sb ev5
        obtain ⟨_, _, _, _, evB3, cal3⟩ := KernelPrimSpec.evalExprN_call1_inv evU3
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf3 evB3
        obtain ⟨rfl, rfl, x3, hx3, hc3Eq⟩ := hu8.backward cal3.toEvalFn
        obtain ⟨_, _, evAs, evCons⟩ := evalExprN_let_wild_inv_sb ev6
        cases evAs with
        | builtin ha hbi =>
          cases ha with | cons eP t1 =>
          cases t1 with | cons eW2 t2 =>
          cases t2
          rw [hc0Eq] at hf0; rw [hc1Eq] at hf1; rw [hc2Eq] at hf2; rw [hc3Eq] at hf3
          obtain ⟨rfl, rfl⟩ := evalExprN_pack4FF_inv hf0 hf1 hf2 hf3 eP
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfw eW2
          simp only [Aiur.Generic.Builtin.apply, evalAssertEq_ok] at hbi
          obtain ⟨_, hEqW, _⟩ := hbi
          set n := x0 + 256 * x1 + 65536 * x2 + 16777216 * x3
          have hnLt : n < 4294967296 := by omega
          have hvwEq : vw = .field (n : F) := hEqW.symm
          have hx0E : (UInt8.ofNat (n % 256)).toNat = x0 := by
            rw [UInt8.toNat_ofNat']; omega
          have hx1E : (UInt8.ofNat ((n / 256) % 256)).toNat = x1 := by
            rw [UInt8.toNat_ofNat']; omega
          have hx2E : (UInt8.ofNat ((n / 65536) % 256)).toNat = x2 := by
            rw [UInt8.toNat_ofNat']; omega
          have hx3E : (UInt8.ofNat ((n / 16777216) % 256)).toNat = x3 := by
            rw [UInt8.toNat_ofNat']; omega
          have hloc2Eq : loc2 =
              (pfx ++ "_0", .field ((UInt8.ofNat (n % 256)).toNat : F)) ::
              (pfx ++ "_1", .field ((UInt8.ofNat ((n / 256) % 256)).toNat : F)) ::
              (pfx ++ "_2", .field ((UInt8.ofNat ((n / 65536) % 256)).toNat : F)) ::
              (pfx ++ "_3", .field ((UInt8.ofNat ((n / 16777216) % 256)).toNat : F)) ::
              (pfx ++ "_w", .field (n : F)) :: locD := by
            simp only [loc2, hc0Eq, hc1Eq, hc2Eq, hc3Eq, hvwEq, hx0E, hx1E, hx2E, hx3E]
          rw [hloc2Eq] at evCons hf0 hf1 hf2 hf3
          rw [← hx0E] at hf0; rw [← hx1E] at hf1; rw [← hx2E] at hf2; rw [← hx3E] at hf3
          have hBinds : List.Forall₂
              (fun nm b =>
                ((pfx ++ "_0", .field ((UInt8.ofNat (n % 256)).toNat : F)) ::
                 (pfx ++ "_1", .field ((UInt8.ofNat ((n / 256) % 256)).toNat : F)) ::
                 (pfx ++ "_2", .field ((UInt8.ofNat ((n / 65536) % 256)).toNat : F)) ::
                 (pfx ++ "_3", .field ((UInt8.ofNat ((n / 16777216) % 256)).toNat : F)) ::
                 (pfx ++ "_w", .field (n : F)) :: locD).find? (·.1 == nm) =
                  some (nm, .field (b.toNat : F)))
              [pfx ++ "_0", pfx ++ "_1", pfx ++ "_2", pfx ++ "_3"]
              (CodecPrimSpec.encodeU32LE n) :=
            .cons hf0 (.cons hf1 (.cons hf2 (.cons hf3 .nil)))
          obtain ⟨hTail, vTailD, evTail, extTail, hDL, hTVR⟩ :=
            evalExprN_consDVarsF_bwd hBinds evCons
          exact ⟨n, _, hTail, vTailD, hnLt, hvwEq ▸ evW, evTail, extTail, hDL, hTVR⟩

private theorem evalExprN_index_arr_sb {wD : World F} {depth : Nat} {loc : Environment F Nat}
    {arrNm : String} {xs : List (SourceValue F)} {h : Heap F} {i : Nat} {v : SourceValue F}
    (hf : loc.find? (·.1 == arrNm) = some (arrNm, .tuple xs))
    (hg : xs[i]? = some v) :
    EvalExprN wD depth [] loc (.index (.var arrNm) i) h v h :=
  .index (.var hf) (by simp [projectValue, hg, pure, Except.pure])

private theorem strHasPrefix_append (pfx s : String) :
    strHasPrefix pfx (pfx ++ s) = true := by
  simp [strHasPrefix, String.toList_append]

private theorem strHasPrefix_sb_w_of_not_sb (k : Nat) {x : String}
    (hx : (!strHasPrefix "_sb_" x) = true) : (!strHasPrefix s!"_sb_w{k}" x) = true := by
  cases hs : strHasPrefix s!"_sb_w{k}" x with
  | false => rfl
  | true =>
    exfalso
    simp only [strHasPrefix, beq_iff_eq] at hs
    have hwk : s!"_sb_w{k}".toList = ['_', 's', 'b', '_', 'w'] ++ (toString k).toList := by
      simp [toString, String.toList_append]
    have h4 : x.toList.take 4 = ['_', 's', 'b', '_'] := by
      have hlt : 4 ≤ s!"_sb_w{k}".toList.length := by rw [hwk]; simp
      have h := congrArg (List.take 4) hs
      rw [List.take_take, Nat.min_eq_left hlt, hwk] at h
      simpa using h
    have hsb : strHasPrefix "_sb_" x = true := by
      simp [strHasPrefix, h4]
    rw [hsb] at hx; cases hx

private theorem strHasPrefix_sb_arr_w (k : Nat) :
    (!strHasPrefix s!"_sb_w{k}" "_sb_arr") = true := by
  cases hs : strHasPrefix s!"_sb_w{k}" "_sb_arr" with
  | false => rfl
  | true =>
    exfalso
    simp only [strHasPrefix, beq_iff_eq] at hs
    have hwk : s!"_sb_w{k}".toList = ['_', 's', 'b', '_', 'w'] ++ (toString k).toList := by
      simp [toString, String.toList_append]
    have h5 : ("_sb_arr").toList.take 5 = ['_', 's', 'b', '_', 'w'] := by
      have hlt : 5 ≤ s!"_sb_w{k}".toList.length := by rw [hwk]; simp
      have h := congrArg (List.take 5) hs
      rw [List.take_take, Nat.min_eq_left hlt, hwk] at h
      simp at h
    simp at h5

omit [Field F] [DecidableEq F] in
private theorem find?_behind_word4_sb {pfx nm : String}
    {v0 v1 v2 v3 vw : SourceValue F} {loc : Environment F Nat}
    (hne : (!strHasPrefix pfx nm) = true) :
    ((pfx ++ "_0", v0) :: (pfx ++ "_1", v1) :: (pfx ++ "_2", v2) ::
     (pfx ++ "_3", v3) :: (pfx ++ "_w", vw) :: loc).find? (·.1 == nm) =
    loc.find? (·.1 == nm) := by
  have hneq : ∀ s, (pfx ++ s == nm) = false := by
    intro s
    rw [beq_eq_false_iff_ne]; intro heq; subst heq
    rw [strHasPrefix_append] at hne; cases hne
  simp [hneq "_0", hneq "_1", hneq "_2", hneq "_3", hneq "_w"]

/-- **Forward `vPrependDigest8F` builder preserving `ShadowHeap`** at any `0 < depth`
(never traverses `tailBs`, allocates 32 `DataByteList` cells onto `hOrig`!). -/
theorem evalExprN_vPrependDigest8F_fwd_shadow {s : Generic.Source F} {wD : World F}
    {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {arrExpr tailExpr : Aiur.Generic.Expr F}
    {hOpt hD hD1 : Heap F} {ws : Vector UInt32 8} {tailBs : List UInt8}
    {vTailD sOutPtr : SourceValue F}
    (hDepth : 0 < depth)
    (hTyped : wD.typed = s.world.typed)
    (hu8 : U8FromFieldSpec wD)
    (evArr : EvalExprN wD depth [] locD arrExpr hD (BytesPrimSpec.digestWordsVal ws) hD)
    (hBS : ByteStreamRel hOpt ((Blake3.Pure.cvBytes ws).toList ++ tailBs) sOutPtr)
    (evTail : ∀ locExt : Environment F Nat,
      (∀ x, (!strHasPrefix "_sb_" x) = true → locExt.find? (·.1 == x) = locD.find? (·.1 == x)) →
      EvalExprN wD depth [] locExt tailExpr hD vTailD hD1)
    (hTailD : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD1 tailBs vTailD)
    (hsh1 : ShadowHeap d hOpt hD1) :
    ∃ vOutD hD',
      Heap.Extends hD1 hD' ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD'
        ((Blake3.Pure.cvBytes ws).toList ++ tailBs) vOutD ∧
      ShadowHeap d hOpt hD' ∧
      EvalExprN wD depth [] locD (vPrependDigest8F d arrExpr tailExpr) hD vOutD hD' := by
  have hcv := CertifiedBindingsCodecBytes.cvBytes_toList_eq_encodeU32LE ws
  rw [hcv] at hBS ⊢
  simp only [List.append_assoc] at hBS ⊢
  obtain ⟨s1, hBS1⟩ := byteStreamRel_tail_of_append hBS
  obtain ⟨s2, hBS2⟩ := byteStreamRel_tail_of_append hBS1
  obtain ⟨s3, hBS3⟩ := byteStreamRel_tail_of_append hBS2
  obtain ⟨s4, hBS4⟩ := byteStreamRel_tail_of_append hBS3
  obtain ⟨s5, hBS5⟩ := byteStreamRel_tail_of_append hBS4
  obtain ⟨s6, hBS6⟩ := byteStreamRel_tail_of_append hBS5
  obtain ⟨s7, hBS7⟩ := byteStreamRel_tail_of_append hBS6
  have hStep : ∀ (i : Nat) (hi : i < 8) (pfx : String) (loc : Environment F Nat)
      (tailE : Aiur.Generic.Expr F) (tBs : List UInt8) (sP : SourceValue F)
      (hT : Heap F) (vT : SourceValue F),
      loc.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) →
      ByteStreamRel hOpt (CodecPrimSpec.encodeU32LE ws[i].toNat ++ tBs) sP →
      (∀ v0 v1 v2 v3 vw,
        EvalExprN wD depth []
          ((pfx ++ "_0", v0) :: (pfx ++ "_1", v1) :: (pfx ++ "_2", v2) ::
           (pfx ++ "_3", v3) :: (pfx ++ "_w", vw) :: loc) tailE hD vT hT) →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hT tBs vT →
      ShadowHeap d hOpt hT →
      ∃ vO hO,
        Heap.Extends hT hO ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hO
          (CodecPrimSpec.encodeU32LE ws[i].toNat ++ tBs) vO ∧
        ShadowHeap d hOpt hO ∧
        EvalExprN wD depth [] loc
          (vPrependWord4F d pfx (.index (.var "_sb_arr") i) tailE) hD vO hO := by
    intro i hi pfx loc tailE tBs sP hT vT hfArr hBSP evT hDLT hshT
    have hgetI : (ws.toList.map (fun w : UInt32 => Value.field (Address := Nat) (w.toNat : F)))[i]? =
        some (.field (ws[i].toNat : F)) := by
      simp [hi]
    have evIdx : EvalExprN wD depth [] loc (.index (.var "_sb_arr") i) hD (.field (ws[i].toNat : F)) hD :=
      evalExprN_index_arr_sb (by simpa [BytesPrimSpec.digestWordsVal] using hfArr) hgetI
    exact evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
      (UInt32.toNat_lt _) evIdx hBSP (evT _ _ _ _ _) hDLT hshT
  have hNotSb := strHasPrefix_sb_w_of_not_sb
  have hArrNotW := strHasPrefix_sb_arr_w
  -- Chain backwards from word 7 down to word 0
  have hPresAll : ∀ (loc : Environment F Nat)
      (hL : ∀ x, (!strHasPrefix "_sb_" x) = true → loc.find? (·.1 == x) = locD.find? (·.1 == x))
      (k : Nat) (v0 v1 v2 v3 vw : SourceValue F),
      ∀ x, (!strHasPrefix "_sb_" x) = true →
        ((s!"_sb_w{k}" ++ "_0", v0) :: (s!"_sb_w{k}" ++ "_1", v1) ::
         (s!"_sb_w{k}" ++ "_2", v2) :: (s!"_sb_w{k}" ++ "_3", v3) ::
         (s!"_sb_w{k}" ++ "_w", vw) :: loc).find? (·.1 == x) = locD.find? (·.1 == x) := by
    intro loc hL k v0 v1 v2 v3 vw x hx
    rw [find?_behind_word4_sb (hNotSb k hx), hL x hx]
  -- Build step by step: each inner step produces a uniform `(vO, hO)` independent of outer bindings!
  -- Because `tailExpr` produces the SAME `(vTailD, hD1)` for any `_sb_*`-preserving `locExt`,
  -- each `evalExprN_vPrependWord4F_fwd_shadow` produces the EXACT SAME `vO, hO` (using `evalExprN_consDVarsF_shadow` determinism? No, just thread one fixed `loc0..loc8`!).
  set loc0 : Environment F Nat := ("_sb_arr", BytesPrimSpec.digestWordsVal ws) :: locD
  let pushW (i : Nat) (w : UInt32) (l : Environment F Nat) : Environment F Nat :=
    (s!"_sb_w{i}" ++ "_0", .field ((UInt8.ofNat (w.toNat % 256)).toNat : F)) ::
    (s!"_sb_w{i}" ++ "_1", .field ((UInt8.ofNat ((w.toNat / 256) % 256)).toNat : F)) ::
    (s!"_sb_w{i}" ++ "_2", .field ((UInt8.ofNat ((w.toNat / 65536) % 256)).toNat : F)) ::
    (s!"_sb_w{i}" ++ "_3", .field ((UInt8.ofNat ((w.toNat / 16777216) % 256)).toNat : F)) ::
    (s!"_sb_w{i}" ++ "_w", .field (w.toNat : F)) :: l
  set loc1 := pushW 0 ws[0] loc0
  set loc2 := pushW 1 ws[1] loc1
  set loc3 := pushW 2 ws[2] loc2
  set loc4 := pushW 3 ws[3] loc3
  set loc5 := pushW 4 ws[4] loc4
  set loc6 := pushW 5 ws[5] loc5
  set loc7 := pushW 6 ws[6] loc6
  set loc8 := pushW 7 ws[7] loc7
  have hArr0 : loc0.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by simp [loc0]
  have hArr1 : loc1.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by
    simp only [loc1, pushW]; rw [find?_behind_word4_sb (hArrNotW 0)]; exact hArr0
  have hArr2 : loc2.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by
    simp only [loc2, pushW]; rw [find?_behind_word4_sb (hArrNotW 1)]; exact hArr1
  have hArr3 : loc3.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by
    simp only [loc3, pushW]; rw [find?_behind_word4_sb (hArrNotW 2)]; exact hArr2
  have hArr4 : loc4.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by
    simp only [loc4, pushW]; rw [find?_behind_word4_sb (hArrNotW 3)]; exact hArr3
  have hArr5 : loc5.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by
    simp only [loc5, pushW]; rw [find?_behind_word4_sb (hArrNotW 4)]; exact hArr4
  have hArr6 : loc6.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by
    simp only [loc6, pushW]; rw [find?_behind_word4_sb (hArrNotW 5)]; exact hArr5
  have hArr7 : loc7.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) := by
    simp only [loc7, pushW]; rw [find?_behind_word4_sb (hArrNotW 6)]; exact hArr6
  have hPres0 : ∀ x, (!strHasPrefix "_sb_" x) = true → loc0.find? (·.1 == x) = locD.find? (·.1 == x) := by
    intro x hx
    have hne : ("_sb_arr" == x) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hx
    simp [loc0, hne]
  have hPres8 : ∀ x, (!strHasPrefix "_sb_" x) = true → loc8.find? (·.1 == x) = locD.find? (·.1 == x) :=
    hPresAll _ (hPresAll _ (hPresAll _ (hPresAll _ (hPresAll _ (hPresAll _ (hPresAll _ (hPresAll _ hPres0 0 _ _ _ _ _) 1 _ _ _ _ _) 2 _ _ _ _ _) 3 _ _ _ _ _) 4 _ _ _ _ _) 5 _ _ _ _ _) 6 _ _ _ _ _) 7 _ _ _ _ _
  have evT8 := evTail loc8 hPres8
  have hIdx : ∀ (i : Nat) (hi : i < 8) (loc : Environment F Nat),
      loc.find? (·.1 == "_sb_arr") = some ("_sb_arr", BytesPrimSpec.digestWordsVal ws) →
      EvalExprN wD depth [] loc (.index (.var "_sb_arr") i) hD (.field (ws[i].toNat : F)) hD := by
    intro i hi loc hf
    exact evalExprN_index_arr_sb (by simpa [BytesPrimSpec.digestWordsVal] using hf) (by simp [hi])
  obtain ⟨v7, h7, e7, dl7, sh7, ev7⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 7 (by omega) loc7 hArr7) hBS7 evT8 hTailD hsh1
  obtain ⟨v6, h6, e6, dl6, sh6, ev6⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 6 (by omega) loc6 hArr6) hBS6 ev7 dl7 sh7
  obtain ⟨v5, h5, e5, dl5, sh5, ev5⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 5 (by omega) loc5 hArr5) hBS5 ev6 dl6 sh6
  obtain ⟨v4, h4, e4, dl4, sh4, ev4⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 4 (by omega) loc4 hArr4) hBS4 ev5 dl5 sh5
  obtain ⟨v3, h3, e3, dl3, sh3, ev3⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 3 (by omega) loc3 hArr3) hBS3 ev4 dl4 sh4
  obtain ⟨v2, h2, e2, dl2, sh2, ev2⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 2 (by omega) loc2 hArr2) hBS2 ev3 dl3 sh3
  obtain ⟨v1, h1, e1, dl1, sh1, ev1⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 1 (by omega) loc1 hArr1) hBS1 ev2 dl2 sh2
  obtain ⟨v0, h0, e0, dl0, sh0, ev0⟩ := evalExprN_vPrependWord4F_fwd_shadow hDepth hTyped hu8
    (UInt32.toNat_lt _) (hIdx 0 (by omega) loc0 hArr0) hBS ev1 dl1 sh1
  have hmArr : wD.matchPattern [] hD (.bind "_sb_arr") (BytesPrimSpec.digestWordsVal ws) =
      .ok (some [("_sb_arr", BytesPrimSpec.digestWordsVal ws)]) := by
    simp [World.matchPattern, matchPatternWith, pure, Except.pure]
  exact ⟨v0, h0,
    e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans (e1.trans e0)))))),
    dl0, sh0, .letValue evArr hmArr ev0⟩

/-- **Backward inversion of `vPrependDigest8F`**: recovers `ws : Vector UInt32 8` (`arrVal =
digestWordsVal ws`), `tailExpr` evaluation on an `_sb_*`-extended env, AND BOTH `DataByteListRel`
and `TVR` prepending `(Blake3.Pure.cvBytes ws).toList` onto the untouched tail! -/
theorem evalExprN_vPrependDigest8F_bwd {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {arrExpr tailExpr : Aiur.Generic.Expr F}
    {hD hD' : Heap F} {vOutD : SourceValue F}
    (hu8 : U8FromFieldSpec wD)
    (hArrLen : ∀ v h', EvalExprN wD depth [] locD arrExpr hD v h' →
      ∃ xs, v = .tuple xs ∧ xs.length = 8)
    (ev : EvalExprN wD depth [] locD (vPrependDigest8F d arrExpr tailExpr) hD vOutD hD') :
    ∃ (ws : Vector UInt32 8) (hArr hTail : Heap F) (vTailD : SourceValue F)
      (locTail : Environment F Nat),
      EvalExprN wD depth [] locD arrExpr hD (BytesPrimSpec.digestWordsVal ws) hArr ∧
      (∀ x, (!strHasPrefix "_sb_" x) = true → locTail.find? (·.1 == x) = locD.find? (·.1 == x)) ∧
      EvalExprN wD depth [] locTail tailExpr hArr vTailD hTail ∧
      Heap.Extends hTail hD' ∧
      (∀ {tailBs : List UInt8},
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hTail tailBs vTailD →
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD'
          ((Blake3.Pure.cvBytes ws).toList ++ tailBs) vOutD) ∧
      (∀ {P : Program} {cert : ShapeCert} {dByte idxNil idxCons : Nat}
         {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
         (_L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
         {vTailFir : Val},
         qualified d.enumName = dataQName dByte →
         d.consCtor = Lower.ctorNameOf idxCons cCons.key →
         TypedBackward.TVR P cert (scanFeatures P) hTail (.data dByte) vTailFir vTailD →
         TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte)
           (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList vTailFir) vOutD) := by
  unfold vPrependDigest8F at ev
  obtain ⟨vArr, hArr, evArr, ev0⟩ := Backward.evalExprN_let_bind_inv ev
  obtain ⟨xs0, rfl, hLen8⟩ := hArrLen vArr hArr evArr
  have hIdxInv : ∀ {loc : Environment F Nat} {i n : Nat} {h1 h2 : Heap F},
      loc.find? (·.1 == "_sb_arr") = some ("_sb_arr", .tuple xs0) →
      EvalExprN wD depth [] loc (.index (.var "_sb_arr") i) h1 (.field (n : F)) h2 →
      h2 = h1 ∧ xs0[i]? = some (.field (n : F)) := by
    intro loc i n h1 h2 hf evI
    cases evI with
    | index evV hidx =>
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf evV
      simp only [projectValue] at hidx
      cases hg : xs0[i]? with
      | none => rw [hg] at hidx; cases hidx
      | some vi =>
        simp only [hg, pure, Except.pure, Except.ok.injEq] at hidx
        exact ⟨rfl, congrArg some hidx⟩
  have hNotSb := strHasPrefix_sb_w_of_not_sb
  obtain ⟨n0, _, hT0, vT0, hn0, evI0, ev1, ext0, dl0, tvr0⟩ := evalExprN_vPrependWord4F_bwd hu8 ev0
  obtain ⟨rfl, hxs0⟩ := hIdxInv (by simp) evI0
  obtain ⟨n1, _, hT1, vT1, hn1, evI1, ev2, ext1, dl1, tvr1⟩ := evalExprN_vPrependWord4F_bwd hu8 ev1
  obtain ⟨rfl, hxs1⟩ := hIdxInv (by rw [find?_behind_word4_sb (pfx := "_sb_w0") (by decide)]; simp) evI1
  obtain ⟨n2, _, hT2, vT2, hn2, evI2, ev3, ext2, dl2, tvr2⟩ := evalExprN_vPrependWord4F_bwd hu8 ev2
  obtain ⟨rfl, hxs2⟩ := hIdxInv (by
    rw [find?_behind_word4_sb (pfx := "_sb_w1") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w0") (by decide)]; simp) evI2
  obtain ⟨n3, _, hT3, vT3, hn3, evI3, ev4, ext3, dl3, tvr3⟩ := evalExprN_vPrependWord4F_bwd hu8 ev3
  obtain ⟨rfl, hxs3⟩ := hIdxInv (by
    rw [find?_behind_word4_sb (pfx := "_sb_w2") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w1") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w0") (by decide)]; simp) evI3
  obtain ⟨n4, _, hT4, vT4, hn4, evI4, ev5, ext4, dl4, tvr4⟩ := evalExprN_vPrependWord4F_bwd hu8 ev4
  obtain ⟨rfl, hxs4⟩ := hIdxInv (by
    rw [find?_behind_word4_sb (pfx := "_sb_w3") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w2") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w1") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w0") (by decide)]; simp) evI4
  obtain ⟨n5, _, hT5, vT5, hn5, evI5, ev6, ext5, dl5, tvr5⟩ := evalExprN_vPrependWord4F_bwd hu8 ev5
  obtain ⟨rfl, hxs5⟩ := hIdxInv (by
    rw [find?_behind_word4_sb (pfx := "_sb_w4") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w3") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w2") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w1") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w0") (by decide)]; simp) evI5
  obtain ⟨n6, _, hT6, vT6, hn6, evI6, ev7, ext6, dl6, tvr6⟩ := evalExprN_vPrependWord4F_bwd hu8 ev6
  obtain ⟨rfl, hxs6⟩ := hIdxInv (by
    rw [find?_behind_word4_sb (pfx := "_sb_w5") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w4") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w3") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w2") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w1") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w0") (by decide)]; simp) evI6
  obtain ⟨n7, _, hT7, vT7, hn7, evI7, evTail, ext7, dl7, tvr7⟩ := evalExprN_vPrependWord4F_bwd hu8 ev7
  obtain ⟨rfl, hxs7⟩ := hIdxInv (by
    rw [find?_behind_word4_sb (pfx := "_sb_w6") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w5") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w4") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w3") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w2") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w1") (by decide),
        find?_behind_word4_sb (pfx := "_sb_w0") (by decide)]; simp) evI7
  let ws : Vector UInt32 8 :=
    ⟨#[UInt32.ofNat n0, UInt32.ofNat n1, UInt32.ofNat n2, UInt32.ofNat n3,
       UInt32.ofNat n4, UInt32.ofNat n5, UInt32.ofNat n6, UInt32.ofNat n7], rfl⟩
  have hw0 : ws[0].toNat = n0 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn0]
  have hw1 : ws[1].toNat = n1 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn1]
  have hw2 : ws[2].toNat = n2 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn2]
  have hw3 : ws[3].toNat = n3 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn3]
  have hw4 : ws[4].toNat = n4 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn4]
  have hw5 : ws[5].toNat = n5 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn5]
  have hw6 : ws[6].toNat = n6 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn6]
  have hw7 : ws[7].toNat = n7 := by simp [ws, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn7]
  have hxsEq : xs0 = ws.toList.map (fun w : UInt32 => Value.field (w.toNat : F)) := by
    apply List.ext_getElem (by simp [hLen8])
    intro i hi _
    have hgi : xs0[i]? = some xs0[i] := List.getElem?_eq_getElem hi
    have hi8 : i < 8 := by omega
    interval_cases i
    · rw [hxs0, Option.some.injEq] at hgi; simp [← hgi, hw0]
    · rw [hxs1, Option.some.injEq] at hgi; simp [← hgi, hw1]
    · rw [hxs2, Option.some.injEq] at hgi; simp [← hgi, hw2]
    · rw [hxs3, Option.some.injEq] at hgi; simp [← hgi, hw3]
    · rw [hxs4, Option.some.injEq] at hgi; simp [← hgi, hw4]
    · rw [hxs5, Option.some.injEq] at hgi; simp [← hgi, hw5]
    · rw [hxs6, Option.some.injEq] at hgi; simp [← hgi, hw6]
    · rw [hxs7, Option.some.injEq] at hgi; simp [← hgi, hw7]
  have hcv := CertifiedBindingsCodecBytes.cvBytes_toList_eq_encodeU32LE ws
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] at hcv
  refine ⟨ws, _, hT7, vT7, _, ?_, ?_, evTail,
    ext7.trans (ext6.trans (ext5.trans (ext4.trans (ext3.trans (ext2.trans (ext1.trans ext0)))))),
    ?_, ?_⟩
  · simpa only [BytesPrimSpec.digestWordsVal, ← hxsEq] using evArr
  · intro x hx
    rw [find?_behind_word4_sb (pfx := "_sb_w7") (hNotSb 7 hx),
        find?_behind_word4_sb (pfx := "_sb_w6") (hNotSb 6 hx),
        find?_behind_word4_sb (pfx := "_sb_w5") (hNotSb 5 hx),
        find?_behind_word4_sb (pfx := "_sb_w4") (hNotSb 4 hx),
        find?_behind_word4_sb (pfx := "_sb_w3") (hNotSb 3 hx),
        find?_behind_word4_sb (pfx := "_sb_w2") (hNotSb 2 hx),
        find?_behind_word4_sb (pfx := "_sb_w1") (hNotSb 1 hx),
        find?_behind_word4_sb (pfx := "_sb_w0") (hNotSb 0 hx)]
    have hne : ("_sb_arr" == x) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hx
    simp [hne]
  · intro tailBs hTailDL
    rw [hcv]
    simp only [List.append_assoc]
    exact dl0 (dl1 (dl2 (dl3 (dl4 (dl5 (dl6 (dl7 hTailDL)))))))
  · intro P cert dByte idxNil idxCons cNil cCons eNil eCons L vTailFir hqD hcD hTailTVR
    rw [hcv]
    simp only [firPrependBytes_append]
    exact tvr0 L hqD hcD (tvr1 L hqD hcD (tvr2 L hqD hcD (tvr3 L hqD hcD
      (tvr4 L hqD hcD (tvr5 L hqD hcD (tvr6 L hqD hcD (tvr7 L hqD hcD hTailTVR)))))))

end Combinators

/-! ## Section 2: Lockstep `DataByteList` `IxCodec` Mirrors & Bidirectional Bisimulation -/

section VCodecMirrors

variable {F : Type} [Field F] [DecidableEq F]

/-- Unqualified local name of a proof-only `DataByteList` mirror of an `IxCodec` helper. -/
def vCodecLocalName (d : DataByteListDesc) (sfx : String) : String :=
  "_ixvm_v_codec_" ++ d.enumName ++ "_" ++ sfx

/-- Qualified `Prog::` name of a proof-only `DataByteList` mirror of an `IxCodec` helper. -/
def vCodecQual (d : DataByteListDesc) (sfx : String) : String :=
  qualified (vCodecLocalName d sfx)

/-- Suffix list of all 10 proof-only `DataByteList` `IxCodec` mirrors. -/
def vCodecSuffixes : List String :=
  [ "read_u64_le"
  , "read_tag_u64_add"
  , "read_tag_wide"
  , "read_tag_tail"
  , "read_tag0"
  , "read_tag2"
  , "read_tag4"
  , "read_addr32"
  , "skip_bytes_n"
  , "read_bytes_slice" ]

/-- All 10 unqualified virtual `IxCodec` helper names for `d`. -/
def vCodecLocalNames (d : DataByteListDesc) : List String :=
  vCodecSuffixes.map (vCodecLocalName d)

/-- Elaborated `UInt8::from_field` call wrapper over `Aiur.Generic.Expr F`. -/
def u8FromFF (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::from_field" (some []) [e]

/-- Elaborated `UInt8::to_field` call wrapper over `Aiur.Generic.Expr F`. -/
def u8ToFF (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

def pack2FF (b0 b1 : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .binary .add b0 (.binary .mul (.literal ((256 : Nat) : F)) b1)

def pack3FF (b0 b1 b2 : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .binary .add (pack2FF b0 b1) (.binary .mul (.literal ((65536 : Nat) : F)) b2)

def pack7FF (b0 b1 b2 b3 b4 b5 b6 : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (pack4FF b0 b1 b2 b3)
        (.binary .mul (.literal ((4294967296 : Nat) : F)) b4))
      (.binary .mul (.literal ((1099511627776 : Nat) : F)) b5))
    (.binary .mul (.literal ((281474976710656 : Nat) : F)) b6)

/-- 1. Virtual `DataByteList` mirror of `IxCodec::read_u64_le` (uses `UInt8::from_field` on popped
bytes so every popped byte is range-checked `< 256` on arbitrary `List Nat` tails!). -/
def vCodecReadU64LeBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  .matchValue (.var "n")
    [ (.literal ((2 : Nat) : F),
       popDBytesF d fail ["b0", "b1"] (.var "s") "rest" <|
       .tuple [.literal 1, pack2FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1")),
               .literal 0, .var "rest"])
    , (.literal ((3 : Nat) : F),
       popDBytesF d fail ["b0", "b1", "b2"] (.var "s") "rest" <|
       .tuple [.literal 1,
               pack3FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1")) (u8FromFF (.var "b2")),
               .literal 0, .var "rest"])
    , (.literal ((4 : Nat) : F),
       popDBytesF d fail ["b0", "b1", "b2", "b3"] (.var "s") "rest" <|
       .tuple [.literal 1,
               pack4FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1"))
                 (u8FromFF (.var "b2")) (u8FromFF (.var "b3")),
               .literal 0, .var "rest"])
    , (.literal ((8 : Nat) : F),
       popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "rest" <|
       .tuple [.literal 1,
               pack7FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1")) (u8FromFF (.var "b2"))
                 (u8FromFF (.var "b3")) (u8FromFF (.var "b4")) (u8FromFF (.var "b5"))
                 (u8FromFF (.var "b6")),
               u8FromFF (.var "b7"), .var "rest"])
    , (.wildcard, fail) ]

/-- 2. Virtual `DataByteList` mirror of `IxCodec::read_tag_u64_add`. -/
def vCodecReadTagU64AddBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "rest"
    (elabNatExpr CodecPrimSpec.codecReadTagU64AddCont)

/-- 3. Virtual `DataByteList` mirror of `IxCodec::read_tag_wide`. -/
def vCodecReadTagWideBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  elabNatExpr (CodecPrimSpec.codecReadTagWideBody (vCodecQual d))

/-- 4. Virtual `DataByteList` mirror of `IxCodec::read_tag_tail` (uses `UInt8::from_field` on `lo`). -/
def vCodecReadTagTailBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  .matchValue (.call "UInt8::raw_lt" (some []) [.var "q", .var "h"])
    [ (.literal 1,
       popDOneF d (.var "s") "lo" "rest" fail <|
       .tuple [.literal 1,
               .binary .add
                 (.binary .add
                   (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
                   (.binary .mul (.literal ((256 : Nat) : F)) (.var "q")))
                 (u8FromFF (.var "lo")),
               .literal 0, .var "rest"])
    , (.wildcard,
       .call (vCodecQual d "read_tag_wide") (some [])
         [.binary .sub (.var "q") (.var "h"), .var "h", .var "s"]) ]

/-- 5. Virtual `DataByteList` mirror of `IxCodec::read_tag0`. -/
def vCodecReadTag0BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  popDOneF d (.var "s") "b" "rest" fail <|
  .letValue (.bind "bf") (u8ToFF (.var "b")) <|
  .matchValue (.call "UInt8::raw_lt" (some []) [.var "bf", .literal ((128 : Nat) : F)])
    [ (.literal 1, .tuple [.literal 1, .var "bf", .literal 0, .var "rest"])
    , (.wildcard,
       .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
         (.call (vCodecQual d "read_tag_tail") (some [])
           [.binary .sub (.var "bf") (.literal ((128 : Nat) : F)),
            .literal ((64 : Nat) : F), .var "rest"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "lo", .var "hi", .var "r"])
         , (.wildcard, fail) ]) ]

/-- 6. Virtual `DataByteList` mirror of `IxCodec::read_tag2`. -/
def vCodecReadTag2BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F :=
    .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]
  popDOneF d (.var "s") "b" "rest" fail <|
  .letValue (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
    (.call "UInt8::bit_decomposition" (some []) [.var "b"]) <|
  .letValue (.bind "flag")
    (.binary .add (.var "k6") (.binary .mul (.literal ((2 : Nat) : F)) (.var "k7"))) <|
  .letValue (.bind "low")
    (.binary .add (.binary .add (.binary .add (.binary .add (.var "k0")
      (.binary .mul (.literal ((2 : Nat) : F)) (.var "k1")))
      (.binary .mul (.literal ((4 : Nat) : F)) (.var "k2")))
      (.binary .mul (.literal ((8 : Nat) : F)) (.var "k3")))
      (.binary .mul (.literal ((16 : Nat) : F)) (.var "k4"))) <|
  .matchValue (.var "k5")
    [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
    , (.wildcard,
       .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
         (.call (vCodecQual d "read_tag_tail") (some [])
           [.var "low", .literal ((16 : Nat) : F), .var "rest"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
         , (.wildcard, fail) ]) ]

/-- 7. Virtual `DataByteList` mirror of `IxCodec::read_tag4`. -/
def vCodecReadTag4BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F :=
    .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]
  popDOneF d (.var "s") "b" "rest" fail <|
  .letValue (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
    (.call "UInt8::bit_decomposition" (some []) [.var "b"]) <|
  .letValue (.bind "flag")
    (.binary .add (.binary .add (.binary .add (.var "k4")
      (.binary .mul (.literal ((2 : Nat) : F)) (.var "k5")))
      (.binary .mul (.literal ((4 : Nat) : F)) (.var "k6")))
      (.binary .mul (.literal ((8 : Nat) : F)) (.var "k7"))) <|
  .letValue (.bind "low")
    (.binary .add (.binary .add (.var "k0")
      (.binary .mul (.literal ((2 : Nat) : F)) (.var "k1")))
      (.binary .mul (.literal ((4 : Nat) : F)) (.var "k2"))) <|
  .matchValue (.var "k3")
    [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
    , (.wildcard,
       .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
         (.call (vCodecQual d "read_tag_tail") (some [])
           [.var "low", .literal ((4 : Nat) : F), .var "rest"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
         , (.wildcard, fail) ]) ]

/-- Pop 4 bytes from `cur` (`DataByteList`), check each via `UInt8::from_field`, pack LE word
into `wVar`, bind tail to `restVar`, and continue with `contExpr`. -/
def popDWord4F (d : DataByteListDesc) (cur : Aiur.Generic.Expr F) (wVar restVar : String)
    (failExpr contExpr : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  popDBytesF d failExpr ["_b0", "_b1", "_b2", "_b3"] cur restVar <|
  .letValue (.bind wVar)
    (pack4FF (u8FromFF (.var "_b0")) (u8FromFF (.var "_b1"))
      (u8FromFF (.var "_b2")) (u8FromFF (.var "_b3"))) contExpr

/-- 8. Virtual `DataByteList` mirror of `IxCodec::read_addr32`. -/
def vCodecReadAddr32BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F :=
    .tuple [.literal 0,
            .array [.literal 0, .literal 0, .literal 0, .literal 0,
                    .literal 0, .literal 0, .literal 0, .literal 0],
            .var "s"]
  popDWord4F d (.var "s") "_w0" "_s1" fail <|
  popDWord4F d (.var "_s1") "_w1" "_s2" fail <|
  popDWord4F d (.var "_s2") "_w2" "_s3" fail <|
  popDWord4F d (.var "_s3") "_w3" "_s4" fail <|
  popDWord4F d (.var "_s4") "_w4" "_s5" fail <|
  popDWord4F d (.var "_s5") "_w5" "_s6" fail <|
  popDWord4F d (.var "_s6") "_w6" "_s7" fail <|
  popDWord4F d (.var "_s7") "_w7" "_s8" fail <|
  .tuple [.literal 1,
          .array [.var "_w0", .var "_w1", .var "_w2", .var "_w3",
                  .var "_w4", .var "_w5", .var "_w6", .var "_w7"],
          .var "_s8"]

/-- 9. Virtual `DataByteList` mirror of `IxCodec::skip_bytes_n` (8-byte unrolled, zero `.store`). -/
def vCodecSkipBytesNBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .var "s"]
  let arm (bs : List String) : Aiur.Generic.Expr F :=
    popDBytesF d fail bs (.var "s") "rest" <| .tuple [.literal 1, .var "rest"]
  .matchValue (.var "n")
    [ (.literal ((0 : Nat) : F), .tuple [.literal 1, .var "s"])
    , (.literal ((1 : Nat) : F), arm ["b0"])
    , (.literal ((2 : Nat) : F), arm ["b0", "b1"])
    , (.literal ((3 : Nat) : F), arm ["b0", "b1", "b2"])
    , (.literal ((4 : Nat) : F), arm ["b0", "b1", "b2", "b3"])
    , (.literal ((5 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4"])
    , (.literal ((6 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5"])
    , (.literal ((7 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
    , (.wildcard,
       popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "r8" <|
       .letValue (.tuple [.bind "ok", .bind "rest"])
         (.call (vCodecQual d "skip_bytes_n") (some [])
           [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "rest"])
         , (.wildcard, fail) ]) ]

/-- 10. Virtual `DataByteList` mirror of `IxCodec::read_bytes_slice` (8-byte unrolled). -/
def vCodecReadBytesSliceBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, dataNilF d, .var "s"]
  let arm (bs : List String) : Aiur.Generic.Expr F :=
    popDBytesF d fail bs (.var "s") "rest" <|
    .tuple [.literal 1, consDVarsF d bs (dataNilF d), .var "rest"]
  .matchValue (.var "n")
    [ (.literal ((0 : Nat) : F), .tuple [.literal 1, dataNilF d, .var "s"])
    , (.literal ((1 : Nat) : F), arm ["b0"])
    , (.literal ((2 : Nat) : F), arm ["b0", "b1"])
    , (.literal ((3 : Nat) : F), arm ["b0", "b1", "b2"])
    , (.literal ((4 : Nat) : F), arm ["b0", "b1", "b2", "b3"])
    , (.literal ((5 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4"])
    , (.literal ((6 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5"])
    , (.literal ((7 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
    , (.wildcard,
       popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "r8" <|
       .letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
         (.call (vCodecQual d "read_bytes_slice") (some [])
           [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"]) <|
       .matchValue (.var "ok")
         [ (.literal 1,
            .tuple [.literal 1,
                    consDVarsF d ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "tl"),
                    .var "rest"])
         , (.wildcard, .tuple [.literal 0, .var "tl", .var "s"]) ]) ]

/-- Complete table `(qualifiedName, params, body)` of all 10 proof-only `DataByteList` `IxCodec`
mirrors for `d`. -/
def vCodecFns (d : DataByteListDesc) : List (String × List String × Aiur.Generic.Expr F) :=
  [ (vCodecQual d "read_u64_le",      ["n", "s"],       vCodecReadU64LeBodyF d)
  , (vCodecQual d "read_tag_u64_add", ["h", "s"],       vCodecReadTagU64AddBodyF d)
  , (vCodecQual d "read_tag_wide",    ["c", "h", "s"],  vCodecReadTagWideBodyF d)
  , (vCodecQual d "read_tag_tail",    ["q", "h", "s"],  vCodecReadTagTailBodyF d)
  , (vCodecQual d "read_tag0",        ["s"],            vCodecReadTag0BodyF d)
  , (vCodecQual d "read_tag2",        ["s"],            vCodecReadTag2BodyF d)
  , (vCodecQual d "read_tag4",        ["s"],            vCodecReadTag4BodyF d)
  , (vCodecQual d "read_addr32",      ["s"],            vCodecReadAddr32BodyF d)
  , (vCodecQual d "skip_bytes_n",     ["n", "s"],       vCodecSkipBytesNBodyF d)
  , (vCodecQual d "read_bytes_slice", ["n", "s"],       vCodecReadBytesSliceBodyF d) ]

/-- Exact `prepare` & `WorldHasFn` interface for all 10 `vCodecFns d` in `wOrig`. -/
structure VCodecWorld (w : World F) (d : DataByteListDesc) : Prop where
  prep : ∀ entry ∈ vCodecFns (F := F) d, ∀ args : List (SourceValue F),
    args.length = entry.2.1.length →
    w.prepare entry.1 args = .ok ([], entry.2.1.zip args, entry.2.2)
  hasFn : ∀ entry ∈ vCodecFns (F := F) d,
    WorldHasFn w entry.1 entry.2.1 entry.2.2

/-- Extract `WorldHasFn` for a named `IxCodec::` helper from `CodecPrimWorld`. -/
private theorem codecWorld_fn_of_mem {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w)
    {nm : String} {ps : List String} {body : Expr}
    (hmem : (nm, ps, body) ∈ CodecPrimSpec.expectedCodecPrimFnsNat) :
    WorldHasFn w nm ps (elabNatExpr body) :=
  hW.hasFn (nm, ps, elabNatExpr body) (List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩)

omit [DecidableEq F] in
/-- Helper: extract `prepare` for a `vCodecFns` entry from `VCodecWorld`. -/
private theorem vCodecWorld_prep_of_mem {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) {nm : String} {ps : List String} {body : Aiur.Generic.Expr F}
    (hmem : (nm, ps, body) ∈ vCodecFns (F := F) d) {args : List (SourceValue F)}
    (hlen : args.length = ps.length) :
    w.prepare nm args = .ok ([], ps.zip args, body) :=
  hVC.prep (nm, ps, body) hmem args hlen

private theorem codecWorld_fn_read_u64_le {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_u64_le" ["n", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadU64LeBody .field)) :=
  codecWorld_fn_of_mem hW (.head _)

private theorem codecWorld_fn_read_tag_u64_add {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag_u64_add" ["h", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadTagU64AddBody .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.head _))

private theorem codecWorld_fn_read_tag_wide {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag_wide" ["c", "h", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadTagWideBody (fun nm => "IxCodec::" ++ nm))) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.head _)))

private theorem codecWorld_fn_read_tag_tail {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag_tail" ["q", "h", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadTagTailBody (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.head _))))

private theorem codecWorld_fn_read_tag0 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag0" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadTag0Body (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private theorem codecWorld_fn_read_tag2 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag2" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadTag2Body (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private theorem codecWorld_fn_read_tag4 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag4" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadTag4Body (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

private theorem codecWorld_fn_read_addr32 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_addr32" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadAddr32Body .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

private theorem codecWorld_fn_read_bytes_slice {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_bytes_slice" ["n", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

private theorem codecWorld_fn_skip_bytes_n {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::skip_bytes_n" ["n", "s"]
      (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_u64_le {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "read_u64_le") [a0, a1] =
      .ok ([], [("n", a0), ("s", a1)], vCodecReadU64LeBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.head _) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag_u64_add {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag_u64_add") [a0, a1] =
      .ok ([], [("h", a0), ("s", a1)], vCodecReadTagU64AddBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.head _)) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag_wide {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 a2 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag_wide") [a0, a1, a2] =
      .ok ([], [("c", a0), ("h", a1), ("s", a2)], vCodecReadTagWideBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.head _))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag_tail {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 a2 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag_tail") [a0, a1, a2] =
      .ok ([], [("q", a0), ("h", a1), ("s", a2)], vCodecReadTagTailBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.head _)))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag0 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag0") [a0] =
      .ok ([], [("s", a0)], vCodecReadTag0BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag2 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag2") [a0] =
      .ok ([], [("s", a0)], vCodecReadTag2BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag4 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag4") [a0] =
      .ok ([], [("s", a0)], vCodecReadTag4BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_addr32 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_addr32") [a0] =
      .ok ([], [("s", a0)], vCodecReadAddr32BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_skip_bytes_n {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "skip_bytes_n") [a0, a1] =
      .ok ([], [("n", a0), ("s", a1)], vCodecSkipBytesNBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_bytes_slice {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "read_bytes_slice") [a0, a1] =
      .ok ([], [("n", a0), ("s", a1)], vCodecReadBytesSliceBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_u64_le {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_u64_le") ["n", "s"] (vCodecReadU64LeBodyF d) :=
  hVC.hasFn _ (.head _)

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag_u64_add {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag_u64_add") ["h", "s"] (vCodecReadTagU64AddBodyF d) :=
  hVC.hasFn _ (.tail _ (.head _))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag_wide {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag_wide") ["c", "h", "s"] (vCodecReadTagWideBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.head _)))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag_tail {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag_tail") ["q", "h", "s"] (vCodecReadTagTailBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.head _))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag0 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag0") ["s"] (vCodecReadTag0BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag2 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag2") ["s"] (vCodecReadTag2BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag4 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag4") ["s"] (vCodecReadTag4BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_addr32 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_addr32") ["s"] (vCodecReadAddr32BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_skip_bytes_n {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "skip_bytes_n") ["n", "s"] (vCodecSkipBytesNBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_bytes_slice {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_bytes_slice") ["n", "s"] (vCodecReadBytesSliceBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

private theorem evalExprN_u8ToF_to_fromF_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {nm : String} {b : UInt8}
    {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS)
    (hu8 : U8FromFieldSpec wD)
    (hfS : locS.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
    (hfD : locD.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
    (ev : EvalExprN wS depth [] locS (u8ToFF (.var nm)) hS rS hS') :
    hS' = hS ∧ rS = .field (b.toNat : F) ∧
      EvalExprN wD depth [] locD (u8FromFF (.var nm)) hD (.field (b.toNat : F)) hD := by
  obtain ⟨d0, v, _, hlt, evV, cal⟩ := KernelPrimSpec.evalExprN_call1_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS evV
  obtain ⟨rfl, rfl⟩ := hbase.u8_to_field _ _ _ _ cal.toEvalFn
  exact ⟨rfl, rfl, .call (Nat.zero_lt_of_lt hlt) (.cons (.var hfD) .nil) (hu8.eval_depth0 b hD)⟩

private theorem evalExprN_pack2_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {s0 s1 : String} {b0 b1 : UInt8}
    {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack2FF (u8ToFF (.var s0)) (u8ToFF (.var s1))) hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD (pack2FF (u8FromFF (.var s0)) (u8FromFF (.var s1))) hD rS hD := by
  obtain ⟨v0, v1, _, e0, e1, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, rfl, d0⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS0 hfD0 e0
  obtain ⟨vc, vb, _, ec, eb, hmul⟩ := Backward.evalExprN_binary_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, rfl, d1⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS1 hfD1 eb
  exact ⟨rfl, .binary d0 (.binary .literal d1 hmul) hop⟩

private theorem evalExprN_pack3_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {s0 s1 s2 : String} {b0 b1 b2 : UInt8}
    {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfS2 : locS.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfD2 : locD.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack3FF (u8ToFF (.var s0)) (u8ToFF (.var s1)) (u8ToFF (.var s2))) hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD
        (pack3FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2))) hD rS hD := by
  obtain ⟨v01, v2, _, e01, e2, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, d01⟩ := evalExprN_pack2_fwd hbase hu8 hfS0 hfD0 hfS1 hfD1 e01
  obtain ⟨vc, vb, _, ec, eb, hmul⟩ := Backward.evalExprN_binary_inv e2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, rfl, d2⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS2 hfD2 eb
  exact ⟨rfl, .binary d01 (.binary .literal d2 hmul) hop⟩

private theorem evalExprN_pack4_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {s0 s1 s2 s3 : String}
    {b0 b1 b2 b3 : UInt8} {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfS2 : locS.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfD2 : locD.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfS3 : locS.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (hfD3 : locD.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack4FF (u8ToFF (.var s0)) (u8ToFF (.var s1)) (u8ToFF (.var s2)) (u8ToFF (.var s3)))
      hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD
        (pack4FF (u8FromFF (.var s0)) (u8FromFF (.var s1))
          (u8FromFF (.var s2)) (u8FromFF (.var s3))) hD rS hD := by
  obtain ⟨v012, v3, _, e012, e3, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, d012⟩ := evalExprN_pack3_fwd hbase hu8 hfS0 hfD0 hfS1 hfD1 hfS2 hfD2 e012
  obtain ⟨vc, vb, _, ec, eb, hmul⟩ := Backward.evalExprN_binary_inv e3
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, rfl, d3⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS3 hfD3 eb
  exact ⟨rfl, .binary d012 (.binary .literal d3 hmul) hop⟩

private theorem evalExprN_pack7_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F}
    {s0 s1 s2 s3 s4 s5 s6 : String} {b0 b1 b2 b3 b4 b5 b6 : UInt8} {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfS2 : locS.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfD2 : locD.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfS3 : locS.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (hfD3 : locD.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (hfS4 : locS.find? (·.1 == s4) = some (s4, .field (b4.toNat : F)))
    (hfD4 : locD.find? (·.1 == s4) = some (s4, .field (b4.toNat : F)))
    (hfS5 : locS.find? (·.1 == s5) = some (s5, .field (b5.toNat : F)))
    (hfD5 : locD.find? (·.1 == s5) = some (s5, .field (b5.toNat : F)))
    (hfS6 : locS.find? (·.1 == s6) = some (s6, .field (b6.toNat : F)))
    (hfD6 : locD.find? (·.1 == s6) = some (s6, .field (b6.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack7FF (u8ToFF (.var s0)) (u8ToFF (.var s1)) (u8ToFF (.var s2)) (u8ToFF (.var s3))
        (u8ToFF (.var s4)) (u8ToFF (.var s5)) (u8ToFF (.var s6))) hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD
        (pack7FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2))
          (u8FromFF (.var s3)) (u8FromFF (.var s4)) (u8FromFF (.var s5)) (u8FromFF (.var s6)))
        hD rS hD := by
  obtain ⟨v05, v6, _, e05, e6, hop6⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨v04, v5, _, e04, e5, hop5⟩ := Backward.evalExprN_binary_inv e05
  obtain ⟨v03, v4, _, e03, e4, hop4⟩ := Backward.evalExprN_binary_inv e04
  obtain ⟨rfl, d03⟩ := evalExprN_pack4_fwd hbase hu8 hfS0 hfD0 hfS1 hfD1 hfS2 hfD2 hfS3 hfD3 e03
  obtain ⟨vc4, vb4, _, ec4, eb4, hm4⟩ := Backward.evalExprN_binary_inv e4
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec4
  obtain ⟨rfl, rfl, d4⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS4 hfD4 eb4
  obtain ⟨vc5, vb5, _, ec5, eb5, hm5⟩ := Backward.evalExprN_binary_inv e5
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec5
  obtain ⟨rfl, rfl, d5⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS5 hfD5 eb5
  obtain ⟨vc6, vb6, _, ec6, eb6, hm6⟩ := Backward.evalExprN_binary_inv e6
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec6
  obtain ⟨rfl, rfl, d6⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS6 hfD6 eb6
  exact ⟨rfl, .binary (.binary (.binary d03 (.binary .literal d4 hm4) hop4)
    (.binary .literal d5 hm5) hop5) (.binary .literal d6 hm6) hop6⟩

private theorem evalExprN_pack_val_field_sb {w : World F} {depth : Nat} {loc : Environment F Nat}
    {a b : Aiur.Generic.Expr F} {h h' : Heap F} {v : SourceValue F}
    (ev : EvalExprN w depth [] loc (.binary .add a b) h v h') :
    ∃ x : F, v = .field x := by
  obtain ⟨v1, v2, _, _, _, hop⟩ := Backward.evalExprN_binary_inv ev
  cases v1 <;> cases v2 <;> simp [evalBinOp] at hop
  exact ⟨_, hop.symm⟩

/-! ### 2.2 Forward Lockstep Bisimulation (`wOpt → wOrig`, Exact Depth `dSub`, `CodecValRel` & `ShadowHeap`) -/

private theorem fail4_fwd_sb {wS wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {c0 : F} {rS : SourceValue F}
    (henv : CodecEnvRel d hS hD locS locD)
    (ev : EvalExprN wS depth [] locS
      (.tuple [.literal c0, .literal c0, .literal c0, .var "s"]) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD depth [] locD
        (.tuple [.literal c0, .literal c0, .literal c0, .var "s"]) hD rD hD := by
  obtain ⟨_, _, _, _, _, _, _, rfl, e0, e1, e2, eS⟩ := evalExprN_tuple4_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
  obtain ⟨hfS, rfl⟩ := Backward.evalExprN_var_inv eS
  obtain ⟨vD, hfD, hrS⟩ := henv.find?_fwd (by decide) hfS
  exact ⟨rfl, _, .tuple (.cons (.field _) (.cons (.field _) (.cons (.field _) (.cons hrS .nil)))),
    .tuple (.cons .literal (.cons .literal (.cons .literal (.cons (.var hfD) .nil))))⟩

private theorem fail4E_fwd_sb {wS wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {rS : SourceValue F}
    (henv : CodecEnvRel d hS hD locS locD)
    (ev : EvalExprN wS depth [] locS
      (elabNatExpr (.tuple [litE 0, litE 0, litE 0, vE "s"])) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD depth [] locD
        (.tuple [.literal 0, .literal 0, .literal 0, .var "s"]) hD rD hD := by
  simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨rfl, rD, hr, eFD⟩ := fail4_fwd_sb (wD := wD) henv ev
  exact ⟨rfl, rD, hr, by simpa [Nat.cast_zero] using eFD⟩

private theorem fail5_fwd_sb {wS wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {c0 : F} {rS : SourceValue F}
    (henv : CodecEnvRel d hS hD locS locD)
    (ev : EvalExprN wS depth [] locS
      (.tuple [.literal c0, .literal c0, .literal c0, .literal c0, .var "s"]) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD depth [] locD
        (.tuple [.literal c0, .literal c0, .literal c0, .literal c0, .var "s"]) hD rD hD := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e0, e1, e2, e3, eS⟩ := evalExprN_tuple5_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e3
  obtain ⟨hfS, rfl⟩ := Backward.evalExprN_var_inv eS
  obtain ⟨vD, hfD, hrS⟩ := henv.find?_fwd (by decide) hfS
  exact ⟨rfl, _, .tuple (.cons (.field _) (.cons (.field _) (.cons (.field _)
    (.cons (.field _) (.cons hrS .nil))))),
    .tuple (.cons .literal (.cons .literal (.cons .literal
      (.cons .literal (.cons (.var hfD) .nil)))))⟩

/-- 1. Forward lockstep: `IxCodec::read_u64_le` → `vCodecQual d "read_u64_le"` (0 `.store`s, exact depth). -/
theorem vCodec_read_u64_le_fwd (fc : FieldCompatible F) {wS wD : World F} {d : DataByteListDesc}
    (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hu8 : U8FromFieldSpec wD)
    (hVC : VCodecWorld wD d)
    {dSub : Nat} {x : F} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_u64_le" [.field x, sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_u64_le") [.field x, vD] hD rD hD := by
  have hfn := codecWorld_fn_read_u64_le hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_u64_le hVC (.field x) vD
  simp only [CodecPrimSpec.codecReadU64LeBody, matchE, vE, litE, elabNatExpr,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vn, _, bsM, armS, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
  have henv0 : CodecEnvRel d hS hD [("n", .field x), ("s", sPtr)] [("n", .field x), ("s", vD)] :=
    CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field x)
  have evND : EvalExprN wD dSub [] (["n", "s"].zip [.field x, vD]) (.var "n") hD (.field x) hD :=
    .var (by simp)
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm2, rfl⟩ | ⟨hno2, hsel1⟩
  · -- Arm 2
    simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm2
    split at hm2; swap; · cases hm2
    next hx2 =>
    simp only [Except.ok.injEq, Option.some.injEq] at hm2; subst hm2
    rw [List.nil_append] at evArm
    obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
      (bVars := ["b0", "b1"]) (curVar := "s") (restVar := "rest")
      (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
      (by decide) (by decide) (by simp) henv0 hs hd
      (fun lS lD he _ eF => by
        obtain ⟨rfl, rD, hr, eFD⟩ := fail4E_fwd_sb (wD := wD) he eF
        exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD⟩)
      (fun lS lD popped restBs sR vR _ he hBinds _ hRS hRD hsR hdR evC => by
        rcases hBinds with _ | ⟨⟨hS0, hD0⟩, _ | ⟨⟨hS1, hD1⟩, _⟩⟩
        simp only [CodecPrimSpec.pack2F, CodecPrimSpec.u8ToF, CodecPrimSpec.mulE, addE, litE, callE,
          elabNatExpr, Aiur.Generic.Expr.map, List.map] at evC
        obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
        obtain ⟨xf, rfl⟩ := evalExprN_pack_val_field_sb eP
        obtain ⟨rfl, dP⟩ := evalExprN_pack2_fwd hCodecS.base hu8 hS0 hD0 hS1 hD1 eP
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
        exact ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons (.field _)
          (.cons (.field _) (.cons (.stream hsR hdR) .nil))))⟩,
          .tuple (.cons .literal (.cons dP (.cons .literal (.cons (.var hRD) .nil))))⟩)
      evArm
    subst hx2
    refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ (by simpa [List.zip] using evD))⟩
    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
  · rcases Blake3Spec.selectArm_cons_inv hsel1 with ⟨hm3, rfl⟩ | ⟨hno3, hsel2⟩
    · -- Arm 3
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm3 hno2
      split at hm3; swap; · cases hm3
      next hx3 =>
      simp only [Except.ok.injEq, Option.some.injEq] at hm3; subst hm3
      rw [List.nil_append] at evArm
      obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
        (bVars := ["b0", "b1", "b2"]) (curVar := "s") (restVar := "rest")
        (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
        (by decide) (by decide) (by simp) henv0 hs hd
        (fun lS lD he _ eF => by
          obtain ⟨rfl, rD, hr, eFD⟩ := fail4E_fwd_sb (wD := wD) he eF
          exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD⟩)
        (fun lS lD popped restBs sR vR _ he hBinds _ hRS hRD hsR hdR evC => by
          rcases hBinds with _ | ⟨⟨hS0, hD0⟩, _ | ⟨⟨hS1, hD1⟩, _ | ⟨⟨hS2, hD2⟩, _⟩⟩⟩
          simp only [CodecPrimSpec.pack3F, CodecPrimSpec.pack2F, CodecPrimSpec.u8ToF, CodecPrimSpec.mulE,
            addE, litE, callE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
          obtain ⟨xf, rfl⟩ := evalExprN_pack_val_field_sb eP
          obtain ⟨rfl, dP⟩ := evalExprN_pack3_fwd hCodecS.base hu8 hS0 hD0 hS1 hD1 hS2 hD2 eP
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
          exact ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons (.field _)
            (.cons (.field _) (.cons (.stream hsR hdR) .nil))))⟩,
            .tuple (.cons .literal (.cons dP (.cons .literal (.cons (.var hRD) .nil))))⟩)
        evArm
      have hne2 : x ≠ ((2 : Nat) : F) := by split at hno2 <;> [simp_all; exact Ne.symm ‹_›]
      subst hx3
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ (by simpa [List.zip] using evD))⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        hne2.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm4, rfl⟩ | ⟨hno4, hsel3⟩
      · -- Arm 4
        simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm4 hno2 hno3
        split at hm4; swap; · cases hm4
        next hx4 =>
        simp only [Except.ok.injEq, Option.some.injEq] at hm4; subst hm4
        rw [List.nil_append] at evArm
        obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
          (bVars := ["b0", "b1", "b2", "b3"]) (curVar := "s") (restVar := "rest")
          (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
          (by decide) (by decide) (by simp) henv0 hs hd
          (fun lS lD he _ eF => by
            obtain ⟨rfl, rD, hr, eFD⟩ := fail4E_fwd_sb (wD := wD) he eF
            exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD⟩)
          (fun lS lD popped restBs sR vR _ he hBinds _ hRS hRD hsR hdR evC => by
            rcases hBinds with _ | ⟨⟨hS0, hD0⟩, _ | ⟨⟨hS1, hD1⟩, _ | ⟨⟨hS2, hD2⟩, _ | ⟨⟨hS3, hD3⟩, _⟩⟩⟩⟩
            simp only [CodecPrimSpec.pack4F, CodecPrimSpec.pack3F, CodecPrimSpec.pack2F, CodecPrimSpec.u8ToF,
              CodecPrimSpec.mulE, addE, litE, callE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evC
            obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
            obtain ⟨xf, rfl⟩ := evalExprN_pack_val_field_sb eP
            obtain ⟨rfl, dP⟩ :=
              evalExprN_pack4_fwd hCodecS.base hu8 hS0 hD0 hS1 hD1 hS2 hD2 hS3 hD3 eP
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
            exact ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons (.field _)
              (.cons (.field _) (.cons (.stream hsR hdR) .nil))))⟩,
              .tuple (.cons .literal (.cons dP (.cons .literal (.cons (.var hRD) .nil))))⟩)
          evArm
        have hne2 : x ≠ ((2 : Nat) : F) := by split at hno2 <;> [simp_all; exact Ne.symm ‹_›]
        have hne3 : x ≠ ((3 : Nat) : F) := by split at hno3 <;> [simp_all; exact Ne.symm ‹_›]
        subst hx4
        refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ (by simpa [List.zip] using evD))⟩
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          hne2.symm, hne3.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
      · rcases Blake3Spec.selectArm_cons_inv hsel3 with ⟨hm8, rfl⟩ | ⟨hno8, hsel4⟩
        · -- Arm 8
          simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm8 hno2 hno3 hno4
          split at hm8; swap; · cases hm8
          next hx8 =>
          simp only [Except.ok.injEq, Option.some.injEq] at hm8; subst hm8
          rw [List.nil_append] at evArm
          obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
            (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"])
            (curVar := "s") (restVar := "rest")
            (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
            (by decide) (by decide) (by simp) henv0 hs hd
            (fun lS lD he _ eF => by
              obtain ⟨rfl, rD, hr, eFD⟩ := fail4E_fwd_sb (wD := wD) he eF
              exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD⟩)
            (fun lS lD popped restBs sR vR _ he hBinds _ hRS hRD hsR hdR evC => by
              rcases hBinds with _ | ⟨⟨hS0, hD0⟩, _ | ⟨⟨hS1, hD1⟩, _ | ⟨⟨hS2, hD2⟩, _ | ⟨⟨hS3, hD3⟩,
                _ | ⟨⟨hS4, hD4⟩, _ | ⟨⟨hS5, hD5⟩, _ | ⟨⟨hS6, hD6⟩, _ | ⟨⟨hS7, hD7⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
              simp only [CodecPrimSpec.pack7F, CodecPrimSpec.pack4F, CodecPrimSpec.pack3F,
                CodecPrimSpec.pack2F, CodecPrimSpec.u8ToF, CodecPrimSpec.mulE, addE, litE, callE,
                elabNatExpr, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, e7, eR⟩ := evalExprN_tuple4_inv_sb evC
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
              obtain ⟨xf, rfl⟩ := evalExprN_pack_val_field_sb eP
              obtain ⟨rfl, dP⟩ := evalExprN_pack7_fwd hCodecS.base hu8
                hS0 hD0 hS1 hD1 hS2 hD2 hS3 hD3 hS4 hD4 hS5 hD5 hS6 hD6 eP
              obtain ⟨rfl, rfl, d7⟩ := evalExprN_u8ToF_to_fromF_fwd hCodecS.base hu8 hS7 hD7 e7
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
              exact ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons (.field _)
                (.cons (.field _) (.cons (.stream hsR hdR) .nil))))⟩,
                .tuple (.cons .literal (.cons dP (.cons d7 (.cons (.var hRD) .nil))))⟩)
            evArm
          have hne2 : x ≠ ((2 : Nat) : F) := by split at hno2 <;> [simp_all; exact Ne.symm ‹_›]
          have hne3 : x ≠ ((3 : Nat) : F) := by split at hno3 <;> [simp_all; exact Ne.symm ‹_›]
          have hne4 : x ≠ ((4 : Nat) : F) := by split at hno4 <;> [simp_all; exact Ne.symm ‹_›]
          subst hx8
          refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ (by simpa [List.zip] using evD))⟩
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            hne2.symm, hne3.symm, hne4.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
        · -- Wildcard
          rcases Blake3Spec.selectArm_cons_inv hsel4 with ⟨hmW, rfl⟩ | ⟨_, hsel5⟩
          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
            rw [List.nil_append] at evArm
            obtain ⟨rfl, rD, hrD, evFD⟩ := fail4_fwd_sb (wD := wD) henv0 evArm
            have hne2 : x ≠ ((2 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno2; split at hno2 <;> [simp_all; exact Ne.symm ‹_›]
            have hne3 : x ≠ ((3 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno3; split at hno3 <;> [simp_all; exact Ne.symm ‹_›]
            have hne4 : x ≠ ((4 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno4; split at hno4 <;> [simp_all; exact Ne.symm ‹_›]
            have hne8 : x ≠ ((8 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno8; split at hno8 <;> [simp_all; exact Ne.symm ‹_›]
            refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ (by simpa [List.zip, Nat.cast_zero] using evFD))⟩
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
              hne2.symm, hne3.symm, hne4.symm, hne8.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
          · exact False.elim (Blake3Spec.selectArm_nil_inv hsel5)

/-- 2. Forward lockstep: `IxCodec::read_tag_u64_add` → `vCodecQual d "read_tag_u64_add"` (0 `.store`s). -/
theorem vCodec_read_tag_u64_add_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hHF : CodecHelperHeapFree wS wD)
    (hVC : VCodecWorld wD d)
    {dSub : Nat} {hv : F} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_tag_u64_add" [.field hv, sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_tag_u64_add") [.field hv, vD] hD rD hD := by
  have hfn := codecWorld_fn_read_tag_u64_add hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_tag_u64_add hVC (.field hv) vD
  have henv0 : CodecEnvRel d hS hD [("h", .field hv), ("s", sPtr)] [("h", .field hv), ("s", vD)] :=
    CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field hv)
  have hPure : isCodecPure ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"]
      (elabNatExpr (F := F) CodecPrimSpec.codecReadTagU64AddCont) = true := by
    rw [elabNatExpr, isCodecPure_map]; decide
  obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
    (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"])
    (curVar := "s") (restVar := "rest")
    (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
    (by decide) (by decide) (by simp) henv0 hs hd
    (fun lS lD he _ eF => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at eF
      obtain ⟨rfl, rD, hr, eFD⟩ := fail4_fwd_sb (wD := wD) he eF
      have eFD' : EvalExprN wD dSub [] lD (.tuple [.literal 0, .literal 0, .literal 0, .var "s"]) hD rD hD := by
        simpa [Nat.cast_zero] using eFD
      exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD'⟩)
    (fun lS lD popped restBs sR vR _ he hBinds hPres _ _ _ _ evC => by
      rcases hBinds with _ | ⟨⟨hS0, _⟩, _ | ⟨⟨hS1, _⟩, _ | ⟨⟨hS2, _⟩, _ | ⟨⟨hS3, _⟩,
        _ | ⟨⟨hS4, _⟩, _ | ⟨⟨hS5, _⟩, _ | ⟨⟨hS6, _⟩, _ | ⟨⟨hS7, _⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
      have hH : lS.find? (·.1 == "h") = some ("h", .field hv) := by
        rw [hPres "h" (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by decide)]
        simp
      have hfoVars : ∀ x ∈ ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"],
          (!strHasPrefix "_v_" x) = true → ∀ v, lS.find? (·.1 == x) = some (x, v) → valIsFieldOnly v = true := by
        intro x hx _ v hfx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hS0, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hS1, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hS2, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hS3, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hS4, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hS5, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hS6, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hS7, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
        · rw [hH, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; simp [valIsFieldOnly]
      obtain ⟨rfl, rD, hrD, evCD⟩ := evalExprN_isCodecPure (pureValRelSpec_fwd d hS hD) hHF.u8
        (codecHelperFieldOnly_of_base hCodecS.base) hPure he.toLookup_fwd
        (fieldVarsAgree_of_codecEnvRel_fwd he hfoVars) evC
      exact ⟨rD, hD, ⟨rfl, rfl, hrD⟩, evCD⟩)
    body
  exact ⟨rfl, rD, hrD, EvalFnN.intro hprepD evD⟩

/-- Shared helper for arms `0, 1, 2` of `read_tag_wide` (`let (ok, lo, _, rest) = read_u64_le [k, s]`). -/
private theorem readTagWide_arm_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS) (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub k : Nat} {c hv : F} {bs : List UInt8} {sPtr vD rS : SourceValue F}
    {hS hS' hD : Heap F} {rKExpr : Expr}
    (hrKPure : isFieldExpr ["h"] rKExpr = true)
    (hHF : CodecHelperHeapFree wS wD)
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalExprN wS dSub [] [("c", .field c), ("h", .field hv), ("s", sPtr)]
      (.letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (.call "IxCodec::read_u64_le" (some []) [.literal (k : F), .var "s"])
        (.matchValue (.var "ok")
          [ (.literal 1, .tuple [.literal 1, .binary .add (elabNatExpr rKExpr) (.var "lo"),
              .literal 0, .var "rest"])
          , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ])) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD dSub [] [("c", .field c), ("h", .field hv), ("s", vD)]
        (.letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
          (.call (vCodecQual d "read_u64_le") (some []) [.literal (k : F), .var "s"])
          (.matchValue (.var "ok")
            [ (.literal 1, .tuple [.literal 1, .binary .add (elabNatExpr rKExpr) (.var "lo"),
                .literal 0, .var "rest"])
            , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ])) hD rD hD := by
  cases ev with
  | letValue evCall hmTup evBody =>
    obtain ⟨d1, vk, vs', _, _, hlt, evK, evS, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    obtain ⟨rfl, hEq1⟩ := Backward.evalExprN_literal_inv evK
    rw [hEq1] at evS
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evS (by simp; rfl)
    obtain ⟨rfl, vCallD, hrCall, calD⟩ :=
      vCodec_read_u64_le_fwd fc hneCtor hCodecS hu8 hVC hs hd cal
    cases hrCall with
    | field _ => simp [World.matchPattern, matchPatternWith] at hmTup
    | stream hsC _ => cases hsC <;> simp [World.matchPattern, matchPatternWith] at hmTup
    | tuple items =>
      rcases items with _ | ⟨hrOk, _ | ⟨hrLo, _ | ⟨hrHi, _ | ⟨hrRest, _ | _⟩⟩⟩⟩
      all_goals try (simp [World.matchPattern, matchPatternWith] at hmTup)
      rename_i vOkS vOkD vLoS vLoD vHiS vHiD vRestS vRestD
      simp [matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
      subst hmTup
      have hmTupD : wD.matchPattern [] hD
          (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
          (.tuple [vOkD, vLoD, vHiD, vRestD]) =
          .ok (some [("ok", vOkD), ("lo", vLoD), ("rest", vRestD)]) := by
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure]
      have henv0 : CodecEnvRel d _ hD
          [("c", .field c), ("h", .field hv), ("s", sPtr)]
          [("c", .field c), ("h", .field hv), ("s", vD)] :=
        CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field hv) |>.cons (.field c)
      have henv1 : CodecEnvRel d _ hD
          (("ok", vOkS) :: ("lo", vLoS) :: ("rest", vRestS) :: [("c", .field c), ("h", .field hv), ("s", sPtr)])
          (("ok", vOkD) :: ("lo", vLoD) :: ("rest", vRestD) :: [("c", .field c), ("h", .field hv), ("s", vD)]) :=
        ((henv0.cons hrRest).cons hrLo).cons hrOk
      have evCallD : EvalExprN wD dSub [] [("c", .field c), ("h", .field hv), ("s", vD)]
          (.call (vCodecQual d "read_u64_le") (some []) [.literal (k : F), .var "s"])
          hD (.tuple _) hD :=
        .call hlt (.cons .literal (.cons (.var (by simp)) .nil)) calD
      obtain ⟨vOkS, _, _, _, evOk, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evBody)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
      cases hrOk with
      | field okF =>
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, hselW⟩
        · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1
          split at hm1; swap; · cases hm1
          next hok1 =>
          simp only [Except.ok.injEq, Option.some.injEq] at hm1; subst hm1
          rw [List.nil_append] at evArm
          obtain ⟨_, _, _, _, _, _, _, rfl, e1, eAdd, eZ, eR⟩ := evalExprN_tuple4_inv_sb evArm
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
          obtain ⟨vrK, vlo, _, evRK, evLo, hopAdd⟩ := Backward.evalExprN_binary_inv eAdd
          have hfvH : FieldVarsAgree ["h"]
              (("ok", .field okF) :: ("lo", vLoS) :: ("rest", vRestS) :: [("c", .field c), ("h", .field hv), ("s", sPtr)])
              (("ok", .field okF) :: ("lo", vLoD) :: ("rest", vRestD) :: [("c", .field c), ("h", .field hv), ("s", vD)]) := by
            intro x hx _ v hf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
            simp only [List.find?_cons] at hf
            obtain ⟨_, rfl⟩ := hf
            exact ⟨by simp, by simp [valIsFieldOnly]⟩
          obtain ⟨rfl, _, evRKD⟩ := evalExprN_isFieldExpr hHF.u8
            (codecHelperFieldOnly_of_base hCodecS.base)
            (by rw [elabNatExpr, isFieldExpr_map]; exact hrKPure) hfvH evRK
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evLo (by simp; rfl)
          cases hrLo with
          | field loF =>
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
            obtain ⟨xf, haddF⟩ := evalExprN_pack_val_field_sb (.binary evRK evLo hopAdd)
            subst haddF; subst hok1
            have evArmD : EvalExprN wD dSub []
                (("ok", Value.field 1) :: ("lo", Value.field loF) :: ("rest", vRestD) ::
                  [("c", Value.field c), ("h", Value.field hv), ("s", vD)])
                (.tuple [.literal 1, .binary .add (elabNatExpr rKExpr) (.var "lo"), .literal 0, .var "rest"])
                hD (.tuple [.field 1, .field xf, .field 0, vRestD]) hD :=
              .tuple (.cons .literal (.cons (.binary evRKD (.var (by simp)) hopAdd)
                (.cons .literal (.cons (.var (by simp)) .nil))))
            refine ⟨rfl, _, .tuple (.cons (.field _) (.cons (.field _)
              (.cons (.field _) (.cons hrRest .nil)))),
              .letValue evCallD hmTupD (evalExprN_matchValue_nil_sb
                (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD (.field 1) hD) ?_ evArmD)⟩
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
              bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
          | tuple _ => cases vrK <;> simp [evalBinOp] at hopAdd
          | stream hsL _ => cases hsL <;> cases vrK <;> simp [evalBinOp] at hopAdd
        · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
            rw [List.nil_append] at evArm
            obtain ⟨rfl, rD, hrD, evFD⟩ := fail4_fwd_sb (wD := wD) henv1 evArm
            have hne1 : okF ≠ 1 := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno1; split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
            refine ⟨rfl, rD, hrD, .letValue evCallD hmTupD (evalExprN_matchValue_nil_sb
              (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD (.field okF) hD) ?_ (by simpa [Nat.cast_zero] using evFD))⟩
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
              hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
          · exact False.elim (Blake3Spec.selectArm_nil_inv hselE)
      | tuple hItems =>
        rename_i xsOk ysOk
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hselW⟩
        · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm1
        · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
            rw [List.nil_append] at evArm
            obtain ⟨rfl, rD, hrD, evFD⟩ := fail4_fwd_sb (wD := wD) henv1 evArm
            refine ⟨rfl, rD, hrD, .letValue evCallD hmTupD (evalExprN_matchValue_nil_sb
              (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD (.tuple ysOk) hD) ?_ (by simpa [Nat.cast_zero] using evFD))⟩
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
          · exact False.elim (Blake3Spec.selectArm_nil_inv hselE)
      | stream hsOk hdOk =>
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hselW⟩
        · cases hsOk <;> simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm1
        · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
            rw [List.nil_append] at evArm
            obtain ⟨rfl, rD, hrD, evFD⟩ := fail4_fwd_sb (wD := wD) henv1 evArm
            refine ⟨rfl, rD, hrD, .letValue evCallD hmTupD (evalExprN_matchValue_nil_sb
              (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD vOkD hD) ?_ (by simpa [Nat.cast_zero] using evFD))⟩
            cases hdOk <;> simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
          · exact False.elim (Blake3Spec.selectArm_nil_inv hselE)

/-- 3. Forward lockstep: `IxCodec::read_tag_wide` → `vCodecQual d "read_tag_wide"` (0 `.store`s). -/
theorem vCodec_read_tag_wide_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hHF : CodecHelperHeapFree wS wD) (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {c hv : F} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_tag_wide" [.field c, .field hv, sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_tag_wide") [.field c, .field hv, vD] hD rD hD := by
  have hfn := codecWorld_fn_read_tag_wide hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_tag_wide hVC (.field c) (.field hv) vD
  simp only [CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE, CodecPrimSpec.mulE, callE, elabNatExpr,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vc, _, _, _, evC, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evC (by simp; rfl)
  have henv0 : CodecEnvRel d hS hD
      [("c", .field c), ("h", .field hv), ("s", sPtr)]
      [("c", .field c), ("h", .field hv), ("s", vD)] :=
    CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field hv) |>.cons (.field c)
  have evCD : EvalExprN wD dSub [] [("c", .field c), ("h", .field hv), ("s", vD)] (.var "c") hD (.field c) hD := .var (by simp)
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hno0, hsel1⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
    split at hm0; swap; · cases hm0
    next hc0 =>
    simp only [Except.ok.injEq, Option.some.injEq] at hm0; subst hm0
    rw [List.nil_append] at evArm
    obtain ⟨rfl, rD, hrD, evD⟩ := readTagWide_arm_fwd fc hneCtor hCodecS hu8 hVC (k := 2)
      (rKExpr := addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h")))
      (by decide) hHF hs hd
      (by simpa [List.zip, addE, mulE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] using evArm)
    subst hc0
    refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (by
      simp only [vCodecReadTagWideBodyF, CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE,
        CodecPrimSpec.mulE, callE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
        Nat.cast_zero, Nat.cast_one]
      exact evalExprN_matchValue_nil_sb (by simpa [Nat.cast_zero] using evCD)
        (by simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]; rfl)
        (by simpa only [List.zip, addE, mulE, CodecPrimSpec.mulE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map, Nat.cast_zero, Nat.cast_one] using evD))⟩
  · rcases Blake3Spec.selectArm_cons_inv hsel1 with ⟨hm1, rfl⟩ | ⟨hno1, hsel2⟩
    · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1 hno0
      split at hm1; swap; · cases hm1
      next hc1 =>
      simp only [Except.ok.injEq, Option.some.injEq] at hm1; subst hm1
      rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := readTagWide_arm_fwd fc hneCtor hCodecS hu8 hVC (k := 3)
        (rKExpr := addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h"))) (litE 65536))
        (by decide) hHF hs hd
        (by simpa [List.zip, addE, mulE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] using evArm)
      have hne0 : c ≠ ((0 : Nat) : F) := by split at hno0 <;> [simp_all; exact Ne.symm ‹_›]
      subst hc1
      simp only [Nat.cast_zero, Nat.cast_one] at hne0
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (by
        simp only [vCodecReadTagWideBodyF, CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE,
          CodecPrimSpec.mulE, callE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
          Nat.cast_zero, Nat.cast_one]
        exact evalExprN_matchValue_nil_sb (by simpa [Nat.cast_one] using evCD)
          (by simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]; rfl)
          (by simpa only [List.zip, addE, mulE, CodecPrimSpec.mulE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map, Nat.cast_zero, Nat.cast_one] using evD))⟩
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, hsel3⟩
      · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm2 hno0 hno1
        split at hm2; swap; · cases hm2
        next hc2 =>
        simp only [Except.ok.injEq, Option.some.injEq] at hm2; subst hm2
        rw [List.nil_append] at evArm
        obtain ⟨rfl, rD, hrD, evD⟩ := readTagWide_arm_fwd fc hneCtor hCodecS hu8 hVC (k := 4)
          (rKExpr := addE (addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h")))
            (litE 65536)) (litE 16777216))
          (by decide) hHF hs hd
          (by simpa [List.zip, addE, mulE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] using evArm)
        have hne0 : c ≠ ((0 : Nat) : F) := by split at hno0 <;> [simp_all; exact Ne.symm ‹_›]
        have hne1 : c ≠ ((1 : Nat) : F) := by split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
        subst hc2
        simp only [Nat.cast_zero, Nat.cast_one] at hne0 hne1
        refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (by
          simp only [vCodecReadTagWideBodyF, CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE,
            CodecPrimSpec.mulE, callE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
            Nat.cast_zero, Nat.cast_one]
          exact evalExprN_matchValue_nil_sb evCD
            (by simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]; rfl)
            (by simpa only [List.zip, addE, mulE, CodecPrimSpec.mulE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map, Nat.cast_zero, Nat.cast_one] using evD))⟩
      · rcases Blake3Spec.selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, hsel4⟩
        · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm3 hno0 hno1 hno2
          split at hm3; swap; · cases hm3
          next hc3 =>
          simp only [Except.ok.injEq, Option.some.injEq] at hm3; subst hm3
          rw [List.nil_append] at evArm
          obtain ⟨d1, vh, vs', _, _, hlt, evH, evS, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evArm
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evH (by simp; rfl)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evS (by simp; rfl)
          obtain ⟨rfl, rD, hrD, calD⟩ := vCodec_read_tag_u64_add_fwd fc hneCtor hCodecS hHF hVC hs hd cal
          have hne0 : c ≠ ((0 : Nat) : F) := by split at hno0 <;> [simp_all; exact Ne.symm ‹_›]
          have hne1 : c ≠ ((1 : Nat) : F) := by split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
          have hne2 : c ≠ ((2 : Nat) : F) := by split at hno2 <;> [simp_all; exact Ne.symm ‹_›]
          subst hc3
          have evArmD : EvalExprN wD dSub [] [("c", .field ((3 : Nat) : F)), ("h", .field hv), ("s", vD)]
              (.call (vCodecQual d "read_tag_u64_add") (some []) [.var "h", .var "s"]) hD rD hD :=
            .call hlt (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) calD
          refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (by
            simp only [vCodecReadTagWideBodyF, CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE,
              CodecPrimSpec.mulE, callE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
            exact evalExprN_matchValue_nil_sb evCD
              (by simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte])
              evArmD)⟩
        · rcases Blake3Spec.selectArm_cons_inv hsel4 with ⟨hmW, rfl⟩ | ⟨_, hsel5⟩
          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
            rw [List.nil_append] at evArm
            obtain ⟨rfl, rD, hrD, evFD⟩ := fail4_fwd_sb (wD := wD) henv0 evArm
            have hne0 : c ≠ ((0 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno0; split at hno0 <;> [simp_all; exact Ne.symm ‹_›]
            have hne1 : c ≠ ((1 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno1; split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
            have hne2 : c ≠ ((2 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno2; split at hno2 <;> [simp_all; exact Ne.symm ‹_›]
            have hne3 : c ≠ ((3 : Nat) : F) := by simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno3; split at hno3 <;> [simp_all; exact Ne.symm ‹_›]
            simp only [Nat.cast_zero, Nat.cast_one] at hne0 hne1
            refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (by
              simp only [vCodecReadTagWideBodyF, CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE,
                CodecPrimSpec.mulE, callE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
                Nat.cast_zero, Nat.cast_one]
              exact evalExprN_matchValue_nil_sb evCD
                (by simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]; rfl)
                (by simpa [List.zip, Nat.cast_zero] using evFD))⟩
          · exact False.elim (Blake3Spec.selectArm_nil_inv hsel5)

/-- 4. Forward lockstep: `IxCodec::read_tag_tail` → `vCodecQual d "read_tag_tail"` (0 `.store`s). -/
theorem vCodec_read_tag_tail_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hHF : CodecHelperHeapFree wS wD) (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {q hv : F} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_tag_tail" [.field q, .field hv, sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_tag_tail") [.field q, .field hv, vD] hD rD hD := by
  have hfn := codecWorld_fn_read_tag_tail hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_tag_tail hVC (.field q) (.field hv) vD
  simp only [CodecPrimSpec.codecReadTagTailBody, matchE, callE, vE, litE, addE, subE,
    elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vLt, _, _, _, evLt, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨dLt, vq, vh, _, _, hltLt, evQ, evH, calLt⟩ := KernelPrimSpec.evalExprN_call2_inv evLt
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evQ (by simp; rfl)
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evH (by simp; rfl)
  obtain ⟨hLtEq, _, _, _, _, _, _, hvLt⟩ := hCodecS.base.u8_raw_lt _ _ _ _ _ calLt.toEvalFn
  rw [hLtEq] at calLt hsel evArm
  obtain ⟨ltF, rfl⟩ : ∃ ltF : F, vLt = .field ltF := ⟨_, hvLt⟩
  have calLtD := (hHF.u8 "UInt8::raw_lt" (by decide) (h2 := hD) calLt).2
  have evLtD : EvalExprN wD dSub [] [("q", .field q), ("h", .field hv), ("s", vD)]
      (.call "UInt8::raw_lt" (some []) [.var "q", .var "h"]) hD _ hD :=
    .call hltLt (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) calLtD
  have henv0 : CodecEnvRel d hS hD
      [("q", .field q), ("h", .field hv), ("s", sPtr)]
      [("q", .field q), ("h", .field hv), ("s", vD)] :=
    CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field hv) |>.cons (.field q)
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, hselW⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1
    split at hm1; swap; · cases hm1
    next hlt1 =>
    simp only [Except.ok.injEq, Option.some.injEq] at hm1; subst hm1
    rw [List.nil_append] at evArm
    obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
      (bVars := ["lo"]) (curVar := "s") (restVar := "rest")
      (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
      (by decide) (by decide) (by simp) henv0 hs hd
      (fun lS lD he _ eF => by
        obtain ⟨rfl, rD, hr, eFD⟩ := fail4E_fwd_sb (wD := wD) he eF
        exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD⟩)
      (fun lS lD popped restBs sR vR _ he hBinds hPres hRS hRD hsR hdR evC => by
        rcases hBinds with _ | ⟨⟨hSLo, hDLo⟩, _⟩
        simp only [CodecPrimSpec.mulE, CodecPrimSpec.u8ToF, callE,
          elabNatExpr, Aiur.Generic.Expr.map, List.map] at evC
        have hQH : lS.find? (·.1 == "q") = some ("q", .field q) ∧
            lS.find? (·.1 == "h") = some ("h", .field hv) :=
          ⟨by rw [hPres "q" (by decide) (by intro b hb; simp at hb; subst hb; decide) (by decide)]; simp,
           by rw [hPres "h" (by decide) (by intro b hb; simp at hb; subst hb; decide) (by decide)]; simp⟩
        obtain ⟨_, hDQ, hrQ⟩ := he.find?_fwd (by decide) hQH.1
        obtain ⟨_, hDH, hrH⟩ := he.find?_fwd (by decide) hQH.2
        rw [hrQ.field_inv_fwd] at hDQ; rw [hrH.field_inv_fwd] at hDH
        obtain ⟨_, _, _, _, _, _, _, rfl, e1, eAdd, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
        obtain ⟨xf, rfl⟩ := evalExprN_pack_val_field_sb eAdd
        obtain ⟨v1, v2, _, e12, eLo, hop2⟩ := Backward.evalExprN_binary_inv eAdd
        obtain ⟨va, vb, _, ea, eb, hop1⟩ := Backward.evalExprN_binary_inv e12
        obtain ⟨_, _, _, e2c, eH2, hmH⟩ := Backward.evalExprN_binary_inv ea
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2c
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hQH.2 eH2
        obtain ⟨_, _, _, e256c, eQ2, hmQ⟩ := Backward.evalExprN_binary_inv eb
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e256c
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hQH.1 eQ2
        obtain ⟨rfl, rfl, dLo⟩ := evalExprN_u8ToF_to_fromF_fwd hCodecS.base hu8 hSLo hDLo eLo
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
        exact ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons (.field _)
          (.cons (.field _) (.cons (.stream hsR hdR) .nil))))⟩,
          .tuple (.cons .literal (.cons (.binary (.binary (.binary .literal (.var hDH) hmH)
            (.binary .literal (.var hDQ) hmQ) hop1) dLo hop2)
            (.cons .literal (.cons (.var hRD) .nil))))⟩)
      evArm
    simp only [Nat.cast_one] at hlt1
    subst hlt1
    refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evLtD ?_ (by simpa [popDBytesF, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using evD))⟩
    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]; rfl
  · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
      rw [List.nil_append] at evArm
      cases evArm with
      | call hltW ha calW =>
        cases ha with | cons eSub t1 =>
        cases t1 with | cons eH t2 =>
        cases t2 with | cons eS t3 =>
        cases t3
        obtain ⟨_, _, _, eQ, eH1, hopSub⟩ := Backward.evalExprN_binary_inv eSub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eQ (by simp; rfl)
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH1 (by simp; rfl)
        simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH (by simp; rfl)
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
        obtain ⟨rfl, rD, hrD, calWD⟩ :=
          vCodec_read_tag_wide_fwd fc hneCtor hCodecS hHF hu8 hVC hs hd calW
        have hne1 : ltF ≠ (1 : F) := by
          simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Nat.cast_one] at hno1
          split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
        have evArmD : EvalExprN wD dSub [] [("q", .field q), ("h", .field hv), ("s", vD)]
            (.call (vCodecQual d "read_tag_wide") (some [])
              [.binary .sub (.var "q") (.var "h"), .var "h", .var "s"]) hD rD hD :=
          .call hltW (.cons (.binary
              (.var (by simp) : EvalExprN wD dSub [] _ (.var "q") hD (.field q) hD)
              (.var (by simp) : EvalExprN wD dSub [] _ (.var "h") hD (.field hv) hD) rfl)
            (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) calWD
        refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evLtD ?_ evArmD)⟩
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings, hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    · exact False.elim (Blake3Spec.selectArm_nil_inv hselE)

/-- 5. Forward lockstep: `IxCodec::read_tag0` → `vCodecQual d "read_tag0"` (0 `.store`s). -/
theorem vCodec_read_tag0_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hHF : CodecHelperHeapFree wS wD) (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_tag0" [sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_tag0") [vD] hD rD hD := by
  have hfn := codecWorld_fn_read_tag0 hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_tag0 hVC vD
  have henv0 : CodecEnvRel d hS hD [("s", sPtr)] [("s", vD)] := CodecEnvRel.nil.cons (.stream hs hd)
  obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor (wD := wD)
    (bVars := ["b"]) (curVar := "s") (restVar := "rest")
    (failD := .tuple [.literal 0, .literal 0, .literal 0, .var "s"])
    (contD := .letValue (.bind "bf") (u8ToFF (.var "b"))
      (.matchValue (.call "UInt8::raw_lt" (some []) [.var "bf", .literal ((128 : Nat) : F)])
        [ (.literal 1, .tuple [.literal 1, .var "bf", .literal 0, .var "rest"])
        , (.wildcard,
            .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
              (.call (vCodecQual d "read_tag_tail") (some [])
                [.binary .sub (.var "bf") (.literal ((128 : Nat) : F)),
                 .literal ((64 : Nat) : F), .var "rest"])
              (.matchValue (.var "ok")
                [ (.literal 1, .tuple [.literal 1, .var "lo", .var "hi", .var "r"])
                , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ])) ]))
    (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
    (by decide) (by decide) (by simp) henv0 hs hd
    (fun lS lD he _ eF => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at eF
      obtain ⟨rfl, rD, hr, eFD⟩ := fail4_fwd_sb (wD := wD) he eF
      have eFD' : EvalExprN wD dSub [] lD (.tuple [.literal 0, .literal 0, .literal 0, .var "s"]) hD rD hD := by
        simpa [Nat.cast_zero] using eFD
      exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD'⟩)
    (fun lS lD popped restBs sR vR _ he hBinds _ hRS hRD hsR hdR evC => by
      rcases popped with _ | ⟨b0, _ | _⟩
      · cases hBinds
      swap
      · cases hBinds with | cons _ htl => cases htl
      rcases hBinds with _ | ⟨⟨hSB, hDB⟩, _⟩
      simp only [letE, CodecPrimSpec.u8ToF, callE, vE, litE, subE, matchE, elabNatExpr, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map] at evC
      obtain ⟨vbf, _, evBf, evM1⟩ := Backward.evalExprN_let_bind_inv evC
      obtain ⟨dTo, vb', _, hltTo, evB, calTo⟩ := KernelPrimSpec.evalExprN_call1_inv evBf
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hSB evB
      obtain ⟨hToEq, hvbfEq⟩ := hCodecS.base.u8_to_field _ _ _ _ calTo.toEvalFn
      rw [hToEq] at calTo evM1
      subst hvbfEq
      have calToD := (hHF.u8 "UInt8::to_field" (by decide) (h2 := hD) calTo).2
      have evBfD : EvalExprN wD dSub [] lD (u8ToFF (.var "b")) hD (.field (b0.toNat : F)) hD :=
        .call hltTo (.cons (.var hDB) .nil) calToD
      have hmBfD : wD.matchPattern [] hD (.bind "bf") (.field (b0.toNat : F)) =
          .ok (some [("bf", .field (b0.toNat : F))]) := by
        simp [World.matchPattern, matchPatternWith, pure, Except.pure]
      have he1 : CodecEnvRel d _ hD (("bf", .field (b0.toNat : F)) :: lS)
          (("bf", .field (b0.toNat : F)) :: lD) := he.cons (.field _)
      obtain ⟨vLt, _, _, _, evLt, hsel1, evArm1⟩ := KernelPrimSpec.evalExprN_match_inv evM1
      obtain ⟨dLt, v1, v2, _, _, hltLt, eBfV, e128, calLt⟩ := KernelPrimSpec.evalExprN_call2_inv evLt
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBfV (by simp; rfl)
      obtain ⟨rfl, hEq128⟩ := Backward.evalExprN_literal_inv e128
      rw [hEq128] at calLt
      obtain ⟨hLtEq, _, _, _, _, _, _, hvLt⟩ := hCodecS.base.u8_raw_lt _ _ _ _ _ calLt.toEvalFn
      rw [hLtEq] at calLt hsel1 evArm1
      obtain ⟨ltF, rfl⟩ : ∃ ltF : F, vLt = .field ltF := ⟨_, hvLt⟩
      have calLtD := (hHF.u8 "UInt8::raw_lt" (by decide) (h2 := hD) calLt).2
      have evLtD : EvalExprN wD dSub [] (("bf", .field (b0.toNat : F)) :: lD)
          (.call "UInt8::raw_lt" (some []) [.var "bf", .literal ((128 : Nat) : F)]) hD (.field ltF) hD :=
        .call hltLt (.cons (.var (by simp)) (.cons .literal .nil)) calLtD
      rcases Blake3Spec.selectArm_cons_inv hsel1 with ⟨hm1, rfl⟩ | ⟨hno1, hsel1W⟩
      · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1
        split at hm1; swap; · cases hm1
        next hlt1 =>
        simp only [Except.ok.injEq, Option.some.injEq] at hm1; subst hm1
        rw [List.nil_append] at evArm1
        obtain ⟨_, _, _, _, _, _, _, rfl, e1, eBf, e0, eR⟩ := evalExprN_tuple4_inv_sb evArm1
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf (by simp; rfl)
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp [hRS]; rfl)
        simp only [Nat.cast_one] at hlt1
        subst hlt1
        have evArmD : EvalExprN wD dSub [] (("bf", .field (b0.toNat : F)) :: lD)
            (.tuple [.literal 1, .var "bf", .literal 0, .var "rest"]) hD
            (.tuple [.field 1, .field (b0.toNat : F), .field 0, vR]) hD :=
          .tuple (.cons .literal (.cons (.var (by simp)) (.cons .literal (.cons (.var (by simp [hRD])) .nil))))
        refine ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons (.field _)
          (.cons (.field _) (.cons (.stream hsR hdR) .nil))))⟩,
          .letValue evBfD hmBfD (evalExprN_matchValue_nil_sb evLtD ?_ (by simpa [Nat.cast_zero, Nat.cast_one] using evArmD))⟩
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
      · rcases Blake3Spec.selectArm_cons_inv hsel1W with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
        · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
            Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
          rw [List.nil_append] at evArm1
          cases evArm1 with
          | letValue evTail hmTup evM2 =>
            cases evTail with
            | call hltTail ha calTail =>
              cases ha with | cons eSub t1 =>
              cases t1 with | cons e64 t2 =>
              cases t2 with | cons eR t3 =>
              cases t3
              obtain ⟨_, _, _, eBf2, e128', hopSub⟩ := Backward.evalExprN_binary_inv eSub
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e128'
              simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e64
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp [hRS]; rfl)
              obtain ⟨rfl, vTailD, hrTail, calTailD⟩ :=
                vCodec_read_tag_tail_fwd fc hneCtor hCodecS hHF hu8 hVC hsR hdR calTail
              cases hrTail with
              | field _ => simp [World.matchPattern, matchPatternWith] at hmTup
              | stream hsT _ => cases hsT <;> simp [World.matchPattern, matchPatternWith] at hmTup
              | tuple items =>
                rcases items with _ | ⟨hrOk, _ | ⟨hrLo, _ | ⟨hrHi, _ | ⟨hrR, _ | _⟩⟩⟩⟩
                all_goals try (simp [World.matchPattern, matchPatternWith] at hmTup)
                rename_i vOkS vOkD vLoS vLoD vHiS vHiD vRS vRD
                simp [matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
                subst hmTup
                have hmTupD : wD.matchPattern [] hD
                    (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                    (.tuple [vOkD, vLoD, vHiD, vRD]) =
                    .ok (some [("ok", vOkD), ("lo", vLoD), ("hi", vHiD), ("r", vRD)]) := by
                  simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                    pure, Except.pure]
                have he2 : CodecEnvRel d _ hD
                    (("ok", vOkS) :: ("lo", vLoS) :: ("hi", vHiS) :: ("r", vRS) :: ("bf", .field (b0.toNat : F)) :: lS)
                    (("ok", vOkD) :: ("lo", vLoD) :: ("hi", vHiD) :: ("r", vRD) :: ("bf", .field (b0.toNat : F)) :: lD) :=
                  (((he1.cons hrR).cons hrHi).cons hrLo).cons hrOk
                have hPureM2 : isCodecPure ["ok"]
                    (.matchValue (.var "ok")
                      [ (.literal (1 : F), .tuple [.literal (1 : F), .var "lo", .var "hi", .var "r"])
                      , (.wildcard, .tuple [.literal (0 : F), .literal (0 : F), .literal (0 : F), .var "s"]) ]) = true := rfl
                have hne1 : ltF ≠ (1 : F) := by
                  simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Nat.cast_one] at hno1
                  split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
                have evTailD : EvalExprN wD dSub [] (("bf", .field (b0.toNat : F)) :: lD)
                    (.call (vCodecQual d "read_tag_tail") (some [])
                      [.binary .sub (.var "bf") (.literal ((128 : Nat) : F)),
                       .literal ((64 : Nat) : F), .var "rest"]) hD (.tuple [vOkD, vLoD, vHiD, vRD]) hD :=
                  .call hltTail (.cons (.binary
                      (.var (by simp) : EvalExprN wD dSub [] _ (.var "bf") hD (.field (b0.toNat : F)) hD)
                      .literal rfl)
                    (.cons .literal (.cons (.var (by simp [hRD])) .nil))) calTailD
                cases hrOk with
                | field okF =>
                  obtain ⟨rfl, rD, hrD, evM2D⟩ := evalExprN_isCodecPure (pureValRelSpec_fwd d _ hD) hHF.u8
                    (codecHelperFieldOnly_of_base hCodecS.base) hPureM2 he2.toLookup_fwd
                    (fieldVarsAgree_of_codecEnvRel_fwd he2 fun x hx _ v hf => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
                      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf
                      rw [← hf.2]; simp [valIsFieldOnly])
                    (by simpa [Nat.cast_zero, Nat.cast_one] using evM2)
                  refine ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
                    .letValue evBfD hmBfD (evalExprN_matchValue_nil_sb evLtD ?_
                      (.letValue evTailD hmTupD (by simpa using evM2D)))⟩
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                    hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
                | tuple hItems =>
                  rename_i xsOk ysOk
                  obtain ⟨vOk', _, _, _, evOk', hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM2)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk' (by simp; rfl)
                  rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel2W⟩
                  · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm2
                  · rcases Blake3Spec.selectArm_cons_inv hsel2W with ⟨hm2W, rfl⟩ | ⟨_, hsel2E⟩
                    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                        Except.ok.injEq, Option.some.injEq] at hm2W; subst hm2W
                      rw [List.nil_append] at evArm2
                      obtain ⟨rfl, rD, hrD, evFD⟩ := fail4_fwd_sb (wD := wD) he2 evArm2
                      have evM2D : EvalExprN wD dSub []
                          ([("ok", Value.tuple ysOk), ("lo", vLoD), ("hi", vHiD), ("r", vRD)] ++ (("bf", .field (b0.toNat : F)) :: lD))
                          (.matchValue (.var "ok")
                            [ (.literal 1, .tuple [.literal 1, .var "lo", .var "hi", .var "r"])
                            , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ]) hD rD hD :=
                        evalExprN_matchValue_nil_sb
                          (.var (by simp : _ = some ("ok", Value.tuple ysOk)))
                          (by simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]; rfl)
                          (by simpa [Nat.cast_zero] using evFD)
                      refine ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
                        .letValue evBfD hmBfD (evalExprN_matchValue_nil_sb evLtD ?_ (.letValue evTailD hmTupD evM2D))⟩
                      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                        hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
                    · exact False.elim (Blake3Spec.selectArm_nil_inv hsel2E)
                | stream hsOk hdOk =>
                  obtain ⟨vOk', _, _, _, evOk', hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM2)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk' (by simp; rfl)
                  rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel2W⟩
                  · cases hsOk <;> simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm2
                  · rcases Blake3Spec.selectArm_cons_inv hsel2W with ⟨hm2W, rfl⟩ | ⟨_, hsel2E⟩
                    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                        Except.ok.injEq, Option.some.injEq] at hm2W; subst hm2W
                      rw [List.nil_append] at evArm2
                      obtain ⟨rfl, rD, hrD, evFD⟩ := fail4_fwd_sb (wD := wD) he2 evArm2
                      have evM2D : EvalExprN wD dSub []
                          ([("ok", vOkD), ("lo", vLoD), ("hi", vHiD), ("r", vRD)] ++ (("bf", .field (b0.toNat : F)) :: lD))
                          (.matchValue (.var "ok")
                            [ (.literal 1, .tuple [.literal 1, .var "lo", .var "hi", .var "r"])
                            , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ]) hD rD hD :=
                        evalExprN_matchValue_nil_sb
                          (.var (by simp : _ = some ("ok", vOkD)))
                          (by cases hdOk <;> (simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]; try rfl))
                          (by simpa [Nat.cast_zero] using evFD)
                      refine ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
                        .letValue evBfD hmBfD (evalExprN_matchValue_nil_sb evLtD ?_ (.letValue evTailD hmTupD evM2D))⟩
                      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                        hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
                    · exact False.elim (Blake3Spec.selectArm_nil_inv hsel2E)
        · exact False.elim (Blake3Spec.selectArm_nil_inv hselE))
    body
  exact ⟨rfl, rD, hrD, EvalFnN.intro hprepD evD⟩

/-- Shared helper for the slow-path `let (ok, lo, hi, r) = read_tag_tail [low, hLit, rest]; match ok`
of `read_tag2` and `read_tag4`. -/
private theorem readTag24_slow_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hHF : CodecHelperHeapFree wS wD) (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub hLit : Nat} {lowF : F} {restBs : List UInt8} {sR vR rS : SourceValue F}
    {hS hS' hD : Heap F} {lS lD : Environment F Nat}
    (he : CodecEnvRel d hS hD lS lD)
    (hLowS : lS.find? (·.1 == "low") = some ("low", .field lowF))
    (hLowD : lD.find? (·.1 == "low") = some ("low", .field lowF))
    (hRS : lS.find? (·.1 == "rest") = some ("rest", sR))
    (hRD : lD.find? (·.1 == "rest") = some ("rest", vR))
    (hsR : ByteStreamRel hS restBs sR)
    (hdR : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD restBs vR)
    (ev : EvalExprN wS dSub [] lS
      (.letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (.call "IxCodec::read_tag_tail" (some []) [.var "low", .literal (hLit : F), .var "rest"])
        (.matchValue (.var "ok")
          [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
          , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD dSub [] lD
        (.letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
          (.call (vCodecQual d "read_tag_tail") (some []) [.var "low", .literal (hLit : F), .var "rest"])
          (.matchValue (.var "ok")
            [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
            , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) hD rD hD := by
  cases ev with
  | letValue evTail hmTup evM2 =>
    cases evTail with
    | call hltTail ha calTail =>
      cases ha with | cons eLow t1 =>
      cases t1 with | cons eH t2 =>
      cases t2 with | cons eR t3 =>
      cases t3
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLowS eLow
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eH
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
      obtain ⟨rfl, vTailD, hrTail, calTailD⟩ :=
        vCodec_read_tag_tail_fwd fc hneCtor hCodecS hHF hu8 hVC hsR hdR calTail
      cases hrTail with
      | field _ => simp [World.matchPattern, matchPatternWith] at hmTup
      | stream hsT _ => cases hsT <;> simp [World.matchPattern, matchPatternWith] at hmTup
      | tuple items =>
        rcases items with _ | ⟨hrOk, _ | ⟨hrLo, _ | ⟨hrHi, _ | ⟨hrR, _ | _⟩⟩⟩⟩
        all_goals try (simp [World.matchPattern, matchPatternWith] at hmTup)
        rename_i vOkS vOkD vLoS vLoD vHiS vHiD vRS vRD
        simp [matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
        subst hmTup
        have hmTupD : wD.matchPattern [] hD
            (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
            (.tuple [vOkD, vLoD, vHiD, vRD]) =
            .ok (some [("ok", vOkD), ("lo", vLoD), ("hi", vHiD), ("r", vRD)]) := by
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        have he2 : CodecEnvRel d _ hD
            (("ok", vOkS) :: ("lo", vLoS) :: ("hi", vHiS) :: ("r", vRS) :: lS)
            (("ok", vOkD) :: ("lo", vLoD) :: ("hi", vHiD) :: ("r", vRD) :: lD) :=
          (((he.cons hrR).cons hrHi).cons hrLo).cons hrOk
        have evTailD : EvalExprN wD dSub [] lD
            (.call (vCodecQual d "read_tag_tail") (some [])
              [.var "low", .literal (hLit : F), .var "rest"]) hD (.tuple _) hD :=
          .call hltTail (.cons (.var hLowD) (.cons .literal (.cons (.var hRD) .nil))) calTailD
        have hPureM2 : isCodecPure ["ok"]
            (.matchValue (.var "ok")
              [ (.literal (1 : F), .tuple [.literal (1 : F), .var "flag", .var "lo", .var "hi", .var "r"])
              , (.wildcard, .tuple [.literal (0 : F), .literal (0 : F), .literal (0 : F), .literal (0 : F), .var "s"]) ]) = true := rfl
        cases hrOk with
        | field okF =>
          obtain ⟨rfl, rD, hrD, evM2D⟩ := evalExprN_isCodecPure (pureValRelSpec_fwd d _ hD) hHF.u8
            (codecHelperFieldOnly_of_base hCodecS.base) hPureM2 he2.toLookup_fwd
            (fieldVarsAgree_of_codecEnvRel_fwd he2 fun x hx _ v hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
              simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf
              rw [← hf.2]; simp [valIsFieldOnly])
            (by simpa [Nat.cast_zero, Nat.cast_one] using evM2)
          exact ⟨rfl, rD, hrD, .letValue evTailD hmTupD (by simpa using evM2D)⟩
        | tuple hItems =>
          rename_i xsOk ysOk
          obtain ⟨_, _, _, _, evOk', hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM2)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk' (by simp; rfl)
          rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel2W⟩
          · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm2
          · rcases Blake3Spec.selectArm_cons_inv hsel2W with ⟨hm2W, rfl⟩ | ⟨_, hsel2E⟩
            · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                Except.ok.injEq, Option.some.injEq] at hm2W; subst hm2W
              rw [List.nil_append] at evArm2
              obtain ⟨rfl, rD, hrD, evFD⟩ := fail5_fwd_sb (wD := wD) he2 evArm2
              refine ⟨rfl, rD, hrD, .letValue evTailD hmTupD
                (evalExprN_matchValue_nil_sb (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD (.tuple ysOk) hD) ?_ evFD)⟩
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
            · exact False.elim (Blake3Spec.selectArm_nil_inv hsel2E)
        | stream hsOk hdOk =>
          obtain ⟨_, _, _, _, evOk', hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM2)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk' (by simp; rfl)
          rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel2W⟩
          · cases hsOk <;> simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm2
          · rcases Blake3Spec.selectArm_cons_inv hsel2W with ⟨hm2W, rfl⟩ | ⟨_, hsel2E⟩
            · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                Except.ok.injEq, Option.some.injEq] at hm2W; subst hm2W
              rw [List.nil_append] at evArm2
              obtain ⟨rfl, rD, hrD, evFD⟩ := fail5_fwd_sb (wD := wD) he2 evArm2
              refine ⟨rfl, rD, hrD, .letValue evTailD hmTupD
                (evalExprN_matchValue_nil_sb (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD vOkD hD) ?_ evFD)⟩
              cases hdOk <;> simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
            · exact False.elim (Blake3Spec.selectArm_nil_inv hsel2E)

/-- 6. Forward lockstep: `IxCodec::read_tag2` → `vCodecQual d "read_tag2"` (0 `.store`s). -/
theorem vCodec_read_tag2_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hHF : CodecHelperHeapFree wS wD) (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_tag2" [sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_tag2") [vD] hD rD hD := by
  have hfn := codecWorld_fn_read_tag2 hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_tag2 hVC vD
  have henv0 : CodecEnvRel d hS hD [("s", sPtr)] [("s", vD)] := CodecEnvRel.nil.cons (.stream hs hd)
  obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
    (bVars := ["b"]) (curVar := "s") (restVar := "rest")
    (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
    (by decide) (by decide) (by simp) henv0 hs hd
    (fun lS lD he _ eF => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at eF
      obtain ⟨rfl, rD, hr, eFD⟩ := fail5_fwd_sb (wD := wD) he eF
      have eFD' : EvalExprN wD dSub [] lD (.tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) hD rD hD := by
        simpa [Nat.cast_zero] using eFD
      exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD'⟩)
    (fun lS lD popped restBs sR vR _ he hBinds _ hRS hRD hsR hdR evC => by
      rcases hBinds with _ | ⟨⟨hSB, hDB⟩, _⟩
      simp only [letE, callE, vE, litE, addE, CodecPrimSpec.mulE, matchE, elabNatExpr, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map] at evC
      cases evC with
      | letValue evBD hmBD ev1 =>
        obtain ⟨dBD, vb', _, hltBD, evB, calBD⟩ := KernelPrimSpec.evalExprN_call1_inv evBD
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hSB evB
        obtain ⟨rfl, bNat, _, _, rfl⟩ := hCodecS.base.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
        have calBDD := (hHF.u8 "UInt8::bit_decomposition" (by decide) (h2 := hD) calBD).2
        have evBDD : EvalExprN wD dSub [] lD (.call "UInt8::bit_decomposition" (some []) [.var "b"])
            hD (.tuple ((List.range 8).map fun i => .field (((bNat / 2 ^ i) % 2 : Nat) : F))) hD :=
          .call hltBD (.cons (.var hDB) .nil) calBDD
        rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl] at hmBD
        simp [List.map_cons, List.map_nil, World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmBD
        subst hmBD
        let kBinds : Environment F Nat :=
          [("k0", .field ((bNat % 2 : Nat) : F)),
           ("k1", .field (((bNat / 2) % 2 : Nat) : F)),
           ("k2", .field (((bNat / 4) % 2 : Nat) : F)),
           ("k3", .field (((bNat / 8) % 2 : Nat) : F)),
           ("k4", .field (((bNat / 16) % 2 : Nat) : F)),
           ("k5", .field (((bNat / 32) % 2 : Nat) : F)),
           ("k6", .field (((bNat / 64) % 2 : Nat) : F)),
           ("k7", .field (((bNat / 128) % 2 : Nat) : F))]
        have hmBDD : wD.matchPattern [] hD
            (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
            (.tuple ((List.range 8).map fun i => .field (((bNat / 2 ^ i) % 2 : Nat) : F))) =
            .ok (some kBinds) := by
          rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl]
          simp [kBinds, World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        have heBD : CodecEnvRel d _ hD (kBinds ++ lS) (kBinds ++ lD) :=
          (((((((he.cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)
        obtain ⟨vFl, _, evFl, ev2⟩ := Backward.evalExprN_let_bind_inv (by simpa using ev1)
        obtain ⟨flF, rfl⟩ := evalExprN_pack_val_field_sb evFl
        have hFlFE : isFieldExpr ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (.binary .add (.var "k6") (.binary .mul (.literal ((2 : Nat) : F)) (.var "k7"))) = true := rfl
        have hfvK : FieldVarsAgree ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (kBinds ++ lS) (kBinds ++ lD) := by
          intro x hx _ v hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [kBinds, List.cons_append, List.find?_cons] at hf;
             obtain ⟨_, rfl⟩ := hf; exact ⟨by simp [kBinds], by simp [valIsFieldOnly]⟩)
        obtain ⟨rfl, _, evFlD⟩ := evalExprN_isFieldExpr hHF.u8
          (codecHelperFieldOnly_of_base hCodecS.base) hFlFE hfvK evFl
        have hmFlD : wD.matchPattern [] hD (.bind "flag") (.field flF) = .ok (some [("flag", .field flF)]) := by
          simp [World.matchPattern, matchPatternWith, pure, Except.pure]
        have heFl : CodecEnvRel d _ hD (("flag", .field flF) :: (kBinds ++ lS))
            (("flag", .field flF) :: (kBinds ++ lD)) := heBD.cons (.field flF)
        obtain ⟨vLo, _, evLo, evM⟩ := Backward.evalExprN_let_bind_inv ev2
        obtain ⟨loF, rfl⟩ := evalExprN_pack_val_field_sb evLo
        have hLoFE : isFieldExpr ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (.binary .add (.binary .add (.binary .add (.binary .add (.var "k0")
              (.binary .mul (.literal ((2 : Nat) : F)) (.var "k1")))
              (.binary .mul (.literal ((4 : Nat) : F)) (.var "k2")))
              (.binary .mul (.literal ((8 : Nat) : F)) (.var "k3")))
              (.binary .mul (.literal ((16 : Nat) : F)) (.var "k4"))) = true := rfl
        have hfvK2 : FieldVarsAgree ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (("flag", .field flF) :: (kBinds ++ lS)) (("flag", .field flF) :: (kBinds ++ lD)) := by
          intro x hx _ v hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [kBinds, List.cons_append, List.find?_cons] at hf;
             obtain ⟨_, rfl⟩ := hf; exact ⟨by simp [kBinds], by simp [valIsFieldOnly]⟩)
        obtain ⟨rfl, _, evLoD⟩ := evalExprN_isFieldExpr hHF.u8
          (codecHelperFieldOnly_of_base hCodecS.base) hLoFE hfvK2 evLo
        have hmLoD : wD.matchPattern [] hD (.bind "low") (.field loF) = .ok (some [("low", .field loF)]) := by
          simp [World.matchPattern, matchPatternWith, pure, Except.pure]
        have heLo : CodecEnvRel d _ hD
            (("low", .field loF) :: ("flag", .field flF) :: (kBinds ++ lS))
            (("low", .field loF) :: ("flag", .field flF) :: (kBinds ++ lD)) := heFl.cons (.field loF)
        obtain ⟨vk5, _, _, _, evK5, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evK5 (by simp; rfl)
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hno0, hselW⟩
        · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
          split at hm0; swap; · cases hm0
          next hk0 =>
          simp only [Except.ok.injEq, Option.some.injEq] at hm0; subst hm0
          rw [List.nil_append] at evArm
          have hPureFast : isCodecPure []
              (.tuple [.literal (1 : F), .var "flag", .var "low", .literal (0 : F), .var "rest"]) = true := rfl
          obtain ⟨rfl, rD, hrD, evArmD⟩ := evalExprN_isCodecPure (pureValRelSpec_fwd d _ hD) hHF.u8
            (codecHelperFieldOnly_of_base hCodecS.base) hPureFast heLo.toLookup_fwd
            (fun _ hx => by cases hx) (by simpa [kBinds, Nat.cast_zero, Nat.cast_one] using evArm)
          have hselD : SourceSemantics.selectArm wD [] hD (.field (((bNat / 32) % 2 : Nat) : F))
              [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
              , (.wildcard,
                  .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                    (.call (vCodecQual d "read_tag_tail") (some [])
                      [.var "low", .literal ((16 : Nat) : F), .var "rest"])
                    (.matchValue (.var "ok")
                      [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                      , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) ] =
              .ok (some ([], .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])) := by
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hk0.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
          exact ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
            .letValue evBDD hmBDD (by simpa only [List.nil_append, List.cons_append, Nat.cast_zero, Nat.cast_one] using
              (EvalExprN.letValue evFlD hmFlD (.letValue evLoD hmLoD
                (.matchValue (.var (by simp [kBinds]) : EvalExprN wD dSub [] _ (.var "k5") hD (.field (((bNat / 32) % 2 : Nat) : F)) hD) hselD (by simpa only [List.nil_append, List.cons_append] using evArmD)))))⟩
        · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
            rw [List.nil_append] at evArm
            obtain ⟨rfl, rD, hrD, evSlowD⟩ := readTag24_slow_fwd fc hneCtor hCodecS hHF hu8 hVC
              (hLit := 16) (lowF := loF) heLo (by simp) (by simp) (by simp [kBinds, hRS]) (by simp [kBinds, hRD]) hsR hdR evArm
            have hne0 : (((bNat / 32) % 2 : Nat) : F) ≠ (0 : F) := by
              simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno0
              split at hno0 <;> [simp_all; exact Ne.symm ‹_›]
            have hselD : SourceSemantics.selectArm wD [] hD (.field (((bNat / 32) % 2 : Nat) : F))
                [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
                , (.wildcard,
                    .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                      (.call (vCodecQual d "read_tag_tail") (some [])
                        [.var "low", .literal ((16 : Nat) : F), .var "rest"])
                      (.matchValue (.var "ok")
                        [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                        , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) ] =
                .ok (some ([],
                  .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                    (.call (vCodecQual d "read_tag_tail") (some [])
                      [.var "low", .literal ((16 : Nat) : F), .var "rest"])
                    (.matchValue (.var "ok")
                      [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                      , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ]))) := by
              simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                hne0.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
            exact ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
              .letValue evBDD hmBDD (by simpa only [List.nil_append, List.cons_append, Nat.cast_zero, Nat.cast_one] using
                (EvalExprN.letValue evFlD hmFlD (.letValue evLoD hmLoD
                  (.matchValue (.var (by simp [kBinds]) : EvalExprN wD dSub [] _ (.var "k5") hD (.field (((bNat / 32) % 2 : Nat) : F)) hD) hselD (by simpa only [List.nil_append, List.cons_append] using evSlowD)))))⟩
          · exact False.elim (Blake3Spec.selectArm_nil_inv hselE))
    body
  exact ⟨rfl, rD, hrD, EvalFnN.intro hprepD evD⟩

/-- 7. Forward lockstep: `IxCodec::read_tag4` → `vCodecQual d "read_tag4"` (0 `.store`s). -/
theorem vCodec_read_tag4_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hHF : CodecHelperHeapFree wS wD) (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_tag4" [sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_tag4") [vD] hD rD hD := by
  have hfn := codecWorld_fn_read_tag4 hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_tag4 hVC vD
  have henv0 : CodecEnvRel d hS hD [("s", sPtr)] [("s", vD)] := CodecEnvRel.nil.cons (.stream hs hd)
  obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
    (bVars := ["b"]) (curVar := "s") (restVar := "rest")
    (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
    (by decide) (by decide) (by simp) henv0 hs hd
    (fun lS lD he _ eF => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at eF
      obtain ⟨rfl, rD, hr, eFD⟩ := fail5_fwd_sb (wD := wD) he eF
      have eFD' : EvalExprN wD dSub [] lD (.tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) hD rD hD := by
        simpa [Nat.cast_zero] using eFD
      exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD'⟩)
    (fun lS lD popped restBs sR vR _ he hBinds _ hRS hRD hsR hdR evC => by
      rcases hBinds with _ | ⟨⟨hSB, hDB⟩, _⟩
      simp only [letE, callE, vE, litE, addE, CodecPrimSpec.mulE, matchE, elabNatExpr, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map] at evC
      cases evC with
      | letValue evBD hmBD ev1 =>
        obtain ⟨dBD, vb', _, hltBD, evB, calBD⟩ := KernelPrimSpec.evalExprN_call1_inv evBD
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hSB evB
        obtain ⟨rfl, bNat, _, _, rfl⟩ := hCodecS.base.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
        have calBDD := (hHF.u8 "UInt8::bit_decomposition" (by decide) (h2 := hD) calBD).2
        have evBDD : EvalExprN wD dSub [] lD (.call "UInt8::bit_decomposition" (some []) [.var "b"])
            hD (.tuple ((List.range 8).map fun i => .field (((bNat / 2 ^ i) % 2 : Nat) : F))) hD :=
          .call hltBD (.cons (.var hDB) .nil) calBDD
        rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl] at hmBD
        simp [List.map_cons, List.map_nil, World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmBD
        subst hmBD
        let kBinds : Environment F Nat :=
          [("k0", .field ((bNat % 2 : Nat) : F)),
           ("k1", .field (((bNat / 2) % 2 : Nat) : F)),
           ("k2", .field (((bNat / 4) % 2 : Nat) : F)),
           ("k3", .field (((bNat / 8) % 2 : Nat) : F)),
           ("k4", .field (((bNat / 16) % 2 : Nat) : F)),
           ("k5", .field (((bNat / 32) % 2 : Nat) : F)),
           ("k6", .field (((bNat / 64) % 2 : Nat) : F)),
           ("k7", .field (((bNat / 128) % 2 : Nat) : F))]
        have hmBDD : wD.matchPattern [] hD
            (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
            (.tuple ((List.range 8).map fun i => .field (((bNat / 2 ^ i) % 2 : Nat) : F))) =
            .ok (some kBinds) := by
          rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl]
          simp [kBinds, World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        have heBD : CodecEnvRel d _ hD (kBinds ++ lS) (kBinds ++ lD) :=
          (((((((he.cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)).cons (.field _)
        obtain ⟨vFl, _, evFl, ev2⟩ := Backward.evalExprN_let_bind_inv (by simpa using ev1)
        obtain ⟨flF, rfl⟩ := evalExprN_pack_val_field_sb evFl
        have hFlFE : isFieldExpr ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (.binary .add (.binary .add (.binary .add (.var "k4")
              (.binary .mul (.literal ((2 : Nat) : F)) (.var "k5")))
              (.binary .mul (.literal ((4 : Nat) : F)) (.var "k6")))
              (.binary .mul (.literal ((8 : Nat) : F)) (.var "k7"))) = true := rfl
        have hfvK : FieldVarsAgree ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (kBinds ++ lS) (kBinds ++ lD) := by
          intro x hx _ v hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [kBinds, List.cons_append, List.find?_cons] at hf;
             obtain ⟨_, rfl⟩ := hf; exact ⟨by simp [kBinds], by simp [valIsFieldOnly]⟩)
        obtain ⟨rfl, _, evFlD⟩ := evalExprN_isFieldExpr hHF.u8
          (codecHelperFieldOnly_of_base hCodecS.base) hFlFE hfvK evFl
        have hmFlD : wD.matchPattern [] hD (.bind "flag") (.field flF) = .ok (some [("flag", .field flF)]) := by
          simp [World.matchPattern, matchPatternWith, pure, Except.pure]
        have heFl : CodecEnvRel d _ hD (("flag", .field flF) :: (kBinds ++ lS))
            (("flag", .field flF) :: (kBinds ++ lD)) := heBD.cons (.field flF)
        obtain ⟨vLo, _, evLo, evM⟩ := Backward.evalExprN_let_bind_inv ev2
        obtain ⟨loF, rfl⟩ := evalExprN_pack_val_field_sb evLo
        have hLoFE : isFieldExpr ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (.binary .add (.binary .add (.var "k0")
              (.binary .mul (.literal ((2 : Nat) : F)) (.var "k1")))
              (.binary .mul (.literal ((4 : Nat) : F)) (.var "k2"))) = true := rfl
        have hfvK2 : FieldVarsAgree ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"]
            (("flag", .field flF) :: (kBinds ++ lS)) (("flag", .field flF) :: (kBinds ++ lD)) := by
          intro x hx _ v hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [kBinds, List.cons_append, List.find?_cons] at hf;
             obtain ⟨_, rfl⟩ := hf; exact ⟨by simp [kBinds], by simp [valIsFieldOnly]⟩)
        obtain ⟨rfl, _, evLoD⟩ := evalExprN_isFieldExpr hHF.u8
          (codecHelperFieldOnly_of_base hCodecS.base) hLoFE hfvK2 evLo
        have hmLoD : wD.matchPattern [] hD (.bind "low") (.field loF) = .ok (some [("low", .field loF)]) := by
          simp [World.matchPattern, matchPatternWith, pure, Except.pure]
        have heLo : CodecEnvRel d _ hD
            (("low", .field loF) :: ("flag", .field flF) :: (kBinds ++ lS))
            (("low", .field loF) :: ("flag", .field flF) :: (kBinds ++ lD)) := heFl.cons (.field loF)
        obtain ⟨vk3, _, _, _, evK3, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evK3 (by simp; rfl)
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hno0, hselW⟩
        · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
          split at hm0; swap; · cases hm0
          next hk0 =>
          simp only [Except.ok.injEq, Option.some.injEq] at hm0; subst hm0
          rw [List.nil_append] at evArm
          have hPureFast : isCodecPure []
              (.tuple [.literal (1 : F), .var "flag", .var "low", .literal (0 : F), .var "rest"]) = true := rfl
          obtain ⟨rfl, rD, hrD, evArmD⟩ := evalExprN_isCodecPure (pureValRelSpec_fwd d _ hD) hHF.u8
            (codecHelperFieldOnly_of_base hCodecS.base) hPureFast heLo.toLookup_fwd
            (fun _ hx => by cases hx) (by simpa [kBinds, Nat.cast_zero, Nat.cast_one] using evArm)
          have hselD : SourceSemantics.selectArm wD [] hD (.field (((bNat / 8) % 2 : Nat) : F))
              [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
              , (.wildcard,
                  .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                    (.call (vCodecQual d "read_tag_tail") (some [])
                      [.var "low", .literal ((4 : Nat) : F), .var "rest"])
                    (.matchValue (.var "ok")
                      [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                      , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) ] =
              .ok (some ([], .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])) := by
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hk0.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
          exact ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
            .letValue evBDD hmBDD (by simpa only [List.nil_append, List.cons_append, Nat.cast_zero, Nat.cast_one] using
              (EvalExprN.letValue evFlD hmFlD (.letValue evLoD hmLoD
                (.matchValue (.var (by simp [kBinds]) : EvalExprN wD dSub [] _ (.var "k3") hD (.field (((bNat / 8) % 2 : Nat) : F)) hD) hselD (by simpa only [List.nil_append, List.cons_append] using evArmD)))))⟩
        · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
            rw [List.nil_append] at evArm
            obtain ⟨rfl, rD, hrD, evSlowD⟩ := readTag24_slow_fwd fc hneCtor hCodecS hHF hu8 hVC
              (hLit := 4) (lowF := loF) heLo (by simp) (by simp) (by simp [kBinds, hRS]) (by simp [kBinds, hRD]) hsR hdR evArm
            have hne0 : (((bNat / 8) % 2 : Nat) : F) ≠ (0 : F) := by
              simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno0
              split at hno0 <;> [simp_all; exact Ne.symm ‹_›]
            have hselD : SourceSemantics.selectArm wD [] hD (.field (((bNat / 8) % 2 : Nat) : F))
                [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
                , (.wildcard,
                    .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                      (.call (vCodecQual d "read_tag_tail") (some [])
                        [.var "low", .literal ((4 : Nat) : F), .var "rest"])
                      (.matchValue (.var "ok")
                        [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                        , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) ] =
                .ok (some ([],
                  .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                    (.call (vCodecQual d "read_tag_tail") (some [])
                      [.var "low", .literal ((4 : Nat) : F), .var "rest"])
                    (.matchValue (.var "ok")
                      [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                      , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ]))) := by
              simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                hne0.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
            exact ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
              .letValue evBDD hmBDD (by simpa only [List.nil_append, List.cons_append, Nat.cast_zero, Nat.cast_one] using
                (EvalExprN.letValue evFlD hmFlD (.letValue evLoD hmLoD
                  (.matchValue (.var (by simp [kBinds]) : EvalExprN wD dSub [] _ (.var "k3") hD (.field (((bNat / 8) % 2 : Nat) : F)) hD) hselD (by simpa only [List.nil_append, List.cons_append] using evSlowD)))))⟩
          · exact False.elim (Blake3Spec.selectArm_nil_inv hselE))
    body
  exact ⟨rfl, rD, hrD, EvalFnN.intro hprepD evD⟩

private theorem failAddr32_fwd_sb {wS wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {c0 : F} {rS : SourceValue F}
    (henv : CodecEnvRel d hS hD locS locD)
    (ev : EvalExprN wS depth [] locS
      (.tuple [.literal c0,
               .array [.literal c0, .literal c0, .literal c0, .literal c0,
                       .literal c0, .literal c0, .literal c0, .literal c0],
               .var "s"]) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD depth [] locD
        (.tuple [.literal c0,
                 .array [.literal c0, .literal c0, .literal c0, .literal c0,
                         .literal c0, .literal c0, .literal c0, .literal c0],
                 .var "s"]) hD rD hD := by
  obtain ⟨_, _, _, _, _, rfl, e0, eArr, eS⟩ := evalExprN_tuple3_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  cases eArr with
  | array haA =>
    cases haA with | cons a0 r0 =>
    cases r0 with | cons a1 r1 =>
    cases r1 with | cons a2 r2 =>
    cases r2 with | cons a3 r3 =>
    cases r3 with | cons a4 r4 =>
    cases r4 with | cons a5 r5 =>
    cases r5 with | cons a6 r6 =>
    cases r6 with | cons a7 r7 =>
    cases r7
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a0
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a1
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a2
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a3
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a4
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a5
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a6
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a7
    obtain ⟨hfS, rfl⟩ := Backward.evalExprN_var_inv eS
    obtain ⟨vD, hfD, hrS⟩ := henv.find?_fwd (by decide) hfS
    exact ⟨rfl, _,
      .tuple (.cons (.field _) (.cons (.tuple (.cons (.field _) (.cons (.field _)
        (.cons (.field _) (.cons (.field _) (.cons (.field _) (.cons (.field _)
          (.cons (.field _) (.cons (.field _) .nil))))))))) (.cons hrS .nil))),
      .tuple (.cons .literal (.cons (.array (.cons .literal (.cons .literal (.cons .literal
        (.cons .literal (.cons .literal (.cons .literal (.cons .literal
          (.cons .literal .nil))))))))) (.cons (.var hfD) .nil)))⟩

/-- Single 4-byte word step for `vCodec_read_addr32_fwd`. -/
private theorem popWord4_fwd_step (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} {depth : Nat} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    {curVar wVar restVar : String} {contS : Expr} {contD : Aiur.Generic.Expr F}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {bs : List UInt8}
    {sPtr vD rS : SourceValue F}
    (hcurNV : (!strHasPrefix "_v_" curVar) = true)
    (hvars : popVarsOk ["_b0", "_b1", "_b2", "_b3"] restVar = true)
    (hwNeR : wVar ≠ restVar)
    (hcurS : locS.find? (·.1 == curVar) = some (curVar, sPtr))
    (henv : CodecEnvRel d hS hD locS locD)
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (hCont : ∀ locS' locD' restBs sR vR,
      CodecEnvRel d hS hD locS' locD' →
      locS'.find? (·.1 == restVar) = some (restVar, sR) →
      ByteStreamRel hS restBs sR →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD restBs vR →
      EvalExprN wS depth [] locS' (elabNatExpr contS) hS rS hS' →
      hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧ EvalExprN wD depth [] locD' contD hD rD hD)
    (ev : EvalExprN wS depth [] locS
      (elabNatExpr (popSBytesE
        (.tuple [litE 0, .array [litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0], vE "s"])
        ["_b0", "_b1", "_b2", "_b3"] (vE curVar) restVar
        (letE wVar (pack4FE (u8ToFE (vE "_b0")) (u8ToFE (vE "_b1"))
          (u8ToFE (vE "_b2")) (u8ToFE (vE "_b3"))) contS))) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD depth [] locD
        (popDWord4F d (.var curVar) wVar restVar
          (.tuple [.literal 0,
                   .array [.literal 0, .literal 0, .literal 0, .literal 0,
                           .literal 0, .literal 0, .literal 0, .literal 0],
                   .var "s"]) contD) hD rD hD := by
  obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
    (bVars := ["_b0", "_b1", "_b2", "_b3"]) (curVar := curVar) (restVar := restVar)
    (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
    hcurNV hvars hcurS henv hs hd
    (fun lS lD he _ eF => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at eF
      obtain ⟨rfl, rD, hr, eFD⟩ := failAddr32_fwd_sb (wD := wD) he eF
      have eFD' : EvalExprN wD depth [] lD
          (.tuple [.literal 0,
                   .array [.literal 0, .literal 0, .literal 0, .literal 0,
                           .literal 0, .literal 0, .literal 0, .literal 0],
                   .var "s"]) hD rD hD := by
        simpa [Nat.cast_zero] using eFD
      exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD'⟩)
    (fun lS lD popped restBs sR vR _ he hBinds _ hRS _ hsR hdR evC => by
      rcases hBinds with _ | ⟨⟨hS0, hD0⟩, _ | ⟨⟨hS1, hD1⟩, _ | ⟨⟨hS2, hD2⟩, _ | ⟨⟨hS3, hD3⟩, _⟩⟩⟩⟩
      simp only [letE, pack4FE, pack3FE, pack2FE, u8ToFE, addE, mulE, litE, callE, vE,
        elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evC
      obtain ⟨vw, _, evW, evBody⟩ := Backward.evalExprN_let_bind_inv evC
      obtain ⟨wf, rfl⟩ := evalExprN_pack_val_field_sb evW
      obtain ⟨rfl, evWD⟩ := evalExprN_pack4_fwd hbase hu8 hS0 hD0 hS1 hD1 hS2 hD2 hS3 hD3 evW
      have hmWD : wD.matchPattern [] hD (.bind wVar) (.field wf) = .ok (some [(wVar, .field wf)]) := by
        simp [World.matchPattern, matchPatternWith, pure, Except.pure]
      have hRS' : ((wVar, .field wf) :: lS).find? (·.1 == restVar) = some (restVar, sR) := by
        simp [beq_eq_false_iff_ne.mpr hwNeR, hRS]
      obtain ⟨rfl, rD, hrD, evBodyD⟩ := hCont _ _ restBs sR vR (he.cons (.field wf)) hRS' hsR hdR evBody
      exact ⟨rD, hD, ⟨rfl, rfl, hrD⟩, .letValue evWD hmWD (by simpa using evBodyD)⟩)
    ev
  exact ⟨rfl, rD, hrD, evD⟩

/-- 8. Forward lockstep: `IxCodec::read_addr32` → `vCodecQual d "read_addr32"` (0 `.store`s). -/
theorem vCodec_read_addr32_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F}
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalFnN wS dSub "IxCodec::read_addr32" [sPtr] hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalFnN wD dSub (vCodecQual d "read_addr32") [vD] hD rD hD := by
  have hfn := codecWorld_fn_read_addr32 hCodecS
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
  have hprepD := vCodecWorld_prep_read_addr32 hVC vD
  have henv0 : CodecEnvRel d hS hD [("s", sPtr)] [("s", vD)] := CodecEnvRel.nil.cons (.stream hs hd)
  obtain ⟨rfl, rD, hrD, evD⟩ :=
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "s") (wVar := "_w0") (restVar := "_s1")
      (by decide) (by decide) (by decide) (by simp) henv0 hs hd
    (fun _ _ _ _ _ he1 h1 hs1 hd1 ev1 =>
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "_s1") (wVar := "_w1") (restVar := "_s2")
      (by decide) (by decide) (by decide) h1 he1 hs1 hd1
    (fun _ _ _ _ _ he2 h2 hs2 hd2 ev2 =>
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "_s2") (wVar := "_w2") (restVar := "_s3")
      (by decide) (by decide) (by decide) h2 he2 hs2 hd2
    (fun _ _ _ _ _ he3 h3 hs3 hd3 ev3 =>
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "_s3") (wVar := "_w3") (restVar := "_s4")
      (by decide) (by decide) (by decide) h3 he3 hs3 hd3
    (fun _ _ _ _ _ he4 h4 hs4 hd4 ev4 =>
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "_s4") (wVar := "_w4") (restVar := "_s5")
      (by decide) (by decide) (by decide) h4 he4 hs4 hd4
    (fun _ _ _ _ _ he5 h5 hs5 hd5 ev5 =>
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "_s5") (wVar := "_w5") (restVar := "_s6")
      (by decide) (by decide) (by decide) h5 he5 hs5 hd5
    (fun _ _ _ _ _ he6 h6 hs6 hd6 ev6 =>
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "_s6") (wVar := "_w6") (restVar := "_s7")
      (by decide) (by decide) (by decide) h6 he6 hs6 hd6
    (fun _ _ _ _ _ he7 h7 hs7 hd7 ev7 =>
    popWord4_fwd_step fc hneCtor hCodecS.base hu8 (curVar := "_s7") (wVar := "_w7") (restVar := "_s8")
      (by decide) (by decide) (by decide) h7 he7 hs7 hd7
    (fun _ _ _ _ _ he8 _ _ _ ev8 => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map, Nat.cast_one] at ev8
      obtain ⟨_, _, _, _, _, rfl, e1, eArr, eS⟩ := evalExprN_tuple3_inv_sb ev8
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      cases eArr with
      | array haA =>
        cases haA with | cons a0 r0 =>
        cases r0 with | cons a1 r1 =>
        cases r1 with | cons a2 r2 =>
        cases r2 with | cons a3 r3 =>
        cases r3 with | cons a4 r4 =>
        cases r4 with | cons a5 r5 =>
        cases r5 with | cons a6 r6 =>
        cases r6 with | cons a7 r7 =>
        cases r7
        obtain ⟨hf0, rfl⟩ := Backward.evalExprN_var_inv a0
        obtain ⟨hf1, rfl⟩ := Backward.evalExprN_var_inv a1
        obtain ⟨hf2, rfl⟩ := Backward.evalExprN_var_inv a2
        obtain ⟨hf3, rfl⟩ := Backward.evalExprN_var_inv a3
        obtain ⟨hf4, rfl⟩ := Backward.evalExprN_var_inv a4
        obtain ⟨hf5, rfl⟩ := Backward.evalExprN_var_inv a5
        obtain ⟨hf6, rfl⟩ := Backward.evalExprN_var_inv a6
        obtain ⟨hf7, rfl⟩ := Backward.evalExprN_var_inv a7
        obtain ⟨hfS, rfl⟩ := Backward.evalExprN_var_inv eS
        obtain ⟨d0, hd0, hr0⟩ := he8.find?_fwd (by decide) hf0
        obtain ⟨d1, hd1, hr1⟩ := he8.find?_fwd (by decide) hf1
        obtain ⟨d2, hd2, hr2⟩ := he8.find?_fwd (by decide) hf2
        obtain ⟨d3, hd3, hr3⟩ := he8.find?_fwd (by decide) hf3
        obtain ⟨d4, hd4, hr4⟩ := he8.find?_fwd (by decide) hf4
        obtain ⟨d5, hd5, hr5⟩ := he8.find?_fwd (by decide) hf5
        obtain ⟨d6, hd6, hr6⟩ := he8.find?_fwd (by decide) hf6
        obtain ⟨d7, hd7, hr7⟩ := he8.find?_fwd (by decide) hf7
        obtain ⟨dS, hdS, hrS⟩ := he8.find?_fwd (by decide) hfS
        exact ⟨rfl, _,
          .tuple (.cons (.field _) (.cons (.tuple (.cons hr0 (.cons hr1 (.cons hr2
            (.cons hr3 (.cons hr4 (.cons hr5 (.cons hr6 (.cons hr7 .nil))))))))) (.cons hrS .nil))),
          .tuple (.cons .literal (.cons (.array (.cons (.var hd0) (.cons (.var hd1) (.cons (.var hd2)
            (.cons (.var hd3) (.cons (.var hd4) (.cons (.var hd5) (.cons (.var hd6)
              (.cons (.var hd7) .nil))))))))) (.cons (.var hdS) .nil)))⟩) ev7) ev6) ev5) ev4) ev3) ev2) ev1) body
  exact ⟨rfl, rD, hrD, EvalFnN.intro hprepD evD⟩

private theorem failSkip_fwd_sb {wS wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {c0 : F} {rS : SourceValue F}
    (henv : CodecEnvRel d hS hD locS locD)
    (ev : EvalExprN wS depth [] locS (.tuple [.literal c0, .var "s"]) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD depth [] locD (.tuple [.literal c0, .var "s"]) hD rD hD := by
  obtain ⟨_, _, _, rfl, e0, eS⟩ := evalExprN_tuple2_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨hfS, rfl⟩ := Backward.evalExprN_var_inv eS
  obtain ⟨vD, hfD, hrS⟩ := henv.find?_fwd (by decide) hfS
  exact ⟨rfl, _, .tuple (.cons (.field _) (.cons hrS .nil)),
      .tuple (.cons .literal (.cons (.var hfD) .nil))⟩

/-- Shared helper for arms `1..7` of `vCodec_skip_bytes_n_fwd`. -/
private theorem skipArm_fwd_sb (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} {depth : Nat} (hneCtor : d.nilCtor ≠ d.consCtor)
    {bVars : List String} {x : F} {bs : List UInt8} {sPtr vD rS : SourceValue F}
    {hS hS' hD : Heap F}
    (hvars : popVarsOk bVars "rest" = true)
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (ev : EvalExprN wS depth [] [("n", .field x), ("s", sPtr)]
      (elabNatExpr (popSBytesE (.tuple [litE 0, vE "s"]) bVars (vE "s") "rest"
        (.tuple [litE 1, vE "rest"]))) hS rS hS') :
    hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
      EvalExprN wD depth [] [("n", .field x), ("s", vD)]
        (popDBytesF d (.tuple [.literal 0, .var "s"]) bVars (.var "s") "rest"
          (.tuple [.literal 1, .var "rest"])) hD rD hD := by
  have henv0 : CodecEnvRel d hS hD [("n", .field x), ("s", sPtr)] [("n", .field x), ("s", vD)] :=
    CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field x)
  obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor
    (bVars := bVars) (curVar := "s") (restVar := "rest")
    (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
    (by decide) hvars (by simp) henv0 hs hd
    (fun lS lD he _ eF => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at eF
      obtain ⟨rfl, rD, hr, eFD⟩ := failSkip_fwd_sb (wD := wD) he eF
      have eFD' : EvalExprN wD depth [] lD (.tuple [.literal 0, .var "s"]) hD rD hD := by
        simpa [Nat.cast_zero] using eFD
      exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD'⟩)
    (fun lS lD _ _ _ _ _ _ _ _ hRS hRD hsR hdR evC => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, _, _, rfl, e1, eR⟩ := evalExprN_tuple2_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
      exact ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons (.stream hsR hdR) .nil))⟩,
        by simpa [Nat.cast_one] using
            EvalExprN.tuple (.cons (.literal (x := ((1 : Nat) : F))) (.cons (.var hRD) .nil))⟩)
    ev
  exact ⟨rfl, rD, hrD, evD⟩

/-- 9. Forward lockstep: `IxCodec::skip_bytes_n` → `vCodecQual d "skip_bytes_n"` (0 `.store`s,
exact depth `dSub`, strong induction on `dSub`). -/
theorem vCodec_skip_bytes_n_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS) (hVC : VCodecWorld wD d) :
    ∀ (dSub : Nat) {x : F} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F},
      ByteStreamRel hS bs sPtr →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
      EvalFnN wS dSub "IxCodec::skip_bytes_n" [.field x, sPtr] hS rS hS' →
      hS' = hS ∧ ∃ rD, CodecValRel d hS hD rS rD ∧
        EvalFnN wD dSub (vCodecQual d "skip_bytes_n") [.field x, vD] hD rD hD := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro x bs sPtr vD rS hS hS' hD hs hd ev
    have hfn := codecWorld_fn_skip_bytes_n hCodecS
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
    have hprepD := vCodecWorld_prep_skip_bytes_n hVC (.field x) vD
    simp only [CodecPrimSpec.codecSkipBytesNBody, matchE, vE, litE, subE, callE, elabNatExpr,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
    have henv0 : CodecEnvRel d hS hD [("n", .field x), ("s", sPtr)] [("n", .field x), ("s", vD)] :=
      CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field x)
    have evND : EvalExprN wD dSub [] [("n", .field x), ("s", vD)] (.var "n") hD (.field x) hD := .var (by simp)
    -- Helper: extract arm match equality or inequality
    have stepLit : ∀ {k : Nat} {a : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
        {bsM armS},
        SourceSemantics.selectArm wS [] hS (.field x) ((.literal (k : F), a) :: rest) = .ok (some (bsM, armS)) →
        (x = (k : F) ∧ bsM = [] ∧ armS = a) ∨
        (x ≠ (k : F) ∧ SourceSemantics.selectArm wS [] hS (.field x) rest = .ok (some (bsM, armS))) := by
      intro k a rest bsM armS hs'
      rcases Blake3Spec.selectArm_cons_inv hs' with ⟨hm, rfl⟩ | ⟨hno, hr⟩
      · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
        split at hm; swap; · cases hm
        next heq => simp only [Except.ok.injEq, Option.some.injEq] at hm; exact Or.inl ⟨heq.symm, hm.symm, rfl⟩
      · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno
        have hne : x ≠ (k : F) := by split at hno <;> [simp_all; exact Ne.symm ‹_›]
        exact Or.inr ⟨hne, hr⟩
    rcases stepLit hsel with ⟨rfl, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · rw [List.nil_append] at evArm
      obtain ⟨_, _, _, rfl, e1, eS⟩ := evalExprN_tuple2_inv_sb evArm
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
      have evArmD : EvalExprN wD dSub [] [("n", .field ((0 : Nat) : F)), ("s", vD)]
          (.tuple [.literal 1, .var "s"]) hD (.tuple [.field 1, vD]) hD :=
        .tuple (.cons .literal (.cons (.var (by simp)) .nil))
      refine ⟨rfl, _, .tuple (.cons (.field _) (.cons (.stream hs hd) .nil)),
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ (by simpa [Nat.cast_one] using evArmD))⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel1 with ⟨rfl, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := skipArm_fwd_sb fc hneCtor (bVars := ["b0"]) (by decide) hs hd evArm
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel2 with ⟨rfl, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := skipArm_fwd_sb fc hneCtor (bVars := ["b0", "b1"]) (by decide) hs hd evArm
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel3 with ⟨rfl, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := skipArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2"]) (by decide) hs hd evArm
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel4 with ⟨rfl, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := skipArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3"]) (by decide) hs hd evArm
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel5 with ⟨rfl, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := skipArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3", "b4"]) (by decide) hs hd evArm
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel6 with ⟨rfl, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := skipArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"]) (by decide) hs hd evArm
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel7 with ⟨rfl, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · rw [List.nil_append] at evArm
      obtain ⟨rfl, rD, hrD, evD⟩ := skipArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]) (by decide) hs hd evArm
      refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, hne6.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    · -- Wildcard: pop 8 + recursive skip_bytes_n(n - 8, r8)
      rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
        rw [List.nil_append] at evArm
        obtain ⟨rD, _, ⟨rfl, rfl, hrD⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor (wD := wD)
          (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"])
          (curVar := "s") (restVar := "r8")
          (failD := .tuple [.literal 0, .var "s"])
          (contD := .letValue (.tuple [.bind "ok", .bind "rest"])
            (.call (vCodecQual d "skip_bytes_n") (some [])
              [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"])
            (.matchValue (.var "ok")
              [ (.literal 1, .tuple [.literal 1, .var "rest"])
              , (.wildcard, .tuple [.literal 0, .var "s"]) ]))
          (P := fun hS1 hD1 r1 r2 => hS1 = hS ∧ hD = hD1 ∧ CodecValRel d hS hD r1 r2)
          (by decide) (by decide) (by simp) henv0 hs hd
          (fun lS lD he _ eF => by
            simp only [elabNatExpr, Aiur.Generic.Expr.map, List.map] at eF
            obtain ⟨rfl, rD, hr, eFD⟩ := failSkip_fwd_sb (wD := wD) he eF
            have eFD' : EvalExprN wD dSub [] lD (.tuple [.literal 0, .var "s"]) hD rD hD := by
              simpa [Nat.cast_zero] using eFD
            exact ⟨rD, hD, ⟨rfl, rfl, hr⟩, eFD'⟩)
          (fun lS lD _ _ sR vR _ he _ hPres hRS hRD hsR hdR evC => by
            have hNS : lS.find? (·.1 == "n") = some ("n", .field x) := by
              rw [hPres "n" (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by decide)]
              simp
            obtain ⟨_, hND, hrN⟩ := he.find?_fwd (by decide) hNS
            rw [hrN.field_inv_fwd] at hND
            simp only [elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evC
            cases evC with
            | letValue evRec hmTup evM =>
              obtain ⟨d1, vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
              obtain ⟨_, _, _, eNv, e8, hopSub⟩ := Backward.evalExprN_binary_inv eSub
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hNS eNv
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
              simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR8
              obtain ⟨rfl, vRecD, hrRec, calRecD⟩ := ih d1 hlt hsR hdR calRec
              cases hrRec with
              | field _ => simp [World.matchPattern, matchPatternWith] at hmTup
              | stream hsR0 _ => cases hsR0 <;> simp [World.matchPattern, matchPatternWith] at hmTup
              | tuple items =>
                rcases items with _ | ⟨hrOk, _ | ⟨hrRest, _ | _⟩⟩
                all_goals try (simp [World.matchPattern, matchPatternWith] at hmTup)
                rename_i vOkS vOkD vRestS vRestD
                simp [matchPatternWith, matchListWith, bind, Except.bind, pure,
                  Except.pure] at hmTup
                subst hmTup
                have hmTupD : wD.matchPattern [] hD (.tuple [.bind "ok", .bind "rest"]) (.tuple [vOkD, vRestD]) =
                    .ok (some [("ok", vOkD), ("rest", vRestD)]) := by
                  simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                    pure, Except.pure]
                have evRecD : EvalExprN wD dSub [] lD
                    (.call (vCodecQual d "skip_bytes_n") (some [])
                      [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"])
                    hD (.tuple [vOkD, vRestD]) hD :=
                  .call hlt (.cons (.binary (.var hND) .literal rfl) (.cons (.var hRD) .nil)) calRecD
                have he2 : CodecEnvRel d _ hD
                    (("ok", vOkS) :: ("rest", vRestS) :: lS) (("ok", vOkD) :: ("rest", vRestD) :: lD) :=
                  (he.cons hrRest).cons hrOk
                obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                cases hrOk with
                | field okF =>
                  rcases Blake3Spec.selectArm_cons_inv hselM with ⟨hm1, rfl⟩ | ⟨hno1, hselMW⟩
                  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1
                    split at hm1; swap; · cases hm1
                    next hok1 =>
                    simp only [Except.ok.injEq, Option.some.injEq] at hm1; subst hm1
                    rw [List.nil_append] at evArmM
                    obtain ⟨_, _, _, rfl, e1, eR⟩ := evalExprN_tuple2_inv_sb evArmM
                    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
                    subst hok1
                    have evArmMD : EvalExprN wD dSub []
                        (("ok", .field 1) :: ("rest", vRestD) :: lD)
                        (.tuple [.literal 1, .var "rest"]) hD (.tuple [.field 1, vRestD]) hD :=
                      .tuple (.cons .literal (.cons (.var (by simp)) .nil))
                    refine ⟨_, hD, ⟨rfl, rfl, .tuple (.cons (.field _) (.cons hrRest .nil))⟩,
                      .letValue evRecD hmTupD (evalExprN_matchValue_nil_sb
                        (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD (.field 1) hD) ?_
                        (by simpa [Nat.cast_one] using evArmMD))⟩
                    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
                  · rcases Blake3Spec.selectArm_cons_inv hselMW with ⟨hmMW, rfl⟩ | ⟨_, hselME⟩
                    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                        Except.ok.injEq, Option.some.injEq] at hmMW; subst hmMW
                      rw [List.nil_append] at evArmM
                      obtain ⟨rfl, rD, hrD, evFD⟩ := failSkip_fwd_sb (wD := wD) he2 evArmM
                      have hne1 : okF ≠ 1 := by
                        simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno1
                        split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
                      refine ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
                        .letValue evRecD hmTupD (evalExprN_matchValue_nil_sb
                          (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD (.field okF) hD) ?_
                          (by simpa [Nat.cast_zero] using evFD))⟩
                      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                        hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
                    · exact False.elim (Blake3Spec.selectArm_nil_inv hselME)
                | tuple hItems =>
                  rename_i xsOk ysOk
                  rcases Blake3Spec.selectArm_cons_inv hselM with ⟨hm1, _⟩ | ⟨_, hselMW⟩
                  · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm1
                  · rcases Blake3Spec.selectArm_cons_inv hselMW with ⟨hmMW, rfl⟩ | ⟨_, hselME⟩
                    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                        Except.ok.injEq, Option.some.injEq] at hmMW; subst hmMW
                      rw [List.nil_append] at evArmM
                      obtain ⟨rfl, rD, hrD, evFD⟩ := failSkip_fwd_sb (wD := wD) he2 evArmM
                      refine ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
                        .letValue evRecD hmTupD (evalExprN_matchValue_nil_sb
                          (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD (.tuple ysOk) hD) ?_
                          (by simpa [Nat.cast_zero] using evFD))⟩
                      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
                    · exact False.elim (Blake3Spec.selectArm_nil_inv hselME)
                | stream hsOk hdOk =>
                  rcases Blake3Spec.selectArm_cons_inv hselM with ⟨hm1, _⟩ | ⟨_, hselMW⟩
                  · cases hsOk <;> simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm1
                  · rcases Blake3Spec.selectArm_cons_inv hselMW with ⟨hmMW, rfl⟩ | ⟨_, hselME⟩
                    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                        Except.ok.injEq, Option.some.injEq] at hmMW; subst hmMW
                      rw [List.nil_append] at evArmM
                      obtain ⟨rfl, rD, hrD, evFD⟩ := failSkip_fwd_sb (wD := wD) he2 evArmM
                      refine ⟨rD, hD, ⟨rfl, rfl, hrD⟩,
                        .letValue evRecD hmTupD (evalExprN_matchValue_nil_sb
                          (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD vOkD hD) ?_
                          (by simpa [Nat.cast_zero] using evFD))⟩
                      cases hdOk <;> simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
                    · exact False.elim (Blake3Spec.selectArm_nil_inv hselME))
          evArm
        refine ⟨rfl, rD, hrD, EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, hne6.symm, hne7.symm,
          bind, Except.bind, pure, Except.pure, ↓reduceIte]
      · exact False.elim (Blake3Spec.selectArm_nil_inv hselE)

private theorem evalExprN_streamNilE_inv {wS : World F} {depth : Nat} {locS : Environment F Nat}
    {hS hS' : Heap F} {v : SourceValue F}
    (ev : EvalExprN wS depth [] locS (elabNatExpr streamNilE) hS v hS') :
    Heap.Extends hS hS' ∧ ByteStreamRel hS' [] v := by
  simp only [streamNilE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨vNode, _, evC, rfl, rfl⟩ := Backward.evalExprN_store_inv ev
  cases evC with
  | construct ha =>
    cases ha
    have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum :=
      Blake3Spec.byteStreamEnum_inst
    simp only [Value.type, hinst]
    exact ⟨Heap.Extends.snoc _ _, Aiur.RepLinkedList.nil (by simp)⟩

private theorem evalExprN_dataNilF_build {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {hD : Heap F} :
    EvalExprN wD depth [] locD (dataNilF d) hD (.construct (qualified d.enumName) d.nilCtor []) hD := by
  have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
    simp [instanceName, Instance.symbol]
  simpa [dataNilF, hinstD] using (EvalExprN.construct (world := wD) (d := depth) (types := [])
    (locals := locD) (before := hD) (name := qualified d.enumName) (typeArgs := some [])
    (ctor := d.nilCtor) .nil)

private theorem failSlice_fwd_sb {wS wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {bs : List UInt8}
    {sPtr vD rS : SourceValue F}
    (hsFindS : locS.find? (·.1 == "s") = some ("s", sPtr))
    (hsFindD : locD.find? (·.1 == "s") = some ("s", vD))
    (hs : ByteStreamRel hS bs sPtr)
    (_hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (hsh : ShadowHeap d hS hD)
    (ev : EvalExprN wS depth [] locS
      (elabNatExpr (.tuple [litE 0, streamNilE, vE "s"])) hS rS hS') :
    ∃ sNilS, rS = .tuple [.field 0, sNilS, sPtr] ∧
      Heap.Extends hS hS' ∧
      ByteStreamRel hS' [] sNilS ∧
      ShadowHeap d hS' hD ∧
      EvalExprN wD depth [] locD (.tuple [.literal 0, dataNilF d, .var "s"]) hD
        (.tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], vD]) hD := by
  simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map, Nat.cast_zero] at ev
  obtain ⟨_, _, _, _, _, rfl, e0, eNil, eS⟩ := evalExprN_tuple3_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨extS, hNilBS⟩ := evalExprN_streamNilE_inv eNil
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hsFindS eS
  exact ⟨_, rfl, extS, hNilBS, hsh.mono_opt extS,
    .tuple (.cons .literal (.cons evalExprN_dataNilF_build (.cons (.var hsFindD) .nil)))⟩

/-- Shared helper for arms `1..7` of `vCodec_read_bytes_slice_fwd` (preserves `ShadowHeap`!). -/
private theorem sliceArm_fwd_sb (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} {depth : Nat} (hneCtor : d.nilCtor ≠ d.consCtor)
    {bVars : List String} {x : F} {bs : List UInt8} {sPtr vD rS : SourceValue F}
    {hS hS' hD : Heap F}
    (hvars : popVarsOk bVars "rest" = true)
    (hsNotB : "s" ∉ bVars)
    (hsNotBR : ∀ b ∈ bVars, "s" ≠ b ++ "_r")
    (hs : ByteStreamRel hS bs sPtr)
    (hd : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD)
    (hsh : ShadowHeap d hS hD)
    (ev : EvalExprN wS depth [] [("n", .field x), ("s", sPtr)]
      (elabNatExpr (popSBytesE (.tuple [litE 0, streamNilE, vE "s"]) bVars (vE "s") "rest"
        (.tuple [litE 1, consSVarsE bVars streamNilE, vE "rest"]))) hS rS hS') :
    ∃ okF sSlS vSlD sResS vResD bsSl bsRes hD',
      rS = .tuple [.field okF, sSlS, sResS] ∧
      Heap.Extends hS hS' ∧ Heap.Extends hD hD' ∧
      ByteStreamRel hS' bsSl sSlS ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsSl vSlD ∧
      ByteStreamRel hS' bsRes sResS ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsRes vResD ∧
      ShadowHeap d hS' hD' ∧
      EvalExprN wD depth [] [("n", .field x), ("s", vD)]
        (popDBytesF d (.tuple [.literal 0, dataNilF d, .var "s"]) bVars (.var "s") "rest"
          (.tuple [.literal 1, consDVarsF d bVars (dataNilF d), .var "rest"])) hD
        (.tuple [.field okF, vSlD, vResD]) hD' := by
  have henv0 : CodecEnvRel d hS hD [("n", .field x), ("s", sPtr)] [("n", .field x), ("s", vD)] :=
    CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field x)
  obtain ⟨rD, hD', ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, rfl, rfl, extS, extD,
      hsSl, hdSl, hsRes, hdRes, hsh'⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor (wD := wD)
    (bVars := bVars) (curVar := "s") (restVar := "rest")
    (failD := .tuple [.literal 0, dataNilF d, .var "s"])
    (contD := .tuple [.literal 1, consDVarsF d bVars (dataNilF d), .var "rest"])
    (P := fun hS1 hD1 r1 r2 =>
      ∃ okF sSlS vSlD sResS vResD bsSl bsRes,
        r1 = .tuple [.field okF, sSlS, sResS] ∧ r2 = .tuple [.field okF, vSlD, vResD] ∧
        Heap.Extends hS hS1 ∧ Heap.Extends hD hD1 ∧
        ByteStreamRel hS1 bsSl sSlS ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD1 bsSl vSlD ∧
        ByteStreamRel hS1 bsRes sResS ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD1 bsRes vResD ∧
        ShadowHeap d hS1 hD1)
    (by decide) hvars (by simp) henv0 hs hd
    (fun lS lD he hPres eF => by
      have hsFS : lS.find? (·.1 == "s") = some ("s", sPtr) := by
        rw [hPres "s" hsNotB hsNotBR (by decide)]; simp
      obtain ⟨vD', hsFD, hrS⟩ := he.find?_fwd (by decide) hsFS
      have hd' := hrS.stream_inv_fwd fc hs
      obtain ⟨sNilS, rfl, extS, hNilBS, hsh', eFD⟩ := failSlice_fwd_sb (wD := wD) hsFS hsFD hs hd' hsh eF
      exact ⟨_, hD, ⟨0, sNilS, _, sPtr, vD', [], bs, rfl, rfl, extS, Heap.Extends.refl _,
        hNilBS, .nil, hs.mono extS, hd', hsh'⟩, eFD⟩)
    (fun lS lD popped restBs sR vR _ _ hBinds _ hRS hRD hsR hdR evC => by
      simp only [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map, Nat.cast_one] at evC
      obtain ⟨_, _, _, _, _, rfl, e1, eCons, eR⟩ := evalExprN_tuple3_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      have hBindsS : List.Forall₂ (fun nm b => lS.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
          bVars popped := hBinds.imp (fun _ _ h => h.1)
      have hBindsD : List.Forall₂ (fun nm b => lD.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
          bVars popped := hBinds.imp (fun _ _ h => h.2)
      obtain ⟨hTailS, sNil, evNilS, extTailS, hBSFn⟩ :=
        evalExprN_consSVarsE_inv (tailBs := []) hBindsS eCons
      obtain ⟨extNilS, hNilBS⟩ := evalExprN_streamNilE_inv evNilS
      have hPopBS : ByteStreamRel _ (popped ++ []) _ := hBSFn hNilBS
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR
      have extAllS := extNilS.trans extTailS
      obtain ⟨vSliceD, hD', extD, hSliceDL, hsh', evConsD⟩ :=
        evalExprN_consDVarsF_shadow hBindsD hPopBS evalExprN_dataNilF_build .nil (hsh.mono_opt extAllS)
      exact ⟨_, hD', ⟨1, _, vSliceD, sR, vR, popped ++ [], restBs, rfl, rfl,
        extAllS, extD, hPopBS, hSliceDL, hsR.mono extAllS, hdR.mono extD, hsh'⟩,
        .tuple (.cons .literal (.cons evConsD (.cons (.var hRD) .nil)))⟩)
    ev
  exact ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD,
    hsSl, hdSl, hsRes, hdRes, hsh', evD⟩

/-- 10. Forward lockstep: `IxCodec::read_bytes_slice` → `vCodecQual d "read_bytes_slice"`
(exact depth `dSub`, preserving both output streams and `ShadowHeap` via `ShadowHeap.snoc_orig_byteList`!). -/
theorem vCodec_read_bytes_slice_fwd (fc : FieldCompatible F) {wS wD : World F}
    {d : DataByteListDesc} (hneCtor : d.nilCtor ≠ d.consCtor)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS) (hVC : VCodecWorld wD d) :
    ∀ (dSub : Nat) {x : F} {bs : List UInt8} {sPtr vD rS : SourceValue F} {hS hS' hD : Heap F},
      ByteStreamRel hS bs sPtr →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
      ShadowHeap d hS hD →
      EvalFnN wS dSub "IxCodec::read_bytes_slice" [.field x, sPtr] hS rS hS' →
      ∃ okF sSlS vSlD sResS vResD bsSl bsRes hD',
        rS = .tuple [.field okF, sSlS, sResS] ∧
        Heap.Extends hS hS' ∧ Heap.Extends hD hD' ∧
        ByteStreamRel hS' bsSl sSlS ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsSl vSlD ∧
        ByteStreamRel hS' bsRes sResS ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsRes vResD ∧
        ShadowHeap d hS' hD' ∧
        EvalFnN wD dSub (vCodecQual d "read_bytes_slice") [.field x, vD] hD
          (.tuple [.field okF, vSlD, vResD]) hD' := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro x bs sPtr vD rS hS hS' hD hs hd hsh ev
    have hfn := codecWorld_fn_read_bytes_slice hCodecS
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
    have hprepD := vCodecWorld_prep_read_bytes_slice hVC (.field x) vD
    simp only [CodecPrimSpec.codecReadBytesSliceBody, matchE, vE, litE, subE, callE, elabNatExpr,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
    have henv0 : CodecEnvRel d hS hD [("n", .field x), ("s", sPtr)] [("n", .field x), ("s", vD)] :=
      CodecEnvRel.nil.cons (.stream hs hd) |>.cons (.field x)
    have evND : EvalExprN wD dSub [] [("n", .field x), ("s", vD)] (.var "n") hD (.field x) hD := .var (by simp)
    have stepLit : ∀ {k : Nat} {a : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
        {bsM armS},
        SourceSemantics.selectArm wS [] hS (.field x) ((.literal (k : F), a) :: rest) = .ok (some (bsM, armS)) →
        (x = (k : F) ∧ bsM = [] ∧ armS = a) ∨
        (x ≠ (k : F) ∧ SourceSemantics.selectArm wS [] hS (.field x) rest = .ok (some (bsM, armS))) := by
      intro k a rest bsM armS hs'
      rcases Blake3Spec.selectArm_cons_inv hs' with ⟨hm, rfl⟩ | ⟨hno, hr⟩
      · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
        split at hm; swap; · cases hm
        next heq => simp only [Except.ok.injEq, Option.some.injEq] at hm; exact Or.inl ⟨heq.symm, hm.symm, rfl⟩
      · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno
        have hne : x ≠ (k : F) := by split at hno <;> [simp_all; exact Ne.symm ‹_›]
        exact Or.inr ⟨hne, hr⟩
    rcases stepLit hsel with ⟨rfl, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · rw [List.nil_append] at evArm
      obtain ⟨_, _, _, _, _, rfl, e1, eNil, eS⟩ := evalExprN_tuple3_inv_sb evArm
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨extS, hNilBS⟩ := evalExprN_streamNilE_inv eNil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
      have evArmD : EvalExprN wD dSub [] [("n", .field ((0 : Nat) : F)), ("s", vD)]
          (.tuple [.literal 1, dataNilF d, .var "s"]) hD
          (.tuple [.field 1, .construct (qualified d.enumName) d.nilCtor [], vD]) hD :=
        .tuple (.cons .literal (.cons evalExprN_dataNilF_build (.cons (.var (by simp)) .nil)))
      refine ⟨1, _, _, sPtr, vD, [], bs, hD, by simp, extS, Heap.Extends.refl _,
        hNilBS, .nil, hs.mono extS, hd, hsh.mono_opt extS,
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evArmD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel1 with ⟨rfl, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · rw [List.nil_append] at evArm
      obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh', evD⟩ :=
        sliceArm_fwd_sb fc hneCtor (bVars := ["b0"]) (by decide) (by decide) (by intro b hb; simp at hb; subst hb; decide) hs hd hsh evArm
      refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh',
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel2 with ⟨rfl, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · rw [List.nil_append] at evArm
      obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh', evD⟩ :=
        sliceArm_fwd_sb fc hneCtor (bVars := ["b0", "b1"]) (by decide) (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl <;> decide) hs hd hsh evArm
      refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh',
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel3 with ⟨rfl, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · rw [List.nil_append] at evArm
      obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh', evD⟩ :=
        sliceArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2"]) (by decide) (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl <;> decide) hs hd hsh evArm
      refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh',
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel4 with ⟨rfl, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · rw [List.nil_append] at evArm
      obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh', evD⟩ :=
        sliceArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3"]) (by decide) (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl <;> decide) hs hd hsh evArm
      refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh',
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel5 with ⟨rfl, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · rw [List.nil_append] at evArm
      obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh', evD⟩ :=
        sliceArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3", "b4"]) (by decide) (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide) hs hd hsh evArm
      refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh',
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel6 with ⟨rfl, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · rw [List.nil_append] at evArm
      obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh', evD⟩ :=
        sliceArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"]) (by decide) (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hs hd hsh evArm
      refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh',
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    rcases stepLit hsel7 with ⟨rfl, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · rw [List.nil_append] at evArm
      obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh', evD⟩ :=
        sliceArm_fwd_sb fc hneCtor (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]) (by decide) (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hs hd hsh evArm
      refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD, hsSl, hdSl, hsRes, hdRes, hsh',
        EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
      simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, hne6.symm, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
    · -- Wildcard: pop 8 + recursive read_bytes_slice(n - 8, r8) + cons 8
      rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
        rw [List.nil_append] at evArm
        obtain ⟨rD, hD', ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, rfl, rfl, extS, extD,
            hsSl, hdSl, hsRes, hdRes, hsh'⟩, evD⟩ := evalExprN_popBytes_fwd fc hneCtor (wD := wD)
          (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"])
          (curVar := "s") (restVar := "r8")
          (failD := .tuple [.literal 0, dataNilF d, .var "s"])
          (contD := .letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
            (.call (vCodecQual d "read_bytes_slice") (some [])
              [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"])
            (.matchValue (.var "ok")
              [ (.literal 1,
                  .tuple [.literal 1,
                    consDVarsF d ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "tl"),
                    .var "rest"])
              , (.wildcard, .tuple [.literal 0, .var "tl", .var "s"]) ]))
          (P := fun hS1 hD1 r1 r2 =>
            ∃ okF sSlS vSlD sResS vResD bsSl bsRes,
              r1 = .tuple [.field okF, sSlS, sResS] ∧ r2 = .tuple [.field okF, vSlD, vResD] ∧
              Heap.Extends hS hS1 ∧ Heap.Extends hD hD1 ∧
              ByteStreamRel hS1 bsSl sSlS ∧
              DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD1 bsSl vSlD ∧
              ByteStreamRel hS1 bsRes sResS ∧
              DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD1 bsRes vResD ∧
              ShadowHeap d hS1 hD1)
          (by decide) (by decide) (by simp) henv0 hs hd
          (fun lS lD he hPres eF => by
            have hsFS : lS.find? (·.1 == "s") = some ("s", sPtr) := by
              rw [hPres "s" (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by decide)]
              simp
            obtain ⟨vD', hsFD, hrS⟩ := he.find?_fwd (by decide) hsFS
            have hd' := hrS.stream_inv_fwd fc hs
            obtain ⟨sNilS, hrS1, extS, hNilBS, hsh', eFD⟩ := failSlice_fwd_sb (wD := wD) hsFS hsFD hs hd' hsh eF
            exact ⟨_, hD, ⟨0, sNilS, _, sPtr, vD', [], bs, hrS1, rfl, extS, Heap.Extends.refl _,
              hNilBS, .nil, hs.mono extS, hd', hsh'⟩, eFD⟩)
          (fun lS lD popped _ sR vR _ he hBinds hPres hRS hRD hsR hdR evC => by
            have hNS : lS.find? (·.1 == "n") = some ("n", .field x) := by
              rw [hPres "n" (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by decide)]
              simp
            have hsFS : lS.find? (·.1 == "s") = some ("s", sPtr) := by
              rw [hPres "s" (by decide) (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by decide)]
              simp
            obtain ⟨_, hND, hrN⟩ := he.find?_fwd (by decide) hNS
            rw [hrN.field_inv_fwd] at hND
            obtain ⟨vD', hsFD, hrS0⟩ := he.find?_fwd (by decide) hsFS
            have hd' := hrS0.stream_inv_fwd fc hs
            simp only [elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evC
            cases evC with
            | letValue evRec hmTup evM =>
              obtain ⟨d1, vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
              obtain ⟨_, _, _, eNv, e8, hopSub⟩ := Backward.evalExprN_binary_inv eSub
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hNS eNv
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
              simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRS eR8
              obtain ⟨okF, sSl1, vSl1, sRes1, vRes1, bsSl1, bsRes1, hD1, rfl,
                extS1, extD1, hsSl1, hdSl1, hsRes1, hdRes1, hsh1, calRecD⟩ := ih d1 hlt hsR hdR hsh calRec
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
              subst hmTup
              have hmTupD : wD.matchPattern [] hD1
                  (.tuple [.bind "ok", .bind "tl", .bind "rest"])
                  (.tuple [.field okF, vSl1, vRes1]) =
                  .ok (some [("ok", .field okF), ("tl", vSl1), ("rest", vRes1)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                  pure, Except.pure]
              have evRecD : EvalExprN wD dSub [] lD
                  (.call (vCodecQual d "read_bytes_slice") (some [])
                    [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"])
                  hD (.tuple [.field okF, vSl1, vRes1]) hD1 :=
                .call hlt (.cons (.binary (.var hND) .literal rfl) (.cons (.var hRD) .nil)) calRecD
              obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
              rcases Blake3Spec.selectArm_cons_inv hselM with ⟨hm1, rfl⟩ | ⟨hno1, hselMW⟩
              · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1
                split at hm1; swap; · cases hm1
                next hok1 =>
                simp only [Except.ok.injEq, Option.some.injEq] at hm1; subst hm1
                rw [List.nil_append] at evArmM
                obtain ⟨_, _, _, _, _, rfl, e1, eCons, eR⟩ := evalExprN_tuple3_inv_sb evArmM
                obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                have hBindsS2 : List.Forall₂ (fun nm b =>
                    (("ok", .field okF) :: ("tl", sSl1) :: ("rest", sRes1) :: lS).find? (·.1 == nm) =
                      some (nm, .field (b.toNat : F)))
                    ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] popped := by
                  rcases popped with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
                  all_goals try (have hlen := hBinds.length_eq; simp at hlen)
                  rcases hBinds with _ | ⟨⟨h0,_⟩, _ | ⟨⟨h1,_⟩, _ | ⟨⟨h2,_⟩, _ | ⟨⟨h3,_⟩,
                    _ | ⟨⟨h4,_⟩, _ | ⟨⟨h5,_⟩, _ | ⟨⟨h6,_⟩, _ | ⟨⟨h7,_⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
                  exact .cons (by simp [h0]) (.cons (by simp [h1]) (.cons (by simp [h2])
                    (.cons (by simp [h3]) (.cons (by simp [h4]) (.cons (by simp [h5])
                    (.cons (by simp [h6]) (.cons (by simp [h7]) .nil)))))))
                have hBindsD2 : List.Forall₂ (fun nm b =>
                    (("ok", .field okF) :: ("tl", vSl1) :: ("rest", vRes1) :: lD).find? (·.1 == nm) =
                      some (nm, .field (b.toNat : F)))
                    ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] popped := by
                  rcases popped with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
                  all_goals try (have hlen := hBinds.length_eq; simp at hlen)
                  rcases hBinds with _ | ⟨⟨_,h0⟩, _ | ⟨⟨_,h1⟩, _ | ⟨⟨_,h2⟩, _ | ⟨⟨_,h3⟩,
                    _ | ⟨⟨_,h4⟩, _ | ⟨⟨_,h5⟩, _ | ⟨⟨_,h6⟩, _ | ⟨⟨_,h7⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
                  exact .cons (by simp [h0]) (.cons (by simp [h1]) (.cons (by simp [h2])
                    (.cons (by simp [h3]) (.cons (by simp [h4]) (.cons (by simp [h5])
                    (.cons (by simp [h6]) (.cons (by simp [h7]) .nil)))))))
                obtain ⟨hTailS, sTl', evTlS, extConsS, hBSFn⟩ :=
                  evalExprN_consSVarsE_inv (tailBs := bsSl1) hBindsS2 eCons
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb (by simpa [elabNatExpr, Aiur.Generic.Expr.map] using evTlS) (by simp; rfl)
                have hPopBS := hBSFn hsSl1
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
                obtain ⟨vOutD, hD2, extConsD, hOutDL, hsh2, evConsD⟩ :=
                  evalExprN_consDVarsF_shadow hBindsD2 hPopBS
                    (.var (by simp) : EvalExprN wD dSub [] _ (.var "tl") hD1 vSl1 hD1) hdSl1
                    (hsh1.mono_opt extConsS)
                subst hok1
                have evArmMD : EvalExprN wD dSub []
                    (("ok", .field 1) :: ("tl", vSl1) :: ("rest", vRes1) :: lD)
                    (.tuple [.literal 1, consDVarsF d ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "tl"), .var "rest"])
                    hD1 (.tuple [.field 1, vOutD, vRes1]) hD2 :=
                  .tuple (.cons .literal (.cons evConsD (.cons (.var (by simp)) .nil)))
                refine ⟨_, hD2, ⟨1, _, vOutD, sRes1, vRes1, popped ++ bsSl1, bsRes1, by simp, rfl,
                  extS1.trans extConsS, extD1.trans extConsD,
                  hPopBS, hOutDL, hsRes1.mono extConsS, hdRes1.mono extConsD, hsh2⟩,
                  .letValue evRecD hmTupD (evalExprN_matchValue_nil_sb
                    (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD1 (.field 1) hD1) ?_ evArmMD)⟩
                simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
              · rcases Blake3Spec.selectArm_cons_inv hselMW with ⟨hmMW, rfl⟩ | ⟨_, hselME⟩
                · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                    Except.ok.injEq, Option.some.injEq] at hmMW; subst hmMW
                  rw [List.nil_append] at evArmM
                  obtain ⟨_, _, _, _, _, rfl, e0, eTl, eS⟩ := evalExprN_tuple3_inv_sb evArmM
                  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eTl (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp [hsFS]; rfl)
                  have hne1 : okF ≠ 1 := by
                    simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno1
                    split at hno1 <;> [simp_all; exact Ne.symm ‹_›]
                  have evArmMD : EvalExprN wD dSub []
                      (("ok", .field okF) :: ("tl", vSl1) :: ("rest", vRes1) :: lD)
                      (.tuple [.literal 0, .var "tl", .var "s"]) hD1
                      (.tuple [.field 0, vSl1, vD']) hD1 :=
                    .tuple (.cons .literal (.cons (.var (by simp)) (.cons (.var (by simp [hsFD])) .nil)))
                  refine ⟨_, hD1, ⟨0, sSl1, vSl1, sPtr, vD', bsSl1, bs, by simp, rfl,
                    extS1, extD1, hsSl1, hdSl1, hs.mono extS1, hd'.mono extD1, hsh1⟩,
                    .letValue evRecD hmTupD (evalExprN_matchValue_nil_sb
                      (.var (by simp) : EvalExprN wD dSub [] _ (.var "ok") hD1 (.field okF) hD1) ?_ evArmMD)⟩
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                    hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
                · exact False.elim (Blake3Spec.selectArm_nil_inv hselME))
          evArm
        refine ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hD', rfl, extS, extD,
          hsSl, hdSl, hsRes, hdRes, hsh',
          EvalFnN.intro hprepD (evalExprN_matchValue_nil_sb evND ?_ evD)⟩
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          hne0.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, hne6.symm, hne7.symm,
          bind, Except.bind, pure, Except.pure, ↓reduceIte]
      · exact False.elim (Blake3Spec.selectArm_nil_inv hselE)

/-! ### 2.3 Backward `TVR` Soundness of All 10 Virtual `DataByteList` `IxCodec` Mirrors
(Works on arbitrary `DataByteListLayout` `List Nat` tails without traversing untouched tails!) -/

/-- Exact `List Nat` view of a `Fir.Val` byte list up to `CtorKey` (matches `Wire.ByteList`). -/
inductive FirNatListVal (kNil kCons : IxCC.Key.CtorKey) : List Nat → Val → Prop where
  | nil {c : CtorInfo} (hk : c.key = kNil) : FirNatListVal kNil kCons [] (.ctor c [])
  | cons {c : CtorInfo} (hk : c.key = kCons) {n : Nat} {ns : List Nat} {tl : Val}
      (htl : FirNatListVal kNil kCons ns tl) :
      FirNatListVal kNil kCons (n :: ns) (.ctor c [.lit (.nat n), tl])

/-- Canonical `Fir.Val` list built from `List Nat` using `(cNil, cCons)`. -/
def firNatByteList (cNil cCons : CtorInfo) : List Nat → Val
  | [] => .ctor cNil []
  | n :: rest => .ctor cCons [.lit (.nat n), firNatByteList cNil cCons rest]

theorem firNatByteList_firNatListVal (cNil cCons : CtorInfo) :
    ∀ ns : List Nat, FirNatListVal cNil.key cCons.key ns (firNatByteList cNil cCons ns)
  | [] => .nil rfl
  | _ :: rest => .cons rfl (firNatByteList_firNatListVal cNil cCons rest)

theorem firNatListVal_det {kNil kCons : IxCC.Key.CtorKey} :
    ∀ {ns1 ns2 : List Nat} {v : Val},
      FirNatListVal kNil kCons ns1 v → FirNatListVal kNil kCons ns2 v → ns1 = ns2
  | [], [], _, .nil _, .nil _ => rfl
  | [], _ :: _, _, .nil _, h => nomatch h
  | _ :: _, [], _, h, .nil _ => nomatch h
  | _ :: _, _ :: _, _, .cons _ ht1, .cons _ ht2 =>
    congrArg (_ :: ·) (firNatListVal_det ht1 ht2)

/-- Pure `List Nat` reference decoders matching `CodecPrimSpec.decode*` on `bs.map UInt8.toNat`
and matching `Wire.parse*` on arbitrary `ByteList` (`List Nat`) tails. -/
def decodeU64LENat : Nat → List Nat → Option (Nat × List Nat)
  | 2, b0 :: b1 :: rest => some (b0 + 256 * b1, rest)
  | 3, b0 :: b1 :: b2 :: rest => some (b0 + 256 * b1 + 65536 * b2, rest)
  | 4, b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3, rest)
  | 8, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    some (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
          4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 +
          natLimit * b7, rest)
  | _, _ => none

def decodeTagNWideNat (c h : Nat) (ns : List Nat) : Option (Nat × List Nat) :=
  match c with
  | 0 => (decodeU64LENat 2 ns).map fun (x, r) => (CodecPrimSpec.tagR2 h + x, r)
  | 1 => (decodeU64LENat 3 ns).map fun (x, r) => (CodecPrimSpec.tagR3 h + x, r)
  | 2 => (decodeU64LENat 4 ns).map fun (x, r) => (CodecPrimSpec.tagR4 h + x, r)
  | 3 =>
    match decodeU64LENat 8 ns with
    | some (x, r) =>
      if CodecPrimSpec.tagR5 h + x < CodecPrimSpec.u64Limit then
        some (CodecPrimSpec.tagR5 h + x, r)
      else none
    | none => none
  | _ => none

def decodeTagNTailNat (q h : Nat) (ns : List Nat) : Option (Nat × List Nat) :=
  if q < h then
    match ns with
    | [] => none
    | lo :: rest => some (CodecPrimSpec.tagR1 h + 256 * q + lo, rest)
  else
    decodeTagNWideNat (q - h) h ns

/-- Bounds for complete reads only. The eight-byte case needs both the low
word and the total, even when adding the rung overflows. -/
def TagWordBounds (k : Nat) (ns : List Nat) : Prop :=
  ∀ x r, decodeU64LENat k ns = some (x,r) → x < 4294967296

def TagWideBounds (c : Nat) (ns : List Nat) : Prop :=
  match c with
  | 0 => TagWordBounds 2 ns
  | 1 => TagWordBounds 3 ns
  | 2 => TagWordBounds 4 ns
  | 3 => ∀ x r, decodeU64LENat 8 ns = some (x,r) →
    x < 18446744073709551616 ∧ TagWordBounds 4 ns
  | _ => True

def TagTailBounds (q h : Nat) (ns : List Nat) : Prop :=
  if q < h then ∀ b t, ns = b :: t → b < 256 else TagWideBounds (q - h) ns

def TagN0Bounds : List Nat → Prop
  | [] => True
  | b :: rest => b < 256 ∧ (¬ b < 128 → TagTailBounds (b - 128) 64 rest)

def TagN2Bounds : List Nat → Prop
  | [] => True
  | b :: rest => b < 256 ∧ (¬ b % 64 < 32 → TagTailBounds (b % 64 - 32) 16 rest)

def TagN4Bounds : List Nat → Prop
  | [] => True
  | b :: rest => b < 256 ∧ (¬ b % 16 < 8 → TagTailBounds (b % 16 - 8) 4 rest)

def decodeTagN0Nat : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
    if b < 128 then some (b, rest)
    else decodeTagNTailNat (b - 128) 64 rest

def decodeTagN2Nat : List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | b :: rest =>
    let flag := b / 64
    let payload := b % 64
    if payload < 32 then some (flag, payload, rest)
    else (decodeTagNTailNat (payload - 32) 16 rest).map fun (v, r) => (flag, v, r)

def decodeTagN4Nat : List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | b :: rest =>
    let flag := b / 16
    let payload := b % 16
    if payload < 8 then some (flag, payload, rest)
    else (decodeTagNTailNat (payload - 8) 4 rest).map fun (v, r) => (flag, v, r)

def decodeAddr32Nat : List Nat → Option (List Nat × List Nat)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
    b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
    b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rest =>
    some ([ b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
          , b4 + 256 * b5 + 65536 * b6 + 16777216 * b7
          , b8 + 256 * b9 + 65536 * b10 + 16777216 * b11
          , b12 + 256 * b13 + 65536 * b14 + 16777216 * b15
          , b16 + 256 * b17 + 65536 * b18 + 16777216 * b19
          , b20 + 256 * b21 + 65536 * b22 + 16777216 * b23
          , b24 + 256 * b25 + 65536 * b26 + 16777216 * b27
          , b28 + 256 * b29 + 65536 * b30 + 16777216 * b31 ], rest)
  | _ => none

omit [DecidableEq F] in
/-- Structural decomposition of any `TVR P cert (scanFeatures P) h (.data dByte) fv w` into
`FirNatListVal`. -/
theorem TVR_dataByteList_exists_natList {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons) :
    ∀ {h : Heap F} {fv : Val} {w : SourceValue F},
      TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) fv w →
      ∃ ns : List Nat, FirNatListVal cNil.key cCons.key ns fv := by
  intro h fv w htvr
  obtain ⟨D', c', fl', _, _, fs, ws, hd', hc', _, _, _, _, hfs, hfv, _⟩ :=
    TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
  rw [L.hdata, Option.some.injEq] at hd'; subst hd'
  rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
  · cases hfs; rw [hfv]; exact ⟨[], .nil hkNil⟩
  · cases hfs with
    | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
      cases hTl with
      | @consPtr _ _ _ vTl _ addr wTl _ _ _ hTailTVR hNil =>
        cases hNil
        have hHdNat : ∃ n : Nat, vHd = .lit (.nat n) := by
          rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
          · rw [h8] at hHd; obtain ⟨n, _, rfl, _⟩ := TypedBackward.TVR_w8_inv hHd; exact ⟨n, rfl⟩
          · rw [hNat] at hHd; obtain ⟨n, _, _, rfl, _⟩ := TypedBackward.TVR_nat_inv hHd; exact ⟨n, rfl⟩
        obtain ⟨n, rfl⟩ := hHdNat
        rw [L.hTailRep] at hTailTVR
        have hsz : sizeOf vTl < sizeOf fv := by rw [hfv]; simp; omega
        obtain ⟨ns, hns⟩ := TVR_dataByteList_exists_natList L hTailTVR
        rw [hfv]; exact ⟨n :: ns, .cons hkCons hns⟩
      | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
    | consPtr hp _ _ _ =>
      rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
      · rw [h8] at hp; cases hp
      · rw [hNat] at hp; cases hp
termination_by _ fv _ _ => sizeOf fv
decreasing_by exact hsz

/-- Direct `TVR` inversion of `popDOneF` on any `DataByteListLayout` (zero assumptions on
`P.ctors` key uniqueness!). -/
theorem popDOneF_inv_tvr {P : Program} {cert : ShapeCert} {wD : World F}
    {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {locD : Environment F Nat} {curVar bVar rVar : String}
    {failD contD : Aiur.Generic.Expr F} {hD hD' : Heap F}
    {fv : Val} {wD0 rD : SourceValue F}
    (hbNotV : (!strHasPrefix "_v_" bVar) = true)
    (hcur : locD.find? (·.1 == curVar) = some (curVar, wD0))
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wD0)
    (ev : EvalExprN wD depth [] locD (popDOneF d (.var curVar) bVar rVar failD contD) hD rD hD') :
    (∃ c, fv = .ctor c [] ∧ c.key = cNil.key ∧
      EvalExprN wD depth [] locD failD hD rD hD') ∨
    (∃ c n addr vTl wTl,
      fv = .ctor c [.lit (.nat n), vTl] ∧ c.key = cCons.key ∧ n < natLimit ∧
      TypedBackward.TVR P cert (scanFeatures P) hD
        (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat n)) (.field (n : F)) ∧
      hD[addr]? = some wTl ∧
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vTl wTl ∧
      EvalExprN wD depth []
        ((rVar, wTl) :: (bVar, .field (n : F)) ::
         ("_v_p", .ptr (.enum (dataQName dByte)) addr) :: locD)
        contD hD rD hD') := by
  unfold popDOneF at ev
  rw [hqD, hnilD, hconsD] at ev
  obtain ⟨vx, _, _, _, evX, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hcur evX
  have hctor : constructorName [] (.named (dataQName dByte) []) = dataQName dByte := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  obtain ⟨D', c', fl', idx', e', fs, ws, hd', hc', _, _, _, _, hfs, rfl, rfl⟩ :=
    TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
  rw [L.hdata, Option.some.injEq] at hd'; subst hd'
  rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
  · cases hfs
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
    · simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false, Bool.false_or,
        List.length_nil, Bool.or_false] at hm
      split at hm
      · simp at hm
      · simp [matchListWith] at hm; subst hm
        exact Or.inl ⟨c', rfl, hkNil, by simpa using evArm⟩
    · exfalso
      rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hm2
      · exact Blake3Spec.selectArm_nil_inv hsel3
  · cases hfs with
    | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
      cases hTl with
      | @consPtr _ _ _ _ _ addr wTl _ _ hat hTailTVR hNil =>
        cases hNil
        have hHdNat : ∃ n : Nat, n < natLimit ∧ vHd = .lit (.nat n) ∧ wHd = .field (n : F) := by
          rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
          · rw [h8] at hHd
            obtain ⟨n, hlt, rfl, rfl⟩ := TypedBackward.TVR_w8_inv hHd
            exact ⟨n, by unfold natLimit; omega, rfl, rfl⟩
          · rw [hNat] at hHd
            obtain ⟨n, _, hlt, rfl, rfl⟩ := TypedBackward.TVR_nat_inv hHd
            exact ⟨n, hlt, rfl, rfl⟩
        obtain ⟨n, hnLt, rfl, rfl⟩ := hHdNat
        rw [L.hTailRep] at hTailTVR
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hctor] at hm1
        · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
          · simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false,
              Bool.false_or, List.length_cons, List.length_nil, Bool.or_false] at hm2
            split at hm2
            · simp at hm2
            · simp [matchListWith, matchPatternWith] at hm2; subst hm2
              have hTy : wTl.type = .enum (dataQName dByte) := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
                  TypedBackward.TVR_data_noPtr_inv L.hnoPtr hTailTVR
                simp
              rw [hTy] at evArm
              obtain ⟨vLoad, _, evLoad, evCont⟩ := Backward.evalExprN_let_bind_inv (by simpa using evArm)
              obtain ⟨vP, evVP, hld⟩ := Backward.evalExprN_load_inv evLoad
              have hbNeVP : (bVar == "_v_p") = false := by
                rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hbNotV
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evVP (by simp [hbNeVP]; rfl)
              simp [loadValue, hat, hTy, bind, Except.bind, pure, Except.pure] at hld
              subst hld
              exact Or.inr ⟨c', n, addr, _, wTl, rfl, hkCons, hnLt, hHd, hat, hTailTVR, evCont⟩
          · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3
      | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
    | consPtr hp _ _ _ =>
      rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
      · rw [h8] at hp; cases hp
      · rw [hNat] at hp; cases hp

/-- Direct `TVR` inversion of `popDBytesF` on any `DataByteListLayout`, returning either EOF
(`ns.length < bVars.length`) or the exact `bVars.length` popped `Nat`s + untouched `TVR` tail! -/
theorem popDBytesF_inv_tvr {P : Program} {cert : ShapeCert} {wD : World F}
    {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {failD contD : Aiur.Generic.Expr F} :
    ∀ {bVars : List String} {curVar restVar : String}
      {locD : Environment F Nat} {hD hD' : Heap F} {ns : List Nat}
      {fv : Val} {wD0 rD : SourceValue F},
      (!strHasPrefix "_v_" curVar) = true →
      popVarsOk bVars restVar = true →
      locD.find? (·.1 == curVar) = some (curVar, wD0) →
      FirNatListVal cNil.key cCons.key ns fv →
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wD0 →
      EvalExprN wD depth [] locD (popDBytesF d failD bVars (.var curVar) restVar contD) hD rD hD' →
      (ns.length < bVars.length ∧
        ∃ locD',
          (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ bVars →
            (∀ b ∈ bVars.dropLast, x ≠ b ++ "_r") → x ≠ restVar →
            locD'.find? (·.1 == x) = locD.find? (·.1 == x)) ∧
          EvalExprN wD depth [] locD' failD hD rD hD') ∨
      (∃ (popped restNs : List Nat) (vRest : Val) (wRest : SourceValue F) (locD' : Environment F Nat),
        ns = popped ++ restNs ∧
        FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        List.Forall₂ (fun nm x =>
          x < natLimit ∧
          TypedBackward.TVR P cert (scanFeatures P) hD
            (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat x)) (.field (x : F)) ∧
          locD'.find? (·.1 == nm) = some (nm, .field (x : F))) bVars popped ∧
        (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ bVars →
          (∀ b ∈ bVars.dropLast, x ≠ b ++ "_r") → x ≠ restVar →
          locD'.find? (·.1 == x) = locD.find? (·.1 == x)) ∧
        locD'.find? (·.1 == restVar) = some (restVar, wRest) ∧
        EvalExprN wD depth [] locD' contD hD rD hD')
  | [], curVar, restVar, locD, hD, hD', ns, fv, wD0, rD, _, _, hcur, hNL, htvr, ev => by
    simp only [popDBytesF] at ev
    obtain ⟨vC, _, evC, evBody⟩ := Backward.evalExprN_let_bind_inv ev
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hcur evC
    exact Or.inr ⟨[], ns, fv, wD0, (restVar, wD0) :: locD, rfl, hNL, htvr, .nil,
      fun x _ _ _ hxR => by simp [beq_eq_false_iff_ne.mpr hxR.symm], by simp, evBody⟩
  | [bVar], curVar, restVar, locD, hD, hD', ns, fv, wD0, rD, _, hvars, hcur, hNL, htvr, ev => by
    obtain ⟨hbNV, _, hbNeR, _, _, _, _, _, _⟩ := popVarsOk_cons hvars
    simp only [popDBytesF] at ev
    rcases popDOneF_inv_tvr L hqD hnilD hconsD hbNV hcur htvr ev with
      ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, hHead, _, htlTVR, evC⟩
    · cases hNL with
      | nil _ => exact Or.inl ⟨by simp, locD, fun _ _ _ _ _ => rfl, evF⟩
    · cases hNL with
      | cons _ htlNL =>
        refine Or.inr ⟨[n], _, vTl, wTl, _, rfl, htlNL, htlTVR,
          .cons ⟨hnLt, hHead, by simp [beq_eq_false_iff_ne.mpr hbNeR.symm]⟩ .nil, ?_, by simp, evC⟩
        intro x hxNV hxB _ hxR
        have h1 : bVar ≠ x := fun h => hxB (by simp [h])
        have hvp : ("_v_p" == x) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
        simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hxR.symm, hvp]
  | bVar :: b2 :: more, curVar, restVar, locD, hD, hD', ns, fv, wD0, rD,
    _, hvars, hcur, hNL, htvr, ev => by
    obtain ⟨hbNV, hbrNV, hbNeRest, hbrNeRest, hbNeTmp, hbNotMore, _, hMoreRNeB, hvarsRest⟩ :=
      popVarsOk_cons hvars
    simp only [popDBytesF] at ev
    rcases popDOneF_inv_tvr L hqD hnilD hconsD hbNV hcur htvr ev with
      ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, hHead, _, htlTVR, evC⟩
    · cases hNL with
      | nil _ => exact Or.inl ⟨by simp, locD, fun _ _ _ _ _ => rfl, evF⟩
    · cases hNL with
      | cons _ htlNL =>
        rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := b2 :: more)
            (curVar := bVar ++ "_r") (restVar := restVar) hbrNV hvarsRest (by simp)
            htlNL htlTVR evC with
          ⟨hltRest, locD', hpres', evF'⟩ |
          ⟨popRest, restNs, vRest, wRest, locD', htlEq, hRestNL, hRestTVR, hBinds', hpres', hRF, evC'⟩
        · refine Or.inl ⟨by simp only [List.length_cons] at hltRest ⊢; omega, locD', ?_, evF'⟩
          intro x hxNV hxB hxR hxRest
          have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
          have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
          have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar (by simp)).symm
          have hxNotMoreR : ∀ bm ∈ (b2 :: more).dropLast, x ≠ bm ++ "_r" :=
            fun bm hbm => hxR bm (by simp [List.dropLast_cons_of_ne_nil, hbm])
          have hvp : ("_v_p" == x) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
          rw [hpres' x hxNV hxNotMore hxNotMoreR hxRest]
          simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR, hvp]
        · have hbPres : locD'.find? (·.1 == bVar) = some (bVar, .field (n : F)) := by
            rw [hpres' bVar hbNV hbNotMore (fun bm hbm => (hMoreRNeB bm (List.dropLast_subset _ hbm)).symm) hbNeRest]
            simp [beq_eq_false_iff_ne.mpr hbNeTmp.symm]
          refine Or.inr ⟨n :: popRest, restNs, vRest, wRest, locD', by simp [htlEq],
            hRestNL, hRestTVR, .cons ⟨hnLt, hHead, hbPres⟩ hBinds', ?_, hRF, evC'⟩
          intro x hxNV hxB hxR hxRest
          have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
          have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
          have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar (by simp)).symm
          have hxNotMoreR : ∀ bm ∈ (b2 :: more).dropLast, x ≠ bm ++ "_r" :=
            fun bm hbm => hxR bm (by simp [List.dropLast_cons_of_ne_nil, hbm])
          have hvp : ("_v_p" == x) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
          rw [hpres' x hxNV hxNotMore hxNotMoreR hxRest]
          simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR, hvp]

/-- Invert `u8FromFF (.var nm)` on a `< natLimit` binding to prove `n < 256`! -/
private theorem evalExprN_u8FromFF_inv_nat (fc : FieldCompatible F) {wD : World F}
    {depth : Nat} {locD : Environment F Nat} {nm : String} {n : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (hnLt : n < natLimit)
    (hf : locD.find? (·.1 == nm) = some (nm, .field (n : F)))
    (ev : EvalExprN wD depth [] locD (u8FromFF (.var nm)) hD r hD') :
    hD' = hD ∧ n < 256 ∧ r = .field (n : F) := by
  obtain ⟨_, v, _, _, evV, cal⟩ := KernelPrimSpec.evalExprN_call1_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf evV
  obtain ⟨rfl, rfl, x, hx, heq⟩ := hu8.backward cal.toEvalFn
  have hnx : n = x := fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj heq)
  subst hnx
  exact ⟨rfl, hx, rfl⟩

private theorem evalExprN_pack2_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 : String} {n0 n1 : Nat} {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (ev : EvalExprN wD depth [] locD (pack2FF (u8FromFF (.var s0)) (u8FromFF (.var s1))) hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ r = .field (((n0 + 256 * n1 : Nat) : F)) := by
  obtain ⟨v0, v1, _, e0, e1, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, hb0, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h0 hf0 e0
  obtain ⟨vc, vb, _, ec, eb, hm⟩ := Backward.evalExprN_binary_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, hb1, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h1 hf1 eb
  simp only [evalBinOp, Except.ok.injEq] at hm; subst hm
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  exact ⟨rfl, hb0, hb1, by congr 1; push_cast; rfl⟩

private theorem evalExprN_pack3_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 s2 : String} {n0 n1 n2 : Nat} {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit) (h2 : n2 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (hf2 : locD.find? (·.1 == s2) = some (s2, .field (n2 : F)))
    (ev : EvalExprN wD depth [] locD
      (pack3FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2))) hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧
      r = .field (((n0 + 256 * n1 + 65536 * n2 : Nat) : F)) := by
  obtain ⟨v01, v2, _, e01, e2, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, hb0, hb1, rfl⟩ := evalExprN_pack2_bwd_nat fc hu8 h0 h1 hf0 hf1 e01
  obtain ⟨vc, vb, _, ec, eb, hm⟩ := Backward.evalExprN_binary_inv e2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, hb2, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h2 hf2 eb
  simp only [evalBinOp, Except.ok.injEq] at hm; subst hm
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  exact ⟨rfl, hb0, hb1, hb2, by congr 1; push_cast; rfl⟩

private theorem evalExprN_pack4_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 s2 s3 : String} {n0 n1 n2 n3 : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit)
    (h2 : n2 < natLimit) (h3 : n3 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (hf2 : locD.find? (·.1 == s2) = some (s2, .field (n2 : F)))
    (hf3 : locD.find? (·.1 == s3) = some (s3, .field (n3 : F)))
    (ev : EvalExprN wD depth [] locD
      (pack4FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2)) (u8FromFF (.var s3)))
      hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧ n3 < 256 ∧
      r = .field (((n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 : Nat) : F)) := by
  obtain ⟨v012, v3, _, e012, e3, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, hb0, hb1, hb2, rfl⟩ := evalExprN_pack3_bwd_nat fc hu8 h0 h1 h2 hf0 hf1 hf2 e012
  obtain ⟨vc, vb, _, ec, eb, hm⟩ := Backward.evalExprN_binary_inv e3
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, hb3, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h3 hf3 eb
  simp only [evalBinOp, Except.ok.injEq] at hm; subst hm
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  exact ⟨rfl, hb0, hb1, hb2, hb3, by congr 1; push_cast; rfl⟩

private theorem evalExprN_pack7_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 s2 s3 s4 s5 s6 : String} {n0 n1 n2 n3 n4 n5 n6 : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit) (h2 : n2 < natLimit)
    (h3 : n3 < natLimit) (h4 : n4 < natLimit) (h5 : n5 < natLimit) (h6 : n6 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (hf2 : locD.find? (·.1 == s2) = some (s2, .field (n2 : F)))
    (hf3 : locD.find? (·.1 == s3) = some (s3, .field (n3 : F)))
    (hf4 : locD.find? (·.1 == s4) = some (s4, .field (n4 : F)))
    (hf5 : locD.find? (·.1 == s5) = some (s5, .field (n5 : F)))
    (hf6 : locD.find? (·.1 == s6) = some (s6, .field (n6 : F)))
    (ev : EvalExprN wD depth [] locD
      (pack7FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2)) (u8FromFF (.var s3))
        (u8FromFF (.var s4)) (u8FromFF (.var s5)) (u8FromFF (.var s6))) hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧ n3 < 256 ∧ n4 < 256 ∧ n5 < 256 ∧ n6 < 256 ∧
      r = .field (((n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
        4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 : Nat) : F)) := by
  obtain ⟨v05, v6, _, e05, e6, hop6⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨v04, v5, _, e04, e5, hop5⟩ := Backward.evalExprN_binary_inv e05
  obtain ⟨v03, v4, _, e03, e4, hop4⟩ := Backward.evalExprN_binary_inv e04
  obtain ⟨rfl, hb0, hb1, hb2, hb3, rfl⟩ := evalExprN_pack4_bwd_nat fc hu8 h0 h1 h2 h3 hf0 hf1 hf2 hf3 e03
  obtain ⟨vc4, vb4, _, ec4, eb4, hm4⟩ := Backward.evalExprN_binary_inv e4
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec4
  obtain ⟨rfl, hb4, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h4 hf4 eb4
  obtain ⟨vc5, vb5, _, ec5, eb5, hm5⟩ := Backward.evalExprN_binary_inv e5
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec5
  obtain ⟨rfl, hb5, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h5 hf5 eb5
  obtain ⟨vc6, vb6, _, ec6, eb6, hm6⟩ := Backward.evalExprN_binary_inv e6
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec6
  obtain ⟨rfl, hb6, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h6 hf6 eb6
  simp only [evalBinOp, Except.ok.injEq] at hm4; subst hm4
  simp only [evalBinOp, Except.ok.injEq] at hop4; subst hop4
  simp only [evalBinOp, Except.ok.injEq] at hm5; subst hm5
  simp only [evalBinOp, Except.ok.injEq] at hop5; subst hop5
  simp only [evalBinOp, Except.ok.injEq] at hm6; subst hm6
  simp only [evalBinOp, Except.ok.injEq] at hop6; subst hop6
  exact ⟨rfl, hb0, hb1, hb2, hb3, hb4, hb5, hb6, by congr 1; push_cast; rfl⟩

private theorem fail4_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD
      (.tuple [.literal 0, .literal 0, .literal 0, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .field 0, .field 0, w0] := by
  obtain ⟨_, _, _, _, _, _, _, rfl, e0, e1, e2, eS⟩ := evalExprN_tuple4_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

private theorem fail5_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD
      (.tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .field 0, .field 0, .field 0, w0] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e0, e1, e2, e3, eS⟩ := evalExprN_tuple5_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e3
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

omit [DecidableEq F] in
private theorem zero_ne_one_sb (fc : FieldCompatible F) : (0 : F) ≠ 1 := by
  intro h
  have h01 : (0 : Nat) = 1 := fc.natCast_inj (by omega) (by omega) (by simp [h])
  cases h01

omit [Field F] in
private theorem selectArm_lit_step_sb {w : World F} {h : Heap F} {x c : F}
    {a : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bsM : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm w [] h (.field x) ((.literal c, a) :: rest) =
      .ok (some (bsM, arm))) :
    (x = c ∧ bsM = [] ∧ arm = a) ∨
    (x ≠ c ∧ SourceSemantics.selectArm w [] h (.field x) rest = .ok (some (bsM, arm))) := by
  rcases Blake3Spec.selectArm_cons_inv hs with ⟨hm, rfl⟩ | ⟨hno, hr⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
    split at hm; swap; · cases hm
    next heq => simp only [Except.ok.injEq, Option.some.injEq] at hm; exact Or.inl ⟨heq.symm, hm.symm, rfl⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno
    have hne : x ≠ c := by split at hno <;> [simp_all; exact Ne.symm ‹_›]
    exact Or.inr ⟨hne, hr⟩

omit [Field F] in
private theorem selectArm_wild_only_sb {w : World F} {h : Heap F} {v : SourceValue F}
    {a : Aiur.Generic.Expr F} {bsM : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm w [] h v [(.wildcard, a)] = .ok (some (bsM, arm))) :
    bsM = [] ∧ arm = a := by
  rcases Blake3Spec.selectArm_cons_inv hs with ⟨hm, rfl⟩ | ⟨_, hs2⟩
  · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    exact ⟨hm.symm, rfl⟩
  · exact False.elim (Blake3Spec.selectArm_nil_inv hs2)

/-- 1. Backward `TVR` soundness of `vCodecQual d "read_u64_le"`. -/
theorem vCodec_read_u64_le_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub n : Nat} (hnLt : n < natLimit)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_u64_le") [.field (n : F), wIn] hD r hD') :
    hD' = hD ∧
    match decodeU64LENat n ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧ (n ≤ 4 → v < 4294967296) ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_u64_le hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
  rcases selectArm_lit_step_sb hsel with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel1⟩
  · have hEq2 : n = 2 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn2; subst hEq2
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["b0", "b1"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | _⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · simp at hlt
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩
      all_goals try (cases hBinds; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2; done)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, rfl⟩ := evalExprN_pack2_bwd_nat fc hu8 h0 h1 hf0 hf1 eP
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      have hvLt : n0 + 256 * n1 < natLimit := by unfold natLimit; omega
      have hvU64 : n0 + 256 * n1 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append, CodecPrimSpec.split56_of_lt hvLt]
      exact ⟨hvU64, fun _ => by omega, vRest, wRest, hRNL, hRTVR, by simp⟩
  rcases selectArm_lit_step_sb hsel1 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel2⟩
  · have hEq3 : n = 3 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn3; subst hEq3
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact ⟨rfl, rfl⟩
      simp at hlt; omega
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | _⟩⟩⟩
      all_goals try (cases hBinds; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3; done)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _⟩⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, hb2, rfl⟩ := evalExprN_pack3_bwd_nat fc hu8 h0 h1 h2 hf0 hf1 hf2 eP
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      have hvLt : n0 + 256 * n1 + 65536 * n2 < natLimit := by unfold natLimit; omega
      have hvU64 : n0 + 256 * n1 + 65536 * n2 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append, CodecPrimSpec.split56_of_lt hvLt]
      exact ⟨hvU64, fun _ => by omega, vRest, wRest, hRNL, hRTVR, by simp⟩
  rcases selectArm_lit_step_sb hsel2 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel3⟩
  · have hEq4 : n = 4 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn4; subst hEq4
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact ⟨rfl, rfl⟩
      simp at hlt; omega
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | _⟩⟩⟩⟩
      all_goals try (cases hBinds; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4; done)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩, _⟩⟩⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, hb2, hb3, rfl⟩ := evalExprN_pack4_bwd_nat fc hu8 h0 h1 h2 h3 hf0 hf1 hf2 hf3 eP
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      have hvLt : n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 < natLimit := by unfold natLimit; omega
      have hvU64 : n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append, CodecPrimSpec.split56_of_lt hvLt]
      exact ⟨hvU64, fun _ => by omega, vRest, wRest, hRNL, hRTVR, by simp⟩
  rcases selectArm_lit_step_sb hsel3 with ⟨hn8, rfl, rfl⟩ | ⟨hne8, hselW⟩
  · have hEq8 : n = 8 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn8; subst hEq8
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD
        (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try exact ⟨rfl, rfl⟩
      simp at hlt; omega
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (have hlen := hBinds.length_eq; simp at hlen)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩,
        _ | ⟨⟨h4, _, hf4⟩, _ | ⟨⟨h5, _, hf5⟩, _ | ⟨⟨h6, _, hf6⟩, _ | ⟨⟨h7, _, hf7⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, e7, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, hb2, hb3, hb4, hb5, hb6, rfl⟩ :=
        evalExprN_pack7_bwd_nat fc hu8 h0 h1 h2 h3 h4 h5 h6 hf0 hf1 hf2 hf3 hf4 hf5 hf6 eP
      obtain ⟨rfl, hb7, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h7 hf7 e7
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      let lo7 := n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
          4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6
      have hloLt : lo7 < natLimit := CodecPrimSpec.packLE_7_lt n0 n1 n2 n3 n4 n5 n6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
      have hvU64 : lo7 + natLimit * n7 < CodecPrimSpec.u64Limit := by unfold natLimit CodecPrimSpec.u64Limit at *; omega
      have hsp1 : (CodecPrimSpec.split56 (lo7 + natLimit * n7)).1 = lo7 := by
        unfold CodecPrimSpec.split56; unfold natLimit at *; omega
      have hsp2 : (CodecPrimSpec.split56 (lo7 + natLimit * n7)).2 = n7 := by
        unfold CodecPrimSpec.split56; unfold natLimit at *; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append]
      rw [hsp1, hsp2]
      exact ⟨hvU64, fun h8 => by omega, vRest, wRest, hRNL, hRTVR, rfl⟩
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
    rw [List.nil_append] at evArm
    have hfS : [("n", .field (n : F)), ("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
    obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evArm
    have hne : n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 8 :=
      ⟨fun h => hne2 (by simp [h]), fun h => hne3 (by simp [h]),
       fun h => hne4 (by simp [h]), fun h => hne8 (by simp [h])⟩
    have hnone : decodeU64LENat n ns = none := by
      unfold decodeU64LENat; split <;> simp_all
    rw [hnone]; exact ⟨rfl, rfl⟩

private inductive TwoStreamRel (hS0 : Heap F) (a1 a2 b1 b2 : SourceValue F) :
    SourceValue F → SourceValue F → Prop where
  | field (x : F) : TwoStreamRel hS0 a1 a2 b1 b2 (.field x) (.field x)
  | tuple {xs ys : List (SourceValue F)}
      (items : List.Forall₂ (TwoStreamRel hS0 a1 a2 b1 b2) xs ys) :
      TwoStreamRel hS0 a1 a2 b1 b2 (.tuple xs) (.tuple ys)
  | leftA : TwoStreamRel hS0 a1 a2 b1 b2 a1 a2
  | leftB : TwoStreamRel hS0 a1 a2 b1 b2 b1 b2
  | otherPtr {u : SourceValue F} {addr : Nat} {v1 v2 : SourceValue F}
      (hcons : hS0[addr]? = some (.construct byteStreamEnum "Cons" [v1, v2]))
      (hnA : Value.ptr (.enum byteStreamEnum) addr ≠ a2)
      (hnB : Value.ptr (.enum byteStreamEnum) addr ≠ b2) :
      TwoStreamRel hS0 a1 a2 b1 b2 u (.ptr (.enum byteStreamEnum) addr)

omit [Field F] [DecidableEq F] in
private theorem twoStreamRel_inv_field {hS0 : Heap F} {a1 a2 b1 b2 u : SourceValue F} {x : F}
    (haP : ∃ k, a2 = .ptr (.enum byteStreamEnum) k)
    (hbP : ∃ k, b2 = .ptr (.enum byteStreamEnum) k)
    (h : TwoStreamRel hS0 a1 a2 b1 b2 u (.field x)) : u = .field x := by
  cases h with
  | field => rfl
  | leftA => obtain ⟨_, h⟩ := haP; cases h
  | leftB => obtain ⟨_, h⟩ := hbP; cases h

omit [Field F] [DecidableEq F] in
private theorem twoStreamRel_inv_leftA {hS0 : Heap F} {a1 a2 b1 b2 u : SourceValue F}
    (haP : ∃ k, a2 = .ptr (.enum byteStreamEnum) k)
    (hne : a2 ≠ b2)
    (h : TwoStreamRel hS0 a1 a2 b1 b2 u a2) : u = a1 := by
  cases h with
  | field => obtain ⟨_, h⟩ := haP; cases h
  | tuple _ => obtain ⟨_, h⟩ := haP; cases h
  | leftA => rfl
  | leftB => exact False.elim (hne rfl)
  | otherPtr _ hnA _ => exact False.elim (hnA rfl)

omit [DecidableEq F] in
private theorem twoStreamRel_inv_nil_leftB {hS0 : Heap F} {a1 a2 b1 b2 u restPtr : SourceValue F}
    (hNil : ByteStreamRel hS0 [] restPtr)
    (hNotNilA : ¬ ByteStreamRel hS0 [] a2)
    (h : TwoStreamRel hS0 a1 a2 b1 b2 u restPtr) : u = b1 := by
  cases hNil with | @nil aR hget =>
  cases h with
  | leftA => exact False.elim (hNotNilA (.nil hget))
  | leftB => rfl
  | otherPtr hcons _ _ => rw [hget] at hcons; simp at hcons

omit [Field F] [DecidableEq F] in
private theorem twoStreamRel_ofFieldOnly {hS0 : Heap F} {a1 a2 b1 b2 : SourceValue F} :
    ∀ {v : SourceValue F}, valIsFieldOnly v = true → TwoStreamRel hS0 a1 a2 b1 b2 v v
  | .field x, _ => .field x
  | .tuple xs, h => .tuple (by
      have hxs : ∀ y ∈ xs, valIsFieldOnly y = true := by
        simpa [valIsFieldOnly, List.all_eq_true] using h
      have go : ∀ ys, (∀ y ∈ ys, valIsFieldOnly y = true) →
          (∀ y ∈ ys, valIsFieldOnly y = true → TwoStreamRel hS0 a1 a2 b1 b2 y y) →
          List.Forall₂ (TwoStreamRel hS0 a1 a2 b1 b2) ys ys := by
        intro ys hys ih
        induction ys with
        | nil => exact .nil
        | cons y rest ihr =>
          exact .cons (ih y List.mem_cons_self (hys y List.mem_cons_self))
            (ihr (fun z hz => hys z (List.mem_cons_of_mem _ hz))
              (fun z hz => ih z (List.mem_cons_of_mem _ hz)))
      exact go xs hxs fun _ _ h' => twoStreamRel_ofFieldOnly h')
  | .ptr _ _, h => by simp [valIsFieldOnly] at h
  | .construct _ _ _, h => by simp [valIsFieldOnly] at h
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem pureValRelSpec_twoStream {hS0 : Heap F} {a1 a2 b1 b2 : SourceValue F} :
    PureValRelSpec (TwoStreamRel hS0 a1 a2 b1 b2) :=
  ⟨twoStreamRel_ofFieldOnly, fun h => .tuple h⟩

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_popDOneF {d : DataByteListDesc} {cur failD contD : Aiur.Generic.Expr F}
    {bVar rVar : String}
    (hc : Lower.isPlainExpr cur = true) (hf : Lower.isPlainExpr failD = true)
    (hk : Lower.isPlainExpr contD = true) :
    Lower.isPlainExpr (popDOneF d cur bVar rVar failD contD) = true := by
  simp [popDOneF, Lower.isPlainExpr, Lower.isPlainArms, hc, hf, hk]

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_popDBytesF {d : DataByteListDesc} {failD contD : Aiur.Generic.Expr F}
    (hf : Lower.isPlainExpr failD = true) (hk : Lower.isPlainExpr contD = true) :
    ∀ {bVars : List String} {cur : Aiur.Generic.Expr F} {restVar : String},
      Lower.isPlainExpr cur = true →
      Lower.isPlainExpr (popDBytesF d failD bVars cur restVar contD) = true
  | [], _, _, hc => by simp [popDBytesF, Lower.isPlainExpr, hc, hk]
  | [_], _, _, hc => isPlainExpr_popDOneF hc hf hk
  | _ :: _ :: _, _, _, hc =>
    isPlainExpr_popDOneF hc hf (isPlainExpr_popDBytesF hf hk (by simp [Lower.isPlainExpr]))

private theorem isPlainExpr_codecReadTagU64AddCont :
    Lower.isPlainExpr CodecPrimSpec.codecReadTagU64AddCont = true := by
  unfold CodecPrimSpec.codecReadTagU64AddCont
  simp [Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms, CodecPrimSpec.u8ToF,
    CodecPrimSpec.pack7F, CodecPrimSpec.pack4F, CodecPrimSpec.pack3F, CodecPrimSpec.pack2F,
    callE, vE, litE, addE, CodecPrimSpec.mulE, matchE]

private theorem isCodecPure_codecReadTagU64AddCont :
    isCodecPure ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"]
      CodecPrimSpec.codecReadTagU64AddCont = true := by
  unfold CodecPrimSpec.codecReadTagU64AddCont
  simp [isCodecPure, isCodecPureList, isCodecPureArms, isFieldExpr, isFieldExprList,
    patSimpleBinds?, patSimpleBinds?.go, patLitOrWild, codecU8HelperArity?,
    CodecPrimSpec.u8ToF, CodecPrimSpec.pack7F, CodecPrimSpec.pack4F, CodecPrimSpec.pack3F,
    CodecPrimSpec.pack2F, callE, vE, litE, addE, CodecPrimSpec.mulE,
    matchE, strHasPrefix]

omit [DecidableEq F] in
private theorem elabNatExpr_popOneE_var_sb (curVar bVar rVar : String)
    (failE kE : Aiur.Generic.Expr Nat) :
    elabNatExpr (F := F) (CodecPrimSpec.popOneE .field (vE curVar) bVar rVar failE kE) =
      .matchValue (.load (.var curVar))
        [ (.construct (.named "Lists::Node" [.field]) "Nil" [], elabNatExpr failE)
        , (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar],
           elabNatExpr kE) ] := by
  simp [elabNatExpr, CodecPrimSpec.popOneE, CodecPrimSpec.listNilP, CodecPrimSpec.listConsP,
    matchE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]

omit [DecidableEq F] in
private theorem elabNatExpr_let_raw_add_sb (sNm cNm nm : String) (e2 body' : Aiur.Generic.Expr Nat) :
    elabNatExpr (F := F)
      (.letValue (.tuple [.bind sNm, .bind cNm])
        (.call "UInt8::raw_add" (some []) [CodecPrimSpec.u8ToF (.var nm), e2]) body') =
      .letValue (.tuple [.bind sNm, .bind cNm])
        (.call "UInt8::raw_add" (some []) [u8ToFF (.var nm), elabNatExpr e2])
        (elabNatExpr body') := by
  simp [elabNatExpr, CodecPrimSpec.u8ToF, u8ToFF, callE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map]

private theorem rawAddByte_step_sb (fc : FieldCompatible F) {wD : World F} {dSub : Nat}
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    {loc : Environment F Nat} {nm : String} {n : Nat} {e2 body' : Aiur.Generic.Expr Nat}
    {h1 h2 : Heap F} {r' : SourceValue F} {sNm cNm : String}
    (hnL : n < natLimit) (hfn' : loc.find? (·.1 == nm) = some (nm, .field (n : F)))
    (evL : EvalExprN wD dSub [] loc
      (elabNatExpr (.letValue (.tuple [.bind sNm, .bind cNm])
        (.call "UInt8::raw_add" (some []) [CodecPrimSpec.u8ToF (.var nm), e2]) body')) h1 r' h2) :
    n < 256 ∧ ∃ vS vC hM,
      EvalExprN wD dSub [] ((sNm, vS) :: (cNm, vC) :: loc) (elabNatExpr body') hM r' h2 := by
  rw [elabNatExpr_let_raw_add_sb] at evL
  cases evL with
  | letValue evCall hmTup evB =>
    obtain ⟨_, va, vb, _, _, _, eA, eB, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    obtain ⟨_, vb', _, _, eV, calTo⟩ := KernelPrimSpec.evalExprN_call1_inv eA
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfn' eV
    obtain ⟨rfl, rfl⟩ := hBaseD.u8_to_field _ _ _ _ calTo.toEvalFn
    obtain ⟨rfl, a, b, ha, hb, hva, _, rfl⟩ := hBaseD.u8_raw_add _ _ _ _ _ cal.toEvalFn
    have hEq : n = a := fc.natCast_inj56 hnL (by unfold natLimit; omega) (Value.field.inj hva)
    subst hEq
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
    subst hmTup
    exact ⟨ha, _, _, _, by simpa only [List.cons_append, List.nil_append] using evB⟩

private theorem codecReadTagU64AddCont_bytes_lt_256 (fc : FieldCompatible F) {wD : World F}
    {dSub : Nat} (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    {locC : Environment F Nat} {n0 n1 n2 n3 n4 n5 n6 n7 : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (h0 : n0 < natLimit) (h1 : n1 < natLimit) (h2 : n2 < natLimit) (h3 : n3 < natLimit)
    (h4 : n4 < natLimit) (h5 : n5 < natLimit) (h6 : n6 < natLimit) (h7 : n7 < natLimit)
    (hf0 : locC.find? (·.1 == "b0") = some ("b0", .field (n0 : F)))
    (hf1 : locC.find? (·.1 == "b1") = some ("b1", .field (n1 : F)))
    (hf2 : locC.find? (·.1 == "b2") = some ("b2", .field (n2 : F)))
    (hf3 : locC.find? (·.1 == "b3") = some ("b3", .field (n3 : F)))
    (hf4 : locC.find? (·.1 == "b4") = some ("b4", .field (n4 : F)))
    (hf5 : locC.find? (·.1 == "b5") = some ("b5", .field (n5 : F)))
    (hf6 : locC.find? (·.1 == "b6") = some ("b6", .field (n6 : F)))
    (hf7 : locC.find? (·.1 == "b7") = some ("b7", .field (n7 : F)))
    (evC : EvalExprN wD dSub [] locC (elabNatExpr CodecPrimSpec.codecReadTagU64AddCont) hD r hD') :
    n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧ n3 < 256 ∧ n4 < 256 ∧ n5 < 256 ∧ n6 < 256 ∧ n7 < 256 := by
  unfold CodecPrimSpec.codecReadTagU64AddCont at evC
  obtain ⟨hb0, _, _, _, evC1⟩ := rawAddByte_step_sb fc hBaseD h0 hf0 evC
  obtain ⟨hb1, _, _, _, evC2⟩ := rawAddByte_step_sb fc hBaseD h1 (by simp [hf1]) evC1
  obtain ⟨hb2, _, _, _, evC3⟩ := rawAddByte_step_sb fc hBaseD h2 (by simp [hf2]) evC2
  obtain ⟨hb3, _, _, _, evC4⟩ := rawAddByte_step_sb fc hBaseD h3 (by simp [hf3]) evC3
  obtain ⟨hb4, _, _, _, evC5⟩ := rawAddByte_step_sb fc hBaseD h4 (by simp [hf4]) evC4
  obtain ⟨hb5, _, _, _, evC6⟩ := rawAddByte_step_sb fc hBaseD h5 (by simp [hf5]) evC5
  obtain ⟨hb6, _, _, _, evC7⟩ := rawAddByte_step_sb fc hBaseD h6 (by simp [hf6]) evC6
  obtain ⟨hb7, _, _, _, _⟩ := rawAddByte_step_sb fc hBaseD h7 (by simp [hf7]) evC7
  exact ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩

private theorem decodeTagNWideNat_3_short {hVal : Nat} {ns : List Nat} (hlt : ns.length < 8) :
    decodeTagNWideNat 3 hVal ns = none := by
  rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  simp at hlt; omega

private theorem decodeTagNWideNat_3_cons8 (hVal n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (rest : List Nat) :
    decodeTagNWideNat 3 hVal ([n0, n1, n2, n3, n4, n5, n6, n7] ++ rest) =
      if CodecPrimSpec.tagR5 hVal +
          (n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
            4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 + natLimit * n7) <
          CodecPrimSpec.u64Limit
      then some (CodecPrimSpec.tagR5 hVal +
          (n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
            4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 + natLimit * n7), rest)
      else none := by
  simp only [List.cons_append, List.nil_append, decodeTagNWideNat, decodeU64LENat]

private theorem decodeTagNWide_3_cons8_sb (hVal : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    CodecPrimSpec.decodeTagNWide 3 hVal [b0, b1, b2, b3, b4, b5, b6, b7] =
      if CodecPrimSpec.tagR5 hVal +
          (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
            4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat +
            natLimit * b7.toNat) < CodecPrimSpec.u64Limit
      then some (CodecPrimSpec.tagR5 hVal +
          (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
            4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat +
            natLimit * b7.toNat), [])
      else none := by
  simp only [CodecPrimSpec.decodeTagNWide, CodecPrimSpec.decodeU64LE, CodecPrimSpec.packLE_8]

/-- Opaque predicate packaging `wS.prepare "IxCodec::read_tag_u64_add"` (keeps large AST out of
local contexts during `subst`). -/
def PrepReadTagU64Add (wS : World F) : Prop :=
  ∀ args : List (SourceValue F), args.length = 2 →
    wS.prepare "IxCodec::read_tag_u64_add" args =
      .ok ([], ["h", "s"].zip args, elabNatExpr (CodecPrimSpec.codecReadTagU64AddBody .field))

private theorem readTagU64Add_transport_to_stream (fc : FieldCompatible F) {wD wS : World F}
    {dSub hVal : Nat}
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepS : PrepReadTagU64Add wS)
    {locC : Environment F Nat} {hD hD' : Heap F} {wIn wRest r : SourceValue F}
    {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (hf0 : locC.find? (·.1 == "b0") = some ("b0", .field (b0.toNat : F)))
    (hf1 : locC.find? (·.1 == "b1") = some ("b1", .field (b1.toNat : F)))
    (hf2 : locC.find? (·.1 == "b2") = some ("b2", .field (b2.toNat : F)))
    (hf3 : locC.find? (·.1 == "b3") = some ("b3", .field (b3.toNat : F)))
    (hf4 : locC.find? (·.1 == "b4") = some ("b4", .field (b4.toNat : F)))
    (hf5 : locC.find? (·.1 == "b5") = some ("b5", .field (b5.toNat : F)))
    (hf6 : locC.find? (·.1 == "b6") = some ("b6", .field (b6.toNat : F)))
    (hf7 : locC.find? (·.1 == "b7") = some ("b7", .field (b7.toNat : F)))
    (hRF : locC.find? (·.1 == "rest") = some ("rest", wRest))
    (hpresC : ∀ x, (!strHasPrefix "_v_" x) = true →
      x ∉ ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] →
      (∀ b ∈ (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String).dropLast, x ≠ b ++ "_r") →
      x ≠ "rest" →
      locC.find? (·.1 == x) = [("h", .field (hVal : F)), ("s", wIn)].find? (·.1 == x))
    (evC : EvalExprN wD dSub [] locC (elabNatExpr CodecPrimSpec.codecReadTagU64AddCont) hD r hD') :
    hD' = hD ∧ ∃ (hS0 : Heap F) (a0 a8 : Nat) (rS : SourceValue F),
      ByteStreamRel hS0 [b0, b1, b2, b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a0) ∧
      (¬ ByteStreamRel hS0 [] (.ptr (.enum byteStreamEnum) a0)) ∧
      ((Value.ptr (.enum byteStreamEnum) a0 : SourceValue F) ≠ .ptr (.enum byteStreamEnum) a8) ∧
      TwoStreamRel hS0 wIn (.ptr (.enum byteStreamEnum) a0) wRest (.ptr (.enum byteStreamEnum) a8) r rS ∧
      EvalFnN wS dSub "IxCodec::read_tag_u64_add"
        [.field (hVal : F), .ptr (.enum byteStreamEnum) a0] hS0 rS hS0 := by
  have hfH : locC.find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
    rw [hpresC "h" (by decide) (by decide) (by decide) (by decide)]; simp
  obtain ⟨hS0, sFake, hBS0⟩ := byteStreamRel_exists_of_list (F := F) [b0, b1, b2, b3, b4, b5, b6, b7]
  have hBSOrig := hBS0
  cases hBS0 with | @cons _ _ a0 _ s1 hg0 hv0 hBS1 =>
  cases hBS1 with | @cons _ _ a1 _ s2 hg1 hv1 hBS2 =>
  cases hBS2 with | @cons _ _ a2 _ s3 hg2 hv2 hBS3 =>
  cases hBS3 with | @cons _ _ a3 _ s4 hg3 hv3 hBS4 =>
  cases hBS4 with | @cons _ _ a4 _ s5 hg4 hv4 hBS5 =>
  cases hBS5 with | @cons _ _ a5 _ s6 hg5 hv5 hBS6 =>
  cases hBS6 with | @cons _ _ a6 _ s7 hg6 hv6 hBS7 =>
  cases hBS7 with | @cons _ _ a7 _ s8 hg7 hv7 hBS8 =>
  cases hBS8 with | @nil a8 hg8 =>
  subst hv0; subst hv1; subst hv2; subst hv3; subst hv4; subst hv5; subst hv6; subst hv7
  have hNeBS : ∀ {bs1 bs2 : List UInt8} {u : SourceValue F},
      bs1.length ≠ bs2.length → ByteStreamRel hS0 bs1 u → ∀ {v}, ByteStreamRel hS0 bs2 v → u ≠ v := by
    intro bs1 bs2 u hlen hb1 v hb2 heq; subst heq
    have := byteStreamRel_det_sb fc hb1 hb2; rw [this] at hlen; exact hlen rfl
  have hBS1' : ByteStreamRel hS0 [b1, b2, b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a1) := .cons hg1 rfl (.cons hg2 rfl (.cons hg3 rfl (.cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8)))))))
  have hBS2' : ByteStreamRel hS0 [b2, b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a2) := .cons hg2 rfl (.cons hg3 rfl (.cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8))))))
  have hBS3' : ByteStreamRel hS0 [b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a3) := .cons hg3 rfl (.cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8)))))
  have hBS4' : ByteStreamRel hS0 [b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a4) := .cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8))))
  have hBS5' : ByteStreamRel hS0 [b5, b6, b7] (.ptr (.enum byteStreamEnum) a5) := .cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8)))
  have hBS6' : ByteStreamRel hS0 [b6, b7] (.ptr (.enum byteStreamEnum) a6) := .cons hg6 rfl (.cons hg7 rfl (.nil hg8))
  have hBS7' : ByteStreamRel hS0 [b7] (.ptr (.enum byteStreamEnum) a7) := .cons hg7 rfl (.nil hg8)
  have hBS8' : ByteStreamRel hS0 [] (.ptr (.enum byteStreamEnum) a8) := .nil hg8
  have hNeA8 : Value.ptr (.enum byteStreamEnum) a0 ≠ .ptr (.enum byteStreamEnum) a8 :=
    hNeBS (by simp) hBSOrig hBS8'
  let locS : Environment F Nat :=
    [ ("b7", .field (b7.toNat : F)), ("rest", .ptr (.enum byteStreamEnum) a8),
      ("b6", .field (b6.toNat : F)), ("b6_r", .ptr (.enum byteStreamEnum) a7),
      ("b5", .field (b5.toNat : F)), ("b5_r", .ptr (.enum byteStreamEnum) a6),
      ("b4", .field (b4.toNat : F)), ("b4_r", .ptr (.enum byteStreamEnum) a5),
      ("b3", .field (b3.toNat : F)), ("b3_r", .ptr (.enum byteStreamEnum) a4),
      ("b2", .field (b2.toNat : F)), ("b2_r", .ptr (.enum byteStreamEnum) a3),
      ("b1", .field (b1.toNat : F)), ("b1_r", .ptr (.enum byteStreamEnum) a2),
      ("b0", .field (b0.toNat : F)), ("b0_r", .ptr (.enum byteStreamEnum) a1),
      ("h", .field (hVal : F)), ("s", .ptr (.enum byteStreamEnum) a0) ]
  have hPure : isCodecPure ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"]
      (elabNatExpr (F := F) CodecPrimSpec.codecReadTagU64AddCont) = true := by
    rw [elabNatExpr, isCodecPure_map]; exact isCodecPure_codecReadTagU64AddCont
  have hEnvRel : EnvLookupRel (TwoStreamRel hS0 wIn (.ptr (.enum byteStreamEnum) a0)
      wRest (.ptr (.enum byteStreamEnum) a8)) locC locS := by
    intro x v1 hxNV hf1'
    by_cases hx0 : x = "b0"
    · subst hx0; rw [hf0, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx1 : x = "b1"
    · subst hx1; rw [hf1, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx2 : x = "b2"
    · subst hx2; rw [hf2, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx3 : x = "b3"
    · subst hx3; rw [hf3, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx4 : x = "b4"
    · subst hx4; rw [hf4, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx5 : x = "b5"
    · subst hx5; rw [hf5, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx6 : x = "b6"
    · subst hx6; rw [hf6, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx7 : x = "b7"
    · subst hx7; rw [hf7, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hxR : x = "rest"
    · subst hxR; rw [hRF, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .leftB⟩
    by_cases hxr0 : x = "b0_r"
    · subst hxr0; exact ⟨_, by simp [locS], .otherPtr hg1 (hNeBS (by simp) hBS1' hBSOrig) (hNeBS (by simp) hBS1' hBS8')⟩
    by_cases hxr1 : x = "b1_r"
    · subst hxr1; exact ⟨_, by simp [locS], .otherPtr hg2 (hNeBS (by simp) hBS2' hBSOrig) (hNeBS (by simp) hBS2' hBS8')⟩
    by_cases hxr2 : x = "b2_r"
    · subst hxr2; exact ⟨_, by simp [locS], .otherPtr hg3 (hNeBS (by simp) hBS3' hBSOrig) (hNeBS (by simp) hBS3' hBS8')⟩
    by_cases hxr3 : x = "b3_r"
    · subst hxr3; exact ⟨_, by simp [locS], .otherPtr hg4 (hNeBS (by simp) hBS4' hBSOrig) (hNeBS (by simp) hBS4' hBS8')⟩
    by_cases hxr4 : x = "b4_r"
    · subst hxr4; exact ⟨_, by simp [locS], .otherPtr hg5 (hNeBS (by simp) hBS5' hBSOrig) (hNeBS (by simp) hBS5' hBS8')⟩
    by_cases hxr5 : x = "b5_r"
    · subst hxr5; exact ⟨_, by simp [locS], .otherPtr hg6 (hNeBS (by simp) hBS6' hBSOrig) (hNeBS (by simp) hBS6' hBS8')⟩
    by_cases hxr6 : x = "b6_r"
    · subst hxr6; exact ⟨_, by simp [locS], .otherPtr hg7 (hNeBS (by simp) hBS7' hBSOrig) (hNeBS (by simp) hBS7' hBS8')⟩
    have hNotInB : x ∉ ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] := by
      simp [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]
    have hNotInBR : ∀ b ∈ (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String).dropLast, x ≠ b ++ "_r" := by
      intro b hb; simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    rw [hpresC x hxNV hNotInB hNotInBR hxR] at hf1'
    by_cases hxH : x = "h"
    · subst hxH; simp at hf1'; subst hf1'; exact ⟨_, by simp [locS], .field _⟩
    by_cases hxS : x = "s"
    · subst hxS; simp at hf1'; subst hf1'; exact ⟨_, by simp [locS], .leftA⟩
    simp [beq_eq_false_iff_ne.mpr (Ne.symm hxH), beq_eq_false_iff_ne.mpr (Ne.symm hxS)] at hf1'
  have hfvaVars : FieldVarsAgree ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"] locC locS := by
    intro x hx _ v hfx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf0, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf1, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf2, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf3, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf4, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf5, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf6, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf7, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hfH, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
  obtain ⟨rfl, rS, hrS, evCS⟩ := evalExprN_isCodecPure pureValRelSpec_twoStream hHFBwd.u8
    (codecHelperFieldOnly_of_base hBaseD) (h2 := hS0) hPure hEnvRel hfvaVars evC
  have evS : EvalFnN wS dSub "IxCodec::read_tag_u64_add"
      [.field (hVal : F), .ptr (.enum byteStreamEnum) a0] hS0 rS hS0 := by
    refine EvalFnN.intro (hPrepS _ rfl) ?_
    simp only [List.zip, CodecPrimSpec.codecReadTagU64AddBody, CodecPrimSpec.popBytesE,
      elabNatExpr_popOneE_var_sb]
    exact popSOneE_build_cons (curVar := "s") (bVar := "b0") (rVar := "b0_r") (by simp) hg0 <|
      popSOneE_build_cons (curVar := "b0_r") (bVar := "b1") (rVar := "b1_r") (by simp) hg1 <|
      popSOneE_build_cons (curVar := "b1_r") (bVar := "b2") (rVar := "b2_r") (by simp) hg2 <|
      popSOneE_build_cons (curVar := "b2_r") (bVar := "b3") (rVar := "b3_r") (by simp) hg3 <|
      popSOneE_build_cons (curVar := "b3_r") (bVar := "b4") (rVar := "b4_r") (by simp) hg4 <|
      popSOneE_build_cons (curVar := "b4_r") (bVar := "b5") (rVar := "b5_r") (by simp) hg5 <|
      popSOneE_build_cons (curVar := "b5_r") (bVar := "b6") (rVar := "b6_r") (by simp) hg6 <|
      popSOneE_build_cons (curVar := "b6_r") (bVar := "b7") (rVar := "rest") (by simp) hg7 evCS
  exact ⟨rfl, hS0, a0, a8, rS, hBSOrig, fun h => hNeBS (by simp) hBSOrig h rfl, hNeA8, hrS, evS⟩

/-- 2. Backward `TVR` soundness of `vCodecQual d "read_tag_u64_add"` (reuses
`CodecPrimSpec.eval_read_tag_u64_add` directly — zero carry-chain proofs duplicated!). -/
theorem vCodec_read_tag_u64_add_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepS : PrepReadTagU64Add wS)
    (hVC : VCodecWorld wD d)
    {dSub hVal : Nat} (hh : hVal ≤ 64)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag_u64_add") [.field (hVal : F), wIn] hD r hD') :
    TagWideBounds 3 ns ∧ hD' = hD ∧
    match decodeTagNWideNat 3 hVal ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag_u64_add hVC
  have hplain : Lower.isPlainExpr (vCodecReadTagU64AddBodyF (F := F) d) = true :=
    isPlainExpr_popDBytesF (by simp [Lower.isPlainExpr, Lower.isPlainList])
      (by rw [elabNatExpr, Lower.isPlainExpr_map]; exact isPlainExpr_codecReadTagU64AddCont)
      (by simp [Lower.isPlainExpr])
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn hplain ev
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD
      (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
      (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr body with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
      rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
    obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
    rw [decodeTagNWideNat_3_short (by simpa using hlt)]
    refine ⟨?_, rfl, rfl⟩
    rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals try simp [TagWideBounds, decodeU64LENat]
    simp at hlt; omega
  · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (have hlen := hBinds.length_eq; simp at hlen)
    rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩,
      _ | ⟨⟨h4, _, hf4⟩, _ | ⟨⟨h5, _, hf5⟩, _ | ⟨⟨h6, _, hf6⟩, _ | ⟨⟨h7, _, hf7⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
      codecReadTagU64AddCont_bytes_lt_256 fc hBaseD h0 h1 h2 h3 h4 h5 h6 h7
        hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 evC
    let b0 := UInt8.ofNat n0; let b1 := UInt8.ofNat n1; let b2 := UInt8.ofNat n2; let b3 := UInt8.ofNat n3
    let b4 := UInt8.ofNat n4; let b5 := UInt8.ofNat n5; let b6 := UInt8.ofNat n6; let b7 := UInt8.ofNat n7
    have hbt0 : b0.toNat = n0 := by simp [b0, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb0]
    have hbt1 : b1.toNat = n1 := by simp [b1, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb1]
    have hbt2 : b2.toNat = n2 := by simp [b2, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb2]
    have hbt3 : b3.toNat = n3 := by simp [b3, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb3]
    have hbt4 : b4.toNat = n4 := by simp [b4, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb4]
    have hbt5 : b5.toNat = n5 := by simp [b5, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb5]
    have hbt6 : b6.toNat = n6 := by simp [b6, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb6]
    have hbt7 : b7.toNat = n7 := by simp [b7, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb7]
    obtain ⟨rfl, hS0, a0, a8, rS, hBSOrig, hNotNilA0, hNeA8, hrS, evS⟩ :=
      readTagU64Add_transport_to_stream fc hBaseD hHFBwd hPrepS
        (hbt0.symm ▸ hf0) (hbt1.symm ▸ hf1) (hbt2.symm ▸ hf2) (hbt3.symm ▸ hf3)
        (hbt4.symm ▸ hf4) (hbt5.symm ▸ hf5) (hbt6.symm ▸ hf6) (hbt7.symm ▸ hf7)
        hRF (fun x hxNV hxB hxR hxRest => by simpa [List.zip] using hpresC x hxNV hxB hxR hxRest) evC
    have hSpec := CodecPrimSpec.eval_read_tag_u64_add fc hCodecS hh hBSOrig evS.toEvalFn
    rw [decodeTagNWide_3_cons8_sb, hbt0, hbt1, hbt2, hbt3, hbt4, hbt5, hbt6, hbt7] at hSpec
    refine ⟨?_, rfl, ?_⟩
    · simp [TagWideBounds, TagWordBounds, decodeU64LENat, natLimit]
      omega
    rw [decodeTagNWideNat_3_cons8]
    by_cases hlt64 : CodecPrimSpec.tagR5 hVal +
        (n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
          4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 + natLimit * n7) <
        CodecPrimSpec.u64Limit
    · simp only [hlt64, ↓reduceIte] at hSpec ⊢
      obtain ⟨_, hvLt, restPtr, hRestBS, rfl⟩ := hSpec
      cases hrS with
      | tuple items =>
        rcases items with _ | ⟨h0', _ | ⟨h1', _ | ⟨h2', _ | ⟨h3', hnil⟩⟩⟩⟩
        cases hnil
        rw [twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h0',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h1',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h2',
            twoStreamRel_inv_nil_leftB hRestBS hNotNilA0 h3']
        exact ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩
    · simp only [hlt64, ↓reduceIte] at hSpec ⊢
      obtain ⟨_, rfl⟩ := hSpec
      cases hrS with
      | tuple items =>
        rcases items with _ | ⟨h0', _ | ⟨h1', _ | ⟨h2', _ | ⟨h3', hnil⟩⟩⟩⟩
        cases hnil
        rw [twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h0',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h1',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h2',
            twoStreamRel_inv_leftA ⟨_, rfl⟩ hNeA8 h3']

/-- Shared arm helper (`c = 0, 1, 2`) for `vCodec_read_tag_wide_bwd_tvr`. -/
private theorem vCodec_read_tag_wide_arm_bwd_tvr (fc : FieldCompatible F) {P : Program}
    {cert : ShapeCert} {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub cVal hVal k rung : Nat} (hk : k ∈ [2, 3, 4])
    {rKExpr : Aiur.Generic.Expr F}
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hRung : ∀ locD' : Environment F Nat,
      locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
      ∀ v h', EvalExprN wD dSub [] locD' rKExpr hD v h' → h' = hD ∧ v = .field (rung : F))
    (hRungSmall : rung + 4294967296 < natLimit)
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalExprN wD dSub []
      [("c", .field (cVal : F)), ("h", .field (hVal : F)), ("s", wIn)]
      (.letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (.call (vCodecQual d "read_u64_le") (some []) [.literal (k : F), .var "s"])
        (.matchValue (.var "ok")
          [ (.literal 1, .tuple [.literal 1, .binary .add rKExpr (.var "lo"), .literal 0, .var "rest"])
          , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ])) hD r hD') :
    TagWordBounds k ns ∧ hD' = hD ∧
    match (decodeU64LENat k ns).map (fun (x, rs) => (rung + x, rs)) with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hkLt : k < natLimit := by simp at hk; unfold natLimit; omega
  cases ev with
  | letValue evCall hmTup evM =>
    obtain ⟨d1, vk, vs', _, _, _, eK, eS, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eK
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
    obtain ⟨rfl, hRes⟩ := vCodec_read_u64_le_bwd_tvr fc L hqD hnilD hconsD hu8 hVC hkLt hNL htvr cal
    cases hdec : decodeU64LENat k ns with
    | none =>
      rw [hdec] at hRes; subst hRes
      simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
      subst hmTup
      obtain ⟨_, _, _, _, evOk, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
      rcases selectArm_lit_step_sb hsel with ⟨h01, _, _⟩ | ⟨_, hselW⟩
      · exact False.elim (zero_ne_one_sb fc h01)
      · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
        rw [List.nil_append] at evArm
        have hfS : ((("ok", Value.field 0) :: ("lo", Value.field 0) :: ("rest", wIn) ::
            [("c", Value.field (cVal : F)), ("h", Value.field (hVal : F)), ("s", wIn)]).find?
            (·.1 == "s")) = some ("s", wIn) := by simp
        obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evArm
        exact ⟨by simp [TagWordBounds, hdec], rfl, rfl⟩
    | some p =>
      rcases p with ⟨x, restNs⟩
      rw [hdec] at hRes
      obtain ⟨_, hx4, vRest, wRest, hRNL, hRTVR, rfl⟩ := hRes
      have hxSmall : x < 4294967296 := hx4 (by simp at hk; omega)
      have hxLtNat : x < natLimit := by unfold natLimit; omega
      have hspX : CodecPrimSpec.split56 x = (x, 0) := CodecPrimSpec.split56_of_lt hxLtNat
      simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
      subst hmTup
      obtain ⟨_, _, _, _, evOk, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
      rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
      · rw [List.nil_append] at evArm
        obtain ⟨_, _, _, _, _, _, _, rfl, e1, eAdd, eZ, eR⟩ := evalExprN_tuple4_inv_sb evArm
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
        obtain ⟨vRK, vLo, _, evRK, evLo, hopAdd⟩ := Backward.evalExprN_binary_inv eAdd
        obtain ⟨rfl, rfl⟩ := hRung _ (by simp) _ _ evRK
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evLo (by simp; rfl)
        simp only [hspX, evalBinOp, Except.ok.injEq] at hopAdd; subst hopAdd
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
        have hvLtNat : rung + x < natLimit := by omega
        have hvU64 : rung + x < CodecPrimSpec.u64Limit := by unfold natLimit CodecPrimSpec.u64Limit at *; omega
        refine ⟨by simp [TagWordBounds, hdec, hxSmall], rfl, ?_⟩
        simp only [Option.map_some, CodecPrimSpec.split56_of_lt hvLtNat]
        exact ⟨hvU64, vRest, wRest, hRNL, hRTVR, by congr 1; simp [Nat.cast_add]⟩
      · exact False.elim (hne1 rfl)

/-- 3. Backward `TVR` soundness of `vCodecQual d "read_tag_wide"`. -/
theorem vCodec_read_tag_wide_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub cVal hVal : Nat} (hcLt : cVal < natLimit) (hh : hVal ≤ 64)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag_wide")
      [.field (cVal : F), .field (hVal : F), wIn] hD r hD') :
    TagWideBounds cVal ns ∧ hD' = hD ∧
    match decodeTagNWideNat cVal hVal ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag_wide hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [vCodecReadTagWideBodyF, Lower.isPlainExpr_map]; rfl) ev
  simp only [vCodecReadTagWideBodyF, CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE,
    CodecPrimSpec.mulE, callE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vc, _, _, _, evC, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evC (by simp; rfl)
  have hR2 : ∀ locD' : Environment F Nat,
      locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
      ∀ v h', EvalExprN wD dSub [] locD'
        (.binary .add (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
          (.binary .mul (.literal ((256 : Nat) : F)) (.var "h"))) hD v h' →
        h' = hD ∧ v = .field ((CodecPrimSpec.tagR2 hVal : Nat) : F) := by
    intro l hf v h' e
    obtain ⟨_, _, _, e1, e2, hop⟩ := Backward.evalExprN_binary_inv e
    obtain ⟨_, _, _, e2c, eh1, hm1⟩ := Backward.evalExprN_binary_inv e1
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2c
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf eh1
    obtain ⟨_, _, _, e256c, eh2, hm2⟩ := Backward.evalExprN_binary_inv e2
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e256c
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf eh2
    simp only [evalBinOp, Except.ok.injEq] at hm1 hm2; subst hm1; subst hm2
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨rfl, by simp [CodecPrimSpec.tagR2]⟩
  rcases selectArm_lit_step_sb hsel with ⟨hc0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
  · have hEq0 : cVal = 0 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc0; subst hEq0
    rw [List.nil_append] at evArm
    exact vCodec_read_tag_wide_arm_bwd_tvr fc L hqD hnilD hconsD hu8 hVC (cVal := 0) (by decide)
      hR2 (by unfold CodecPrimSpec.tagR2 natLimit; omega) hNL htvr
      (by simpa only [List.zip, List.zipWith, Nat.cast_zero, Nat.cast_one] using evArm)
  rcases selectArm_lit_step_sb hsel1 with ⟨hc1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
  · have hEq1 : cVal = 1 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc1; subst hEq1
    rw [List.nil_append] at evArm
    have hR3 : ∀ locD' : Environment F Nat,
        locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
        ∀ v h', EvalExprN wD dSub [] locD'
          (.binary .add (.binary .add (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
            (.binary .mul (.literal ((256 : Nat) : F)) (.var "h"))) (.literal ((65536 : Nat) : F)))
          hD v h' → h' = hD ∧ v = .field ((CodecPrimSpec.tagR3 hVal : Nat) : F) := by
      intro l hf v h' e
      obtain ⟨_, _, _, e1, e2, hop⟩ := Backward.evalExprN_binary_inv e
      obtain ⟨rfl, rfl⟩ := hR2 l hf _ _ e1
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      exact ⟨rfl, by simp [CodecPrimSpec.tagR3]⟩
    exact vCodec_read_tag_wide_arm_bwd_tvr fc L hqD hnilD hconsD hu8 hVC (cVal := 1) (by decide)
      hR3 (by unfold CodecPrimSpec.tagR3 CodecPrimSpec.tagR2 natLimit; omega) hNL htvr
      (by simpa only [List.zip, List.zipWith, Nat.cast_zero, Nat.cast_one] using evArm)
  rcases selectArm_lit_step_sb hsel2 with ⟨hc2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
  · have hEq2 : cVal = 2 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc2; subst hEq2
    rw [List.nil_append] at evArm
    have hR4 : ∀ locD' : Environment F Nat,
        locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
        ∀ v h', EvalExprN wD dSub [] locD'
          (.binary .add (.binary .add (.binary .add
            (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
            (.binary .mul (.literal ((256 : Nat) : F)) (.var "h")))
            (.literal ((65536 : Nat) : F))) (.literal ((16777216 : Nat) : F)))
          hD v h' → h' = hD ∧ v = .field ((CodecPrimSpec.tagR4 hVal : Nat) : F) := by
      intro l hf v h' e
      obtain ⟨_, _, _, e1, e2, hop⟩ := Backward.evalExprN_binary_inv e
      obtain ⟨_, _, _, e1a, e1b, hop1⟩ := Backward.evalExprN_binary_inv e1
      obtain ⟨rfl, rfl⟩ := hR2 l hf _ _ e1a
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1b
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
      simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      exact ⟨rfl, by simp [CodecPrimSpec.tagR4, CodecPrimSpec.tagR3]⟩
    exact vCodec_read_tag_wide_arm_bwd_tvr fc L hqD hnilD hconsD hu8 hVC (by decide)
      hR4 (by unfold CodecPrimSpec.tagR4 CodecPrimSpec.tagR3 CodecPrimSpec.tagR2 natLimit; omega) hNL htvr
      (by simpa only [List.zip, List.zipWith, Nat.cast_zero, Nat.cast_one] using evArm)
  rcases selectArm_lit_step_sb hsel3 with ⟨hc3, rfl, rfl⟩ | ⟨hne3, hselW⟩
  · have hEq3 : cVal = 3 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc3; subst hEq3
    rw [List.nil_append] at evArm
    obtain ⟨d1, vh, vs', _, _, _, eH, eS, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH (by simp; rfl)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
    exact vCodec_read_tag_u64_add_bwd_tvr fc L hqD hnilD hconsD hCodecS hBaseD hHFBwd hPrepAddS
      hVC hh hNL htvr cal
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
    rw [List.nil_append] at evArm
    have hfS : (["c", "h", "s"].zip [.field (cVal : F), .field (hVal : F), wIn]).find? (·.1 == "s") = some ("s", wIn) := by
      simp [List.zip]
    obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS (by simpa [Nat.cast_zero] using evArm)
    have hne : cVal ≠ 0 ∧ cVal ≠ 1 ∧ cVal ≠ 2 ∧ cVal ≠ 3 :=
      ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]),
       fun h => hne2 (by simp [h]), fun h => hne3 (by simp [h])⟩
    have hnone : decodeTagNWideNat cVal hVal ns = none := by
      unfold decodeTagNWideNat; split <;> simp_all
    rw [hnone]
    refine ⟨?_, rfl, rfl⟩
    unfold TagWideBounds
    split <;> simp_all

/-- 4. Backward `TVR` soundness of `vCodecQual d "read_tag_tail"`. -/
theorem vCodec_read_tag_tail_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub qVal hVal : Nat} (hqLt : qVal < 256) (hh : hVal ≤ 64)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag_tail")
      [.field (qVal : F), .field (hVal : F), wIn] hD r hD') :
    TagTailBounds qVal hVal ns ∧ hD' = hD ∧
    match decodeTagNTailNat qVal hVal ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag_tail hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  obtain ⟨vLt, _, _, _, evLt, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨_, vq, vh, _, _, _, eQ, eH, calLt⟩ := KernelPrimSpec.evalExprN_call2_inv evLt
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eQ (by simp; rfl)
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH (by simp; rfl)
  obtain ⟨rfl, a, b, ha, hb, hva, hvb, rfl⟩ := hBaseD.u8_raw_lt _ _ _ _ _ calLt.toEvalFn
  have haE : qVal = a := fc.natCast_inj (by omega) (by omega) (Value.field.inj hva)
  have hbE : hVal = b := fc.natCast_inj (by omega) (by omega) (Value.field.inj hvb)
  subst haE; subst hbE
  by_cases hltQH : qVal < hVal
  · simp only [hltQH, ↓reduceIte] at hsel
    rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
    · rw [List.nil_append] at evArm
      rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr evArm with
        ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
      · cases hNL with
        | nil _ =>
          have hfS : [("q", Value.field (qVal : F)), ("h", Value.field (hVal : F)), ("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
          obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
          simp [TagTailBounds, decodeTagNTailNat, hltQH]
      · cases hNL with
        | cons _ htlNL =>
          obtain ⟨_, _, _, _, _, _, _, rfl, e1, eAdd, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
          obtain ⟨v1, v2, _, e12, eLo, hop2⟩ := Backward.evalExprN_binary_inv eAdd
          obtain ⟨va, vb, _, ea, eb, hop1⟩ := Backward.evalExprN_binary_inv e12
          obtain ⟨_, _, _, e2c, eh2, hmH⟩ := Backward.evalExprN_binary_inv ea
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2c
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eh2 (by simp; rfl)
          obtain ⟨_, _, _, e256c, eq2, hmQ⟩ := Backward.evalExprN_binary_inv eb
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e256c
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eq2 (by simp; rfl)
          obtain ⟨rfl, hbn, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 hnLt (by simp) eLo
          simp only [evalBinOp, Except.ok.injEq] at hmH hmQ; subst hmH; subst hmQ
          simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
          simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
          have hvLt : CodecPrimSpec.tagR1 hVal + 256 * qVal + n < natLimit := by
            unfold CodecPrimSpec.tagR1 natLimit; omega
          have hvU64 : CodecPrimSpec.tagR1 hVal + 256 * qVal + n < CodecPrimSpec.u64Limit := by
            unfold natLimit CodecPrimSpec.u64Limit at *; omega
          refine ⟨by simp [TagTailBounds, hltQH, hbn], rfl, ?_⟩
          simp only [decodeTagNTailNat, hltQH, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
          exact ⟨hvU64, vTl, wTl, htlNL, htlTVR, by
            congr 1; simp [CodecPrimSpec.tagR1]⟩
    · exact False.elim (hne1 (by simp))
  · simp only [hltQH, ↓reduceIte] at hsel
    rcases selectArm_lit_step_sb hsel with ⟨h01, _, _⟩ | ⟨_, hselW⟩
    · rw [Nat.cast_zero] at h01; exact False.elim (zero_ne_one_sb fc h01)
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
      rw [List.nil_append] at evArm
      cases evArm with
      | call _ haC calW =>
        cases haC with
        | cons eSub t1 =>
          cases t1 with
          | cons eH2 t2 =>
            cases t2 with
            | cons eS2 t3 =>
              cases t3
              obtain ⟨_, _, _, eQ2, eH1, hopSub⟩ := Backward.evalExprN_binary_inv eSub
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eQ2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH1 (by simp; rfl)
              simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS2 (by simp; rfl)
              have hsub : (qVal : F) - (hVal : F) = ((qVal - hVal : Nat) : F) := by
                rw [Nat.cast_sub (by omega)]
              rw [hsub] at calW
              have hRes := vCodec_read_tag_wide_bwd_tvr fc L hqD hnilD hconsD hCodecS hBaseD hHFBwd
                hPrepAddS hu8 hVC (by unfold natLimit; omega) hh hNL htvr calW
              simpa [TagTailBounds, decodeTagNTailNat, hltQH] using hRes

omit [Field F] in
private theorem matchPattern_tuple4_inv_sb {wD : World F} {hD : Heap F}
    {n0 n1 n2 n3 : String} {v0 v1 v2 v3 : SourceValue F} {binds : Environment F Nat}
    (hm : wD.matchPattern [] hD (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
      (.tuple [v0, v1, v2, v3]) = .ok (some binds)) :
    binds = [(n0, v0), (n1, v1), (n2, v2), (n3, v3)] := by
  simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hm
  exact hm.symm

private theorem evalExprN_call3_inv_sb {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.call nm (some []) [e0, e1, e2]) h r h') :
    ∃ d1 v0 v1 v2 h1 h2 h3, d1 < d ∧
      EvalExprN w d [] loc e0 h v0 h1 ∧
      EvalExprN w d [] loc e1 h1 v1 h2 ∧
      EvalExprN w d [] loc e2 h2 v2 h3 ∧
      EvalFnN w d1 nm [v0, v1, v2] h3 r h' := by
  cases ev with
  | call hlt ha cal =>
    rcases ha with _ | ⟨ev0, _ | ⟨ev1, _ | ⟨ev2, hnil⟩⟩⟩
    cases hnil
    have hinst : instanceName [] nm (some []) = nm := by simp [instanceName, Instance.symbol]
    rw [hinst] at cal
    exact ⟨_, _, _, _, _, _, _, hlt, ev0, ev1, ev2, cal⟩

private theorem evalExprN_let_inv_sb {w : World F} {d : Nat} {loc : Environment F Nat}
    {pat : Aiur.Generic.Pattern F} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue pat e body) h r h') :
    ∃ v1 h1 binds, EvalExprN w d [] loc e h v1 h1 ∧
      w.matchPattern [] h1 pat v1 = .ok (some binds) ∧
      EvalExprN w d [] (binds ++ loc) body h1 r h' := by
  cases ev with
  | letValue ev1 hm ev2 => exact ⟨_, _, _, ev1, hm, ev2⟩

private theorem vCodec_read_tag0_match_arm_bwd (fc : FieldCompatible F) {wD : World F}
    {dSub : Nat} {locD : Environment F Nat} {okVal loVal hiVal wRest wIn r : SourceValue F}
    {hD hD' : Heap F}
    (hfS : locD.find? (·.1 == "s") = some ("s", wIn))
    (evM2 : EvalExprN wD dSub []
      (("ok", okVal) :: ("lo", loVal) :: ("hi", hiVal) :: ("r", wRest) :: locD)
      (.matchValue (.var "ok")
        [ (.literal 1, .tuple [.literal 1, .var "lo", .var "hi", .var "r"])
        , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ]) hD r hD') :
    (okVal = .field 0 → hD' = hD ∧ r = .tuple [.field 0, .field 0, .field 0, wIn]) ∧
    (okVal = .field 1 → hD' = hD ∧ r = .tuple [.field 1, loVal, hiVal, wRest]) := by
  obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv evM2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
  constructor
  · intro h0; subst h0
    rcases selectArm_lit_step_sb hsel2 with ⟨h01, _, _⟩ | ⟨_, hsel2W⟩
    · exact False.elim (zero_ne_one_sb fc h01)
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hsel2W
      rw [List.nil_append] at evArm2
      exact fail4_bwd_sb (by simp [hfS]) evArm2
  · intro h1; subst h1
    rcases selectArm_lit_step_sb hsel2 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
    · rw [List.nil_append] at evArm2
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eLo, eHi, eR2⟩ := evalExprN_tuple4_inv_sb evArm2
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLo (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eHi (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
      exact ⟨rfl, rfl⟩
    · exact False.elim (hne1 rfl)

private theorem evalExprN_sub128_inv_sb {wD : World F} {dSub n : Nat}
    {locD : Environment F Nat} {hD hD' : Heap F} {v : SourceValue F}
    (hle : 128 ≤ n)
    (hfBf : locD.find? (·.1 == "bf") = some ("bf", .field (n : F)))
    (ev : EvalExprN wD dSub [] locD
      (.binary .sub (.var "bf") (.literal ((128 : Nat) : F))) hD v hD') :
    hD' = hD ∧ v = .field ((n - 128 : Nat) : F) := by
  obtain ⟨_, _, _, eBf2, e128', hopSub⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfBf eBf2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e128'
  simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
  exact ⟨rfl, by rw [Nat.cast_sub hle]⟩

set_option maxRecDepth 2000 in
/-- 5. Backward `TVR` soundness of `vCodecQual d "read_tag0"`. -/
theorem vCodec_read_tag0_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag0") [wIn] hD r hD') :
    TagN0Bounds ns ∧ hD' = hD ∧
    match decodeTagN0Nat ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag0 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr body with
    ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
  · cases hNL with
    | nil _ =>
      have hfS : [("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      exact ⟨trivial, rfl, rfl⟩
  · cases hNL with
    | cons _ htlNL =>
      obtain ⟨vbf, _, evBf, evM1⟩ := Backward.evalExprN_let_bind_inv evC
      obtain ⟨_, vb', _, _, evB, calTo⟩ := KernelPrimSpec.evalExprN_call1_inv evBf
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evB (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := hBaseD.u8_to_field _ _ _ _ calTo.toEvalFn
      obtain ⟨vLt, _, _, _, evLt, hsel1, evArm1⟩ := KernelPrimSpec.evalExprN_match_inv evM1
      obtain ⟨_, va, vb, _, _, _, eBf, e128, calLt⟩ := KernelPrimSpec.evalExprN_call2_inv evLt
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e128
      obtain ⟨rfl, a, b, ha, hb, hva, hvb, rfl⟩ := hBaseD.u8_raw_lt _ _ _ _ _ calLt.toEvalFn
      have haE : n = a := fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj hva)
      have hbE : 128 = b := fc.natCast_inj (by omega) (by omega) (Value.field.inj hvb)
      subst haE; subst hbE
      by_cases hlt128 : n < 128
      · simp only [hlt128, ↓reduceIte] at hsel1
        rcases selectArm_lit_step_sb hsel1 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
        · rw [List.nil_append] at evArm1
          obtain ⟨_, _, _, _, _, _, _, rfl, e1, eBf2, eZ, eR⟩ := evalExprN_tuple4_inv_sb evArm1
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf2 (by simp; rfl)
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
          have hvLt : n < natLimit := by unfold natLimit; omega
          have hvU64 : n < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
          refine ⟨⟨by omega, fun h => (h hlt128).elim⟩, rfl, ?_⟩
          simp only [decodeTagN0Nat, hlt128, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
          exact ⟨hvU64, vTl, wTl, htlNL, htlTVR, by simp⟩
        · exact False.elim (hne1 (by simp))
      · simp only [hlt128, ↓reduceIte] at hsel1
        rcases selectArm_lit_step_sb hsel1 with ⟨h01, _, _⟩ | ⟨_, hselW⟩
        · rw [Nat.cast_zero] at h01; exact False.elim (zero_ne_one_sb fc h01)
        · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
          rw [List.nil_append] at evArm1
          obtain ⟨_, _, _, evTail, hmTup, evM2⟩ := evalExprN_let_inv_sb evArm1
          obtain ⟨_, _, _, _, _, _, _, _, eSub, e64, eR, calTail⟩ := evalExprN_call3_inv_sb evTail
          obtain ⟨rfl, rfl⟩ := evalExprN_sub128_inv_sb (Nat.le_of_not_lt hlt128) (by simp) eSub
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e64
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
          obtain ⟨hBounds, rfl, hTailRes⟩ := vCodec_read_tag_tail_bwd_tvr fc L hqD hnilD hconsD hCodecS
            hBaseD hHFBwd hPrepAddS hu8 hVC (qVal := n - 128) (hVal := 64)
            (by omega) (Nat.le_refl 64) htlNL htlTVR calTail
          refine ⟨⟨by omega, fun _ => hBounds⟩, ?_⟩
          simp only [decodeTagN0Nat, hlt128, ↓reduceIte]
          cases hdec : decodeTagNTailNat (n - 128) 64 _ with
          | none =>
            rw [hdec] at hTailRes; subst hTailRes
            have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
            exact (vCodec_read_tag0_match_arm_bwd fc rfl
              (by simpa only [List.cons_append, List.nil_append] using evM2)).1 rfl
          | some p =>
            rcases p with ⟨v, restNs⟩
            rw [hdec] at hTailRes
            obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hTailRes
            have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
            obtain ⟨rfl, rfl⟩ := (vCodec_read_tag0_match_arm_bwd fc rfl
              (by simpa only [List.cons_append, List.nil_append] using evM2)).2 rfl
            exact ⟨rfl, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩

/-- 6. Backward `TVR` soundness of `vCodecQual d "read_tag2"`. -/
theorem vCodec_read_tag2_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag2") [wIn] hD r hD') :
    TagN2Bounds ns ∧ hD' = hD ∧
    match decodeTagN2Nat ns with
    | some (flag, v, restNs) =>
      flag < 4 ∧ v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field (flag : F), .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag2 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr body with
    ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
  · cases hNL with
    | nil _ =>
      have hfS : [("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
      obtain ⟨rfl, rfl⟩ := fail5_bwd_sb hfS evF
      exact ⟨trivial, rfl, rfl⟩
  · cases hNL with
    | cons _ htlNL =>
      cases evC with
      | letValue evBD hmBD ev1 =>
        obtain ⟨_, vb', _, _, evB, calBD⟩ := KernelPrimSpec.evalExprN_call1_inv evBD
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evB (by simp; rfl)
        obtain ⟨rfl, bNat, hbLt, hvb, rfl⟩ := hBaseD.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
        have hbE : n = bNat := fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj hvb)
        subst hbE
        simp [List.range_succ, List.range_zero, World.matchPattern, matchPatternWith,
          matchListWith, bind, Except.bind, pure, Except.pure] at hmBD
        subst hmBD
        obtain ⟨vFl, _, evFl, ev2⟩ := Backward.evalExprN_let_bind_inv (by simpa using ev1)
        obtain ⟨_, _, _, eK6, e2K7, hopFl⟩ := Backward.evalExprN_binary_inv evFl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK6 (by simp; rfl)
        obtain ⟨_, _, _, e2c, eK7, hmK7⟩ := Backward.evalExprN_binary_inv e2K7
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK7 (by simp; rfl)
        simp only [evalBinOp, Except.ok.injEq] at hmK7; subst hmK7
        simp only [evalBinOp, Except.ok.injEq] at hopFl; subst hopFl
        have hFlagEq : (((n / 64) % 2 : Nat) : F) + 2 * (((n / 128) % 2 : Nat) : F) =
            ((n / 64 : Nat) : F) := by
          have h : (n / 64) % 2 + 2 * ((n / 128) % 2) = n / 64 := by omega
          calc (((n / 64) % 2 : Nat) : F) + 2 * (((n / 128) % 2 : Nat) : F)
              = (((n / 64) % 2 + 2 * ((n / 128) % 2) : Nat) : F) := by push_cast; rfl
            _ = ((n / 64 : Nat) : F) := by rw [h]
        rw [hFlagEq] at ev2
        obtain ⟨vLo, _, evLo, evM⟩ := Backward.evalExprN_let_bind_inv ev2
        obtain ⟨_, _, _, eL3, e16, hopL4⟩ := Backward.evalExprN_binary_inv evLo
        obtain ⟨_, _, _, eL2, e8, hopL3⟩ := Backward.evalExprN_binary_inv eL3
        obtain ⟨_, _, _, eL1, e4, hopL2⟩ := Backward.evalExprN_binary_inv eL2
        obtain ⟨_, _, _, eK0, e2, hopL1⟩ := Backward.evalExprN_binary_inv eL1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK0 (by simp; rfl)
        obtain ⟨_, _, _, ec1, ek1, hm1⟩ := Backward.evalExprN_binary_inv e2
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek1 (by simp; rfl)
        obtain ⟨_, _, _, ec2, ek2, hm2⟩ := Backward.evalExprN_binary_inv e4
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek2 (by simp; rfl)
        obtain ⟨_, _, _, ec3, ek3, hm3⟩ := Backward.evalExprN_binary_inv e8
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek3 (by simp; rfl)
        obtain ⟨_, _, _, ec4, ek4, hm4⟩ := Backward.evalExprN_binary_inv e16
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek4 (by simp; rfl)
        simp only [evalBinOp, Except.ok.injEq] at hm1; subst hm1
        simp only [evalBinOp, Except.ok.injEq] at hopL1; subst hopL1
        simp only [evalBinOp, Except.ok.injEq] at hm2; subst hm2
        simp only [evalBinOp, Except.ok.injEq] at hopL2; subst hopL2
        simp only [evalBinOp, Except.ok.injEq] at hm3; subst hm3
        simp only [evalBinOp, Except.ok.injEq] at hopL3; subst hopL3
        simp only [evalBinOp, Except.ok.injEq] at hm4; subst hm4
        simp only [evalBinOp, Except.ok.injEq] at hopL4; subst hopL4
        have hLowEq : ((((n % 2 : Nat) : F) + 2 * (((n / 2) % 2 : Nat) : F)) +
            4 * (((n / 4) % 2 : Nat) : F) +
            8 * (((n / 8) % 2 : Nat) : F) +
            16 * (((n / 16) % 2 : Nat) : F)) = ((n % 32 : Nat) : F) := by
          have h : n % 2 + 2 * ((n / 2) % 2) + 4 * ((n / 4) % 2) + 8 * ((n / 8) % 2) + 16 * ((n / 16) % 2) = n % 32 := by omega
          calc ((((n % 2 : Nat) : F) + 2 * (((n / 2) % 2 : Nat) : F)) +
                4 * (((n / 4) % 2 : Nat) : F) +
                8 * (((n / 8) % 2 : Nat) : F) +
                16 * (((n / 16) % 2 : Nat) : F))
              = ((n % 2 + 2 * ((n / 2) % 2) + 4 * ((n / 4) % 2) + 8 * ((n / 8) % 2) + 16 * ((n / 16) % 2) : Nat) : F) := by push_cast; rfl
            _ = ((n % 32 : Nat) : F) := by rw [h]
        rw [hLowEq] at evM
        obtain ⟨vk5, _, _, _, evK5, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evK5 (by simp; rfl)
        by_cases hlt32 : n % 64 < 32
        · have hk5Z : (n / 32) % 2 = 0 := by omega
          rw [hk5Z] at hsel
          rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne0, _⟩
          · rw [List.nil_append] at evArm
            obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eF, eL, eZ, eR⟩ := evalExprN_tuple5_inv_sb evArm
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eF (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eL (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
            have hpay : n % 64 = n % 32 := by omega
            have hvLt : n % 64 < natLimit := by unfold natLimit; omega
            have hvU64 : n % 64 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
            refine ⟨⟨by omega, fun h => (h hlt32).elim⟩, rfl, ?_⟩
            simp only [decodeTagN2Nat, hlt32, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
            rw [hpay]
            exact ⟨by omega, by omega, vTl, wTl, htlNL, htlTVR, by simp⟩
          · exact False.elim (hne0 (by simp))
        · have hk5O : (n / 32) % 2 = 1 := by omega
          rw [hk5O] at hsel
          rcases selectArm_lit_step_sb hsel with ⟨h10, _, _⟩ | ⟨_, hselW⟩
          · rw [Nat.cast_one] at h10; exact False.elim (zero_ne_one_sb fc h10.symm)
          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
            rw [List.nil_append] at evArm
            cases evArm with
            | letValue evTail hmTup evM2 =>
              obtain ⟨_, _, _, _, _, _, _, _, eLow2, e16', eR, calTail⟩ := evalExprN_call3_inv_sb evTail
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLow2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e16'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
              have hpaySub : n % 64 - 32 = n % 32 := by omega
              obtain ⟨hBounds, rfl, hTailRes⟩ := vCodec_read_tag_tail_bwd_tvr fc L hqD hnilD hconsD hCodecS
                hBaseD hHFBwd hPrepAddS hu8 hVC (qVal := n % 32) (hVal := 16) (by omega) (by omega) htlNL htlTVR
                (by simpa using calTail)
              refine ⟨⟨by omega, fun _ => by rw [hpaySub]; exact hBounds⟩, ?_⟩
              simp only [decodeTagN2Nat, hlt32, ↓reduceIte, hpaySub]
              cases hdec : decodeTagNTailNat (n % 32) 16 _ with
              | none =>
                rw [hdec] at hTailRes; subst hTailRes
                have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                rcases selectArm_lit_step_sb hsel2 with ⟨h01, _, _⟩ | ⟨_, hsel2W⟩
                · exact False.elim (zero_ne_one_sb fc h01)
                · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hsel2W
                  rw [List.nil_append] at evArm2
                  exact fail5_bwd_sb (by simp) evArm2
              | some p =>
                rcases p with ⟨v, restNs⟩
                rw [hdec] at hTailRes
                obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hTailRes
                have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                rcases selectArm_lit_step_sb hsel2 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
                · rw [List.nil_append] at evArm2
                  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eFl2, eLo2, eHi2, eR2⟩ := evalExprN_tuple5_inv_sb evArm2
                  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eFl2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLo2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eHi2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
                  exact ⟨rfl, by omega, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩
                · exact False.elim (hne1 rfl)

/-- 7. Backward `TVR` soundness of `vCodecQual d "read_tag4"`. -/
theorem vCodec_read_tag4_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag4") [wIn] hD r hD') :
    TagN4Bounds ns ∧ hD' = hD ∧
    match decodeTagN4Nat ns with
    | some (flag, v, restNs) =>
      flag < 16 ∧ v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field (flag : F), .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag4 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr body with
    ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
  · cases hNL with
    | nil _ =>
      have hfS : [("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
      obtain ⟨rfl, rfl⟩ := fail5_bwd_sb hfS evF
      exact ⟨trivial, rfl, rfl⟩
  · cases hNL with
    | cons _ htlNL =>
      cases evC with
      | letValue evBD hmBD ev1 =>
        obtain ⟨_, vb', _, _, evB, calBD⟩ := KernelPrimSpec.evalExprN_call1_inv evBD
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evB (by simp; rfl)
        obtain ⟨rfl, bNat, hbLt, hvb, rfl⟩ := hBaseD.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
        have hbE : n = bNat := fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj hvb)
        subst hbE
        simp [List.range_succ, List.range_zero, World.matchPattern, matchPatternWith,
          matchListWith, bind, Except.bind, pure, Except.pure] at hmBD
        subst hmBD
        obtain ⟨vFl, _, evFl, ev2⟩ := Backward.evalExprN_let_bind_inv (by simpa using ev1)
        obtain ⟨_, _, _, eF2, e8, hopF3⟩ := Backward.evalExprN_binary_inv evFl
        obtain ⟨_, _, _, eF1, e4, hopF2⟩ := Backward.evalExprN_binary_inv eF2
        obtain ⟨_, _, _, eK4, e2, hopF1⟩ := Backward.evalExprN_binary_inv eF1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK4 (by simp; rfl)
        obtain ⟨_, _, _, ec1, ek5, hm1⟩ := Backward.evalExprN_binary_inv e2
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek5 (by simp; rfl)
        obtain ⟨_, _, _, ec2, ek6, hm2⟩ := Backward.evalExprN_binary_inv e4
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek6 (by simp; rfl)
        obtain ⟨_, _, _, ec3, ek7, hm3⟩ := Backward.evalExprN_binary_inv e8
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek7 (by simp; rfl)
        simp only [evalBinOp, Except.ok.injEq] at hm1; subst hm1
        simp only [evalBinOp, Except.ok.injEq] at hopF1; subst hopF1
        simp only [evalBinOp, Except.ok.injEq] at hm2; subst hm2
        simp only [evalBinOp, Except.ok.injEq] at hopF2; subst hopF2
        simp only [evalBinOp, Except.ok.injEq] at hm3; subst hm3
        simp only [evalBinOp, Except.ok.injEq] at hopF3; subst hopF3
        have hFlagEq : ((((n / 16) % 2 : Nat) : F) + 2 * (((n / 32) % 2 : Nat) : F)) +
            4 * (((n / 64) % 2 : Nat) : F) +
            8 * (((n / 128) % 2 : Nat) : F) = ((n / 16 : Nat) : F) := by
          have h : (n / 16) % 2 + 2 * ((n / 32) % 2) + 4 * ((n / 64) % 2) + 8 * ((n / 128) % 2) = n / 16 := by omega
          calc ((((n / 16) % 2 : Nat) : F) + 2 * (((n / 32) % 2 : Nat) : F)) +
                4 * (((n / 64) % 2 : Nat) : F) +
                8 * (((n / 128) % 2 : Nat) : F)
              = (((n / 16) % 2 + 2 * ((n / 32) % 2) + 4 * ((n / 64) % 2) + 8 * ((n / 128) % 2) : Nat) : F) := by push_cast; rfl
            _ = ((n / 16 : Nat) : F) := by rw [h]
        rw [hFlagEq] at ev2
        obtain ⟨vLo, _, evLo, evM⟩ := Backward.evalExprN_let_bind_inv ev2
        obtain ⟨_, _, _, eL1, e4', hopL2⟩ := Backward.evalExprN_binary_inv evLo
        obtain ⟨_, _, _, eK0, e2', hopL1⟩ := Backward.evalExprN_binary_inv eL1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK0 (by simp; rfl)
        obtain ⟨_, _, _, ec1', ek1, hm1'⟩ := Backward.evalExprN_binary_inv e2'
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec1'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek1 (by simp; rfl)
        obtain ⟨_, _, _, ec2', ek2, hm2'⟩ := Backward.evalExprN_binary_inv e4'
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec2'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek2 (by simp; rfl)
        simp only [evalBinOp, Except.ok.injEq] at hm1'; subst hm1'
        simp only [evalBinOp, Except.ok.injEq] at hopL1; subst hopL1
        simp only [evalBinOp, Except.ok.injEq] at hm2'; subst hm2'
        simp only [evalBinOp, Except.ok.injEq] at hopL2; subst hopL2
        have hLowEq : (((n % 2 : Nat) : F) + 2 * (((n / 2) % 2 : Nat) : F)) +
            4 * (((n / 4) % 2 : Nat) : F) = ((n % 8 : Nat) : F) := by
          have h : n % 2 + 2 * ((n / 2) % 2) + 4 * ((n / 4) % 2) = n % 8 := by omega
          calc (((n % 2 : Nat) : F) + 2 * (((n / 2) % 2 : Nat) : F)) +
                4 * (((n / 4) % 2 : Nat) : F)
              = ((n % 2 + 2 * ((n / 2) % 2) + 4 * ((n / 4) % 2) : Nat) : F) := by push_cast; rfl
            _ = ((n % 8 : Nat) : F) := by rw [h]
        rw [hLowEq] at evM
        obtain ⟨vk3, _, _, _, evK3, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evK3 (by simp; rfl)
        by_cases hlt8 : n % 16 < 8
        · have hk3Z : (n / 8) % 2 = 0 := by omega
          rw [hk3Z] at hsel
          rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne0, _⟩
          · rw [List.nil_append] at evArm
            obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eF, eL, eZ, eR⟩ := evalExprN_tuple5_inv_sb evArm
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eF (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eL (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
            have hpay : n % 16 = n % 8 := by omega
            have hvLt : n % 16 < natLimit := by unfold natLimit; omega
            have hvU64 : n % 16 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
            refine ⟨⟨by omega, fun h => (h hlt8).elim⟩, rfl, ?_⟩
            simp only [decodeTagN4Nat, hlt8, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
            rw [hpay]
            exact ⟨by omega, by omega, vTl, wTl, htlNL, htlTVR, by simp⟩
          · exact False.elim (hne0 (by simp))
        · have hk3O : (n / 8) % 2 = 1 := by omega
          rw [hk3O] at hsel
          rcases selectArm_lit_step_sb hsel with ⟨h10, _, _⟩ | ⟨_, hselW⟩
          · rw [Nat.cast_one] at h10; exact False.elim (zero_ne_one_sb fc h10.symm)
          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
            rw [List.nil_append] at evArm
            cases evArm with
            | letValue evTail hmTup evM2 =>
              obtain ⟨_, _, _, _, _, _, _, _, eLow2, e4'', eR, calTail⟩ := evalExprN_call3_inv_sb evTail
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLow2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e4''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
              have hpaySub : n % 16 - 8 = n % 8 := by omega
              obtain ⟨hBounds, rfl, hTailRes⟩ := vCodec_read_tag_tail_bwd_tvr fc L hqD hnilD hconsD hCodecS
                hBaseD hHFBwd hPrepAddS hu8 hVC (qVal := n % 8) (hVal := 4) (by omega) (by omega) htlNL htlTVR
                (by simpa using calTail)
              refine ⟨⟨by omega, fun _ => by rw [hpaySub]; exact hBounds⟩, ?_⟩
              simp only [decodeTagN4Nat, hlt8, ↓reduceIte, hpaySub]
              cases hdec : decodeTagNTailNat (n % 8) 4 _ with
              | none =>
                rw [hdec] at hTailRes; subst hTailRes
                have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                rcases selectArm_lit_step_sb hsel2 with ⟨h01, _, _⟩ | ⟨_, hsel2W⟩
                · exact False.elim (zero_ne_one_sb fc h01)
                · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hsel2W
                  rw [List.nil_append] at evArm2
                  exact fail5_bwd_sb (by simp) evArm2
              | some p =>
                rcases p with ⟨v, restNs⟩
                rw [hdec] at hTailRes
                obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hTailRes
                have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                rcases selectArm_lit_step_sb hsel2 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
                · rw [List.nil_append] at evArm2
                  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eFl2, eLo2, eHi2, eR2⟩ := evalExprN_tuple5_inv_sb evArm2
                  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eFl2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLo2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eHi2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
                  exact ⟨rfl, by omega, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩
                · exact False.elim (hne1 rfl)

private theorem failAddr32_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD
      (.tuple [.literal 0,
               .array [.literal 0, .literal 0, .literal 0, .literal 0,
                       .literal 0, .literal 0, .literal 0, .literal 0],
               .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .tuple (List.replicate 8 (.field 0)), w0] := by
  obtain ⟨_, _, _, _, _, rfl, e0, eArr, eS⟩ := evalExprN_tuple3_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  cases eArr with
  | array haA =>
    rcases haA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
    cases hnil
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a0
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a1
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a2
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a3
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a4
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a5
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a6
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a7
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
    exact ⟨rfl, rfl⟩

/-- Single 4-byte word step inversion for `vCodec_read_addr32_bwd_tvr`. -/
private theorem popDWord4F_inv_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD)
    {curVar wVar restVar : String} {contD : Aiur.Generic.Expr F}
    {locD : Environment F Nat} {hD hD' : Heap F} {ns : List Nat}
    {fv : Val} {wIn0 wCur r : SourceValue F}
    (hcurNV : (!strHasPrefix "_v_" curVar) = true)
    (hvars : popVarsOk ["_b0", "_b1", "_b2", "_b3"] restVar = true)
    (hwNeR : wVar ≠ restVar) (hwNeS : wVar ≠ "s") (hrestNeS : restVar ≠ "s")
    (hcur : locD.find? (·.1 == curVar) = some (curVar, wCur))
    (hsOrig : locD.find? (·.1 == "s") = some ("s", wIn0))
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wCur)
    (ev : EvalExprN wD depth [] locD
      (popDWord4F d (.var curVar) wVar restVar
        (.tuple [.literal 0,
                 .array [.literal 0, .literal 0, .literal 0, .literal 0,
                         .literal 0, .literal 0, .literal 0, .literal 0],
                 .var "s"]) contD) hD r hD') :
    (ns.length < 4 ∧ hD' = hD ∧ r = .tuple [.field 0, .tuple (List.replicate 8 (.field 0)), wIn0]) ∨
    (∃ b0 b1 b2 b3 restNs vRest wRest locD',
      ns = b0 :: b1 :: b2 :: b3 :: restNs ∧
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      FirNatListVal cNil.key cCons.key restNs vRest ∧
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
      locD'.find? (·.1 == wVar) = some (wVar, .field (((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 : Nat) : F))) ∧
      locD'.find? (·.1 == restVar) = some (restVar, wRest) ∧
      locD'.find? (·.1 == "s") = some ("s", wIn0) ∧
      (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ ["_b0", "_b1", "_b2", "_b3"] →
        (∀ b ∈ (["_b0", "_b1", "_b2", "_b3"] : List String).dropLast, x ≠ b ++ "_r") →
        x ≠ restVar → x ≠ wVar → locD'.find? (·.1 == x) = locD.find? (·.1 == x)) ∧
      EvalExprN wD depth [] locD' contD hD r hD') := by
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["_b0", "_b1", "_b2", "_b3"])
      (curVar := curVar) (restVar := restVar) hcurNV hvars hcur hNL htvr ev with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn0) := by
      rw [hpresF "s" (by decide) (by decide) (by decide) hrestNeS.symm, hsOrig]
    obtain ⟨rfl, rfl⟩ := failAddr32_bwd_sb hfS evF
    exact Or.inl ⟨hlt, rfl, rfl⟩
  · rcases pop with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    all_goals try (have hlen := hBinds.length_eq; simp at hlen)
    rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩, _⟩⟩⟩⟩
    obtain ⟨vw, _, evW, evBody⟩ := Backward.evalExprN_let_bind_inv evC
    obtain ⟨rfl, hb0, hb1, hb2, hb3, rfl⟩ := evalExprN_pack4_bwd_nat fc hu8 h0 h1 h2 h3 hf0 hf1 hf2 hf3 evW
    have hfS : ((wVar, Value.field (((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 : Nat) : F))) :: locC).find? (·.1 == "s") = some ("s", wIn0) := by
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hwNeS]
      rw [hpresC "s" (by decide) (by decide) (by decide) hrestNeS.symm, hsOrig]
    refine Or.inr ⟨_, _, _, _, restNs, vRest, wRest, _, rfl, hb0, hb1, hb2, hb3, hRNL, hRTVR,
      by simp, by simp [beq_eq_false_iff_ne.mpr hwNeR, hRF], hfS, ?_, evBody⟩
    intro x hxNV hxB hxR hxRest hxW
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hxW.symm]
    exact hpresC x hxNV hxB hxR hxRest

/-- 8. Backward `TVR` soundness of `vCodecQual d "read_addr32"`. -/
theorem vCodec_read_addr32_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_addr32") [wIn] hD r hD') :
    hD' = hD ∧
    match decodeAddr32Nat ns with
    | some (ws, restNs) =>
      ws.length = 8 ∧ (∀ x ∈ ws, x < 4294967296) ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .tuple (ws.map fun x => .field (x : F)), wRest]
    | none => r = .tuple [.field 0, .tuple (List.replicate 8 (.field 0)), wIn] := by
  have hfn := vCodecWorld_hasFn_read_addr32 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  have hNoneShort : ∀ {xs : List Nat}, xs.length < 32 → decodeAddr32Nat xs = none := by
    intro xs hlt
    unfold decodeAddr32Nat; split
    · simp at hlt; omega
    · rfl
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "s") (wVar := "_w0") (restVar := "_s1") (wIn0 := wIn)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) hNL htvr body with
    ⟨hlt, rfl, rfl⟩ | ⟨a0, a1, a2, a3, r1, v1, w1, l1, rfl, ha0, ha1, ha2, ha3, hNL1, hTVR1, hw0, hs1, hS1, _, ev1⟩
  · rw [hNoneShort (by omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s1") (wVar := "_w1") (restVar := "_s2")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hS1 hNL1 hTVR1 ev1 with
    ⟨hlt, rfl, rfl⟩ | ⟨a4, a5, a6, a7, r2, v2, w2, l2, rfl, ha4, ha5, ha6, ha7, hNL2, hTVR2, hw1, hs2, hS2, hp2, ev2⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s2") (wVar := "_w2") (restVar := "_s3")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs2 hS2 hNL2 hTVR2 ev2 with
    ⟨hlt, rfl, rfl⟩ | ⟨a8, a9, a10, a11, r3, v3, w3, l3, rfl, ha8, ha9, ha10, ha11, hNL3, hTVR3, hw2, hs3, hS3, hp3, ev3⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s3") (wVar := "_w3") (restVar := "_s4")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs3 hS3 hNL3 hTVR3 ev3 with
    ⟨hlt, rfl, rfl⟩ | ⟨a12, a13, a14, a15, r4, v4, w4, l4, rfl, ha12, ha13, ha14, ha15, hNL4, hTVR4, hw3, hs4, hS4, hp4, ev4⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s4") (wVar := "_w4") (restVar := "_s5")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs4 hS4 hNL4 hTVR4 ev4 with
    ⟨hlt, rfl, rfl⟩ | ⟨a16, a17, a18, a19, r5, v5, w5, l5, rfl, ha16, ha17, ha18, ha19, hNL5, hTVR5, hw4, hs5, hS5, hp5, ev5⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s5") (wVar := "_w5") (restVar := "_s6")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs5 hS5 hNL5 hTVR5 ev5 with
    ⟨hlt, rfl, rfl⟩ | ⟨a20, a21, a22, a23, r6, v6, w6, l6, rfl, ha20, ha21, ha22, ha23, hNL6, hTVR6, hw5, hs6, hS6, hp6, ev6⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s6") (wVar := "_w6") (restVar := "_s7")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs6 hS6 hNL6 hTVR6 ev6 with
    ⟨hlt, rfl, rfl⟩ | ⟨a24, a25, a26, a27, r7, v7, w7, l7, rfl, ha24, ha25, ha26, ha27, hNL7, hTVR7, hw6, hs7, hS7, hp7, ev7⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s7") (wVar := "_w7") (restVar := "_s8")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs7 hS7 hNL7 hTVR7 ev7 with
    ⟨hlt, rfl, rfl⟩ | ⟨a28, a29, a30, a31, r8, v8, w8, l8, rfl, ha28, ha29, ha30, ha31, hNL8, hTVR8, hw7, hs8, _, hp8, ev8⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  -- Recover `_w0.._w7` in `l8` via `hp2..hp8`
  have hw0_8 :=
    (hp8 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp4 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp3 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp2 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw0
  have hw1_8 :=
    (hp8 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp4 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp3 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw1
  have hw2_8 :=
    (hp8 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp4 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw2
  have hw3_8 :=
    (hp8 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw3
  have hw4_8 :=
    (hp8 "_w4" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w4" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w4" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw4
  have hw5_8 :=
    (hp8 "_w5" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w5" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw5
  have hw6_8 :=
    (hp8 "_w6" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw6
  obtain ⟨_, _, _, _, _, rfl, e1, eArr, eR⟩ := evalExprN_tuple3_inv_sb ev8
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  cases eArr with
  | array haA =>
    rcases haA with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
    cases hnil
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw0_8 x0
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw1_8 x1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw2_8 x2
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw3_8 x3
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw4_8 x4
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw5_8 x5
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw6_8 x6
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw7 x7
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hs8 eR
    refine ⟨rfl, rfl, ?_, v8, w8, hNL8, hTVR8, rfl⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem failSkip_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD (.tuple [.literal 0, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, w0] := by
  obtain ⟨_, _, _, rfl, e0, eS⟩ := evalExprN_tuple2_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

/-- Shared arm helper (`1..7`) for `vCodec_skip_bytes_n_bwd_tvr`. -/
private theorem skipArm_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {bVars : List String} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hvars : popVarsOk bVars "rest" = true)
    (hsNotB : "s" ∉ bVars)
    (hsNotBR : ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r")
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalExprN wD depth [] [("n", .field (bVars.length : F)), ("s", wIn)]
      (popDBytesF d (.tuple [.literal 0, .var "s"]) bVars (.var "s") "rest"
        (.tuple [.literal 1, .var "rest"])) hD r hD') :
    hD' = hD ∧
    (if bVars.length ≤ ns.length then
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key (ns.drop bVars.length) vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, wRest]
     else r = .tuple [.field 0, wIn]) := by
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := bVars) (curVar := "s") (restVar := "rest")
      (by decide) hvars (by simp) hNL htvr ev with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
      rw [hpresF "s" (by decide) hsNotB hsNotBR (by decide)]; simp
    obtain ⟨rfl, rfl⟩ := failSkip_bwd_sb hfS evF
    have hnot : ¬ (bVars.length ≤ ns.length) := by omega
    simp [hnot]
  · obtain ⟨_, _, _, rfl, e1, eR⟩ := evalExprN_tuple2_inv_sb evC
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
    have hlen : pop.length = bVars.length := hBinds.length_eq.symm
    have hle : bVars.length ≤ (pop ++ restNs).length := by simp [hlen]
    have hdrop : (pop ++ restNs).drop bVars.length = restNs := by rw [← hlen, List.drop_left]
    refine ⟨rfl, ?_⟩
    simp only [hle, ↓reduceIte, hdrop]
    exact ⟨vRest, wRest, hRNL, hRTVR, rfl⟩

/-- 9. Backward `TVR` soundness + exact depth bound (`Nat.min n ns.length ≤ 8 * (dSub + 1)`) for
`vCodecQual d "skip_bytes_n"` (works on arbitrary `List Nat` tails without traversing untouched tails!). -/
theorem vCodec_skip_bytes_n_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hVC : VCodecWorld wD d) :
    ∀ (dSub : Nat) {n : Nat} (_ : n < natLimit)
      {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F},
      FirNatListVal cNil.key cCons.key ns fv →
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn →
      EvalFnN wD dSub (vCodecQual d "skip_bytes_n") [.field (n : F), wIn] hD r hD' →
      hD' = hD ∧ Nat.min n ns.length ≤ 8 * (dSub + 1) ∧
      (if n ≤ ns.length then
        ∃ vRest wRest, FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
          r = .tuple [.field 1, wRest]
       else r = .tuple [.field 0, wIn]) := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro n hnLt ns fv wIn r hD hD' hNL htvr ev
    have hfn := vCodecWorld_hasFn_skip_bytes_n hVC
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
    rcases selectArm_lit_step_sb hsel with ⟨hn0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn0; subst this
      rw [List.nil_append] at evArm
      obtain ⟨_, _, _, rfl, e1, eS⟩ := evalExprN_tuple2_inv_sb evArm
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
      refine ⟨rfl, by simp, ?_⟩
      simp only [Nat.zero_le, ↓reduceIte, List.drop_zero]
      exact ⟨fv, wIn, hNL, htvr, rfl⟩
    rcases selectArm_lit_step_sb hsel1 with ⟨hn1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn1; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel2 with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn2; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel3 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn3; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel4 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn4; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel5 with ⟨hn5, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn5; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel6 with ⟨hn6, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn6; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel7 with ⟨hn7, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn7; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
      rw [List.nil_append] at evArm
      have hnGe8 : 8 ≤ n := by
        have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
          ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
           fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
           fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
        omega
      rcases popDBytesF_inv_tvr L hqD hnilD hconsD
          (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
          (restVar := "r8") (by decide) (by decide) (by simp) hNL htvr evArm with
        ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vR8, wR8, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
      · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
        obtain ⟨rfl, rfl⟩ := failSkip_bwd_sb hfS evF
        have hlt8 : ns.length < 8 := by simpa using hlt
        have hnot : ¬ (n ≤ ns.length) := by omega
        exact ⟨rfl, Nat.le_trans (Nat.min_le_right _ _) (by omega), by simp [hnot]⟩
      · have hfN : locC.find? (·.1 == "n") = some ("n", .field (n : F)) := by
          rw [hpresC "n" (by decide) (by decide) (by decide) (by decide)]; simp
        have hfS : locC.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresC "s" (by decide) (by decide) (by decide) (by decide)]; simp
        cases evC with
        | letValue evRec hmTup evM =>
          obtain ⟨d1, vsub, vr8, _, _, hltD, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
          obtain ⟨_, _, _, eNv, e8, hopSub⟩ := Backward.evalExprN_binary_inv eSub
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfN eNv
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
          simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR8
          rw [show (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) from by rw [Nat.cast_sub hnGe8]] at calRec
          obtain ⟨rfl, hMinRec, hRec⟩ := ih d1 hltD (by omega) hRNL hRTVR calRec
          have hPopLen : pop.length = 8 := hBinds.length_eq.symm
          have hMinAll : Nat.min n (pop ++ restNs).length ≤ 8 * (dSub + 1) := by
            simp only [List.length_append, hPopLen, Nat.min_def] at hMinRec ⊢
            split at hMinRec <;> split <;> omega
          by_cases hle : n - 8 ≤ restNs.length
          · simp only [hle, ↓reduceIte] at hRec
            obtain ⟨vRest, wRest, hDropNL, hDropTVR, rfl⟩ := hRec
            simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
            subst hmTup
            obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
            rcases selectArm_lit_step_sb hselM with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
            · rw [List.nil_append] at evArmM
              obtain ⟨_, _, _, rfl, e1, eR2⟩ := evalExprN_tuple2_inv_sb evArmM
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
              have hleAll : n ≤ (pop ++ restNs).length := by simp [hPopLen]; omega
              have hdropAll : (pop ++ restNs).drop n = restNs.drop (n - 8) := by
                rw [List.drop_append, hPopLen, List.drop_eq_nil_of_le (by omega), List.nil_append]
              refine ⟨rfl, hMinAll, ?_⟩
              simp only [hleAll, ↓reduceIte, hdropAll]
              exact ⟨vRest, wRest, hDropNL, hDropTVR, rfl⟩
            · exact False.elim (hne1 rfl)
          · simp only [hle, ↓reduceIte] at hRec
            subst hRec
            simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
            subst hmTup
            obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
            rcases selectArm_lit_step_sb hselM with ⟨h01, _, _⟩ | ⟨_, hselMW⟩
            · exact False.elim (zero_ne_one_sb fc h01)
            · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselMW
              rw [List.nil_append] at evArmM
              obtain ⟨rfl, rfl⟩ := failSkip_bwd_sb (w0 := wIn) (by simp [hfS]) evArmM
              have hnotAll : ¬ (n ≤ (pop ++ restNs).length) := by simp [hPopLen]; omega
              exact ⟨rfl, hMinAll, by simp only [hnotAll, ↓reduceIte]⟩

/-- General `TVR` inversion of `consDVarsF` on arbitrary `List Nat` heads satisfying `TVR` on `L.shHead`
(for `vCodec_read_bytes_slice_bwd_tvr` on arbitrary `List Nat` tails!). -/
private theorem evalExprN_consDVarsF_bwd_tvr_nat {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {locD : Environment F Nat} {tailExpr : Aiur.Generic.Expr F} :
    ∀ {bVars : List String} {xs : List Nat} {hD hD' : Heap F} {vOutD : SourceValue F},
      List.Forall₂ (fun nm x =>
        TypedBackward.TVR P cert (scanFeatures P) hD
          (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat x)) (.field (x : F)) ∧
        locD.find? (·.1 == nm) = some (nm, .field (x : F))) bVars xs →
      EvalExprN wD depth [] locD (consDVarsF d bVars tailExpr) hD vOutD hD' →
      ∃ hTail vTailD,
        EvalExprN wD depth [] locD tailExpr hD vTailD hTail ∧
        Heap.Extends hTail hD' ∧
        (∀ {tailNs : List Nat} {vTailFir : Val},
          Heap.Extends hD hTail →
          FirNatListVal cNil.key cCons.key tailNs vTailFir →
          TypedBackward.TVR P cert (scanFeatures P) hTail (.data dByte) vTailFir vTailD →
          ∃ vOutFir, FirNatListVal cNil.key cCons.key (xs ++ tailNs) vOutFir ∧
            TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vOutFir vOutD)
  | [], [], _, _, _, .nil, ev =>
    ⟨_, _, ev, Heap.Extends.refl _, fun _ hNL hT => ⟨_, hNL, hT⟩⟩
  | bVar :: more, x :: rest, hD, hD', vOutD, .cons ⟨hHead, hfx⟩ hfl, ev => by
    simp only [consDVarsF] at ev
    cases ev with
    | construct ha =>
      rcases ha with _ | ⟨eHd, _ | ⟨eTl, hnil⟩⟩
      cases hnil
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfx eHd
      obtain ⟨vMid, hMid, evMid, rfl, rfl⟩ := Backward.evalExprN_store_inv eTl
      obtain ⟨hTail, vTailD, evTail, ext1, hRec⟩ :=
        evalExprN_consDVarsF_bwd_tvr_nat L hqD hconsD hfl evMid
      have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
        simp [instanceName, Instance.symbol]
      refine ⟨hTail, vTailD, evTail, ext1.trans (Heap.Extends.snoc _ _), ?_⟩
      intro tailNs vTailFir ext0T hNL hT
      obtain ⟨vMidFir, hMidNL, hMidTVR⟩ := hRec ext0T hNL hT
      have htyMid : vMid.type = .enum (dataQName dByte) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
          TypedBackward.TVR_data_noPtr_inv L.hnoPtr hMidTVR
        simp
      have extAll := ext0T.trans (ext1.trans (Heap.Extends.snoc hMid vMid))
      rw [hinstD, hqD, hconsD, htyMid]
      exact ⟨.ctor cCons [.lit (.nat x), vMidFir], .cons rfl hMidNL,
        TVR_dataByteList_cons_head L (hHead.extend extAll) (by simp)
          (hMidTVR.extend (Heap.Extends.snoc hMid vMid))⟩

private theorem evalExprN_dataNilF_inv {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {hD hD' : Heap F} {v : SourceValue F}
    (ev : EvalExprN wD depth [] locD (dataNilF d) hD v hD') :
    hD' = hD ∧ v = .construct (qualified d.enumName) d.nilCtor [] := by
  have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
    simp [instanceName, Instance.symbol]
  cases ev with
  | construct ha => cases ha; rw [hinstD]; exact ⟨rfl, rfl⟩

private theorem failSlice_bwd_sb {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD (.tuple [.literal 0, dataNilF d, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], w0] := by
  obtain ⟨_, _, _, _, _, rfl, e0, eNil, eS⟩ := evalExprN_tuple3_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := evalExprN_dataNilF_inv eNil
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

/-- Shared arm helper (`1..7`) for `vCodec_read_bytes_slice_bwd_tvr`. -/
private theorem sliceArm_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {bVars : List String} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hvars : popVarsOk bVars "rest" = true)
    (hsNotB : "s" ∉ bVars)
    (hsNotBR : ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r")
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalExprN wD depth [] [("n", .field (bVars.length : F)), ("s", wIn)]
      (popDBytesF d (.tuple [.literal 0, dataNilF d, .var "s"]) bVars (.var "s") "rest"
        (.tuple [.literal 1, consDVarsF d bVars (dataNilF d), .var "rest"])) hD r hD') :
    Heap.Extends hD hD' ∧
    (if bVars.length ≤ ns.length then
      ∃ vSl wSl vRest wRest,
        FirNatListVal cNil.key cCons.key (ns.take bVars.length) vSl ∧
        TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vSl wSl ∧
        FirNatListVal cNil.key cCons.key (ns.drop bVars.length) vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, wSl, wRest]
     else
      ∃ wNil,
        TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) (.ctor cNil []) wNil ∧
        r = .tuple [.field 0, wNil, wIn]) := by
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := bVars) (curVar := "s") (restVar := "rest")
      (by decide) hvars (by simp) hNL htvr ev with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
      rw [hpresF "s" (by decide) hsNotB hsNotBR (by decide)]; simp
    obtain ⟨rfl, rfl⟩ := failSlice_bwd_sb hfS evF
    have hnot : ¬ (bVars.length ≤ ns.length) := by omega
    simp only [hnot, ↓reduceIte]
    exact ⟨Heap.Extends.refl _, _, hqD ▸ hnilD ▸ TVR_dataByteList_nil L _, rfl⟩
  · obtain ⟨_, _, _, _, _, rfl, e1, eCons, eR⟩ := evalExprN_tuple3_inv_sb evC
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
    obtain ⟨hTail, vTailD, evNil, extD, hConsTVR⟩ :=
      evalExprN_consDVarsF_bwd_tvr_nat L hqD hconsD (hBinds.imp fun _ _ h => ⟨h.2.1, h.2.2⟩) eCons
    obtain ⟨rfl, rfl⟩ := evalExprN_dataNilF_inv evNil
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
    have hNilTVR : TypedBackward.TVR P cert (scanFeatures P) hTail (.data dByte) (.ctor cNil [])
        (.construct (qualified d.enumName) d.nilCtor []) := by
      rw [hqD, hnilD]; exact TVR_dataByteList_nil L hTail
    obtain ⟨vSl, hSlNL, hSlTVR⟩ := hConsTVR (Heap.Extends.refl _) (.nil rfl) hNilTVR
    have hlen : pop.length = bVars.length := hBinds.length_eq.symm
    have hle : bVars.length ≤ (pop ++ restNs).length := by simp [hlen]
    have htake : (pop ++ restNs).take bVars.length = pop ++ [] := by
      rw [← hlen, List.take_left, List.append_nil]
    have hdrop : (pop ++ restNs).drop bVars.length = restNs := by rw [← hlen, List.drop_left]
    simp only [hle, ↓reduceIte, htake, hdrop]
    exact ⟨extD, vSl, _, vRest, wRest, hSlNL, hSlTVR, hRNL, hRTVR.extend extD, rfl⟩

/-- 10. Backward `TVR` soundness + exact depth bound (`Nat.min n ns.length ≤ 8 * (dSub + 1)`) for
`vCodecQual d "read_bytes_slice"` (works on arbitrary `List Nat` tails without traversing untouched tails!). -/
theorem vCodec_read_bytes_slice_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hVC : VCodecWorld wD d) :
    ∀ (dSub : Nat) {n : Nat} (_ : n < natLimit)
      {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F},
      FirNatListVal cNil.key cCons.key ns fv →
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn →
      EvalFnN wD dSub (vCodecQual d "read_bytes_slice") [.field (n : F), wIn] hD r hD' →
      Heap.Extends hD hD' ∧ Nat.min n ns.length ≤ 8 * (dSub + 1) ∧
      (if n ≤ ns.length then
        ∃ vSl wSl vRest wRest,
          FirNatListVal cNil.key cCons.key (ns.take n) vSl ∧
          TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vSl wSl ∧
          FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vRest wRest ∧
          r = .tuple [.field 1, wSl, wRest]
       else
        ∃ wNil,
          TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) (.ctor cNil []) wNil ∧
          r = .tuple [.field 0, wNil, wIn]) := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro n hnLt ns fv wIn r hD hD' hNL htvr ev
    have hfn := vCodecWorld_hasFn_read_bytes_slice hVC
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
    rcases selectArm_lit_step_sb hsel with ⟨hn0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn0; subst this
      rw [List.nil_append] at evArm
      obtain ⟨_, _, _, _, _, rfl, e1, eNil, eS⟩ := evalExprN_tuple3_inv_sb evArm
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_dataNilF_inv eNil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
      refine ⟨Heap.Extends.refl _, by simp, ?_⟩
      simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero]
      exact ⟨.ctor cNil [], _, fv, wIn, .nil rfl, hqD ▸ hnilD ▸ TVR_dataByteList_nil L _,
        hNL, htvr, rfl⟩
    rcases selectArm_lit_step_sb hsel1 with ⟨hn1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn1; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel2 with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn2; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel3 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn3; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel4 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn4; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel5 with ⟨hn5, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn5; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel6 with ⟨hn6, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn6; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel7 with ⟨hn7, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn7; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
      rw [List.nil_append] at evArm
      have hnGe8 : 8 ≤ n := by
        have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
          ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
           fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
           fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
        omega
      rcases popDBytesF_inv_tvr L hqD hnilD hconsD
          (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
          (restVar := "r8") (by decide) (by decide) (by simp) hNL htvr evArm with
        ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vR8, wR8, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
      · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
        obtain ⟨rfl, rfl⟩ := failSlice_bwd_sb hfS evF
        have hlt8 : ns.length < 8 := by simpa using hlt
        have hnot : ¬ (n ≤ ns.length) := by omega
        exact ⟨Heap.Extends.refl _, Nat.le_trans (Nat.min_le_right _ _) (by omega), by
          simp only [hnot, ↓reduceIte]
          exact ⟨_, hqD ▸ hnilD ▸ TVR_dataByteList_nil L _, rfl⟩⟩
      · have hfN : locC.find? (·.1 == "n") = some ("n", .field (n : F)) := by
          rw [hpresC "n" (by decide) (by decide) (by decide) (by decide)]; simp
        have hfS : locC.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresC "s" (by decide) (by decide) (by decide) (by decide)]; simp
        obtain ⟨vRec, hRecHeap, bindsRec, evRec, hmTup, evM⟩ := evalExprN_let_inv_sb evC
        obtain ⟨d1, vsub, vr8, _, _, hltD, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
        obtain ⟨_, _, _, eNv, e8, hopSub⟩ := Backward.evalExprN_binary_inv eSub
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfN eNv
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
        simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR8
        rw [show (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) from by rw [Nat.cast_sub hnGe8]] at calRec
        obtain ⟨ext1, hMinRec, hRec⟩ := ih d1 hltD (by omega) hRNL hRTVR calRec
        have hPopLen : pop.length = 8 := hBinds.length_eq.symm
        have hMinAll : Nat.min n (pop ++ restNs).length ≤ 8 * (dSub + 1) := by
          simp only [List.length_append, hPopLen, Nat.min_def] at hMinRec ⊢
          split at hMinRec <;> split <;> omega
        by_cases hle : n - 8 ≤ restNs.length
        · simp only [hle, ↓reduceIte] at hRec
          obtain ⟨vSl1, wSl1, vRest, wRest, hSl1NL, hSl1TVR, hDropNL, hDropTVR, rfl⟩ := hRec
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
          subst hmTup
          obtain ⟨_, _, _, hOkHeap, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
          rcases selectArm_lit_step_sb hselM with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
          · rw [List.nil_append] at evArmM
            obtain ⟨_, _, _, h1t, _, rfl, e1, eCons, eR2⟩ := evalExprN_tuple3_inv_sb evArmM
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
            have hBinds2 : List.Forall₂ (fun nm x =>
                TypedBackward.TVR P cert (scanFeatures P) h1t
                  (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat x)) (.field (x : F)) ∧
                (("ok", .field 1) :: ("tl", wSl1) :: ("rest", wRest) :: locC).find? (·.1 == nm) =
                  some (nm, .field (x : F)))
                ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] pop := by
              rcases hBinds with _ | ⟨⟨_,ht0,h0⟩, _ | ⟨⟨_,ht1,h1⟩, _ | ⟨⟨_,ht2,h2⟩, _ | ⟨⟨_,ht3,h3⟩,
                _ | ⟨⟨_,ht4,h4⟩, _ | ⟨⟨_,ht5,h5⟩, _ | ⟨⟨_,ht6,h6⟩, _ | ⟨⟨_,ht7,h7⟩, hnilB⟩⟩⟩⟩⟩⟩⟩⟩
              cases hnilB
              exact .cons ⟨ht0.extend ext1, by simp [h0]⟩ <|
                .cons ⟨ht1.extend ext1, by simp [h1]⟩ <|
                .cons ⟨ht2.extend ext1, by simp [h2]⟩ <|
                .cons ⟨ht3.extend ext1, by simp [h3]⟩ <|
                .cons ⟨ht4.extend ext1, by simp [h4]⟩ <|
                .cons ⟨ht5.extend ext1, by simp [h5]⟩ <|
                .cons ⟨ht6.extend ext1, by simp [h6]⟩ <|
                .cons ⟨ht7.extend ext1, by simp [h7]⟩ .nil
            obtain ⟨hTail, vTl', evTl, extCons, hConsTVR⟩ :=
              evalExprN_consDVarsF_bwd_tvr_nat L hqD hconsD hBinds2 eCons
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evTl (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
            obtain ⟨vOutFir, hOutNL, hOutTVR⟩ := hConsTVR (Heap.Extends.refl _) hSl1NL hSl1TVR
            have hleAll : n ≤ (pop ++ restNs).length := by simp [hPopLen]; omega
            have htakeAll : (pop ++ restNs).take n = pop ++ restNs.take (n - 8) := by
              rw [List.take_append, hPopLen, List.take_of_length_le (by omega)]
            have hdropAll : (pop ++ restNs).drop n = restNs.drop (n - 8) := by
              rw [List.drop_append, hPopLen, List.drop_eq_nil_of_le (by omega), List.nil_append]
            refine ⟨ext1.trans extCons, hMinAll, ?_⟩
            simp only [hleAll, ↓reduceIte, htakeAll, hdropAll]
            exact ⟨vOutFir, _, vRest, wRest,
              hOutNL, hOutTVR, hDropNL, hDropTVR.extend extCons, rfl⟩
          · exact False.elim (hne1 rfl)
        · simp only [hle, ↓reduceIte] at hRec
          obtain ⟨wNil, hNilTVR, rfl⟩ := hRec
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
          subst hmTup
          obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
          rcases selectArm_lit_step_sb hselM with ⟨h01, _, _⟩ | ⟨_, hselMW⟩
          · exact False.elim (zero_ne_one_sb fc h01)
          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselMW
            rw [List.nil_append] at evArmM
            obtain ⟨_, _, _, _, _, rfl, e0, eTl, eS⟩ := evalExprN_tuple3_inv_sb evArmM
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eTl (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp [hfS]; rfl)
            have hnotAll : ¬ (n ≤ (pop ++ restNs).length) := by simp [hPopLen]; omega
            exact ⟨ext1, hMinAll, by simp only [hnotAll, ↓reduceIte]; exact ⟨wNil, hNilTVR, rfl⟩⟩

end VCodecMirrors

/-! ## Section 3: `StageBSpec`, `virtualOrigWorldAB`, Discovery, & Decidable Checker -/

section StageBSpecsAndWorld

variable {F : Type} [Field F] [DecidableEq F]

/-- Adapted TagN result struct descriptor for Stage A × Stage B (`rest` is `d.enumName` in
`lpOrig` and `Bytes::Stream` in `fnsRun`). -/
structure StageBTagDesc where
  enumName      : String
  mkCtor        : String
  hasFlag       : Bool
  okKind        : CodecPrimLink.BoolRepKind
  splitTagToU32 : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Adapted `ParseAddrWords` result struct descriptor for Stage A × Stage B. -/
structure StageBAddrDesc where
  enumName  : String
  mkCtor    : String
  okKind    : CodecPrimLink.BoolRepKind
  wordsKind : CodecPrimLink.Words8RepKind
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Adapted `ParseBytes` result struct descriptor for Stage A × Stage B. -/
structure StageBBytesDesc where
  enumName : String
  mkCtor   : String
  okKind   : CodecPrimLink.BoolRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Adapted `SkipRes` result struct descriptor for Stage A × Stage B. -/
structure StageBSkipDesc where
  enumName : String
  mkCtor   : String
  okKind   : CodecPrimLink.BoolRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

/-- All 9 Stage B stream-typed bindings handled natively across Stage A (`ByteList → Bytes::Stream`). -/
inductive StageBOpKind where
  | digestToStream (dw : BytesPrimLink.DigestWordsDesc)
  | prependDigest  (dw : BytesPrimLink.DigestWordsDesc)
  | writeU32Le
  | readTag0       (td? : Option StageBTagDesc)
  | readTag2       (td? : Option StageBTagDesc)
  | readTag4       (td? : Option StageBTagDesc)
  | readAddr32     (ad? : Option StageBAddrDesc)
  | readBytesSlice (bd? : Option StageBBytesDesc)
  | skipBytesN     (sd? : Option StageBSkipDesc)
  deriving BEq, DecidableEq, Repr

/-- Specification of one Stage B stream-typed bound function in `(lpOrig, fnsRun)`. -/
structure StageBSpec where
  fnName : String
  params : List String
  kind   : StageBOpKind
  deriving BEq, DecidableEq, Repr

def StageBOpKind.needsBytesPrim : StageBOpKind → Bool
  | .digestToStream _ | .prependDigest _ => true
  | _ => false

def StageBOpKind.needsCodecPrim : StageBOpKind → Bool
  | .digestToStream _ | .prependDigest _ => false
  | _ => true

def stageBUnpackDigestE (dw : BytesPrimLink.DigestWordsDesc) (pfx : String) (e : Expr)
    (k : Expr → Expr) : Expr :=
  let scr := if dw.boxed then .load e else e
  let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
  matchE scr
    [ (.construct (.named dw.enumName []) dw.ctorName (vs.map .bind),
       k (.array (vs.map vE))) ]

def stageBUnpackDigestF (dw : BytesPrimLink.DigestWordsDesc) (pfx : String)
    (e : Aiur.Generic.Expr F) (k : Aiur.Generic.Expr F → Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  let scr := if dw.boxed then .load e else e
  let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
  .matchValue scr
    [ (.construct (.named (qualified dw.enumName) []) dw.ctorName (vs.map .bind),
       k (.array (vs.map .var))) ]

def stageBWrapBoolE (k : CodecPrimLink.BoolRepKind) (e : Expr) : Expr :=
  match k with
  | .field => e
  | .boolEnum bd =>
    matchE e
      [ (.literal 0, .construct bd.enumName (some []) bd.falseCtor [])
      , (.wildcard, .construct bd.enumName (some []) bd.trueCtor []) ]

def stageBWrapBoolF (k : CodecPrimLink.BoolRepKind) (e : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  match k with
  | .field => e
  | .boolEnum bd =>
    .matchValue e
      [ (.literal 0, .construct (qualified bd.enumName) (some []) bd.falseCtor [])
      , (.wildcard, .construct (qualified bd.enumName) (some []) bd.trueCtor []) ]

def stageBWrapWords8E (k : CodecPrimLink.Words8RepKind) (wsVar : String) : Expr :=
  match k with
  | .array8 => vE wsVar
  | .digestStruct dd =>
    letE "_c_w0" (.index (vE wsVar) 0) <|
    letE "_c_w1" (.index (vE wsVar) 1) <|
    letE "_c_w2" (.index (vE wsVar) 2) <|
    letE "_c_w3" (.index (vE wsVar) 3) <|
    letE "_c_w4" (.index (vE wsVar) 4) <|
    letE "_c_w5" (.index (vE wsVar) 5) <|
    letE "_c_w6" (.index (vE wsVar) 6) <|
    letE "_c_w7" (.index (vE wsVar) 7) <|
    .construct dd.enumName (some []) dd.mkCtor
      [vE "_c_w0", vE "_c_w1", vE "_c_w2", vE "_c_w3",
       vE "_c_w4", vE "_c_w5", vE "_c_w6", vE "_c_w7"]

def stageBWrapWords8F (k : CodecPrimLink.Words8RepKind) (wsVar : String) :
    Aiur.Generic.Expr F :=
  match k with
  | .array8 => .var wsVar
  | .digestStruct dd =>
    .letValue (.bind "_c_w0") (.index (.var wsVar) 0) <|
    .letValue (.bind "_c_w1") (.index (.var wsVar) 1) <|
    .letValue (.bind "_c_w2") (.index (.var wsVar) 2) <|
    .letValue (.bind "_c_w3") (.index (.var wsVar) 3) <|
    .letValue (.bind "_c_w4") (.index (.var wsVar) 4) <|
    .letValue (.bind "_c_w5") (.index (.var wsVar) 5) <|
    .letValue (.bind "_c_w6") (.index (.var wsVar) 6) <|
    .letValue (.bind "_c_w7") (.index (.var wsVar) 7) <|
    .construct (qualified dd.enumName) (some []) dd.mkCtor
      [.var "_c_w0", .var "_c_w1", .var "_c_w2", .var "_c_w3",
       .var "_c_w4", .var "_c_w5", .var "_c_w6", .var "_c_w7"]

def stageBTagContE (td : StageBTagDesc) (fromFlagVar : Bool) : Expr :=
  let mkOut (loVar hiVar : String) : Expr :=
    letE "_c_ok_b" (stageBWrapBoolE td.okKind (vE "_c_ok")) <|
    letE "_c_rest_w" (vE "_c_rest") <|
    if fromFlagVar then
      .construct td.enumName (some []) td.mkCtor
        [vE "_c_ok_b", vE "_c_flag", vE loVar, vE hiVar, vE "_c_rest_w"]
    else if td.hasFlag then
      letE "_c_fl0" (litE 0) <|
      .construct td.enumName (some []) td.mkCtor
        [vE "_c_ok_b", vE "_c_fl0", vE loVar, vE hiVar, vE "_c_rest_w"]
    else
      .construct td.enumName (some []) td.mkCtor
        [vE "_c_ok_b", vE loVar, vE hiVar, vE "_c_rest_w"]
  if td.splitTagToU32 then
    .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
      (callE "IxCodec::split_56_8_to_32_32" [vE "_c_lo", vE "_c_hi"])
      (mkOut "_c_lo32" "_c_hi32")
  else mkOut "_c_lo" "_c_hi"

def stageBTagContF (td : StageBTagDesc) (fromFlagVar : Bool) : Aiur.Generic.Expr F :=
  let mkOut (loVar hiVar : String) : Aiur.Generic.Expr F :=
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF td.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    if fromFlagVar then
      .construct (qualified td.enumName) (some []) td.mkCtor
        [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
    else if td.hasFlag then
      .letValue (.bind "_c_fl0") (.literal 0) <|
      .construct (qualified td.enumName) (some []) td.mkCtor
        [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
    else
      .construct (qualified td.enumName) (some []) td.mkCtor
        [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]
  if td.splitTagToU32 then
    .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
      (.call "IxCodec::split_56_8_to_32_32" (some []) [.var "_c_lo", .var "_c_hi"])
      (mkOut "_c_lo32" "_c_hi32")
  else mkOut "_c_lo" "_c_hi"

/-- Exact zero-copy Stage-A+B body emitted in `fnsRun` for `spec` (zero stream adapters!). -/
def StageBSpec.expectedRunBody (spec : StageBSpec) : Option Expr :=
  match spec.kind, spec.params with
  | .digestToStream dw, [dNm] =>
    some (stageBUnpackDigestE dw "d" (vE dNm) fun ed => callE "BytesPrim::digest_to_stream" [ed])
  | .prependDigest dw, [dNm, tNm] =>
    some (stageBUnpackDigestE dw "d" (vE dNm) fun ed =>
      callE "BytesPrim::prepend_digest" [ed, vE tNm])
  | .writeU32Le, [wNm, tNm] =>
    some (callE "IxCodec::write_u32_le" [vE wNm, vE tNm])
  | .readTag0 none, [sNm] => some (callE "IxCodec::read_tag0" [vE sNm])
  | .readTag0 (some td), [sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (callE "IxCodec::read_tag0" [vE sNm]) (stageBTagContE td false))
  | .readTag2 none, [sNm] => some (callE "IxCodec::read_tag2" [vE sNm])
  | .readTag2 (some td), [sNm] =>
    if !td.hasFlag then none
    else some (.letValue
      (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (callE "IxCodec::read_tag2" [vE sNm]) (stageBTagContE td true))
  | .readTag4 none, [sNm] => some (callE "IxCodec::read_tag4" [vE sNm])
  | .readTag4 (some td), [sNm] =>
    if !td.hasFlag then none
    else some (.letValue
      (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (callE "IxCodec::read_tag4" [vE sNm]) (stageBTagContE td true))
  | .readAddr32 none, [sNm] => some (callE "IxCodec::read_addr32" [vE sNm])
  | .readAddr32 (some ad), [sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
      (callE "IxCodec::read_addr32" [vE sNm]) <|
      letE "_c_ok_b" (stageBWrapBoolE ad.okKind (vE "_c_ok")) <|
      letE "_c_ws_w" (stageBWrapWords8E ad.wordsKind "_c_ws") <|
      letE "_c_rest_w" (vE "_c_rest") <|
      .construct ad.enumName (some []) ad.mkCtor [vE "_c_ok_b", vE "_c_ws_w", vE "_c_rest_w"])
  | .readBytesSlice none, [nNm, sNm] => some (callE "IxCodec::read_bytes_slice" [vE nNm, vE sNm])
  | .readBytesSlice (some bd), [nNm, sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
      (callE "IxCodec::read_bytes_slice" [vE nNm, vE sNm]) <|
      letE "_c_ok_b" (stageBWrapBoolE bd.okKind (vE "_c_ok")) <|
      letE "_c_sl_w" (vE "_c_sl") <|
      letE "_c_rest_w" (vE "_c_rest") <|
      .construct bd.enumName (some []) bd.mkCtor [vE "_c_ok_b", vE "_c_sl_w", vE "_c_rest_w"])
  | .skipBytesN none, [nNm, sNm] => some (callE "IxCodec::skip_bytes_n" [vE nNm, vE sNm])
  | .skipBytesN (some sd), [nNm, sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
      (callE "IxCodec::skip_bytes_n" [vE nNm, vE sNm]) <|
      letE "_c_ok_b" (stageBWrapBoolE sd.okKind (vE "_c_ok")) <|
      letE "_c_rest_w" (vE "_c_rest") <|
      .construct sd.enumName (some []) sd.mkCtor [vE "_c_ok_b", vE "_c_rest_w"])
  | _, _ => none

/-- Proof-only `DataByteList` virtual body installed in `virtualOrigWorldAB` for `spec`
(exact depth `dOrig = dOpt`, zero traversal of untouched tails!). -/
def StageBSpec.virtualOrigBodyF (d : DataByteListDesc) (spec : StageBSpec) : Aiur.Generic.Expr F :=
  match spec.kind, spec.params with
  | .digestToStream dw, [dNm] =>
    stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (dataNilF d)
  | .prependDigest dw, [dNm, tNm] =>
    stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (.var tNm)
  | .writeU32Le, [wNm, tNm] =>
    vPrependWord4F d "_sb_u32" (.var wNm) (.var tNm)
  | .readTag0 none, [sNm] => .call (vCodecQual d "read_tag0") (some []) [.var sNm]
  | .readTag0 (some td), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (.call (vCodecQual d "read_tag0") (some []) [.var sNm]) (stageBTagContF td false)
  | .readTag2 none, [sNm] => .call (vCodecQual d "read_tag2") (some []) [.var sNm]
  | .readTag2 (some td), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (.call (vCodecQual d "read_tag2") (some []) [.var sNm]) (stageBTagContF td true)
  | .readTag4 none, [sNm] => .call (vCodecQual d "read_tag4") (some []) [.var sNm]
  | .readTag4 (some td), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (.call (vCodecQual d "read_tag4") (some []) [.var sNm]) (stageBTagContF td true)
  | .readAddr32 none, [sNm] => .call (vCodecQual d "read_addr32") (some []) [.var sNm]
  | .readAddr32 (some ad), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
      (.call (vCodecQual d "read_addr32") (some []) [.var sNm]) <|
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF ad.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_ws_w") (stageBWrapWords8F ad.wordsKind "_c_ws") <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    .construct (qualified ad.enumName) (some []) ad.mkCtor
      [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]
  | .readBytesSlice none, [nNm, sNm] =>
    .call (vCodecQual d "read_bytes_slice") (some []) [.var nNm, .var sNm]
  | .readBytesSlice (some bd), [nNm, sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
      (.call (vCodecQual d "read_bytes_slice") (some []) [.var nNm, .var sNm]) <|
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF bd.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_sl_w") (.var "_c_sl") <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    .construct (qualified bd.enumName) (some []) bd.mkCtor
      [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]
  | .skipBytesN none, [nNm, sNm] =>
    .call (vCodecQual d "skip_bytes_n") (some []) [.var nNm, .var sNm]
  | .skipBytesN (some sd), [nNm, sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
      (.call (vCodecQual d "skip_bytes_n") (some []) [.var nNm, .var sNm]) <|
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF sd.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    .construct (qualified sd.enumName) (some []) sd.mkCtor [.var "_c_ok_b", .var "_c_rest_w"]
  | _, _ => .literal 0

/-- **Unified Stage A × Stage B Virtual Original World (`virtualOrigWorldAB`):**
strict generalization of `StreamElimBridge.virtualOrigWorld` that additionally installs:
- the 10 proof-only `DataByteList` `IxCodec` mirrors (`vCodecFns d`), and
- every `spec ∈ stageBSpecs` mapped to `spec.virtualOrigBodyF d`! -/
def virtualOrigWorldAB (wOpt : World F) (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) : World F where
  prepare nm args :=
    if nm == qualified (virtualToStream64Name d) then
      match args with
      | [v] => .ok ([], [("xs", v)], StreamElimBridge.virtualToStream64Body d)
      | _ => .error (.unboundVariable nm)
    else if (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) then
      match f13Spec?, args with
      | some spec, [v] => .ok ([], [(spec.argNm, v)], StreamElimBridge.virtualF13Body F d spec)
      | _, _ => .error (.unboundVariable nm)
    else
      match (vCodecFns (F := F) d).find? (fun e => nm == e.1) with
      | some (_, ps, body) =>
        if args.length == ps.length then .ok ([], ps.zip args, body)
        else .error (.unboundVariable nm)
      | none =>
        match stageBSpecs.find? (fun sp => nm == qualified sp.fnName) with
        | some sp =>
          if args.length == sp.params.length then
            .ok ([], sp.params.zip args, sp.virtualOrigBodyF d)
          else .error (.unboundVariable nm)
        | none =>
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

/-- Predicate identifying `"Prog::"` names overridden by `virtualOrigWorldAB` (strictly excluded
from `subNames`). -/
def isExcludedVirtualProgNameAB (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) (nm : String) : Bool :=
  StreamElimBridge.isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm ||
  (vCodecSuffixes.any fun sfx => nm == vCodecQual d sfx) ||
  (stageBSpecs.any fun sp => nm == qualified sp.fnName)

/-- Decidable check that `subNames` is closed under all calls in `fnsRun` and completely disjoint
from all `virtualOrigWorldAB`-overridden `"Prog::"` symbols. -/
def checkProgSubClosedAB (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) (subNames : List String) : Bool :=
  subNames.all (fun nm => !isExcludedVirtualProgNameAB lpOrig d boundNames f13Spec? stageBSpecs nm) &&
  fnsRun.all (fun f => !subNames.contains (qualified f.name) ||
    StreamElimBridge.exprCallsInSub subNames (qualifyExpr f.body))

/-- Safe unqualified enum-name predicate (`≠ d.enumName`, no `"::"`, no `'$'`). -/
def safeStageBEnumName (d : DataByteListDesc) (en : String) : Bool :=
  (en != d.enumName) && !hasDoubleColon en.toList && !en.toList.contains '$'

/-- Check a `BoolRepKind` enum declaration against `lpOrig.program.enums`. -/
def checkStageBBoolRep (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (k : CodecPrimLink.BoolRepKind) (t : Lower.Ty) : Bool :=
  match k with
  | .field => t == .field
  | .boolEnum bd =>
    safeStageBEnumName d bd.enumName &&
    (t == .named bd.enumName []) &&
    match enums.find? (·.name == bd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      (match ed.constructors.find? (·.name == bd.falseCtor) with
       | some c => c.fields.isEmpty
       | none => false) &&
      (match ed.constructors.find? (·.name == bd.trueCtor) with
       | some c => c.fields.isEmpty
       | none => false)
    | none => false

/-- Check a `Words8RepKind` declaration against `lpOrig.program.enums`. -/
def checkStageBWords8Rep (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (k : CodecPrimLink.Words8RepKind) (t : Lower.Ty) : Bool :=
  match k with
  | .array8 => t == .array .field 8
  | .digestStruct dd =>
    safeStageBEnumName d dd.enumName &&
    (t == .named dd.enumName []) &&
    match enums.find? (·.name == dd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == dd.mkCtor) with
      | some c => c.fields == List.replicate 8 .field
      | none => false
    | none => false

/-- Check a `BytesPrimLink.DigestWordsDesc` input parameter against `lpOrig.program.enums`. -/
def checkStageBDigestIn (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (dw : BytesPrimLink.DigestWordsDesc) (t : Lower.Ty) : Bool :=
  safeStageBEnumName d dw.enumName &&
  (t == if dw.boxed then .ptr (.named dw.enumName []) else .named dw.enumName []) &&
  match enums.find? (·.name == dw.enumName) with
  | some ed =>
    ed.typeParams.isEmpty &&
    match ed.constructors with
    | [c] => c.name == dw.ctorName && c.fields == List.replicate 8 .field
    | _ => false
  | none => false

/-- Check that a parameter name does not collide with Stage B / virtual temporary prefixes. -/
def safeStageBParamName (nm : String) : Bool :=
  !strHasPrefix "_sb_" nm && !strHasPrefix "_bp_" nm &&
  !strHasPrefix "_c_" nm && !strHasPrefix "_v_" nm

/-- Check `fOrig.params` and `fOrig.result` in `lpOrig` for a `StageBSpec`. -/
def checkStageBOrigSig (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (spec : StageBSpec) (fOrig : Fn) : Bool :=
  let dTy : Lower.Ty := .named d.enumName []
  (fOrig.params.map Prod.fst == spec.params) &&
  spec.params.all safeStageBParamName &&
  decide spec.params.Nodup &&
  match spec.kind, fOrig.params with
  | .digestToStream dw, [(_, dT)] =>
    checkStageBDigestIn enums d dw dT && (fOrig.result == dTy)
  | .prependDigest dw, [(_, dT), (_, tT)] =>
    checkStageBDigestIn enums d dw dT && (tT == dTy) && (fOrig.result == dTy)
  | .writeU32Le, [(_, wT), (_, tT)] =>
    (wT == .field) && (tT == dTy) && (fOrig.result == dTy)
  | .readTag0 none, [(_, sT)] =>
    (sT == dTy) && (fOrig.result == .tuple [.field, .field, .field, dTy])
  | .readTag0 (some td), [(_, sT)] =>
    (sT == dTy) && safeStageBEnumName d td.enumName && (fOrig.result == .named td.enumName []) &&
    match enums.find? (·.name == td.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == td.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, .field, .field, tR] => !td.hasFlag && checkStageBBoolRep enums d td.okKind tOk && (tR == dTy)
        | [tOk, .field, .field, .field, tR] => td.hasFlag && checkStageBBoolRep enums d td.okKind tOk && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .readTag2 none, [(_, sT)] | .readTag4 none, [(_, sT)] =>
    (sT == dTy) && (fOrig.result == .tuple [.field, .field, .field, .field, dTy])
  | .readTag2 (some td), [(_, sT)] | .readTag4 (some td), [(_, sT)] =>
    (sT == dTy) && td.hasFlag && safeStageBEnumName d td.enumName &&
    (fOrig.result == .named td.enumName []) &&
    match enums.find? (·.name == td.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == td.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, .field, .field, .field, tR] => checkStageBBoolRep enums d td.okKind tOk && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .readAddr32 none, [(_, sT)] =>
    (sT == dTy) && (fOrig.result == .tuple [.field, .array .field 8, dTy])
  | .readAddr32 (some ad), [(_, sT)] =>
    (sT == dTy) && safeStageBEnumName d ad.enumName && (fOrig.result == .named ad.enumName []) &&
    match enums.find? (·.name == ad.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == ad.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, tW, tR] =>
          checkStageBBoolRep enums d ad.okKind tOk &&
          checkStageBWords8Rep enums d ad.wordsKind tW &&
          (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .readBytesSlice none, [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && (fOrig.result == .tuple [.field, dTy, dTy])
  | .readBytesSlice (some bd), [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && safeStageBEnumName d bd.enumName &&
    (fOrig.result == .named bd.enumName []) &&
    match enums.find? (·.name == bd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == bd.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, tSl, tR] =>
          checkStageBBoolRep enums d bd.okKind tOk && (tSl == dTy) && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .skipBytesN none, [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && (fOrig.result == .tuple [.field, dTy])
  | .skipBytesN (some sd), [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && safeStageBEnumName d sd.enumName &&
    (fOrig.result == .named sd.enumName []) &&
    match enums.find? (·.name == sd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == sd.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, tR] => checkStageBBoolRep enums d sd.okKind tOk && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | _, _ => false

/-- Complete decidable check of one `StageBSpec` against `(lpOrig, fnsRun, d, boundNames, f13Spec?)`. -/
def checkStageBSpec (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String)
    (f13Spec? : Option F13StageASpec) (spec : StageBSpec) : Bool :=
  boundNames.contains spec.fnName &&
  (spec.fnName != virtualToStream64Name d) &&
  !(vCodecLocalNames d).contains spec.fnName &&
  (match f13Spec? with | some f13 => spec.fnName != f13.fnName | none => true) &&
  (match lpOrig.program.functions.find? (·.name == spec.fnName) with
   | none => false
   | some fOrig => checkStageBOrigSig lpOrig.program.enums d spec fOrig) &&
  (match fnsRun.find? (·.name == spec.fnName), spec.expectedRunBody with
   | some fRun, some expBody =>
     (fRun.params.map Prod.fst == spec.params) && (fRun.body == expBody)
   | _, _ => false)

/-- Decidable check that every non-`f13`, non-`StageB` bound function in `lpOrig` is `D`-free on
all params and result, lies in `subNames`, and is certified `ValNoStreamOrD`-returning in `cert`. -/
def checkBoundNonSpecialStageAB (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (closed boundNames subNames : List String) (cert : List (String × RetSafety))
    (f13Spec? : Option F13StageASpec) (stageBSpecs : List StageBSpec) : Bool :=
  lpOrig.program.functions.all fun f =>
    if !boundNames.contains f.name then true
    else if (match f13Spec? with | some spec => f.name == spec.fnName | none => false) then true
    else if stageBSpecs.any (·.fnName == f.name) then true
    else
      absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) &&
      absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) &&
      subNames.contains (qualified f.name) &&
      retCertGuaranteesNoD cert (qualified f.name)

/-- Auto-discover all Stage B stream-typed bindings in `(lpOrig, fnsRun)` (all 9 ops, both
canonical and adapted monomorphic result structs). -/
def discoverStageBSpecs (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String)
    (f13Spec? : Option F13StageASpec) : List StageBSpec :=
  let enums := lpOrig.program.enums
  let dTy : Lower.Ty := .named d.enumName []
  let tryCand (fOrig : Fn) (kind : StageBOpKind) : Option StageBSpec :=
    let sp : StageBSpec := { fnName := fOrig.name, params := fOrig.params.map Prod.fst, kind }
    if checkStageBSpec lpOrig fnsRun d boundNames f13Spec? sp then some sp else none
  let findTag (split : Bool) (ty : Lower.Ty) : Option StageBTagDesc :=
    match CodecPrimLink.findParseTagNDesc enums ty with
    | some td =>
      match td.restKind with
      | .dataByteList dm =>
        if dm.enumName == d.enumName then
          some { enumName := td.enumName, mkCtor := td.mkCtor, hasFlag := td.hasFlag,
                 okKind := td.okKind, splitTagToU32 := split }
        else none
      | _ => none
    | none => none
  let findAddr (ty : Lower.Ty) : Option StageBAddrDesc :=
    match CodecPrimLink.findParseAddrWordsDesc enums ty with
    | some ad =>
      match ad.restKind with
      | .dataByteList dm =>
        if dm.enumName == d.enumName then
          some { enumName := ad.enumName, mkCtor := ad.mkCtor,
                 okKind := ad.okKind, wordsKind := ad.wordsKind }
        else none
      | _ => none
    | none => none
  let findBytes (ty : Lower.Ty) : Option StageBBytesDesc :=
    match CodecPrimLink.findParseBytesDesc enums ty with
    | some bd =>
      match bd.sliceKind, bd.restKind with
      | .dataByteList dm1, .dataByteList dm2 =>
        if dm1.enumName == d.enumName && dm2.enumName == d.enumName then
          some { enumName := bd.enumName, mkCtor := bd.mkCtor, okKind := bd.okKind }
        else none
      | _, _ => none
    | none => none
  let findSkip (ty : Lower.Ty) : Option StageBSkipDesc :=
    match CodecPrimLink.findSkipResDesc enums ty with
    | some sd =>
      match sd.restKind with
      | .dataByteList dm =>
        if dm.enumName == d.enumName then
          some { enumName := sd.enumName, mkCtor := sd.mkCtor, okKind := sd.okKind }
        else none
      | _ => none
    | none => none
  lpOrig.program.functions.filterMap fun fOrig =>
    if !boundNames.contains fOrig.name then none
    else if (match f13Spec? with | some f13 => fOrig.name == f13.fnName | none => false) then none
    else
      match fnsRun.find? (·.name == fOrig.name) with
      | none => none
      | some _ =>
        let cands : List StageBOpKind :=
          match fOrig.params with
          | [(_, t0)] =>
            if t0 == dTy then
              [ .readTag0 none, .readTag2 none, .readTag4 none, .readAddr32 none ] ++
              (match findTag true fOrig.result with
               | some td => [.readTag0 (some td), .readTag2 (some td), .readTag4 (some td)]
               | none => []) ++
              (match findTag false fOrig.result with
               | some td => [.readTag0 (some td), .readTag2 (some td), .readTag4 (some td)]
               | none => []) ++
              (match findAddr fOrig.result with
               | some ad => [.readAddr32 (some ad)]
               | none => [])
            else
              match BytesPrimLink.findDigestWordsDesc enums t0 with
              | some dw => [.digestToStream dw]
              | none => []
          | [(_, t0), (_, t1)] =>
            if t0 == .field && t1 == dTy then
              [ .writeU32Le, .readBytesSlice none, .skipBytesN none ] ++
              (match findBytes fOrig.result with | some bd => [.readBytesSlice (some bd)] | none => []) ++
              (match findSkip fOrig.result with | some sd => [.skipBytesN (some sd)] | none => [])
            else if t1 == dTy then
              match BytesPrimLink.findDigestWordsDesc enums t0 with
              | some dw => [.prependDigest dw]
              | none => []
            else []
          | _ => []
        cands.findSome? (tryCand fOrig)

/-- **Full Decidable Stage A × Stage B Bridge Checker (`checkStreamElimStageABBridge`):**
verifies EVERY hypothesis required to construct `StreamWorldBridgeN`, `BigLoweredWorld`,
`Blake3LibraryWorld`, `U8FromFieldSpec`, `VCodecWorld`, and `BigBoundHookBelow` on
`virtualOrigWorldAB` — strictly subsuming `checkStreamElimStageABridge` when `stageBSpecs = []`! -/
def checkStreamElimStageABBridge (s : Generic.Source F) (skip : List String)
    (lpOrig : LoweredProgram) (fnsRun : List Fn) (d : DataByteListDesc)
    (boundNames closed extSet subNames : List String)
    (cert : List (String × RetSafety)) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) : Bool :=
  canElimByteList d lpOrig.program &&
  enumClosureNoD d lpOrig.program.enums closed &&
  decide (lpOrig.program.functions.map (·.name)).Nodup &&
  decide (fnsRun.map (·.name)).Nodup &&
  decide (stageBSpecs.map (·.fnName)).Nodup &&
  lpOrig.program.functions.all (fun f =>
    f.name != virtualToStream64Name d && !(vCodecLocalNames d).contains f.name) &&
  fnsRun.all (fun f => !(vCodecLocalNames d).contains f.name) &&
  lpOrig.program.functions.all (fun f =>
    boundNames.contains f.name || exprHintsFieldOnly extSet f.body) &&
  extSet.all (fun nm => retCertGuaranteesNoD cert nm) &&
  checkCombinedRetSafetyMap s fnsRun d cert &&
  checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames &&
  checkBoundNonSpecialStageAB lpOrig d closed boundNames subNames cert f13Spec? stageBSpecs &&
  (match f13Spec? with
   | none => true
   | some spec =>
     checkF13StageA lpOrig fnsRun d closed boundNames cert spec &&
     !(vCodecLocalNames d).contains spec.fnName) &&
  stageBSpecs.all (checkStageBSpec lpOrig fnsRun d boundNames f13Spec?) &&
  checkU8FromFieldMap s &&
  !skip.contains "UInt8::from_field" &&
  (if stageBSpecs.any (fun sp => sp.kind.needsBytesPrim) then
     BytesPrimSpec.checkBytesPrimWorld s else true) &&
  (if stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) then
     CodecPrimSpec.checkCodecPrimWorld s else true) &&
  (if stageBSpecs.isEmpty then true else checkSkipNoStageBLib skip)

/-- Deterministically compute all Stage A × Stage B witnesses
`(closed, extSet, subNames, cert, f13Spec?, stageBSpecs)` from `(s, lpOrig, fnsRun, d, boundNames)`. -/
def computeStageABWitnesses (s : Generic.Source F) (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) :
    List String × List String × List String × List (String × RetSafety) ×
      Option F13StageASpec × List StageBSpec :=
  let closed := computeNoDEnums d lpOrig.program.enums
  let extSet := collectStageAExtCalls lpOrig boundNames
  let f13Spec? := discoverF13StageASpec? lpOrig fnsRun d boundNames
  let stageBSpecs := discoverStageBSpecs lpOrig fnsRun d boundNames f13Spec?
  let nonSpecialBoundQ : List String :=
    (boundNames.filter fun nm =>
      (match f13Spec? with | some spec => nm != spec.fnName | none => true) &&
      !stageBSpecs.any (·.fnName == nm)).map qualified
  let subNames := collectProgSubNames fnsRun nonSpecialBoundQ
  let certSeeds := "Blake3::pack_digest" :: (extSet ++ nonSpecialBoundQ)
  let cert := computeCombinedRetSafetyMap s fnsRun d certSeeds
  (closed, extSet, subNames, cert, f13Spec?, stageBSpecs)

end StageBSpecsAndWorld

end IxCC.AiurBackend.StreamElimStageB
