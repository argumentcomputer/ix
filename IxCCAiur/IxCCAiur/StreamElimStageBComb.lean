import IxCCAiur.StreamElimCore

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
   U8FromFieldSpec u8FromFieldSpec_of_check checkU8FromFieldMap
   enumClosureNoD computeNoDEnums absTyNoDClosed absTyNoDClosedList)
open IxCC.AiurBackend.BoundLink (DigestWordsLayout)
open IxCC.AiurBackend.CodecBytesBoundSound
  (BigBoundHookBelow BigBoundSoundRelativeBelow BigSlotBridge
   DigestWordsInLayout ParseTagNLayout ParseAddrWordsLayout
   ParseBytesLayout SkipResLayout DataByteListLayout
   StreamInBridge StreamOutBridge firDigestWordsNat unpackDigestWordsBody
   wrapWords8Body mkTagResultBody)

private def mulE (a b : Expr) : Expr := .binary .mul a b

private theorem wordBytes_toList_sb (w : UInt32) :
    (Blake3.Pure.wordBytes w).toList =
      [ (Blake3.Pure.wordBytes w)[0], (Blake3.Pure.wordBytes w)[1]
      , (Blake3.Pure.wordBytes w)[2], (Blake3.Pure.wordBytes w)[3] ] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 4 := by simpa using hi1
  interval_cases i <;> rfl

private theorem wordBytes_sum_eq_sb (w : UInt32) :
    (Blake3.Pure.wordBytes w)[0].toNat +
      256 * ((Blake3.Pure.wordBytes w)[1].toNat +
        256 * ((Blake3.Pure.wordBytes w)[2].toNat +
          256 * (Blake3.Pure.wordBytes w)[3].toNat)) = w.toNat := by
  have h := congrArg UInt32.toNat (Aiur.Library.Blake3.wordOfBytes_wordBytes w)
  simp only [Aiur.Library.Blake3.wordOfBytes_toNat, Aiur.Library.U32.pack] at h
  omega

private theorem encodeU32LE_eq_wordBytes_sb (w : UInt32) :
    CodecPrimSpec.encodeU32LE w.toNat = (Blake3.Pure.wordBytes w).toList := by
  rw [wordBytes_toList_sb, CodecPrimSpec.encodeU32LE]
  have hsum := wordBytes_sum_eq_sb w
  have h0 := (Blake3.Pure.wordBytes w)[0].toNat_lt
  have h1 := (Blake3.Pure.wordBytes w)[1].toNat_lt
  have h2 := (Blake3.Pure.wordBytes w)[2].toNat_lt
  have h3 := (Blake3.Pure.wordBytes w)[3].toNat_lt
  have hb : ∀ x : UInt8, UInt8.ofNat x.toNat = x := fun x =>
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
      (by rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt x.toNat_lt]))
  have e0 : w.toNat % 256 = (Blake3.Pure.wordBytes w)[0].toNat := by omega
  have e1 : (w.toNat / 256) % 256 = (Blake3.Pure.wordBytes w)[1].toNat := by omega
  have e2 : (w.toNat / 65536) % 256 = (Blake3.Pure.wordBytes w)[2].toNat := by omega
  have e3 : (w.toNat / 16777216) % 256 = (Blake3.Pure.wordBytes w)[3].toNat := by omega
  rw [e0, e1, e2, e3, hb, hb, hb, hb]

private theorem cvBytes_toList_eq_encodeU32LE_sb (ws : Blake3.Pure.CV) :
    (Blake3.Pure.cvBytes ws).toList =
      CodecPrimSpec.encodeU32LE ws[0].toNat ++ CodecPrimSpec.encodeU32LE ws[1].toNat ++
      CodecPrimSpec.encodeU32LE ws[2].toNat ++ CodecPrimSpec.encodeU32LE ws[3].toNat ++
      CodecPrimSpec.encodeU32LE ws[4].toNat ++ CodecPrimSpec.encodeU32LE ws[5].toNat ++
      CodecPrimSpec.encodeU32LE ws[6].toNat ++ CodecPrimSpec.encodeU32LE ws[7].toNat := by
  rw [encodeU32LE_eq_wordBytes_sb, encodeU32LE_eq_wordBytes_sb, encodeU32LE_eq_wordBytes_sb,
      encodeU32LE_eq_wordBytes_sb, encodeU32LE_eq_wordBytes_sb, encodeU32LE_eq_wordBytes_sb,
      encodeU32LE_eq_wordBytes_sb, encodeU32LE_eq_wordBytes_sb]
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 32 := by simpa using hi1
  simp only [wordBytes_toList_sb, List.cons_append, List.nil_append, Vector.getElem_toList,
    Blake3.Pure.cvBytes, Vector.getElem_ofFn]
  interval_cases i <;> rfl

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
  typed_eq : w1.typed = w2.typed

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
  refine ⟨fun nm hnm => ?_, hSplitCall, haux.typed_eq⟩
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
  have hcv := cvBytes_toList_eq_encodeU32LE_sb ws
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
  have hcv := cvBytes_toList_eq_encodeU32LE_sb ws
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


end IxCC.AiurBackend.StreamElimStageB
