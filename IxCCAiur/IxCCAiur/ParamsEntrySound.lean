import IxCCAiur.ParamsEntryRel
import IxCCAiur.TypedClaim
import IxCCAiur.FirPassCompose
import Batteries.Tactic.OpenPrivate

/-! # Operational Soundness of Structured-Parameter Readers & Generic Decoder (`IxCCAiur.ParamsEntrySound`) -/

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
   typed_backward_sound_bounded typed_backward_sound_bounded_noPtrEq typed_backward_sound
   ptrEqClockBudget_of_wraps_nil)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel DataByteListDesc DataByteListRel IxVMIOWorld
   streamToDataByteListName streamToDataByteListBody
   ixvmIo_read_byte_stream_sound ixvmIo_read_tag_sound ixvmIo_read_tag64_sound streamToDataByteList_sound)
open IxCC.AiurBackend.FirPassCompose
  (FirChain typed_backward_sound_firChain_bounded)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)

open private isPlainExpr_wrapStore natDigits_no_colon_pe qualifyName_append_dataName qualifyName_checkU32 qualifyName_readDigest qualifyName_readKeyedBytes qualifyName_readKeyedBytesStream qualifyName_readKeyedTags qualifyName_readParams qualifyName_readParamsStream hasDoubleColon_streamToDataByteList qualifyName_streamToDataByteList checkFnBodyPE qualified_head_ne_dollar from IxCCAiur.ParamsEntryDefs
open private tvr_of_boxed_data tvrDataFields_cons_boxed from IxCCAiur.ParamsEntryRel

/-! ## Section 6: Operational Soundness of Generated Readers & Entry Wrapper -/

section ReaderSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Small Self-Contained `EvalExprN` Inversion Lemmas -/

private theorem evalExprN_binary_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {op : BinOp} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.binary op e1 e2) h r h') :
    ∃ v1 v2 hm,
      EvalExprN world d types locals e1 h v1 hm ∧
      EvalExprN world d types locals e2 hm v2 h' ∧
      evalBinOp op v1 v2 = .ok r := by
  cases ev with | binary h1 h2 hop => exact ⟨_, _, _, h1, h2, hop⟩

private theorem evalExprN_assertEq_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {a : Aiur.Assertion} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.builtin (.assertEq a) [e1, e2]) h r h') :
    ∃ v hm,
      EvalExprN world d types locals e1 h v hm ∧
      EvalExprN world d types locals e2 hm v h' ∧
      r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev1 t1 =>
    cases t1 with | cons ev2 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, hEq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst hEq
    exact ⟨_, _, ev1, ev2, rfl⟩

private theorem evalExprN_let_array8_wild4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .wildcard, .wildcard, .wildcard, .wildcard]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExprN world d types
        ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x0, .bind x1]) e b) h r h') :
    ∃ v0 v1 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1]) hm ∧
      EvalExprN world d types ((x0, v0) :: (x1, v1) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_tuple8_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x0, .bind x1, .bind x2, .bind x3,
                          .bind x4, .bind x5, .bind x6, .bind x7]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExprN world d types
        ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) ::
         (x4, v4) :: (x5, v5) :: (x6, v6) :: (x7, v7) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_hint_var_heap {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {ty : Aiur.Generic.Ty} {x ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint ty (.var x) ch) h r h') : h' = h := by
  cases ev with
  | hint evK _ => exact (evalExprN_var_inv evK).2

private theorem evalExprN_hint_lit_heap {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {ty : Aiur.Generic.Ty} {k : F} {ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint ty (.literal k) ch) h r h') : h' = h := by
  cases ev with
  | hint evK _ => exact (evalExprN_literal_inv evK).2

private theorem evalExprN_hint_tuple2_var_heap {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {ty : Aiur.Generic.Ty} {x y ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint ty (.tuple [.var x, .var y]) ch) h r h') :
    h' = h := by
  cases ev with
  | hint evK _ =>
    cases evK with
    | tuple hargs =>
      cases hargs with | cons ev1 t1 =>
      cases t1 with | cons ev2 t2 =>
      cases t2
      have h1 := (evalExprN_var_inv ev1).2
      have h2 := (evalExprN_var_inv ev2).2
      exact h2.trans h1

private theorem evalExprN_call0_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < d ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

private theorem evalExprN_call3_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h1 h2 h3, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalFnN world d' name [v0, v1, v2] h3 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ev0 t0 =>
  cases t0 with | cons ev1 t1 =>
  cases t1 with | cons ev2 t2 =>
  cases t2
  exact ⟨d', _, _, _, _, _, _, hlt, ev0, ev1, ev2, hcal⟩

private theorem evalExprN_call16_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.call name (some []) [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 h5 ∧
      EvalExprN world d [] locals e5 h5 v5 h6 ∧
      EvalExprN world d [] locals e6 h6 v6 h7 ∧
      EvalExprN world d [] locals e7 h7 v7 h8 ∧
      EvalExprN world d [] locals e8 h8 v8 h9 ∧
      EvalExprN world d [] locals e9 h9 v9 h10 ∧
      EvalExprN world d [] locals e10 h10 v10 h11 ∧
      EvalExprN world d [] locals e11 h11 v11 h12 ∧
      EvalExprN world d [] locals e12 h12 v12 h13 ∧
      EvalExprN world d [] locals e13 h13 v13 h14 ∧
      EvalExprN world d [] locals e14 h14 v14 h15 ∧
      EvalExprN world d [] locals e15 h15 v15 h16 ∧
      EvalFnN world d' name [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] h16 r h' := by
  obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ev0 t0 =>
  cases t0 with | cons ev1 t1 =>
  cases t1 with | cons ev2 t2 =>
  cases t2 with | cons ev3 t3 =>
  cases t3 with | cons ev4 t4 =>
  cases t4 with | cons ev5 t5 =>
  cases t5 with | cons ev6 t6 =>
  cases t6 with | cons ev7 t7 =>
  cases t7 with | cons ev8 t8 =>
  cases t8 with | cons ev9 t9 =>
  cases t9 with | cons ev10 t10 =>
  cases t10 with | cons ev11 t11 =>
  cases t11 with | cons ev12 t12 =>
  cases t12 with | cons ev13 t13 =>
  cases t13 with | cons ev14 t14 =>
  cases t14 with | cons ev15 t15 =>
  cases t15
  exact ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15, hcal⟩

private theorem evalExprN_call17_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.call name (some []) [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 h5 ∧
      EvalExprN world d [] locals e5 h5 v5 h6 ∧
      EvalExprN world d [] locals e6 h6 v6 h7 ∧
      EvalExprN world d [] locals e7 h7 v7 h8 ∧
      EvalExprN world d [] locals e8 h8 v8 h9 ∧
      EvalExprN world d [] locals e9 h9 v9 h10 ∧
      EvalExprN world d [] locals e10 h10 v10 h11 ∧
      EvalExprN world d [] locals e11 h11 v11 h12 ∧
      EvalExprN world d [] locals e12 h12 v12 h13 ∧
      EvalExprN world d [] locals e13 h13 v13 h14 ∧
      EvalExprN world d [] locals e14 h14 v14 h15 ∧
      EvalExprN world d [] locals e15 h15 v15 h16 ∧
      EvalExprN world d [] locals e16 h16 v16 h17 ∧
      EvalFnN world d' name [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] h17 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ev0 t0 =>
  cases t0 with | cons ev1 t1 =>
  cases t1 with | cons ev2 t2 =>
  cases t2 with | cons ev3 t3 =>
  cases t3 with | cons ev4 t4 =>
  cases t4 with | cons ev5 t5 =>
  cases t5 with | cons ev6 t6 =>
  cases t6 with | cons ev7 t7 =>
  cases t7 with | cons ev8 t8 =>
  cases t8 with | cons ev9 t9 =>
  cases t9 with | cons ev10 t10 =>
  cases t10 with | cons ev11 t11 =>
  cases t11 with | cons ev12 t12 =>
  cases t12 with | cons ev13 t13 =>
  cases t13 with | cons ev14 t14 =>
  cases t14 with | cons ev15 t15 =>
  cases t15 with | cons ev16 t16 =>
  cases t16
  exact ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15, ev16, hcal⟩

private theorem evalExprN_wrapStore_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {boxed : Bool} {e : Lower.Expr}
    {h h' : Heap F} {r : SourceValue F}
    {α : Type} {a : α} {R : Heap F → α → SourceValue F → Prop}
    (hMono : ∀ {h₁ h₂ : Heap F} {x v}, Heap.Extends h₁ h₂ → R h₁ x v → R h₂ x v)
    (hInner : ∀ v hm, EvalExprN world d [] locals (qualifyExprF F e) h v hm →
      Heap.Extends h hm ∧ R hm a v)
    (ev : EvalExprN world d [] locals (qualifyExprF F (wrapStore boxed e)) h r h') :
    Heap.Extends h h' ∧ BoxedValRel boxed R h' a r := by
  cases boxed with
  | false => exact hInner r h' ev
  | true =>
    simp only [wrapStore, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨v, hm, evIn, rfl, rfl⟩ := evalExprN_store_inv ev
    obtain ⟨ext, hr⟩ := hInner v hm evIn
    have hSnoc : Heap.Extends hm (hm ++ [v]) := Heap.Extends.snoc hm v
    have hAt : (hm ++ [v])[hm.length]? = some v := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    exact ⟨ext.trans hSnoc, hm.length, v, hAt, rfl, hMono hSnoc hr⟩

private theorem evalExprN_wrapStore_var_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {boxed : Bool} {x : String}
    {h h' : Heap F} {r v : SourceValue F}
    {α : Type} {a : α} {R : Heap F → α → SourceValue F → Prop}
    (ev : EvalExprN world d [] locals (qualifyExprF F (wrapStore boxed (vE x))) h r h')
    (hRel : R h a v)
    (hMono : ∀ {h₁ h₂ : Heap F} {y w}, Heap.Extends h₁ h₂ → R h₁ y w → R h₂ y w)
    (hFind : locals.find? (·.1 == x) = some (x, v)) :
    Heap.Extends h h' ∧ BoxedValRel boxed R h' a r :=
  evalExprN_wrapStore_inv hMono (fun _ _ evV => by
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
    rw [hFind] at hl
    injection hl with hp; injection hp with _ hvEq; subst hvEq
    exact ⟨Heap.Extends.refl _, hRel⟩) ev

/-! ### `checkU32` Soundness -/

/-- The checked range function preserves the heap and returns its UInt32 input.
Its contract is independent of how the enclosing program reads witnesses. -/
theorem checkU32_sound_N_core {world : World F} (hix : IxVMIOWorld world)
    (hU32 : WorldHasFn world (qualified checkU32Name) ["x"] (qualifyExprF F checkU32Body))
    {d : Nat} {vx r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified checkU32Name) [vx] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 32 ∧ vx = .field (n : F) ∧ r = .field (n : F) := by
  have hPlain : isPlainExpr (qualifyExprF F checkU32Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_checkU32Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hU32 hPlain ev
  simp only [checkU32Body, seqE, letE, callE, vE, litE, addE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right] at body
  have hqU8 : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := by decide
  rw [hqU8] at body
  obtain ⟨vb0, vb1, vb2, vb3, _, _, _, _, h1, evHint, body1⟩ :=
    evalExprN_let_array8_wild4_inv body
  have hh1 : h1 = h := evalExprN_hint_var_heap evHint
  subst h1
  -- Pair 0: b0, b1
  obtain ⟨_, h2, evC01, body2⟩ := evalExprN_let_wildcard_inv body1
  obtain ⟨_, _, _, _, _, _, e0, e1, hcal01⟩ := evalExprN_call2_inv evC01
  obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst hl0
  obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst hl1
  obtain ⟨_, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ :=
    hix.bytes.u8_from_fields _ _ _ _ _ hcal01.toEvalFn
  -- Pair 1: b2, b3
  obtain ⟨_, h3, evC23, body3⟩ := evalExprN_let_wildcard_inv body2
  obtain ⟨_, _, _, _, _, _, e2, e3, hcal23⟩ := evalExprN_call2_inv evC23
  obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2; simp at hl2; subst hl2
  obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3; simp at hl3; subst hl3
  obtain ⟨_, rfl, a2, a3, ha2, ha3, rfl, rfl⟩ :=
    hix.bytes.u8_from_fields _ _ _ _ _ hcal23.toEvalFn
  -- Horner recomposition `rec`
  obtain ⟨vRec, h4, evRec, body4⟩ := evalExprN_let_bind_inv body3
  obtain ⟨_, _, _, er0, em0, hopA0⟩ := evalExprN_binary_inv evRec
  obtain ⟨hlr0, rfl⟩ := evalExprN_var_inv er0; simp at hlr0; subst hlr0
  obtain ⟨_, _, _, el256_0, ea1, hopM0⟩ := evalExprN_binary_inv em0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el256_0
  obtain ⟨_, _, _, er1, em1, hopA1⟩ := evalExprN_binary_inv ea1
  obtain ⟨hlr1, rfl⟩ := evalExprN_var_inv er1; simp at hlr1; subst hlr1
  obtain ⟨_, _, _, el256_1, ea2, hopM1⟩ := evalExprN_binary_inv em1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el256_1
  obtain ⟨_, _, _, er2, em2, hopA2⟩ := evalExprN_binary_inv ea2
  obtain ⟨hlr2, rfl⟩ := evalExprN_var_inv er2; simp at hlr2; subst hlr2
  obtain ⟨_, _, _, el256_2, er3, hopM2⟩ := evalExprN_binary_inv em2
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el256_2
  obtain ⟨hlr3, rfl⟩ := evalExprN_var_inv er3; simp at hlr3; subst hlr3
  simp only [evalBinOp, Except.ok.injEq] at hopM2; subst hopM2
  simp only [evalBinOp, Except.ok.injEq] at hopA2; subst hopA2
  simp only [evalBinOp, Except.ok.injEq] at hopM1; subst hopM1
  simp only [evalBinOp, Except.ok.injEq] at hopA1; subst hopA1
  simp only [evalBinOp, Except.ok.injEq] at hopM0; subst hopM0
  simp only [evalBinOp, Except.ok.injEq] at hopA0; subst hopA0
  -- Assert rec = x and return x
  obtain ⟨_, h5, evA, evRet⟩ := evalExprN_let_wildcard_inv body4
  obtain ⟨vEq, _, eRecV, eXV, _⟩ := evalExprN_assertEq_inv evA
  obtain ⟨hlRec, rfl⟩ := evalExprN_var_inv eRecV; simp at hlRec; subst hlRec
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv eXV; simp at hlX
  obtain ⟨hlRet, rfl⟩ := evalExprN_var_inv evRet; simp at hlRet
  refine ⟨rfl, a0 + 256 * (a1 + 256 * (a2 + 256 * a3)), by omega, ?_, ?_⟩
  · rw [hlX]; congr 1; push_cast; ring
  · rw [← hlRet, hlX]; congr 1; push_cast; ring

/-- **Soundness of `Prog::_ixvm_check_u32` (depth-indexed)**: leaves the heap unchanged
and certifies that the argument and return value are identical field elements `< 2^32`. -/
theorem checkU32_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {d : Nat} {vx r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified checkU32Name) [vx] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 32 ∧ vx = .field (n : F) ∧ r = .field (n : F) :=
  checkU32_sound_N_core hix hrw.checkU32 ev

/-! ### `readDigest` Soundness -/

private theorem read_digest_sound_N_core {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc}
    (hU32 : WorldHasFn world (qualified checkU32Name) ["x"] (qualifyExprF F checkU32Body))
    (hDig : WorldHasFn world (qualified (readDigestName desc)) ["ch", "i"]
      (qualifyExprF F (readDigestBody desc)))
    {d : Nat} {vch vi r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readDigestName desc)) [vch, vi] h r h') :
    Heap.Extends h h' ∧ ∃ dig : DigestWords, digestAllLt32 dig ∧ DigestWordsRel desc h' dig r := by
  have hPlain : isPlainExpr (qualifyExprF F (readDigestBody desc)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readDigestBody desc
  obtain ⟨_, body⟩ := evalFnN_plain_inv hDig hPlain ev
  simp only [readDigestBody, letE, callE, vE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_checkU32] at body
  obtain ⟨vw0, vw1, vw2, vw3, vw4, vw5, vw6, vw7, h1, evHint, b0⟩ :=
    evalExprN_let_tuple8_inv body
  have hh1 : h1 = h := evalExprN_hint_tuple2_var_heap evHint
  subst h1
  -- Check u0..u7
  obtain ⟨vu0, h2, ev0, b1⟩ := evalExprN_let_bind_inv b0
  obtain ⟨_, _, hm0, _, e0, fc0⟩ := evalExprN_call1_inv ev0
  obtain ⟨hl0, hh0a⟩ := evalExprN_var_inv e0; subst hm0; simp at hl0; subst hl0
  obtain ⟨hh0b, n0, hn0, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc0; subst h2
  obtain ⟨vu1, h3, ev1, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, hm1, _, e1, fc1⟩ := evalExprN_call1_inv ev1
  obtain ⟨hl1, hh1a⟩ := evalExprN_var_inv e1; subst hm1; simp at hl1; subst hl1
  obtain ⟨hh1b, n1, hn1, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc1; subst h3
  obtain ⟨vu2, h4, ev2, b3⟩ := evalExprN_let_bind_inv b2
  obtain ⟨_, _, hm2, _, e2, fc2⟩ := evalExprN_call1_inv ev2
  obtain ⟨hl2, hh2a⟩ := evalExprN_var_inv e2; subst hm2; simp at hl2; subst hl2
  obtain ⟨hh2b, n2, hn2, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc2; subst h4
  obtain ⟨vu3, h5, ev3, b4⟩ := evalExprN_let_bind_inv b3
  obtain ⟨_, _, hm3, _, e3, fc3⟩ := evalExprN_call1_inv ev3
  obtain ⟨hl3, hh3a⟩ := evalExprN_var_inv e3; subst hm3; simp at hl3; subst hl3
  obtain ⟨hh3b, n3, hn3, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc3; subst h5
  obtain ⟨vu4, h6, ev4, b5⟩ := evalExprN_let_bind_inv b4
  obtain ⟨_, _, hm4, _, e4, fc4⟩ := evalExprN_call1_inv ev4
  obtain ⟨hl4, hh4a⟩ := evalExprN_var_inv e4; subst hm4; simp at hl4; subst hl4
  obtain ⟨hh4b, n4, hn4, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc4; subst h6
  obtain ⟨vu5, h7, ev5, b6⟩ := evalExprN_let_bind_inv b5
  obtain ⟨_, _, hm5, _, e5, fc5⟩ := evalExprN_call1_inv ev5
  obtain ⟨hl5, hh5a⟩ := evalExprN_var_inv e5; subst hm5; simp at hl5; subst hl5
  obtain ⟨hh5b, n5, hn5, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc5; subst h7
  obtain ⟨vu6, h8, ev6, b7⟩ := evalExprN_let_bind_inv b6
  obtain ⟨_, _, hm6, _, e6, fc6⟩ := evalExprN_call1_inv ev6
  obtain ⟨hl6, hh6a⟩ := evalExprN_var_inv e6; subst hm6; simp at hl6; subst hl6
  obtain ⟨hh6b, n6, hn6, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc6; subst h8
  obtain ⟨vu7, h9, ev7, b8⟩ := evalExprN_let_bind_inv b7
  obtain ⟨_, _, hm7, _, e7, fc7⟩ := evalExprN_call1_inv ev7
  obtain ⟨hl7, hh7a⟩ := evalExprN_var_inv e7; subst hm7; simp at hl7; subst hl7
  obtain ⟨hh7b, n7, hn7, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc7; subst h9
  let dig : DigestWords := { w0 := n0, w1 := n1, w2 := n2, w3 := n3,
                             w4 := n4, w5 := n5, w6 := n6, w7 := n7 }
  have hExtRel : Heap.Extends h h' ∧ DigestWordsRel desc h' dig r := by
    have b8' : EvalExprN world d []
        ([("u7", .field (n7 : F)), ("u6", .field (n6 : F)), ("u5", .field (n5 : F)),
          ("u4", .field (n4 : F)), ("u3", .field (n3 : F)), ("u2", .field (n2 : F)),
          ("u1", .field (n1 : F)), ("u0", .field (n0 : F)),
          ("w0", vw0), ("w1", vw1), ("w2", vw2), ("w3", vw3),
          ("w4", vw4), ("w5", vw5), ("w6", vw6), ("w7", vw7),
          ("ch", vch), ("i", vi)])
        (qualifyExprF F (wrapStore desc.digest.isPtr
          (.construct (dataName desc.digest.dataId) (some []) desc.digest.mkCtor
            [vE "u0", vE "u1", vE "u2", vE "u3", vE "u4", vE "u5", vE "u6", vE "u7"]))) h r h' :=
      b8
    refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) b8'
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, vE,
      qualifyName_dataName] at evC
    obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
    cases hargs with | cons c0 t0 =>
    cases t0 with | cons c1 t1 =>
    cases t1 with | cons c2 t2 =>
    cases t2 with | cons c3 t3 =>
    cases t3 with | cons c4 t4 =>
    cases t4 with | cons c5 t5 =>
    cases t5 with | cons c6 t6 =>
    cases t6 with | cons c7 t7 =>
    cases t7
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv c0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv c1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv c2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv c3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv c4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv c5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv c6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv c7; simp at k7; subst k7
    exact ⟨Heap.Extends.refl _, rfl⟩
  exact ⟨hExtRel.1, dig, ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩, hExtRel.2⟩

/-- **Soundness of `Prog::_ixvm_read_digest_<D>` (depth-indexed)**: extends the heap
monotonically and yields a `< 2^32`-validated `DigestWords` satisfying `DigestWordsRel`. -/
theorem read_digest_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {d : Nat} {vch vi r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readDigestName desc)) [vch, vi] h r h') :
    Heap.Extends h h' ∧ ∃ dig : DigestWords, digestAllLt32 dig ∧ DigestWordsRel desc h' dig r :=
  read_digest_sound_N_core hix hrw.checkU32 hrw.readDigest ev

/-! ### `readKeyedBytes` Soundness (Induction on Derivation Depth) -/

/-- **Certified soundness of `Prog::_ixvm_read_keyed_bytes_<D>` (depth-indexed)**:
regardless of untrusted count/key/length/stream hint advice, every finite evaluation
extends the heap monotonically and yields a finite `List (DigestWords × List UInt8)`
whose every key is `< 2^32`, related by `KeyedBytesListRel`. -/
theorem read_keyed_bytes_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedBytesName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × List UInt8),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧ KeyedBytesListRel desc h' xs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vch vi vn r h h' ev
    have hPlain : isPlainExpr (qualifyExprF F (readKeyedBytesBody desc)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readKeyedBytesBody desc
    obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readKeyedBytes hPlain ev
    simp only [List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨vn', hm0, evScrut, hArm⟩ := evalExprN_match_lit_wild_inv body
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrut
    obtain ⟨hlN, hh0⟩ := evalExprN_var_inv evScrut
    subst hm0
    simp at hlN; subst hlN
    rcases hArm with ⟨_, evNil⟩ | ⟨_, evCons⟩
    · -- `n == 0` arm → `[]`
      have hNil : Heap.Extends h h' ∧
          BoxedValRel desc.bytesList.isPtr
            (fun _ (_ : Unit) w =>
              w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
            h' () r := by
        refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) evNil
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs
        exact ⟨Heap.Extends.refl _, rfl⟩
      exact ⟨hNil.1, [], (fun _ hx => nomatch hx), hNil.2⟩
    · -- `n ≠ 0` arm → read `(k, bs)` and recurse at strictly smaller depth `dTl < d`
      simp only [letE, callE, vE, litE, addE, subE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, qualifyName_readDigest, qualifyName_streamToDataByteList,
        qualifyName_readKeyedBytes] at evCons
      have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
      rw [hqRbs] at evCons
      -- 1. `k := readDigest(ch, i)`
      obtain ⟨vk, h1, evK, b1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨_, _, _, _, _, _, eCh1, eI1, fcK⟩ := evalExprN_call2_inv evK
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI1
      obtain ⟨ext01, k, hkLt, hkRel⟩ := read_digest_sound_N hix hrw fcK
      -- 2. `(off, len) := hint "ixvm.params.span"`
      obtain ⟨vOff, vLen, h2, evSpan, b2⟩ := evalExprN_let_tuple2_inv b1
      have hh2 : h2 = h1 := evalExprN_hint_tuple2_var_heap evSpan
      subst h2
      -- 3. `s := IxVMIO::read_byte_stream(ch, off, len)`
      obtain ⟨vS, h3, evS, b3⟩ := evalExprN_let_bind_inv b2
      obtain ⟨_, _, _, _, _, _, _, _, eCh2, eOff, eLen, fcS⟩ := evalExprN_call3_inv evS
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eOff
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eLen
      obtain ⟨ext13, bs, hsRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcS.toEvalFn
      -- 4. `bs := streamToDataByteList(s)`
      obtain ⟨vBs, h4, evBs, b4⟩ := evalExprN_let_bind_inv b3
      obtain ⟨_, _, _, _, eSV, fcBs⟩ := evalExprN_call1_inv evBs
      obtain ⟨hlS, rfl⟩ := evalExprN_var_inv eSV; simp at hlS; subst hlS
      obtain ⟨ext34, hbsRel⟩ := streamToDataByteList_sound hix
        (hasDoubleColon_dataName desc.bytes.dataId)
        (hasDoubleColon_streamToDataByteList desc)
        hrw.streamToBytes hsRel fcBs.toEvalFn
      -- 5. `pair := wrapStore ... (.construct ... [wrapStore ... k, wrapStore ... bs])`
      obtain ⟨vPair, h5, evPair, b5⟩ := evalExprN_let_bind_inv b4
      have hPair : Heap.Extends h4 h5 ∧ KeyedBytesPairRel desc h5 (k, bs) vPair := by
        have evPair' : EvalExprN world d []
            ([("bs", vBs), ("s", vS), ("off", vOff), ("len", vLen),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesPair.isPtr
              (.construct (dataName desc.bytesPair.dataId) (some []) desc.bytesPair.mkCtor
                [wrapStore desc.bytesPair.fstNeedsPtr (vE "k"),
                 wrapStore desc.bytesPair.sndNeedsPtr (vE "bs")]))) h4 vPair h5 :=
          evPair
        refine evalExprN_wrapStore_inv
          (fun ext' ⟨wk, wbs, hw, hk', hbs'⟩ =>
            ⟨wk, wbs, hw,
              BoxedValRel.mono ext' hk' (fun e h' => DigestWordsRel.mono e h'),
              BoxedValRel.mono ext' hbs' (fun e h' => DataByteListRel.mono e h')⟩)
          (fun v hm evC => ?_) evPair'
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs with | cons evFst t1 =>
        cases t1 with | cons evSnd t2 =>
        cases t2
        rename_i wk h4a wbs
        have hFst : Heap.Extends h4 h4a ∧
            BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h4a k wk :=
          evalExprN_wrapStore_var_inv evFst
            (hkRel.mono (ext13.trans ext34)) (fun e h' => DigestWordsRel.mono e h') (by simp)
        have hSnd : Heap.Extends h4a hm ∧
            BoxedValRel desc.bytesPair.sndNeedsPtr
              (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
              hm bs wbs :=
          evalExprN_wrapStore_var_inv evSnd
            (hbsRel.mono hFst.1) (fun e h' => DataByteListRel.mono e h') (by simp)
        exact ⟨hFst.1.trans hSnd.1, wk, wbs, rfl,
          BoxedValRel.mono hSnd.1 hFst.2 (fun e h' => DigestWordsRel.mono e h'), hSnd.2⟩
      -- 6. `tl := readKeyedBytes(ch, i + 1, n - 1)`
      obtain ⟨vTl, h6, evTl, b6⟩ := evalExprN_let_bind_inv b5
      obtain ⟨dTl, _, _, _, _, _, _, hlt, eCh3, eAdd, eSub, fcTl⟩ := evalExprN_call3_inv evTl
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh3
      obtain ⟨_, _, _, eI3, eLit1a, _⟩ := evalExprN_binary_inv eAdd
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1a
      obtain ⟨_, _, _, eN3, eLit1b, _⟩ := evalExprN_binary_inv eSub
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eN3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1b
      obtain ⟨ext56, xs, hXsLt, hXsRel⟩ := ih dTl hlt fcTl
      -- 7. `cons(pair, tl)`
      have hCons : Heap.Extends h6 h' ∧ KeyedBytesListRel desc h' ((k, bs) :: xs) r := by
        have b6' : EvalExprN world d []
            ([("tl", vTl), ("pair", vPair), ("bs", vBs), ("s", vS), ("off", vOff), ("len", vLen),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesList.isPtr
              (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.consCtor
                [wrapStore desc.bytesList.headNeedsPtr (vE "pair"),
                 wrapStore desc.bytesList.tailNeedsPtr (vE "tl")]))) h6 r h' :=
          b6
        have hBox : Heap.Extends h6 h' ∧
            BoxedValRel desc.bytesList.isPtr
              (fun h'' (_ : Unit) w => ∃ whd wtl,
                w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
                BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairRel desc) h'' (k, bs) whd ∧
                BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListRel desc) h'' xs wtl)
              h' () r := by
          refine evalExprN_wrapStore_inv
            (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
              ⟨whd, wtl, hw,
                BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairRel.mono e h'),
                BoxedValRel.mono ext' htl (fun e h' => KeyedBytesListRel.mono e h')⟩)
            (fun v hm evC => ?_) b6'
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            qualifyName_dataName] at evC
          obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
          cases hargs with | cons evHd t1 =>
          cases t1 with | cons evTl' t2 =>
          cases t2
          rename_i whd h6a wtl
          have hHd : Heap.Extends h6 h6a ∧
              BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairRel desc) h6a (k, bs) whd :=
            evalExprN_wrapStore_var_inv evHd
              (hPair.2.mono ext56) (fun e h' => KeyedBytesPairRel.mono e h') (by simp)
          have hTl : Heap.Extends h6a hm ∧
              BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListRel desc) hm xs wtl :=
            evalExprN_wrapStore_var_inv evTl'
              (hXsRel.mono hHd.1) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
          exact ⟨hHd.1.trans hTl.1, whd, wtl, rfl,
            BoxedValRel.mono hTl.1 hHd.2 (fun e h' => KeyedBytesPairRel.mono e h'), hTl.2⟩
        exact ⟨hBox.1, hBox.2⟩
      refine ⟨ext01.trans (ext13.trans (ext34.trans (hPair.1.trans (ext56.trans hCons.1)))),
        (k, bs) :: xs, ?_, hCons.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hkLt
      · exact hXsLt x htl

/-- **Certified soundness of `Prog::_ixvm_read_keyed_bytes_<D>` (unbounded `EvalFn`)**. -/
theorem read_keyed_bytes_sound {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {vch vi vn r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (readKeyedBytesName desc)) [vch, vi, vn] h r h') :
    Heap.Extends h h' ∧
    ∃ xs : List (DigestWords × List UInt8),
      (∀ x ∈ xs, digestAllLt32 x.1) ∧ KeyedBytesListRel desc h' xs r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact read_keyed_bytes_sound_N hix hrw d evN

/-! ### `readKeyedTags` Soundness (Induction on Derivation Depth) -/

private theorem read_keyed_tags_sound_N_core {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc}
    (hU32 : WorldHasFn world (qualified checkU32Name) ["x"] (qualifyExprF F checkU32Body))
    (hDig : WorldHasFn world (qualified (readDigestName desc)) ["ch", "i"]
      (qualifyExprF F (readDigestBody desc)))
    (hTags : WorldHasFn world (qualified (readKeyedTagsName desc)) ["ch", "i", "n"]
      (qualifyExprF F (readKeyedTagsBody desc))) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedTagsName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × Nat),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧
        (∀ x ∈ xs, x.2 < natLimit) ∧
        KeyedTagsListRel desc h' xs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vch vi vn r h h' ev
    have hPlain : isPlainExpr (qualifyExprF F (readKeyedTagsBody desc)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readKeyedTagsBody desc
    obtain ⟨_, body⟩ := evalFnN_plain_inv hTags hPlain ev
    simp only [List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨vn', hm0, evScrut, hArm⟩ := evalExprN_match_lit_wild_inv body
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrut
    obtain ⟨hlN, hh0⟩ := evalExprN_var_inv evScrut
    subst hm0
    simp at hlN; subst hlN
    rcases hArm with ⟨_, evNil⟩ | ⟨_, evCons⟩
    · -- `n == 0` arm → `[]`
      have hNil : Heap.Extends h h' ∧
          BoxedValRel desc.tagsList.isPtr
            (fun _ (_ : Unit) w =>
              w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.nilCtor [])
            h' () r := by
        refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) evNil
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs
        exact ⟨Heap.Extends.refl _, rfl⟩
      exact ⟨hNil.1, [], (fun _ hx => nomatch hx), (fun _ hx => nomatch hx), hNil.2⟩
    · -- `n ≠ 0` arm → read `(k, tag)` and recurse at strictly smaller depth `dTl < d`
      simp only [letE, callE, vE, litE, addE, subE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, qualifyName_readDigest, qualifyName_readKeyedTags] at evCons
      have hqTag : qualifyName "IxVMIO::read_tag64" = "IxVMIO::read_tag64" := by decide
      rw [hqTag] at evCons
      -- 1. `k := readDigest(ch, i)`
      obtain ⟨vk, h1, evK, b1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨_, _, _, _, _, _, eCh1, eI1, fcK⟩ := evalExprN_call2_inv evK
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI1
      obtain ⟨ext01, k, hkLt, hkRel⟩ := read_digest_sound_N_core hix hU32 hDig fcK
      -- 2. `keyArr := hint`
      obtain ⟨vKeyArr, h2, evKeyArr, b2⟩ := evalExprN_let_bind_inv b1
      have hh2 : h2 = h1 := evalExprN_hint_tuple2_var_heap evKeyArr
      subst h2
      -- 3. `tag := IxVMIO::read_tag64(ch, keyArr)`
      obtain ⟨vTag, h3, evTag, b3⟩ := evalExprN_let_bind_inv b2
      obtain ⟨_, _, _, hmA, hmB, _, eCh2, eKey, fcTag⟩ := evalExprN_call2_inv evTag
      obtain ⟨_, hhA⟩ := evalExprN_var_inv eCh2; subst hmA
      obtain ⟨_, hhB⟩ := evalExprN_var_inv eKey; subst hmB
      obtain ⟨hh3, tagVal, hTagLt, rfl⟩ := ixvmIo_read_tag64_sound hix fcTag.toEvalFn; subst h3
      -- 4. `pair := wrapStore ... (.construct ... [wrapStore ... k, wrapStore ... tag])`
      obtain ⟨vPair, h4, evPair, b4⟩ := evalExprN_let_bind_inv b3
      have hPair : Heap.Extends h1 h4 ∧ KeyedTagsPairRel desc h4 (k, tagVal) vPair := by
        have evPair' : EvalExprN world d []
            ([("tag", .field (tagVal : F)), ("keyArr", vKeyArr), ("k", vk),
              ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.tagsPair.isPtr
              (.construct (dataName desc.tagsPair.dataId) (some []) desc.tagsPair.mkCtor
                [wrapStore desc.tagsPair.fstNeedsPtr (vE "k"),
                 wrapStore desc.tagsPair.sndNeedsPtr (vE "tag")]))) h1 vPair h4 :=
          evPair
        refine evalExprN_wrapStore_inv
          (fun ext' ⟨wk, wtag, hw, hk', ht'⟩ =>
            ⟨wk, wtag, hw,
              BoxedValRel.mono ext' hk' (fun e h' => DigestWordsRel.mono e h'),
              BoxedValRel.mono ext' ht' (fun _ hEq => hEq)⟩)
          (fun v hm evC => ?_) evPair'
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs with | cons evFst t1 =>
        cases t1 with | cons evSnd t2 =>
        cases t2
        rename_i wk h1a wtag
        have hFst : Heap.Extends h1 h1a ∧
            BoxedValRel desc.tagsPair.fstNeedsPtr (DigestWordsRel desc) h1a k wk :=
          evalExprN_wrapStore_var_inv evFst hkRel (fun e h' => DigestWordsRel.mono e h') (by simp)
        have hSnd : Heap.Extends h1a hm ∧
            BoxedValRel desc.tagsPair.sndNeedsPtr (fun _ n w' => w' = .field (n : F)) hm tagVal wtag :=
          evalExprN_wrapStore_var_inv evSnd rfl (fun _ hEq => hEq) (by simp)
        exact ⟨hFst.1.trans hSnd.1, wk, wtag, rfl,
          BoxedValRel.mono hSnd.1 hFst.2 (fun e h' => DigestWordsRel.mono e h'), hSnd.2⟩
      -- 5. `tl := readKeyedTags(ch, i + 1, n - 1)`
      obtain ⟨vTl, h5, evTl, b5⟩ := evalExprN_let_bind_inv b4
      obtain ⟨dTl, _, _, _, _, _, _, hlt, eCh3, eAdd, eSub, fcTl⟩ := evalExprN_call3_inv evTl
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh3
      obtain ⟨_, _, _, eI3, eLit1a, _⟩ := evalExprN_binary_inv eAdd
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1a
      obtain ⟨_, _, _, eN3, eLit1b, _⟩ := evalExprN_binary_inv eSub
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eN3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1b
      obtain ⟨ext45, xs, hXsLt, hXsTag, hXsRel⟩ := ih dTl hlt fcTl
      -- 6. `cons(pair, tl)`
      have hCons : Heap.Extends h5 h' ∧ KeyedTagsListRel desc h' ((k, tagVal) :: xs) r := by
        have b5' : EvalExprN world d []
            ([("tl", vTl), ("pair", vPair), ("tag", .field (tagVal : F)), ("keyArr", vKeyArr),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.tagsList.isPtr
              (.construct (dataName desc.tagsList.dataId) (some []) desc.tagsList.consCtor
                [wrapStore desc.tagsList.headNeedsPtr (vE "pair"),
                 wrapStore desc.tagsList.tailNeedsPtr (vE "tl")]))) h5 r h' :=
          b5
        have hBox : Heap.Extends h5 h' ∧
            BoxedValRel desc.tagsList.isPtr
              (fun h'' (_ : Unit) w => ∃ whd wtl,
                w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.consCtor [whd, wtl] ∧
                BoxedValRel desc.tagsList.headNeedsPtr (KeyedTagsPairRel desc) h'' (k, tagVal) whd ∧
                BoxedValRel desc.tagsList.tailNeedsPtr (KeyedTagsListRel desc) h'' xs wtl)
              h' () r := by
          refine evalExprN_wrapStore_inv
            (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
              ⟨whd, wtl, hw,
                BoxedValRel.mono ext' hhd (fun e h' => KeyedTagsPairRel.mono e h'),
                BoxedValRel.mono ext' htl (fun e h' => KeyedTagsListRel.mono e h')⟩)
            (fun v hm evC => ?_) b5'
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            qualifyName_dataName] at evC
          obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
          cases hargs with | cons evHd t1 =>
          cases t1 with | cons evTl' t2 =>
          cases t2
          rename_i whd h5a wtl
          have hHd : Heap.Extends h5 h5a ∧
              BoxedValRel desc.tagsList.headNeedsPtr (KeyedTagsPairRel desc) h5a (k, tagVal) whd :=
            evalExprN_wrapStore_var_inv evHd
              (hPair.2.mono ext45) (fun e h' => KeyedTagsPairRel.mono e h') (by simp)
          have hTl : Heap.Extends h5a hm ∧
              BoxedValRel desc.tagsList.tailNeedsPtr (KeyedTagsListRel desc) hm xs wtl :=
            evalExprN_wrapStore_var_inv evTl'
              (hXsRel.mono hHd.1) (fun e h' => KeyedTagsListRel.mono e h') (by simp)
          exact ⟨hHd.1.trans hTl.1, whd, wtl, rfl,
            BoxedValRel.mono hTl.1 hHd.2 (fun e h' => KeyedTagsPairRel.mono e h'), hTl.2⟩
        exact ⟨hBox.1, hBox.2⟩
      refine ⟨ext01.trans (hPair.1.trans (ext45.trans hCons.1)), (k, tagVal) :: xs, ?_, ?_, hCons.2⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hkLt
        · exact hXsLt x htl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hTagLt
        · exact hXsTag x htl

/-- **Certified soundness of `Prog::_ixvm_read_keyed_tags_<D>` (depth-indexed)**:
regardless of untrusted count/key/tag hint advice, every finite evaluation extends
the heap monotonically and yields a finite `List (DigestWords × Nat)` whose every
key is `< 2^32` and every tag is `< 2^56`, related by `KeyedTagsListRel`. -/
theorem read_keyed_tags_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedTagsName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × Nat),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧
        (∀ x ∈ xs, x.2 < natLimit) ∧
        KeyedTagsListRel desc h' xs r :=
  read_keyed_tags_sound_N_core hix hrw.checkU32 hrw.readDigest hrw.readKeyedTags

/-- **Certified soundness of `Prog::_ixvm_read_keyed_tags_<D>` (unbounded `EvalFn`)**. -/
theorem read_keyed_tags_sound {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {vch vi vn r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (readKeyedTagsName desc)) [vch, vi, vn] h r h') :
    Heap.Extends h h' ∧
    ∃ xs : List (DigestWords × Nat),
      (∀ x ∈ xs, digestAllLt32 x.1) ∧
      (∀ x ∈ xs, x.2 < natLimit) ∧
      KeyedTagsListRel desc h' xs r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact read_keyed_tags_sound_N hix hrw d evN

/-! ### `readParams` Soundness -/

/-- **Certified soundness of `Prog::_ixvm_read_params_<D>` (depth-indexed)**:
any finite evaluation extends the heap monotonically and yields a finite `VerifyParams`
with `< 2^32` keys and `< 2^56` hint tags, related to `r` via `ParamsRel`. -/
theorem read_params_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {d : Nat} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readParamsName desc)) [] h r h') :
    Heap.Extends h h' ∧
    ∃ p : VerifyParams, p.allKeysLt32 ∧ p.allHintsLt56 ∧ ParamsRel desc h' p r := by
  have hPlain : isPlainExpr (qualifyExprF F (readParamsBody desc)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readParamsBody desc
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readParams hPlain ev
  simp only [readParamsBody, letE, callE, vE, litE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_nil_right, qualifyName_streamToDataByteList, qualifyName_readKeyedBytes,
    qualifyName_readKeyedTags] at body
  have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
  rw [hqRbs] at body
  -- Channel 0: claim
  obtain ⟨vCLen, h1, evCLen, b1⟩ := evalExprN_let_bind_inv body
  have hh1 : h1 = h := evalExprN_hint_lit_heap evCLen; subst h1
  obtain ⟨vCS, h2, evCS, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, _, _, hm0a, hm0b, hm0c, _, eC0, eC1, eCL, fcCS⟩ := evalExprN_call3_inv evCS
  obtain ⟨_, hh0a⟩ := evalExprN_literal_inv eC0; subst hm0a
  obtain ⟨_, hh0b⟩ := evalExprN_literal_inv eC1; subst hm0b
  obtain ⟨_, hh0c⟩ := evalExprN_var_inv eCL; subst hm0c
  obtain ⟨ext02, claimBs, hCSRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcCS.toEvalFn
  obtain ⟨vClaim, h3, evClaim, b3⟩ := evalExprN_let_bind_inv b2
  obtain ⟨_, _, hmCS, _, eCSV, fcClaim⟩ := evalExprN_call1_inv evClaim
  obtain ⟨hlCS, hhCS⟩ := evalExprN_var_inv eCSV; subst hmCS; simp at hlCS; subst hlCS
  obtain ⟨ext23, hClaimRel⟩ := streamToDataByteList_sound hix
    (hasDoubleColon_dataName desc.bytes.dataId)
    (hasDoubleColon_streamToDataByteList desc)
    hrw.streamToBytes hCSRel fcClaim.toEvalFn
  -- Channel 2: consts
  obtain ⟨vN1, h4a, evN1, b4a⟩ := evalExprN_let_bind_inv b3
  have hh4a : h4a = h3 := evalExprN_hint_lit_heap evN1; subst h4a
  obtain ⟨vConsts, h4, evConsts, b4⟩ := evalExprN_let_bind_inv b4a
  obtain ⟨_, _, _, _, hm1a, hm1b, hm1c, _, e1a, e1b, e1c, fcConsts⟩ := evalExprN_call3_inv evConsts
  obtain ⟨_, hh1a⟩ := evalExprN_literal_inv e1a; subst hm1a
  obtain ⟨_, hh1b⟩ := evalExprN_literal_inv e1b; subst hm1b
  obtain ⟨_, hh1c⟩ := evalExprN_var_inv e1c; subst hm1c
  obtain ⟨ext34, constsXs, hConstsLt, hConstsRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcConsts
  -- Channel 4: blobs
  obtain ⟨vN2, h5a, evN2, b5a⟩ := evalExprN_let_bind_inv b4
  have hh5a : h5a = h4 := evalExprN_hint_lit_heap evN2; subst h5a
  obtain ⟨vBlobs, h5, evBlobs, b5⟩ := evalExprN_let_bind_inv b5a
  obtain ⟨_, _, _, _, hm2a, hm2b, hm2c, _, e2a, e2b, e2c, fcBlobs⟩ := evalExprN_call3_inv evBlobs
  obtain ⟨_, hh2a⟩ := evalExprN_literal_inv e2a; subst hm2a
  obtain ⟨_, hh2b⟩ := evalExprN_literal_inv e2b; subst hm2b
  obtain ⟨_, hh2c⟩ := evalExprN_var_inv e2c; subst hm2c
  obtain ⟨ext45, blobsXs, hBlobsLt, hBlobsRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcBlobs
  -- Channel 6: roles
  obtain ⟨vN3, h6a, evN3, b6a⟩ := evalExprN_let_bind_inv b5
  have hh6a : h6a = h5 := evalExprN_hint_lit_heap evN3; subst h6a
  obtain ⟨vRoles, h6, evRoles, b6⟩ := evalExprN_let_bind_inv b6a
  obtain ⟨_, _, _, _, hm3a, hm3b, hm3c, _, e3a, e3b, e3c, fcRoles⟩ := evalExprN_call3_inv evRoles
  obtain ⟨_, hh3a⟩ := evalExprN_literal_inv e3a; subst hm3a
  obtain ⟨_, hh3b⟩ := evalExprN_literal_inv e3b; subst hm3b
  obtain ⟨_, hh3c⟩ := evalExprN_var_inv e3c; subst hm3c
  obtain ⟨ext56, rolesXs, hRolesLt, hRolesRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcRoles
  -- Channel 1: trees
  obtain ⟨vN4, h7a, evN4, b7a⟩ := evalExprN_let_bind_inv b6
  have hh7a : h7a = h6 := evalExprN_hint_lit_heap evN4; subst h7a
  obtain ⟨vTrees, h7, evTrees, b7⟩ := evalExprN_let_bind_inv b7a
  obtain ⟨_, _, _, _, hm4a, hm4b, hm4c, _, e4a, e4b, e4c, fcTrees⟩ := evalExprN_call3_inv evTrees
  obtain ⟨_, hh4aa⟩ := evalExprN_literal_inv e4a; subst hm4a
  obtain ⟨_, hh4bb⟩ := evalExprN_literal_inv e4b; subst hm4b
  obtain ⟨_, hh4cc⟩ := evalExprN_var_inv e4c; subst hm4c
  obtain ⟨ext67, treesXs, hTreesLt, hTreesRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcTrees
  -- Channel 3: hints
  obtain ⟨vN5, h8a, evN5, b8a⟩ := evalExprN_let_bind_inv b7
  have hh8a : h8a = h7 := evalExprN_hint_lit_heap evN5; subst h8a
  obtain ⟨vHints, h8, evHints, b8⟩ := evalExprN_let_bind_inv b8a
  obtain ⟨_, _, _, _, hm5a, hm5b, hm5c, _, e5a, e5b, e5c, fcHints⟩ := evalExprN_call3_inv evHints
  obtain ⟨_, hh5aa⟩ := evalExprN_literal_inv e5a; subst hm5a
  obtain ⟨_, hh5bb⟩ := evalExprN_literal_inv e5b; subst hm5b
  obtain ⟨_, hh5cc⟩ := evalExprN_var_inv e5c; subst hm5c
  obtain ⟨ext78, hintsXs, hHintsLt, hHintsTag, hHintsRel⟩ := read_keyed_tags_sound_N hix hrw _ fcHints
  -- Channel 7: advice
  obtain ⟨vN6, h9a, evN6, b9a⟩ := evalExprN_let_bind_inv b8
  have hh9a : h9a = h8 := evalExprN_hint_lit_heap evN6; subst h9a
  obtain ⟨vAdvice, h9, evAdvice, b9⟩ := evalExprN_let_bind_inv b9a
  obtain ⟨_, _, _, _, hm6a, hm6b, hm6c, _, e6a, e6b, e6c, fcAdvice⟩ := evalExprN_call3_inv evAdvice
  obtain ⟨_, hh6aa⟩ := evalExprN_literal_inv e6a; subst hm6a
  obtain ⟨_, hh6bb⟩ := evalExprN_literal_inv e6b; subst hm6b
  obtain ⟨_, hh6cc⟩ := evalExprN_var_inv e6c; subst hm6c
  obtain ⟨ext89, adviceXs, hAdviceLt, hAdviceRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcAdvice
  -- Assemble `VerifyParams`
  let p : VerifyParams :=
    { claim := claimBs, consts := constsXs, blobs := blobsXs, roles := rolesXs,
      trees := treesXs, hints := hintsXs, advice := adviceXs }
  have ext39 : Heap.Extends h3 h9 := ext34.trans (ext45.trans (ext56.trans (ext67.trans (ext78.trans ext89))))
  have ext49 : Heap.Extends h4 h9 := ext45.trans (ext56.trans (ext67.trans (ext78.trans ext89)))
  have ext59 : Heap.Extends h5 h9 := ext56.trans (ext67.trans (ext78.trans ext89))
  have ext69 : Heap.Extends h6 h9 := ext67.trans (ext78.trans ext89)
  have ext79 : Heap.Extends h7 h9 := ext78.trans ext89
  have hP : Heap.Extends h9 h' ∧ ParamsRel desc h' p r := by
    have b9' : EvalExprN world d []
        ([("fAdvice", vAdvice), ("nAdvice", vN6), ("fHints", vHints), ("nHints", vN5),
          ("fTrees", vTrees), ("nTrees", vN4), ("fRoles", vRoles), ("nRoles", vN3),
          ("fBlobs", vBlobs), ("nBlobs", vN2), ("fConsts", vConsts), ("nConsts", vN1),
          ("fClaim", vClaim), ("claimS", vCS), ("claimLen", vCLen)])
        (qualifyExprF F (wrapStore desc.params.isPtr
          (.construct (dataName desc.params.dataId) (some []) desc.params.mkCtor
            [wrapStore desc.params.claimNeedsPtr (vE "fClaim"),
             wrapStore desc.params.constsNeedsPtr (vE "fConsts"),
             wrapStore desc.params.blobsNeedsPtr (vE "fBlobs"),
             wrapStore desc.params.rolesNeedsPtr (vE "fRoles"),
             wrapStore desc.params.treesNeedsPtr (vE "fTrees"),
             wrapStore desc.params.hintsNeedsPtr (vE "fHints"),
             wrapStore desc.params.adviceNeedsPtr (vE "fAdvice")]))) h9 r h' :=
      b9
    refine evalExprN_wrapStore_inv
      (fun ext' ⟨w0, w1, w2, w3, w4, w5, w6, hw, r0, r1, r2, r3, r4, r5, r6⟩ =>
        ⟨w0, w1, w2, w3, w4, w5, w6, hw,
          BoxedValRel.mono ext' r0 (fun e h' => DataByteListRel.mono e h'),
          BoxedValRel.mono ext' r1 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r2 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r3 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r4 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r5 (fun e h' => KeyedTagsListRel.mono e h'),
          BoxedValRel.mono ext' r6 (fun e h' => KeyedBytesListRel.mono e h')⟩)
      (fun v hm evC => ?_) b9'
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      qualifyName_dataName] at evC
    obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
    cases hargs with | cons e0 t0 =>
    cases t0 with | cons e1 t1 =>
    cases t1 with | cons e2 t2 =>
    cases t2 with | cons e3 t3 =>
    cases t3 with | cons e4 t4 =>
    cases t4 with | cons e5 t5 =>
    cases t5 with | cons e6 t6 =>
    cases t6
    rename_i w0 ha0 w1 ha1 w2 ha2 w3 ha3 w4 ha4 w5 ha5 w6
    have r0 := evalExprN_wrapStore_var_inv e0
      (hClaimRel.mono ext39) (fun e h' => DataByteListRel.mono e h') (by simp)
    have r1 := evalExprN_wrapStore_var_inv e1
      (hConstsRel.mono (ext49.trans r0.1)) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r2 := evalExprN_wrapStore_var_inv e2
      (hBlobsRel.mono (ext59.trans (r0.1.trans r1.1))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r3 := evalExprN_wrapStore_var_inv e3
      (hRolesRel.mono (ext69.trans (r0.1.trans (r1.1.trans r2.1)))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r4 := evalExprN_wrapStore_var_inv e4
      (hTreesRel.mono (ext79.trans (r0.1.trans (r1.1.trans (r2.1.trans r3.1))))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r5 := evalExprN_wrapStore_var_inv e5
      (hHintsRel.mono (ext89.trans (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans r4.1)))))) (fun e h' => KeyedTagsListRel.mono e h') (by simp)
    have r6 := evalExprN_wrapStore_var_inv e6
      (hAdviceRel.mono (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans (r4.1.trans r5.1)))))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have ex56 := r6.1
    have ex46 := r5.1.trans ex56
    have ex36 := r4.1.trans ex46
    have ex26 := r3.1.trans ex36
    have ex16 := r2.1.trans ex26
    have ex06 := r1.1.trans ex16
    exact ⟨r0.1.trans ex06, w0, w1, w2, w3, w4, w5, w6, rfl,
      BoxedValRel.mono ex06 r0.2 (fun e h' => DataByteListRel.mono e h'),
      BoxedValRel.mono ex16 r1.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex26 r2.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex36 r3.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex46 r4.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex56 r5.2 (fun e h' => KeyedTagsListRel.mono e h'),
      r6.2⟩
  exact ⟨ext02.trans (ext23.trans (ext39.trans hP.1)), p,
    ⟨hConstsLt, hBlobsLt, hRolesLt, hTreesLt, hHintsLt, hAdviceLt⟩, hHintsTag, hP.2⟩

/-- **Certified soundness of `Prog::_ixvm_read_params_<D>` (unbounded `EvalFn`)**. -/
theorem read_params_sound {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (readParamsName desc)) [] h r h') :
    Heap.Extends h h' ∧
    ∃ p : VerifyParams, p.allKeysLt32 ∧ p.allHintsLt56 ∧ ParamsRel desc h' p r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact read_params_sound_N hix hrw evN

/-! ### Section 7: Entry Wrapper Inversion & Headline `paramsEntry_backward` Theorems -/

/-- **Entry inversion lemma (`paramsEntry_eval_root_N`)**: any accepted evaluation of
`entryName` on `ds.map .field` reads a valid `VerifyParams`, validates `ds = d.toFields`
with `claimDigestAllLt32 d`, and evaluates `Prog::f<root>` at strictly smaller call depth
`dRoot < depth` to `.field 1`. -/
theorem paramsEntry_eval_root_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {root : FunId} {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : Addr64) (vp : SourceValue F) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsRel desc h1 p vp ∧
      EvalFnN world dRoot (qualified (funName root))
        (vp :: (digestToFields (F := F) d).map .field) h1 (.field 1) h' := by
  have hPlain : isPlainExpr (qualifyExprF F (paramsEntryBody desc (funName root))) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_paramsEntryBody desc (funName root)
  obtain ⟨hLen, body⟩ := evalFnN_plain_inv hentry hPlain ev
  simp only [paramsEntryParamNames, List.length_map, List.length_cons, List.length_nil] at hLen
  rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp only [paramsEntryBody, paramsEntryParamNames, letE, seqE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_readParams,
      qualifyName_checkU32, qualifyName_funName, Nat.cast_one] at body
    -- 1. `p := readParams()`
    obtain ⟨vp, h1, evP, b0⟩ := evalExprN_let_bind_inv body
    obtain ⟨_, _, fcP⟩ := evalExprN_call0_inv evP
    obtain ⟨_, p, hKeys, hHints, hPRel⟩ := read_params_sound_N hix hrw fcP
    -- 2. `u0..u15 := checkU32(d0..d15)`
    obtain ⟨vu0, _, ev0, b1⟩ := evalExprN_let_bind_inv b0
    obtain ⟨_, vArg0, _, _, e0, fc0⟩ := evalExprN_call1_inv ev0
    obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst vArg0
    obtain ⟨rfl, n0, hn0, hx0, rfl⟩ := checkU32_sound_N hix hrw fc0
    injection hx0 with hx0; subst hx0
    obtain ⟨vu1, _, ev1, b2⟩ := evalExprN_let_bind_inv b1
    obtain ⟨_, vArg1, _, _, e1, fc1⟩ := evalExprN_call1_inv ev1
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst vArg1
    obtain ⟨rfl, n1, hn1, hx1, rfl⟩ := checkU32_sound_N hix hrw fc1
    injection hx1 with hx1; subst hx1
    obtain ⟨vu2, _, ev2, b3⟩ := evalExprN_let_bind_inv b2
    obtain ⟨_, vArg2, _, _, e2, fc2⟩ := evalExprN_call1_inv ev2
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2; simp at hl2; subst vArg2
    obtain ⟨rfl, n2, hn2, hx2, rfl⟩ := checkU32_sound_N hix hrw fc2
    injection hx2 with hx2; subst hx2
    obtain ⟨vu3, _, ev3, b4⟩ := evalExprN_let_bind_inv b3
    obtain ⟨_, vArg3, _, _, e3, fc3⟩ := evalExprN_call1_inv ev3
    obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3; simp at hl3; subst vArg3
    obtain ⟨rfl, n3, hn3, hx3, rfl⟩ := checkU32_sound_N hix hrw fc3
    injection hx3 with hx3; subst hx3
    obtain ⟨vu4, _, ev4, b5⟩ := evalExprN_let_bind_inv b4
    obtain ⟨_, vArg4, _, _, e4, fc4⟩ := evalExprN_call1_inv ev4
    obtain ⟨hl4, rfl⟩ := evalExprN_var_inv e4; simp at hl4; subst vArg4
    obtain ⟨rfl, n4, hn4, hx4, rfl⟩ := checkU32_sound_N hix hrw fc4
    injection hx4 with hx4; subst hx4
    obtain ⟨vu5, _, ev5, b6⟩ := evalExprN_let_bind_inv b5
    obtain ⟨_, vArg5, _, _, e5, fc5⟩ := evalExprN_call1_inv ev5
    obtain ⟨hl5, rfl⟩ := evalExprN_var_inv e5; simp at hl5; subst vArg5
    obtain ⟨rfl, n5, hn5, hx5, rfl⟩ := checkU32_sound_N hix hrw fc5
    injection hx5 with hx5; subst hx5
    obtain ⟨vu6, _, ev6, b7⟩ := evalExprN_let_bind_inv b6
    obtain ⟨_, vArg6, _, _, e6, fc6⟩ := evalExprN_call1_inv ev6
    obtain ⟨hl6, rfl⟩ := evalExprN_var_inv e6; simp at hl6; subst vArg6
    obtain ⟨rfl, n6, hn6, hx6, rfl⟩ := checkU32_sound_N hix hrw fc6
    injection hx6 with hx6; subst hx6
    obtain ⟨vu7, _, ev7, b8⟩ := evalExprN_let_bind_inv b7
    obtain ⟨_, vArg7, _, _, e7, fc7⟩ := evalExprN_call1_inv ev7
    obtain ⟨hl7, rfl⟩ := evalExprN_var_inv e7; simp at hl7; subst vArg7
    obtain ⟨rfl, n7, hn7, hx7, rfl⟩ := checkU32_sound_N hix hrw fc7
    injection hx7 with hx7; subst hx7
    obtain ⟨vu8, _, ev8, b9⟩ := evalExprN_let_bind_inv b8
    obtain ⟨_, vArg8, _, _, e8, fc8⟩ := evalExprN_call1_inv ev8
    obtain ⟨hl8, rfl⟩ := evalExprN_var_inv e8; simp at hl8; subst vArg8
    obtain ⟨rfl, n8, hn8, hx8, rfl⟩ := checkU32_sound_N hix hrw fc8
    injection hx8 with hx8; subst hx8
    obtain ⟨vu9, _, ev9, b10⟩ := evalExprN_let_bind_inv b9
    obtain ⟨_, vArg9, _, _, e9, fc9⟩ := evalExprN_call1_inv ev9
    obtain ⟨hl9, rfl⟩ := evalExprN_var_inv e9; simp at hl9; subst vArg9
    obtain ⟨rfl, n9, hn9, hx9, rfl⟩ := checkU32_sound_N hix hrw fc9
    injection hx9 with hx9; subst hx9
    obtain ⟨vu10, _, ev10, b11⟩ := evalExprN_let_bind_inv b10
    obtain ⟨_, vArg10, _, _, e10, fc10⟩ := evalExprN_call1_inv ev10
    obtain ⟨hl10, rfl⟩ := evalExprN_var_inv e10; simp at hl10; subst vArg10
    obtain ⟨rfl, n10, hn10, hx10, rfl⟩ := checkU32_sound_N hix hrw fc10
    injection hx10 with hx10; subst hx10
    obtain ⟨vu11, _, ev11, b12⟩ := evalExprN_let_bind_inv b11
    obtain ⟨_, vArg11, _, _, e11, fc11⟩ := evalExprN_call1_inv ev11
    obtain ⟨hl11, rfl⟩ := evalExprN_var_inv e11; simp at hl11; subst vArg11
    obtain ⟨rfl, n11, hn11, hx11, rfl⟩ := checkU32_sound_N hix hrw fc11
    injection hx11 with hx11; subst hx11
    obtain ⟨vu12, _, ev12, b13⟩ := evalExprN_let_bind_inv b12
    obtain ⟨_, vArg12, _, _, e12, fc12⟩ := evalExprN_call1_inv ev12
    obtain ⟨hl12, rfl⟩ := evalExprN_var_inv e12; simp at hl12; subst vArg12
    obtain ⟨rfl, n12, hn12, hx12, rfl⟩ := checkU32_sound_N hix hrw fc12
    injection hx12 with hx12; subst hx12
    obtain ⟨vu13, _, ev13, b14⟩ := evalExprN_let_bind_inv b13
    obtain ⟨_, vArg13, _, _, e13, fc13⟩ := evalExprN_call1_inv ev13
    obtain ⟨hl13, rfl⟩ := evalExprN_var_inv e13; simp at hl13; subst vArg13
    obtain ⟨rfl, n13, hn13, hx13, rfl⟩ := checkU32_sound_N hix hrw fc13
    injection hx13 with hx13; subst hx13
    obtain ⟨vu14, _, ev14, b15⟩ := evalExprN_let_bind_inv b14
    obtain ⟨_, vArg14, _, _, e14, fc14⟩ := evalExprN_call1_inv ev14
    obtain ⟨hl14, rfl⟩ := evalExprN_var_inv e14; simp at hl14; subst vArg14
    obtain ⟨rfl, n14, hn14, hx14, rfl⟩ := checkU32_sound_N hix hrw fc14
    injection hx14 with hx14; subst hx14
    obtain ⟨vu15, _, ev15, b16⟩ := evalExprN_let_bind_inv b15
    obtain ⟨_, vArg15, _, _, e15, fc15⟩ := evalExprN_call1_inv ev15
    obtain ⟨hl15, rfl⟩ := evalExprN_var_inv e15; simp at hl15; subst vArg15
    obtain ⟨rfl, n15, hn15, hx15, rfl⟩ := checkU32_sound_N hix hrw fc15
    injection hx15 with hx15; subst hx15
    -- 3. `r := f<root>(p, u0..u15)`
    obtain ⟨vr, h2, evRoot, b17⟩ := evalExprN_let_bind_inv b16
    obtain ⟨dRoot, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
      erP, er0, er1, er2, er3, er4, er5, er6, er7, er8, er9, er10, er11, er12, er13, er14, er15, fcRoot⟩ := evalExprN_call17_inv evRoot
    obtain ⟨kP, rfl⟩ := evalExprN_var_inv erP; simp at kP; subst kP
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv er0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv er1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv er2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv er3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv er4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv er5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv er6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv er7; simp at k7; subst k7
    obtain ⟨k8, rfl⟩ := evalExprN_var_inv er8; simp at k8; subst k8
    obtain ⟨k9, rfl⟩ := evalExprN_var_inv er9; simp at k9; subst k9
    obtain ⟨k10, rfl⟩ := evalExprN_var_inv er10; simp at k10; subst k10
    obtain ⟨k11, rfl⟩ := evalExprN_var_inv er11; simp at k11; subst k11
    obtain ⟨k12, rfl⟩ := evalExprN_var_inv er12; simp at k12; subst k12
    obtain ⟨k13, rfl⟩ := evalExprN_var_inv er13; simp at k13; subst k13
    obtain ⟨k14, rfl⟩ := evalExprN_var_inv er14; simp at k14; subst k14
    obtain ⟨k15, rfl⟩ := evalExprN_var_inv er15; simp at k15; subst k15
    -- 4. `assertEq(r, 1); ()`
    obtain ⟨_, h3, evAssert, evUnit⟩ := evalExprN_let_wildcard_inv b17
    obtain ⟨_, _, eR, eLit1, _⟩ := evalExprN_assertEq_inv evAssert
    obtain ⟨hlR, rfl⟩ := evalExprN_var_inv eR; simp at hlR; subst hlR
    obtain ⟨hVrEq, rfl⟩ := evalExprN_literal_inv eLit1
    subst hVrEq
    obtain ⟨_, rfl⟩ := evalExprN_tuple0_inv evUnit
    let dig : Addr64 := ⟨⟨n0, n1, n2, n3, n4, n5, n6, n7⟩,
      ⟨n8, n9, n10, n11, n12, n13, n14, n15⟩⟩
    exact ⟨p, dig, vp, _, dRoot, hlt, rfl, ⟨⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩,
      ⟨hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15⟩⟩,
      hKeys, hHints, hPRel, fcRoot⟩
  · simp at hLen

omit [DecidableEq F] in
private theorem tvr_fieldNat_eq_one {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} (fc : FieldCompatible64 F) {retR : Rep} {v : Fir.Val}
    (hfn : retR.isFieldNat = true)
    (htvr : TVR P cert feat h retR v (.field (1 : F))) :
    v = .lit (.nat 1) := by
  obtain ⟨n, _, hnLt, rfl, hEqF⟩ := htvr.fieldNat_inv hfn
  injection hEqF with hF
  have h1Lt : 1 < natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
  subst hn1
  rfl

/-- **Clock-Bounded Structured-Parameter Entry Backward Soundness (General `PtrEqClockBudget`)**:
every accepted `EvalFnN` derivation of `entryName` at call depth `depth` with `PtrEqClockBudget B`
yields a finite `p : VerifyParams`, a `< 2^32` digest `d` matching `ds`, and a terminating
`Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`
with `k ≤ depth + B` (hence `k ≤ depth + 1 + B`). -/
theorem paramsEntry_backward_bounded
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (desc : ParamsDesc) (hdesc : desc.matches P cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth B : Nat} {ds : List F} {h' : Heap F}
    (hbud : PtrEqClockBudget P cert sched h' (some B))
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : Addr64) (k : Nat),
      k ≤ depth + B ∧
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  obtain ⟨htvrs, hvsOk, hRetFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
  obtain ⟨k, v, hk, hrun, htvr⟩ :=
    typed_backward_sound_bounded fc lw hcore hfun hsz hbud htvrs hvsOk evRoot
  have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one fc hRetFn htvr
  subst hv1
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun⟩

/-- **Unconditional Clock-Bounded Structured-Parameter Entry Backward Soundness (`ptrEq`-Free)**:
when `(discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = []`, yields `k ≤ depth`
(hence `k ≤ depth + 1`) with no `PtrEqClockBudget` hypothesis. -/
theorem paramsEntry_backward_bounded_noPtrEq
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hix : IxVMIOWorld world)
    (hwraps : (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = [])
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (desc : ParamsDesc) (hdesc : desc.matches P cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : Addr64) (k : Nat),
      k ≤ depth ∧
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun⟩ :=
    paramsEntry_backward_bounded fc lw hcore hix hfun hsz desc hdesc hentry hreaders
      (ptrEqClockBudget_of_wraps_nil h' hwraps) ev
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun⟩

/-- **Unbounded Structured-Parameter Entry Backward Soundness (`paramsEntry_backward`)**:
every accepted `EvalFn` derivation of `entryName` on `ds.map .field` yields finite
prover parameters `p : VerifyParams`, a `< 2^32` digest `d` with `ds = d.toFields`,
and a terminating `Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`. -/
theorem paramsEntry_backward
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (desc : ParamsDesc) (hdesc : desc.matches P cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {ds : List F} {h' : Heap F}
    (ev : EvalFn world entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : Addr64) (k : Nat),
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨p, d, vp, h1, _, _, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry evN
  obtain ⟨htvrs, hvsOk, hRetFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
  obtain ⟨k, v, hrun, htvr⟩ :=
    typed_backward_sound fc lw hcore hfun hsz htvrs hvsOk evRoot.toEvalFn
  have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one fc hRetFn htvr
  subst hv1
  exact ⟨p, d, k, hds, hdLt, hKeys, hHints, hrun⟩

/-- **End-to-end `FirPassCompose` Integration (`paramsEntry_backward_firChain_bounded`)**:
composes `paramsEntry_eval_root_N` directly with `FirPassCompose.typed_backward_sound_firChain_bounded`,
discharging the `FuelErase` clock obligation `depth + B ≤ minFuel` and landing on an
accepting run of the pre-pass Fir program `P0`:
`evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`. -/
theorem paramsEntry_backward_firChain_bounded
    {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : plan.get? root = none) (hexp : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth B : Nat} {ds : List F} {h' : Heap F}
    (hbud : PtrEqClockBudget P4 cert sched h' (some B))
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel : depth + B ≤ minFuel) :
    ∃ (p : VerifyParams) (d : Addr64) (k : Nat),
      k ≤ depth + B ∧
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  obtain ⟨htvrs, hvsOk, hRetFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
  obtain ⟨k, v, v0, hk, hrun4, htvr, h0k, hrel, _, h0Min⟩ :=
    typed_backward_sound_firChain_bounded hc fc lw hcore hfun hsz hplan hexp
      hbud htvrs hvsOk evRoot (by omega)
  have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one fc hRetFn htvr
  subst hv1
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun4, h0k, h0Min⟩

/-! ### Section 7b: External Entry Alias Bridge (`IxVM::verify_claim`) & Zero-Copy Stream Readers -/

/-- **Depth-bounded alias wrapper inversion (`paramsAliasEntry_eval_inv`)**:
any depth-`depth` evaluation of an external 8-word passthrough alias (e.g.
`"IxVM::verify_claim"`) calling `targetQName` (e.g. `"Prog::main0"`) reduces at
strictly smaller call depth `d' < depth` to `EvalFnN world d' targetQName`. -/
theorem paramsAliasEntry_eval_inv {world : World F}
    {aliasName targetQName : String}
    (hAlias : WorldHasFn world aliasName paramsEntryParamNames (paramsAliasBodyF F targetQName))
    {depth : Nat} {ds : List F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world depth aliasName (ds.map .field) h r h') :
    ∃ d' : Nat, d' < depth ∧
      EvalFnN world d' targetQName (ds.map .field) h r h' := by
  obtain ⟨hLen, body⟩ := evalFnN_plain_inv hAlias (isPlainExpr_paramsAliasBodyF F targetQName) ev
  simp only [paramsEntryParamNames, List.length_map, List.length_cons, List.length_nil] at hLen
  rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp only [paramsAliasBodyF, paramsEntryParamNames, List.map,
      List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, fc⟩ := evalExprN_call16_inv body
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv e0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv e1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv e2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv e3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv e4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv e5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv e6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv e7; simp at k7; subst k7
    obtain ⟨k8, rfl⟩ := evalExprN_var_inv e8; simp at k8; subst k8
    obtain ⟨k9, rfl⟩ := evalExprN_var_inv e9; simp at k9; subst k9
    obtain ⟨k10, rfl⟩ := evalExprN_var_inv e10; simp at k10; subst k10
    obtain ⟨k11, rfl⟩ := evalExprN_var_inv e11; simp at k11; subst k11
    obtain ⟨k12, rfl⟩ := evalExprN_var_inv e12; simp at k12; subst k12
    obtain ⟨k13, rfl⟩ := evalExprN_var_inv e13; simp at k13; subst k13
    obtain ⟨k14, rfl⟩ := evalExprN_var_inv e14; simp at k14; subst k14
    obtain ⟨k15, rfl⟩ := evalExprN_var_inv e15; simp at k15; subst k15
    exact ⟨d', hlt, fc⟩
  · simp at hLen

/-- **Aliased entry inversion (`paramsAliasEntry_eval_root_N`)**: lifts an accepted evaluation of
`aliasName` (e.g. `"IxVM::verify_claim"`) delegating to `entryName` (e.g. `"Prog::main0"`)
directly to `Prog::f<root>` at strictly smaller call depth `dRoot < depth`. -/
theorem paramsAliasEntry_eval_root_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {root : FunId} {aliasName entryName : String}
    (hAlias : WorldHasFn world aliasName paramsEntryParamNames (paramsAliasBodyF F entryName))
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth aliasName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : Addr64) (vp : SourceValue F) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsRel desc h1 p vp ∧
      EvalFnN world dRoot (qualified (funName root))
        (vp :: (digestToFields (F := F) d).map .field) h1 (.field 1) h' := by
  obtain ⟨dInner, hlt1, evInner⟩ := paramsAliasEntry_eval_inv hAlias ev
  obtain ⟨p, d, vp, h1, dRoot, hlt2, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hrw hentry evInner
  exact ⟨p, d, vp, h1, dRoot, Nat.lt_trans hlt2 hlt1, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩

/-- **Aliased end-to-end `FirPassCompose` backward soundness (`paramsAliasEntry_backward_firChain_bounded`)**:
directly lifts an accepted `EvalFnN` derivation of `aliasName` (e.g. `"IxVM::verify_claim"`) through
`entryName` (`"Prog::main0"`) to `evalCall P0 minFuel root (firEncParams P4 desc p :: ...) = .ok (.lit (.nat 1))`. -/
theorem paramsAliasEntry_backward_firChain_bounded
    {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : plan.get? root = none) (hexp : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    {aliasName entryName : String}
    (hAlias : WorldHasFn world aliasName paramsEntryParamNames (paramsAliasBodyF F entryName))
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth B : Nat} {ds : List F} {h' : Heap F}
    (hbud : PtrEqClockBudget P4 cert sched h' (some B))
    (ev : EvalFnN world depth aliasName (ds.map .field) [] (.tuple []) h')
    (hfuel : depth + B ≤ minFuel) :
    ∃ (p : VerifyParams) (d : Addr64) (k : Nat),
      k ≤ depth + B ∧
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨dInner, hlt, evInner⟩ := paramsAliasEntry_eval_inv hAlias ev
  obtain ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun4, h0k, h0Min⟩ :=
    paramsEntry_backward_firChain_bounded hc fc lw hcore hix hfun hsz hplan hexp desc hdesc
      hentry hreaders hbud evInner (by omega)
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun4, h0k, h0Min⟩

/-- **Certified soundness of `Prog::_ixvm_read_keyed_bytes_stream_<D>` (depth-indexed)**:
zero-copy `Bytes::Stream` counterpart of `read_keyed_bytes_sound_N`. -/
theorem read_keyed_bytes_stream_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsStreamReadersWorld world desc) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedBytesStreamName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × List UInt8),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧ KeyedBytesListStreamRel desc h' xs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vch vi vn r h h' ev
    have hPlain : isPlainExpr (qualifyExprF F (readKeyedBytesStreamBody desc)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readKeyedBytesStreamBody desc
    obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readKeyedBytesStream hPlain ev
    simp only [List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨vn', hm0, evScrut, hArm⟩ := evalExprN_match_lit_wild_inv body
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrut
    obtain ⟨hlN, hh0⟩ := evalExprN_var_inv evScrut
    subst hm0
    simp at hlN; subst hlN
    rcases hArm with ⟨_, evNil⟩ | ⟨_, evCons⟩
    · have hNil : Heap.Extends h h' ∧
          BoxedValRel desc.bytesList.isPtr
            (fun _ (_ : Unit) w =>
              w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
            h' () r := by
        refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) evNil
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs
        exact ⟨Heap.Extends.refl _, rfl⟩
      exact ⟨hNil.1, [], (fun _ hx => nomatch hx), hNil.2⟩
    · simp only [letE, callE, vE, litE, addE, subE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, qualifyName_readDigest, qualifyName_readKeyedBytesStream] at evCons
      have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
      rw [hqRbs] at evCons
      obtain ⟨vk, h1, evK, b1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨_, _, _, _, _, _, eCh1, eI1, fcK⟩ := evalExprN_call2_inv evK
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI1
      obtain ⟨ext01, k, hkLt, hkRel⟩ := read_digest_sound_N_core hix hrw.checkU32 hrw.readDigest fcK
      obtain ⟨vOff, vLen, h2, evSpan, b2⟩ := evalExprN_let_tuple2_inv b1
      have hh2 : h2 = h1 := evalExprN_hint_tuple2_var_heap evSpan
      subst h2
      obtain ⟨vS, h3, evS, b3⟩ := evalExprN_let_bind_inv b2
      obtain ⟨_, _, _, _, _, _, _, _, eCh2, eOff, eLen, fcS⟩ := evalExprN_call3_inv evS
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eOff
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eLen
      obtain ⟨ext13, bs, hsRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcS.toEvalFn
      obtain ⟨vPair, h4, evPair, b4⟩ := evalExprN_let_bind_inv b3
      have hPair : Heap.Extends h3 h4 ∧ KeyedBytesPairStreamRel desc h4 (k, bs) vPair := by
        have evPair' : EvalExprN world d []
            ([("s", vS), ("off", vOff), ("len", vLen), ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesPair.isPtr
              (.construct (dataName desc.bytesPair.dataId) (some []) desc.bytesPair.mkCtor
                [wrapStore desc.bytesPair.fstNeedsPtr (vE "k"),
                 wrapStore desc.bytesPair.sndNeedsPtr (vE "s")]))) h3 vPair h4 :=
          evPair
        refine evalExprN_wrapStore_inv
          (fun ext' ⟨wk, wbs, hw, hk', hbs'⟩ =>
            ⟨wk, wbs, hw,
              BoxedValRel.mono ext' hk' (fun e h' => DigestWordsRel.mono e h'),
              BoxedValRel.mono ext' hbs' (fun e h' => ByteStreamRel.mono e h')⟩)
          (fun v hm evC => ?_) evPair'
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs with | cons evFst t1 =>
        cases t1 with | cons evSnd t2 =>
        cases t2
        rename_i wk h3a wbs
        have hFst : Heap.Extends h3 h3a ∧
            BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h3a k wk :=
          evalExprN_wrapStore_var_inv evFst
            (hkRel.mono ext13) (fun e h' => DigestWordsRel.mono e h') (by simp)
        have hSnd : Heap.Extends h3a hm ∧
            BoxedValRel desc.bytesPair.sndNeedsPtr ByteStreamRel hm bs wbs :=
          evalExprN_wrapStore_var_inv evSnd
            (ByteStreamRel.mono hFst.1 hsRel) (fun e h' => ByteStreamRel.mono e h') (by simp)
        exact ⟨hFst.1.trans hSnd.1, wk, wbs, rfl,
          BoxedValRel.mono hSnd.1 hFst.2 (fun e h' => DigestWordsRel.mono e h'), hSnd.2⟩
      obtain ⟨vTl, h5, evTl, b5⟩ := evalExprN_let_bind_inv b4
      obtain ⟨dTl, _, _, _, _, _, _, hlt, eCh3, eAdd, eSub, fcTl⟩ := evalExprN_call3_inv evTl
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh3
      obtain ⟨_, _, _, eI3, eLit1a, _⟩ := evalExprN_binary_inv eAdd
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1a
      obtain ⟨_, _, _, eN3, eLit1b, _⟩ := evalExprN_binary_inv eSub
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eN3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1b
      obtain ⟨ext45, xs, hXsLt, hXsRel⟩ := ih dTl hlt fcTl
      have hCons : Heap.Extends h5 h' ∧ KeyedBytesListStreamRel desc h' ((k, bs) :: xs) r := by
        have b5' : EvalExprN world d []
            ([("tl", vTl), ("pair", vPair), ("s", vS), ("off", vOff), ("len", vLen),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesList.isPtr
              (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.consCtor
                [wrapStore desc.bytesList.headNeedsPtr (vE "pair"),
                 wrapStore desc.bytesList.tailNeedsPtr (vE "tl")]))) h5 r h' :=
          b5
        have hBox : Heap.Extends h5 h' ∧
            BoxedValRel desc.bytesList.isPtr
              (fun h'' (_ : Unit) w => ∃ whd wtl,
                w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
                BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairStreamRel desc) h'' (k, bs) whd ∧
                BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListStreamRel desc) h'' xs wtl)
              h' () r := by
          refine evalExprN_wrapStore_inv
            (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
              ⟨whd, wtl, hw,
                BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairStreamRel.mono e h'),
                BoxedValRel.mono ext' htl (fun e h' => KeyedBytesListStreamRel.mono e h')⟩)
            (fun v hm evC => ?_) b5'
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            qualifyName_dataName] at evC
          obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
          cases hargs with | cons evHd t1 =>
          cases t1 with | cons evTl' t2 =>
          cases t2
          rename_i whd h5a wtl
          have hHd : Heap.Extends h5 h5a ∧
              BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairStreamRel desc) h5a (k, bs) whd :=
            evalExprN_wrapStore_var_inv evHd
              (hPair.2.mono ext45) (fun e h' => KeyedBytesPairStreamRel.mono e h') (by simp)
          have hTl : Heap.Extends h5a hm ∧
              BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListStreamRel desc) hm xs wtl :=
            evalExprN_wrapStore_var_inv evTl'
              (hXsRel.mono hHd.1) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
          exact ⟨hHd.1.trans hTl.1, whd, wtl, rfl,
            BoxedValRel.mono hTl.1 hHd.2 (fun e h' => KeyedBytesPairStreamRel.mono e h'), hTl.2⟩
        exact ⟨hBox.1, hBox.2⟩
      refine ⟨ext01.trans (ext13.trans (hPair.1.trans (ext45.trans hCons.1))),
        (k, bs) :: xs, ?_, hCons.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hkLt
      · exact hXsLt x htl

/-- **Certified soundness of `Prog::_ixvm_read_params_stream_<D>` (depth-indexed)**:
zero-copy `Bytes::Stream` counterpart of `read_params_sound_N`. -/
theorem read_params_stream_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsStreamReadersWorld world desc)
    {d : Nat} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readParamsStreamName desc)) [] h r h') :
    Heap.Extends h h' ∧
    ∃ p : VerifyParams, p.allKeysLt32 ∧ p.allHintsLt56 ∧ ParamsStreamRel desc h' p r := by
  have hPlain : isPlainExpr (qualifyExprF F (readParamsStreamBody desc)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readParamsStreamBody desc
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readParamsStream hPlain ev
  simp only [readParamsStreamBody, letE, callE, vE, litE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_nil_right, qualifyName_readKeyedBytesStream, qualifyName_readKeyedTags] at body
  have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
  rw [hqRbs] at body
  -- Channel 0: claim (`Bytes::Stream` directly)
  obtain ⟨vCLen, h1, evCLen, b1⟩ := evalExprN_let_bind_inv body
  have hh1 : h1 = h := evalExprN_hint_lit_heap evCLen; subst h1
  obtain ⟨vClaim, h2, evClaim, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, _, _, hm0a, hm0b, hm0c, _, eC0, eC1, eCL, fcClaim⟩ := evalExprN_call3_inv evClaim
  obtain ⟨_, hh0a⟩ := evalExprN_literal_inv eC0; subst hm0a
  obtain ⟨_, hh0b⟩ := evalExprN_literal_inv eC1; subst hm0b
  obtain ⟨_, hh0c⟩ := evalExprN_var_inv eCL; subst hm0c
  obtain ⟨ext02, claimBs, hClaimRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcClaim.toEvalFn
  -- Channel 2: consts
  obtain ⟨vN1, h3a, evN1, b3a⟩ := evalExprN_let_bind_inv b2
  have hh3a : h3a = h2 := evalExprN_hint_lit_heap evN1; subst h3a
  obtain ⟨vConsts, h3, evConsts, b3⟩ := evalExprN_let_bind_inv b3a
  obtain ⟨_, _, _, _, hm1a, hm1b, hm1c, _, e1a, e1b, e1c, fcConsts⟩ := evalExprN_call3_inv evConsts
  obtain ⟨_, hh1a⟩ := evalExprN_literal_inv e1a; subst hm1a
  obtain ⟨_, hh1b⟩ := evalExprN_literal_inv e1b; subst hm1b
  obtain ⟨_, hh1c⟩ := evalExprN_var_inv e1c; subst hm1c
  obtain ⟨ext23, constsXs, hConstsLt, hConstsRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcConsts
  -- Channel 4: blobs
  obtain ⟨vN2, h4a, evN2, b4a⟩ := evalExprN_let_bind_inv b3
  have hh4a : h4a = h3 := evalExprN_hint_lit_heap evN2; subst h4a
  obtain ⟨vBlobs, h4, evBlobs, b4⟩ := evalExprN_let_bind_inv b4a
  obtain ⟨_, _, _, _, hm2a, hm2b, hm2c, _, e2a, e2b, e2c, fcBlobs⟩ := evalExprN_call3_inv evBlobs
  obtain ⟨_, hh2a⟩ := evalExprN_literal_inv e2a; subst hm2a
  obtain ⟨_, hh2b⟩ := evalExprN_literal_inv e2b; subst hm2b
  obtain ⟨_, hh2c⟩ := evalExprN_var_inv e2c; subst hm2c
  obtain ⟨ext34, blobsXs, hBlobsLt, hBlobsRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcBlobs
  -- Channel 6: roles
  obtain ⟨vN3, h5a, evN3, b5a⟩ := evalExprN_let_bind_inv b4
  have hh5a : h5a = h4 := evalExprN_hint_lit_heap evN3; subst h5a
  obtain ⟨vRoles, h5, evRoles, b5⟩ := evalExprN_let_bind_inv b5a
  obtain ⟨_, _, _, _, hm3a, hm3b, hm3c, _, e3a, e3b, e3c, fcRoles⟩ := evalExprN_call3_inv evRoles
  obtain ⟨_, hh3a'⟩ := evalExprN_literal_inv e3a; subst hm3a
  obtain ⟨_, hh3b⟩ := evalExprN_literal_inv e3b; subst hm3b
  obtain ⟨_, hh3c⟩ := evalExprN_var_inv e3c; subst hm3c
  obtain ⟨ext45, rolesXs, hRolesLt, hRolesRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcRoles
  -- Channel 1: trees
  obtain ⟨vN4, h6a, evN4, b6a⟩ := evalExprN_let_bind_inv b5
  have hh6a : h6a = h5 := evalExprN_hint_lit_heap evN4; subst h6a
  obtain ⟨vTrees, h6, evTrees, b6⟩ := evalExprN_let_bind_inv b6a
  obtain ⟨_, _, _, _, hm4a, hm4b, hm4c, _, e4a, e4b, e4c, fcTrees⟩ := evalExprN_call3_inv evTrees
  obtain ⟨_, hh4aa⟩ := evalExprN_literal_inv e4a; subst hm4a
  obtain ⟨_, hh4bb⟩ := evalExprN_literal_inv e4b; subst hm4b
  obtain ⟨_, hh4cc⟩ := evalExprN_var_inv e4c; subst hm4c
  obtain ⟨ext56, treesXs, hTreesLt, hTreesRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcTrees
  -- Channel 3: hints
  obtain ⟨vN5, h7a, evN5, b7a⟩ := evalExprN_let_bind_inv b6
  have hh7a : h7a = h6 := evalExprN_hint_lit_heap evN5; subst h7a
  obtain ⟨vHints, h7, evHints, b7⟩ := evalExprN_let_bind_inv b7a
  obtain ⟨_, _, _, _, hm5a, hm5b, hm5c, _, e5a, e5b, e5c, fcHints⟩ := evalExprN_call3_inv evHints
  obtain ⟨_, hh5aa⟩ := evalExprN_literal_inv e5a; subst hm5a
  obtain ⟨_, hh5bb⟩ := evalExprN_literal_inv e5b; subst hm5b
  obtain ⟨_, hh5cc⟩ := evalExprN_var_inv e5c; subst hm5c
  obtain ⟨ext67, hintsXs, hHintsLt, hHintsTag, hHintsRel⟩ :=
    read_keyed_tags_sound_N_core hix hrw.checkU32 hrw.readDigest hrw.readKeyedTags _ fcHints
  -- Channel 7: advice
  obtain ⟨vN6, h8a, evN6, b8a⟩ := evalExprN_let_bind_inv b7
  have hh8a : h8a = h7 := evalExprN_hint_lit_heap evN6; subst h8a
  obtain ⟨vAdvice, h8, evAdvice, b8⟩ := evalExprN_let_bind_inv b8a
  obtain ⟨_, _, _, _, hm6a, hm6b, hm6c, _, e6a, e6b, e6c, fcAdvice⟩ := evalExprN_call3_inv evAdvice
  obtain ⟨_, hh6aa⟩ := evalExprN_literal_inv e6a; subst hm6a
  obtain ⟨_, hh6bb⟩ := evalExprN_literal_inv e6b; subst hm6b
  obtain ⟨_, hh6cc⟩ := evalExprN_var_inv e6c; subst hm6c
  obtain ⟨ext78, adviceXs, hAdviceLt, hAdviceRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcAdvice
  -- Assemble `VerifyParams`
  let p : VerifyParams :=
    { claim := claimBs, consts := constsXs, blobs := blobsXs, roles := rolesXs,
      trees := treesXs, hints := hintsXs, advice := adviceXs }
  have ext28 : Heap.Extends h2 h8 := ext23.trans (ext34.trans (ext45.trans (ext56.trans (ext67.trans ext78))))
  have ext38 : Heap.Extends h3 h8 := ext34.trans (ext45.trans (ext56.trans (ext67.trans ext78)))
  have ext48 : Heap.Extends h4 h8 := ext45.trans (ext56.trans (ext67.trans ext78))
  have ext58 : Heap.Extends h5 h8 := ext56.trans (ext67.trans ext78)
  have ext68 : Heap.Extends h6 h8 := ext67.trans ext78
  have hP : Heap.Extends h8 h' ∧ ParamsStreamRel desc h' p r := by
    have b8' : EvalExprN world d []
        ([("fAdvice", vAdvice), ("nAdvice", vN6), ("fHints", vHints), ("nHints", vN5),
          ("fTrees", vTrees), ("nTrees", vN4), ("fRoles", vRoles), ("nRoles", vN3),
          ("fBlobs", vBlobs), ("nBlobs", vN2), ("fConsts", vConsts), ("nConsts", vN1),
          ("fClaim", vClaim), ("claimLen", vCLen)])
        (qualifyExprF F (wrapStore desc.params.isPtr
          (.construct (dataName desc.params.dataId) (some []) desc.params.mkCtor
            [wrapStore desc.params.claimNeedsPtr (vE "fClaim"),
             wrapStore desc.params.constsNeedsPtr (vE "fConsts"),
             wrapStore desc.params.blobsNeedsPtr (vE "fBlobs"),
             wrapStore desc.params.rolesNeedsPtr (vE "fRoles"),
             wrapStore desc.params.treesNeedsPtr (vE "fTrees"),
             wrapStore desc.params.hintsNeedsPtr (vE "fHints"),
             wrapStore desc.params.adviceNeedsPtr (vE "fAdvice")]))) h8 r h' :=
      b8
    refine evalExprN_wrapStore_inv
      (fun ext' ⟨w0, w1, w2, w3, w4, w5, w6, hw, r0, r1, r2, r3, r4, r5, r6⟩ =>
        ⟨w0, w1, w2, w3, w4, w5, w6, hw,
          BoxedValRel.mono ext' r0 (fun e h' => ByteStreamRel.mono e h'),
          BoxedValRel.mono ext' r1 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r3 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r4 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r5 (fun e h' => KeyedTagsListRel.mono e h'),
          BoxedValRel.mono ext' r6 (fun e h' => KeyedBytesListStreamRel.mono e h')⟩)
      (fun v hm evC => ?_) b8'
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      qualifyName_dataName] at evC
    obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
    cases hargs with | cons e0 t0 =>
    cases t0 with | cons e1 t1 =>
    cases t1 with | cons e2 t2 =>
    cases t2 with | cons e3 t3 =>
    cases t3 with | cons e4 t4 =>
    cases t4 with | cons e5 t5 =>
    cases t5 with | cons e6 t6 =>
    cases t6
    rename_i w0 ha0 w1 ha1 w2 ha2 w3 ha3 w4 ha4 w5 ha5 w6
    have r0 := evalExprN_wrapStore_var_inv e0
      (ByteStreamRel.mono ext28 hClaimRel) (fun e h' => ByteStreamRel.mono e h') (by simp)
    have r1 := evalExprN_wrapStore_var_inv e1
      (hConstsRel.mono (ext38.trans r0.1)) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r2 := evalExprN_wrapStore_var_inv e2
      (hBlobsRel.mono (ext48.trans (r0.1.trans r1.1))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r3 := evalExprN_wrapStore_var_inv e3
      (hRolesRel.mono (ext58.trans (r0.1.trans (r1.1.trans r2.1)))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r4 := evalExprN_wrapStore_var_inv e4
      (hTreesRel.mono (ext68.trans (r0.1.trans (r1.1.trans (r2.1.trans r3.1))))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r5 := evalExprN_wrapStore_var_inv e5
      (hHintsRel.mono (ext78.trans (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans r4.1)))))) (fun e h' => KeyedTagsListRel.mono e h') (by simp)
    have r6 := evalExprN_wrapStore_var_inv e6
      (hAdviceRel.mono (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans (r4.1.trans r5.1)))))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have ex56 := r6.1
    have ex46 := r5.1.trans ex56
    have ex36 := r4.1.trans ex46
    have ex26 := r3.1.trans ex36
    have ex16 := r2.1.trans ex26
    have ex06 := r1.1.trans ex16
    exact ⟨r0.1.trans ex06, w0, w1, w2, w3, w4, w5, w6, rfl,
      BoxedValRel.mono ex06 r0.2 (fun e h' => ByteStreamRel.mono e h'),
      BoxedValRel.mono ex16 r1.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex26 r2.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex36 r3.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex46 r4.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex56 r5.2 (fun e h' => KeyedTagsListRel.mono e h'),
      r6.2⟩
  exact ⟨ext02.trans (ext28.trans hP.1), p,
    ⟨hConstsLt, hBlobsLt, hRolesLt, hTreesLt, hHintsLt, hAdviceLt⟩, hHintsTag, hP.2⟩

/-- **Zero-copy `Bytes::Stream` entry inversion (`paramsEntry_stream_eval_root_N`)**:
extracts `p : VerifyParams` (`ParamsStreamRel`), `< 2^32` digest `d`, and a strictly smaller
call-depth derivation `EvalFnN world dRoot (qualified (funName root)) ... (.field 1) h'`. -/
theorem paramsEntry_stream_eval_root_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsStreamReadersWorld world desc)
    {root : FunId} {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryStreamBody desc (funName root))))
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : Addr64) (vp : SourceValue F) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      ds = digestToFields d ∧
      claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsStreamRel desc h1 p vp ∧
      EvalFnN world dRoot (qualified (funName root))
        (vp :: (digestToFields (F := F) d).map .field) h1 (.field 1) h' := by
  have hPlain : isPlainExpr (qualifyExprF F (paramsEntryStreamBody desc (funName root))) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_paramsEntryStreamBody desc (funName root)
  obtain ⟨hLen, body⟩ := evalFnN_plain_inv hentry hPlain ev
  simp only [paramsEntryParamNames, List.length_map, List.length_cons, List.length_nil] at hLen
  rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp only [paramsEntryStreamBody, paramsEntryParamNames, letE, seqE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_readParamsStream,
      qualifyName_checkU32, qualifyName_funName, Nat.cast_one] at body
    obtain ⟨vp, h1, evP, b0⟩ := evalExprN_let_bind_inv body
    obtain ⟨_, _, fcP⟩ := evalExprN_call0_inv evP
    obtain ⟨_, p, hKeys, hHints, hPRel⟩ := read_params_stream_sound_N hix hrw fcP
    obtain ⟨vu0, _, ev0, b1⟩ := evalExprN_let_bind_inv b0
    obtain ⟨_, vArg0, _, _, e0, fc0⟩ := evalExprN_call1_inv ev0
    obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst vArg0
    obtain ⟨rfl, n0, hn0, hx0, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc0
    injection hx0 with hx0; subst hx0
    obtain ⟨vu1, _, ev1, b2⟩ := evalExprN_let_bind_inv b1
    obtain ⟨_, vArg1, _, _, e1, fc1⟩ := evalExprN_call1_inv ev1
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst vArg1
    obtain ⟨rfl, n1, hn1, hx1, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc1
    injection hx1 with hx1; subst hx1
    obtain ⟨vu2, _, ev2, b3⟩ := evalExprN_let_bind_inv b2
    obtain ⟨_, vArg2, _, _, e2, fc2⟩ := evalExprN_call1_inv ev2
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2; simp at hl2; subst vArg2
    obtain ⟨rfl, n2, hn2, hx2, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc2
    injection hx2 with hx2; subst hx2
    obtain ⟨vu3, _, ev3, b4⟩ := evalExprN_let_bind_inv b3
    obtain ⟨_, vArg3, _, _, e3, fc3⟩ := evalExprN_call1_inv ev3
    obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3; simp at hl3; subst vArg3
    obtain ⟨rfl, n3, hn3, hx3, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc3
    injection hx3 with hx3; subst hx3
    obtain ⟨vu4, _, ev4, b5⟩ := evalExprN_let_bind_inv b4
    obtain ⟨_, vArg4, _, _, e4, fc4⟩ := evalExprN_call1_inv ev4
    obtain ⟨hl4, rfl⟩ := evalExprN_var_inv e4; simp at hl4; subst vArg4
    obtain ⟨rfl, n4, hn4, hx4, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc4
    injection hx4 with hx4; subst hx4
    obtain ⟨vu5, _, ev5, b6⟩ := evalExprN_let_bind_inv b5
    obtain ⟨_, vArg5, _, _, e5, fc5⟩ := evalExprN_call1_inv ev5
    obtain ⟨hl5, rfl⟩ := evalExprN_var_inv e5; simp at hl5; subst vArg5
    obtain ⟨rfl, n5, hn5, hx5, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc5
    injection hx5 with hx5; subst hx5
    obtain ⟨vu6, _, ev6, b7⟩ := evalExprN_let_bind_inv b6
    obtain ⟨_, vArg6, _, _, e6, fc6⟩ := evalExprN_call1_inv ev6
    obtain ⟨hl6, rfl⟩ := evalExprN_var_inv e6; simp at hl6; subst vArg6
    obtain ⟨rfl, n6, hn6, hx6, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc6
    injection hx6 with hx6; subst hx6
    obtain ⟨vu7, _, ev7, b8⟩ := evalExprN_let_bind_inv b7
    obtain ⟨_, vArg7, _, _, e7, fc7⟩ := evalExprN_call1_inv ev7
    obtain ⟨hl7, rfl⟩ := evalExprN_var_inv e7; simp at hl7; subst vArg7
    obtain ⟨rfl, n7, hn7, hx7, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc7
    injection hx7 with hx7; subst hx7
    obtain ⟨vu8, _, ev8, b9⟩ := evalExprN_let_bind_inv b8
    obtain ⟨_, vArg8, _, _, e8, fc8⟩ := evalExprN_call1_inv ev8
    obtain ⟨hl8, rfl⟩ := evalExprN_var_inv e8; simp at hl8; subst vArg8
    obtain ⟨rfl, n8, hn8, hx8, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc8
    injection hx8 with hx8; subst hx8
    obtain ⟨vu9, _, ev9, b10⟩ := evalExprN_let_bind_inv b9
    obtain ⟨_, vArg9, _, _, e9, fc9⟩ := evalExprN_call1_inv ev9
    obtain ⟨hl9, rfl⟩ := evalExprN_var_inv e9; simp at hl9; subst vArg9
    obtain ⟨rfl, n9, hn9, hx9, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc9
    injection hx9 with hx9; subst hx9
    obtain ⟨vu10, _, ev10, b11⟩ := evalExprN_let_bind_inv b10
    obtain ⟨_, vArg10, _, _, e10, fc10⟩ := evalExprN_call1_inv ev10
    obtain ⟨hl10, rfl⟩ := evalExprN_var_inv e10; simp at hl10; subst vArg10
    obtain ⟨rfl, n10, hn10, hx10, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc10
    injection hx10 with hx10; subst hx10
    obtain ⟨vu11, _, ev11, b12⟩ := evalExprN_let_bind_inv b11
    obtain ⟨_, vArg11, _, _, e11, fc11⟩ := evalExprN_call1_inv ev11
    obtain ⟨hl11, rfl⟩ := evalExprN_var_inv e11; simp at hl11; subst vArg11
    obtain ⟨rfl, n11, hn11, hx11, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc11
    injection hx11 with hx11; subst hx11
    obtain ⟨vu12, _, ev12, b13⟩ := evalExprN_let_bind_inv b12
    obtain ⟨_, vArg12, _, _, e12, fc12⟩ := evalExprN_call1_inv ev12
    obtain ⟨hl12, rfl⟩ := evalExprN_var_inv e12; simp at hl12; subst vArg12
    obtain ⟨rfl, n12, hn12, hx12, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc12
    injection hx12 with hx12; subst hx12
    obtain ⟨vu13, _, ev13, b14⟩ := evalExprN_let_bind_inv b13
    obtain ⟨_, vArg13, _, _, e13, fc13⟩ := evalExprN_call1_inv ev13
    obtain ⟨hl13, rfl⟩ := evalExprN_var_inv e13; simp at hl13; subst vArg13
    obtain ⟨rfl, n13, hn13, hx13, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc13
    injection hx13 with hx13; subst hx13
    obtain ⟨vu14, _, ev14, b15⟩ := evalExprN_let_bind_inv b14
    obtain ⟨_, vArg14, _, _, e14, fc14⟩ := evalExprN_call1_inv ev14
    obtain ⟨hl14, rfl⟩ := evalExprN_var_inv e14; simp at hl14; subst vArg14
    obtain ⟨rfl, n14, hn14, hx14, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc14
    injection hx14 with hx14; subst hx14
    obtain ⟨vu15, _, ev15, b16⟩ := evalExprN_let_bind_inv b15
    obtain ⟨_, vArg15, _, _, e15, fc15⟩ := evalExprN_call1_inv ev15
    obtain ⟨hl15, rfl⟩ := evalExprN_var_inv e15; simp at hl15; subst vArg15
    obtain ⟨rfl, n15, hn15, hx15, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc15
    injection hx15 with hx15; subst hx15
    obtain ⟨vr, h2, evRoot, b17⟩ := evalExprN_let_bind_inv b16
    obtain ⟨dRoot, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
      erP, er0, er1, er2, er3, er4, er5, er6, er7, er8, er9, er10, er11, er12, er13, er14, er15, fcRoot⟩ := evalExprN_call17_inv evRoot
    obtain ⟨kP, rfl⟩ := evalExprN_var_inv erP; simp at kP; subst kP
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv er0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv er1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv er2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv er3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv er4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv er5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv er6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv er7; simp at k7; subst k7
    obtain ⟨k8, rfl⟩ := evalExprN_var_inv er8; simp at k8; subst k8
    obtain ⟨k9, rfl⟩ := evalExprN_var_inv er9; simp at k9; subst k9
    obtain ⟨k10, rfl⟩ := evalExprN_var_inv er10; simp at k10; subst k10
    obtain ⟨k11, rfl⟩ := evalExprN_var_inv er11; simp at k11; subst k11
    obtain ⟨k12, rfl⟩ := evalExprN_var_inv er12; simp at k12; subst k12
    obtain ⟨k13, rfl⟩ := evalExprN_var_inv er13; simp at k13; subst k13
    obtain ⟨k14, rfl⟩ := evalExprN_var_inv er14; simp at k14; subst k14
    obtain ⟨k15, rfl⟩ := evalExprN_var_inv er15; simp at k15; subst k15
    obtain ⟨_, h3, evAssert, evUnit⟩ := evalExprN_let_wildcard_inv b17
    obtain ⟨_, _, eR, eLit1, _⟩ := evalExprN_assertEq_inv evAssert
    obtain ⟨hlR, rfl⟩ := evalExprN_var_inv eR; simp at hlR; subst hlR
    obtain ⟨hVrEq, rfl⟩ := evalExprN_literal_inv eLit1
    subst hVrEq
    obtain ⟨_, rfl⟩ := evalExprN_tuple0_inv evUnit
    let dig : Addr64 := ⟨⟨n0, n1, n2, n3, n4, n5, n6, n7⟩,
      ⟨n8, n9, n10, n11, n12, n13, n14, n15⟩⟩
    exact ⟨p, dig, vp, _, dRoot, hlt, rfl, ⟨⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩,
      ⟨hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15⟩⟩,
      hKeys, hHints, hPRel, fcRoot⟩
  · simp at hLen

end ReaderSoundness

/-! ## Section 8: Sanity `#guard`s & Exact Axiom Fences -/

#guard isPlainExpr checkU32Body == true
#guard isPlainExpr (paramsAliasBodyF Nat "Prog::main0") == true
#guard (paramsReaderFns default).length == 6
#guard (paramsStreamReaderFns default).length == 5
#guard digestToNats { w0 := 0, w1 := 1, w2 := 2, w3 := 3, w4 := 4, w5 := 5, w6 := 6, w7 := 7 } ==
  [0, 1, 2, 3, 4, 5, 6, 7]
#guard paramsEntryParamNames.length == 16

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_keyed_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_keyed_bytes_sound

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_keyed_tags_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_keyed_tags_sound

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_params_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_params_sound

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramsEntry_backward_bounded

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward_bounded_noPtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_bounded_noPtrEq

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramsEntry_backward

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_firChain_bounded

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsAliasEntry_backward_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsAliasEntry_backward_firChain_bounded

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_params_stream_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_params_stream_sound_N

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_stream_eval_root_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_stream_eval_root_N

/-! ## Section 9: Generic `ShapeCert`-Driven Structured Parameter Decoder (`S4-07`)

Generalizes the hardcoded 7-type `VerifyParams` decoder above to ANY `ShapeCert`-shaped
structured input signature covering:
* `.irr` (0 reads → `.erased` / `Value.tuple []`);
* `.nat` and `.natLt b` (reads a `< 2^56` / `< b` `Field` or `.w32`/`.w64` word with checked bounds);
* `.word .w8`, `.word .w16`, `.word .w32`, `.word .w64` (reads canonical checked bytes/limbs);
* `.enum ind` (reads constructor tag `< ks.length` and dispatches to the `tag`-th nullary ctor);
* `.data d` (reads constructor tag `< D.ctors.length`, recursively reads all fields via
  `genReaderName d`, and constructs the unboxed or heap-allocated `D<d>` Aiur value per
  `dataIsPtr` / `dataFieldNeedsPtr`).

Provides:
1. `GenShapeVal` & pure stream encoder `encodeGenVal` / `encodeGenVals` / `encodeGenShapeVal`;
2. Generated plain Formal Aiur ASTs `genReaderName`, `genReadExpr`, `genReaderFns`,
   `genParamsEntry`, and `installGenParamsEntry`;
3. `GenReadersWorld` + decidable `checkGenReadersWorld` / `genReadersWorld_of_check`;
4. Backward soundness: `genReadExpr_backward_sound`, `genParamsEntry_backward_sound_N`,
   `genParamsEntry_backward_sound_noPtrEq`, and `genParamsEntry_backward_sound`;
5. Forward completeness: `genReadExpr_forward`, `genDataReader_forward`, and
   `genParamsEntry_forward` constructively evaluating on the exact stream emitted by
   `encodeGenVal` / `encodeGenVals`;
6. Concrete compile-time non-vacuity examples (instantiating both backward and forward
   theorems on `Option Nat`, `Bool`, `Pair`, recursive `List Nat`, and fixed-width words). -/

/-! ### Section 9.1: `GenShapeVal`, Shape Validators & Pure Witness-Stream Encoder -/

/-- Inductive generic structured value shaped by a `ShapeCert`: covers erased values (`.irr`),
naturals (`.nat`), bounded naturals (`.natLt b`), fixed-width words (`.w8`/`.w16`/`.w32`/`.w64`),
nullary enumerations (`.enum ind`), and arbitrary (possibly recursive) algebraic data types
(`.data d`). -/
inductive GenShapeVal where
  | irr
  | nat (n : Nat)
  | natLt (b n : Nat)
  | word (w : IxCC.Src.Width) (n : Nat)
  | enum (ind : IxCC.Src.CId) (tag : Nat)
  | data (d : Nat) (tag : Nat) (fields : List GenShapeVal)
  deriving Repr, Inhabited

/-- The `IxCC.Shape.Shape` corresponding to a `GenShapeVal`. -/
def GenShapeVal.shape : GenShapeVal → Shape
  | .irr => .irr
  | .nat _ => .nat
  | .natLt b _ => .natLt b
  | .word w _ => .word w
  | .enum ind _ => .enum ind
  | .data d _ _ => .data d

/-- Little-endian 4-byte expansion of a 32-bit natural. -/
def genU32Bytes (n : Nat) : List Nat :=
  [n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256]

/-- Little-endian 8-byte expansion of a 64-bit natural. -/
def genU64Bytes (n : Nat) : List Nat :=
  [n % 256,
   (n / 256) % 256,
   (n / 65536) % 256,
   (n / 16777216) % 256,
   (n / 4294967296) % 256,
   (n / 1099511627776) % 256,
   (n / 281474976710656) % 256,
   (n / 72057594037927936) % 256]

/-- Find the 0-based index of constructor key `k` in `ks`. -/
def findKeyIdxAux (k : CtorKey) : Nat → List CtorKey → Option Nat
  | _, [] => none
  | i, k' :: rest => if k' == k then some i else findKeyIdxAux k (i + 1) rest

/-- Find the 0-based index of constructor key `k` in `ks`. -/
def findKeyIdx? (k : CtorKey) (ks : List CtorKey) : Option Nat :=
  findKeyIdxAux k 0 ks

/-- Find the 0-based tag and field shapes `(tag, fl)` of constructor key `k` in `D.ctors`. -/
def findDataCtorAux (k : CtorKey) :
    Nat → List (CtorKey × List Shape) → Option (Nat × List Shape)
  | _, [] => none
  | i, (k', fl) :: rest =>
    if k' == k then some (i, fl) else findDataCtorAux k (i + 1) rest

/-- Find the 0-based tag and field shapes `(tag, fl)` of constructor key `k` in `D.ctors`. -/
def findDataCtor? (k : CtorKey) (ctors : List (CtorKey × List Shape)) :
    Option (Nat × List Shape) :=
  findDataCtorAux k 0 ctors

/-- Decidable check that a single `Shape` lies in the generic structured-input fragment
supported by `genReadExpr` (`.irr`, `.nat`, `.natLt b`, `.word _`, valid `.enum`, valid `.data`). -/
def genShapeOk (P : Program) (cert : ShapeCert) (sh : Shape) : Bool :=
  match sh with
  | .irr => true
  | .nat => true
  | .natLt _ => true
  | .word _ => true
  | .enum ind =>
    TypedRep.validEnum P cert ind &&
    match cert.enum? ind with
    | some ks => Lower.allDistinct ks && decide (ks.length < natLimit)
    | none => false
  | .data d =>
    TypedRep.validData P cert d &&
    match cert.data? d with
    | some D => Lower.allDistinct (D.ctors.map Prod.fst) && decide (D.ctors.length < natLimit)
    | none => false
  | _ => false

/-- Decidable check that every valid data declaration in `cert.datas` has distinct constructor
keys, `< natLimit` constructors, and all field shapes in `genShapeOk`, and `P.ctors` has
distinct constructor keys. -/
def genCertOk (P : Program) (cert : ShapeCert) : Bool :=
  Lower.allDistinct (P.ctors.map (·.key)) &&
  cert.datas.zipIdx.all fun (D, d) =>
    if TypedRep.validData P cert d then
      Lower.allDistinct (D.ctors.map Prod.fst) &&
      decide (D.ctors.length < natLimit) &&
      D.ctors.all fun (_, fl) => fl.all (genShapeOk P cert)
    else true

/-- Whether any valid data field, export parameter, or function parameter in `(P, cert)`
lowers to `.w32`. -/
def certUsesW32 (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  ((P.exports ++ List.range P.size).any fun fid =>
    (cert.fn fid).params.any fun sh => repOf P cert feat sh == .w32) ||
  (cert.datas.zipIdx.any fun (D, d) =>
    TypedRep.validData P cert d &&
    D.ctors.any fun (_, fl) => fl.any fun sh => repOf P cert feat sh == .w32)

/-- Whether any valid data field, export parameter, or function parameter in `(P, cert)`
lowers to `.w64`. -/
def certUsesW64 (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  ((P.exports ++ List.range P.size).any fun fid =>
    (cert.fn fid).params.any fun sh => repOf P cert feat sh == .w64) ||
  (cert.datas.zipIdx.any fun (D, d) =>
    TypedRep.validData P cert d &&
    D.ctors.any fun (_, fl) => fl.any fun sh => repOf P cert feat sh == .w64)

mutual

/-- Convert a `GenShapeVal` into the corresponding `Fir.Val` under `(P, cert)`. -/
def GenShapeVal.toFir? (P : Program) (cert : ShapeCert) : GenShapeVal → Option Fir.Val
  | .irr => some .erased
  | .nat n => some (.lit (.nat n))
  | .natLt _ n => some (.lit (.nat n))
  | .word _ n => some (.lit (.nat n))
  | .enum ind tag => do
    let ks ← cert.enum? ind
    let k ← ks[tag]?
    let (idx, _) ← Lower.ctorEntry? P k
    some (.ctor (ctorInfoAt P idx) [])
  | .data d tag fs => do
    let D ← cert.data? d
    let (k, _) ← D.ctors[tag]?
    let (idx, _) ← Lower.ctorEntry? P k
    let vs ← GenShapeVal.toFirList? P cert fs
    some (.ctor (ctorInfoAt P idx) vs)

/-- Convert a list of `GenShapeVal`s into `List Fir.Val`. -/
def GenShapeVal.toFirList? (P : Program) (cert : ShapeCert) :
    List GenShapeVal → Option (List Fir.Val)
  | [] => some []
  | g :: gs => do
    let v ← g.toFir? P cert
    let vs ← GenShapeVal.toFirList? P cert gs
    some (v :: vs)

end

mutual

/-- Pure witness-stream encoder directly over `GenShapeVal`. -/
def encodeGenShapeVal (P : Program) (cert : ShapeCert) : GenShapeVal → List Nat
  | .irr => []
  | .nat n => [n]
  | .natLt b n =>
    match repOf P cert (scanFeatures P) (.natLt b) with
    | .w32 => genU32Bytes n
    | .w64 => genU64Bytes n
    | _ => [n]
  | .word .w8 n => [n]
  | .word .w16 n => [n]
  | .word .w32 n => genU32Bytes n
  | .word .w64 n => genU64Bytes n
  | .enum _ tag => [tag]
  | .data _ tag fs => tag :: encodeGenShapeValList P cert fs

/-- Pure witness-stream encoder over a list of `GenShapeVal`s. -/
def encodeGenShapeValList (P : Program) (cert : ShapeCert) : List GenShapeVal → List Nat
  | [] => []
  | g :: gs => encodeGenShapeVal P cert g ++ encodeGenShapeValList P cert gs

end

mutual

/-- **Pure witness-stream encoder (`encodeGenVal`)**: serializes any `Fir.Shape.ValOk`
structured `Fir.Val` at shape `sh` into the exact `List Nat` stream consumed by
`genReadExpr` / `genReaderFns` / `genParamsEntry`. -/
def encodeGenVal (P : Program) (cert : ShapeCert) (sh : Shape) : Fir.Val → List Nat
  | .erased => []
  | .lit (.nat n) =>
    match repOf P cert (scanFeatures P) sh with
    | .w32 => genU32Bytes n
    | .w64 => genU64Bytes n
    | .irr => []
    | _ => [n]
  | .lit (.str _) => []
  | .ctor c fs =>
    match sh with
    | .enum ind =>
      match cert.enum? ind with
      | some ks =>
        match findKeyIdx? c.key ks with
        | some tag => [tag]
        | none => []
      | none => []
    | .data d =>
      match cert.data? d with
      | some D =>
        match findDataCtor? c.key D.ctors with
        | some (tag, fl) => tag :: encodeGenValFields P cert fl fs
        | none => []
      | none => []
    | _ => []

/-- Serialize a list of constructor fields or entry arguments according to their shapes. -/
def encodeGenValFields (P : Program) (cert : ShapeCert) :
    List Shape → List Fir.Val → List Nat
  | [], [] => []
  | sh :: shs, v :: vs => encodeGenVal P cert sh v ++ encodeGenValFields P cert shs vs
  | _, _ => []

end

/-- Serialize a full parameter list `args` for `genParamsEntry` according to `shapes`. -/
abbrev encodeGenVals (P : Program) (cert : ShapeCert) (shapes : List Shape)
    (args : List Fir.Val) : List Nat :=
  encodeGenValFields P cert shapes args

mutual

/-- Representation-fit predicate for a `Fir.Val` at shape `sh`: ensures every `.nat` scalar
(and non-word `.natLt` scalar) fits below `natLimit = 2^56`, while allowing full 64-bit values
at `.word .w64` and `.natLt (2^64)` when lowered to `.w64`. -/
inductive GenValFit (P : Program) (cert : ShapeCert) : Shape → Fir.Val → Prop where
  | irr : GenValFit P cert .irr .erased
  | nat {n : Nat} (hlt : n < natLimit) : GenValFit P cert .nat (.lit (.nat n))
  | natLt {b n : Nat}
      (hfit : match repOf P cert (scanFeatures P) (.natLt b) with
        | .w32 => n < 2 ^ 32
        | .w64 => n < 2 ^ 64
        | _ => n < min b natLimit) :
      GenValFit P cert (.natLt b) (.lit (.nat n))
  | word {w : IxCC.Src.Width} {n : Nat} (hlt : n < w.size) :
      GenValFit P cert (.word w) (.lit (.nat n))
  | enum {ind : IxCC.Src.CId} {c : CtorInfo} :
      GenValFit P cert (.enum ind) (.ctor c [])
  | data {d : Nat} {D : DataDecl CtorKey} {c : CtorInfo} {fl : List Shape} {fs : List Fir.Val}
      (hdata : cert.data? d = some D) (hmem : (c.key, fl) ∈ D.ctors)
      (hfs : GenValsFit P cert fl fs) :
      GenValFit P cert (.data d) (.ctor c fs)

/-- Elementwise representation-fit predicate over a list of shapes and values. -/
inductive GenValsFit (P : Program) (cert : ShapeCert) : List Shape → List Fir.Val → Prop where
  | nil : GenValsFit P cert [] []
  | cons {sh : Shape} {v : Fir.Val} {shs : List Shape} {vs : List Fir.Val} :
      GenValFit P cert sh v → GenValsFit P cert shs vs →
      GenValsFit P cert (sh :: shs) (v :: vs)

end

/-! ### Section 9.2: Generic Formal Aiur Reader ASTs (`genReaderName`, `genReadExpr`, `genReaderFns`, `genParamsEntry`) -/

/-- Unqualified helper name for the raw witness-stream slot reader `_ixvm_gen_read_raw(pos)`. -/
def genReadRawName : String := "_ixvm_gen_read_raw"

/-- Unqualified helper name for the self-contained `< 2^56` scalar range check. -/
def genCheckU56Name : String := "_ixvm_gen_check_u56"

/-- Unqualified helper name for the checked `UInt8` stream reader. -/
def genReadU8Name : String := "_ixvm_gen_read_u8"

/-- Unqualified helper name for the checked `UInt16` stream reader. -/
def genReadU16Name : String := "_ixvm_gen_read_u16"

/-- Unqualified helper name for the checked `< 2^56` `Nat` stream reader. -/
def genReadU56Name : String := "_ixvm_gen_read_u56"

/-- Unqualified helper name for the checked `< bound` `natLt` stream reader. -/
def genReadNatLtName : String := "_ixvm_gen_read_nat_lt"

/-- Unqualified helper name for the checked 4-byte `UInt32::U32` stream reader. -/
def genReadU32Name : String := "_ixvm_gen_read_u32"

/-- Unqualified helper name for the checked 8-byte `UInt64::U64` stream reader. -/
def genReadU64Name : String := "_ixvm_gen_read_u64"

/-- Unqualified helper name for the recursive `DataDecl d` reader (`_ixvm_gen_read_D<d>`). -/
def genReaderName (d : Nat) : String :=
  "_ixvm_gen_read_" ++ dataName d

/-- Unqualified entry-wrapper name for export index `rootIdx`. -/
def genParamsEntryName (rootIdx : Nat) : String :=
  "_ixvm_gen_entry_" ++ String.ofList (natDigits rootIdx)

/-- Cursor variable name `_gp<i>` used inside `genReadFieldsSeq`. -/
def genPosVar (i : Nat) : String :=
  "_gp" ++ String.ofList (natDigits i)

/-- Field value variable name `_gf<i>` used inside `genReadFieldsSeq`. -/
def genFieldVar (i : Nat) : String :=
  "_gf" ++ String.ofList (natDigits i)

/-- Body of `Prog::_ixvm_gen_read_raw(pos : Field) -> Field`:
queries untrusted witness stream slot `pos` on channel `"ixvm.gen.stream"`. -/
def genReadRawBody : Lower.Expr :=
  .hint .field (vE "pos") "ixvm.gen.stream"

/-- `Prog::_ixvm_gen_read_raw` function definition. -/
def genReadRawFn : Lower.Fn :=
  { name := genReadRawName
    params := [("pos", .field)]
    result := .field
    isInline := false
    body := genReadRawBody }

/-- Body of `Prog::_ixvm_gen_check_u56(x : Field) -> Field`:
unpacks 8 LE bytes via `"bytes_le"`, validates bytes 0..6 via `UInt8::from_fields` /
`UInt8::from_field`, asserts byte 7 is zero, and asserts Horner recomposition equals `x`. -/
def genCheckU56Body : Lower.Expr :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
    (.hint (.array .field 8) (vE "x") "bytes_le") <|
  seqE (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  seqE (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  seqE (callE "UInt8::from_fields" [vE "b4", vE "b5"]) <|
  seqE (callE "UInt8::from_field" [vE "b6"]) <|
  seqE (.builtin (.assertEq (assertion "ixvm.gen u56 top byte")) [vE "b7", litE 0]) <|
  letE "rec"
    (addE (vE "b0") (.binary .mul (litE 256)
      (addE (vE "b1") (.binary .mul (litE 256)
        (addE (vE "b2") (.binary .mul (litE 256)
          (addE (vE "b3") (.binary .mul (litE 256)
            (addE (vE "b4") (.binary .mul (litE 256)
              (addE (vE "b5") (.binary .mul (litE 256) (vE "b6"))))))))))))) <|
  seqE (.builtin (.assertEq (assertion "ixvm.gen u56 recomposition")) [vE "rec", vE "x"]) <|
  vE "x"

/-- `Prog::_ixvm_gen_check_u56` function definition. -/
def genCheckU56Fn : Lower.Fn :=
  { name := genCheckU56Name
    params := [("x", .field)]
    result := .field
    isInline := false
    body := genCheckU56Body }

/-- Body of `Prog::_ixvm_gen_read_u8(pos : Field) -> Field`:
reads slot `pos` and validates `< 256` via `UInt8::from_field`. -/
def genReadU8Body : Lower.Expr :=
  letE "x" (callE genReadRawName [vE "pos"]) <|
  seqE (callE "UInt8::from_field" [vE "x"]) <|
  vE "x"

/-- `Prog::_ixvm_gen_read_u8` function definition. -/
def genReadU8Fn : Lower.Fn :=
  { name := genReadU8Name
    params := [("pos", .field)]
    result := .field
    isInline := false
    body := genReadU8Body }

/-- Body of `Prog::_ixvm_gen_read_u16(pos : Field) -> Field`:
reads slot `pos`, unpacks 2 LE bytes via `"bytes_le"`, validates them with
`UInt8::from_fields`, and asserts `b0 + 256 * b1 = x` (`x < 65536`). -/
def genReadU16Body : Lower.Expr :=
  letE "x" (callE genReadRawName [vE "pos"]) <|
  .letValue (.array [.bind "b0", .bind "b1", .wildcard, .wildcard,
                     .wildcard, .wildcard, .wildcard, .wildcard])
    (.hint (.array .field 8) (vE "x") "bytes_le") <|
  seqE (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  letE "rec" (addE (vE "b0") (.binary .mul (litE 256) (vE "b1"))) <|
  seqE (.builtin (.assertEq (assertion "ixvm.gen u16 recomposition")) [vE "rec", vE "x"]) <|
  vE "x"

/-- `Prog::_ixvm_gen_read_u16` function definition. -/
def genReadU16Fn : Lower.Fn :=
  { name := genReadU16Name
    params := [("pos", .field)]
    result := .field
    isInline := false
    body := genReadU16Body }

/-- Body of `Prog::_ixvm_gen_read_u56(pos : Field) -> Field`:
reads slot `pos` and validates `< 2^56` via `_ixvm_gen_check_u56`. -/
def genReadU56Body : Lower.Expr :=
  letE "x" (callE genReadRawName [vE "pos"]) <|
  callE genCheckU56Name [vE "x"]

/-- `Prog::_ixvm_gen_read_u56` function definition. -/
def genReadU56Fn : Lower.Fn :=
  { name := genReadU56Name
    params := [("pos", .field)]
    result := .field
    isInline := false
    body := genReadU56Body }

/-- Body of `Prog::_ixvm_gen_read_nat_lt(pos, bound : Field) -> Field`:
reads `x < 2^56` at `pos` and validates `d := (bound - x) - 1 < 2^56`, certifying `x < bound`
for every `bound ≤ 2^56` under `FieldCompatible64 F` (including `bound = 0` → unsatisfiable). -/
def genReadNatLtBody : Lower.Expr :=
  letE "x" (callE genReadU56Name [vE "pos"]) <|
  letE "d" (subE (subE (vE "bound") (vE "x")) (litE 1)) <|
  seqE (callE genCheckU56Name [vE "d"]) <|
  vE "x"

/-- `Prog::_ixvm_gen_read_nat_lt` function definition. -/
def genReadNatLtFn : Lower.Fn :=
  { name := genReadNatLtName
    params := [("pos", .field), ("bound", .field)]
    result := .field
    isInline := false
    body := genReadNatLtBody }

/-- Body of `Prog::_ixvm_gen_read_u32(pos : Field) -> UInt32::U32`:
reads 4 LE bytes from slots `pos..pos+3` and validates them via `UInt32::from_fields`. -/
def genReadU32Body : Lower.Expr :=
  letE "b0" (callE genReadRawName [vE "pos"]) <|
  letE "b1" (callE genReadRawName [addE (vE "pos") (litE 1)]) <|
  letE "b2" (callE genReadRawName [addE (vE "pos") (litE 2)]) <|
  letE "b3" (callE genReadRawName [addE (vE "pos") (litE 3)]) <|
  callE "UInt32::from_fields" [.array [vE "b0", vE "b1", vE "b2", vE "b3"]]

/-- `Prog::_ixvm_gen_read_u32` function definition. -/
def genReadU32Fn : Lower.Fn :=
  { name := genReadU32Name
    params := [("pos", .field)]
    result := TypedRep.u32Ty
    isInline := false
    body := genReadU32Body }

/-- Body of `Prog::_ixvm_gen_read_u64(pos : Field) -> UInt64::U64`:
reads 8 LE bytes from slots `pos..pos+7` and validates them via `UInt64::from_fields`. -/
def genReadU64Body : Lower.Expr :=
  letE "b0" (callE genReadRawName [vE "pos"]) <|
  letE "b1" (callE genReadRawName [addE (vE "pos") (litE 1)]) <|
  letE "b2" (callE genReadRawName [addE (vE "pos") (litE 2)]) <|
  letE "b3" (callE genReadRawName [addE (vE "pos") (litE 3)]) <|
  letE "b4" (callE genReadRawName [addE (vE "pos") (litE 4)]) <|
  letE "b5" (callE genReadRawName [addE (vE "pos") (litE 5)]) <|
  letE "b6" (callE genReadRawName [addE (vE "pos") (litE 6)]) <|
  letE "b7" (callE genReadRawName [addE (vE "pos") (litE 7)]) <|
  callE "UInt64::from_fields"
    [.array [vE "b0", vE "b1", vE "b2", vE "b3", vE "b4", vE "b5", vE "b6", vE "b7"]]

/-- `Prog::_ixvm_gen_read_u64` function definition. -/
def genReadU64Fn : Lower.Fn :=
  { name := genReadU64Name
    params := [("pos", .field)]
    result := TypedRep.u64Ty
    isInline := false
    body := genReadU64Body }

/-- **Generic `ShapeCert`-driven value reader expression (`genReadExpr`)**:
reads a single value of shape `sh` starting at stream cursor `posVar`, returning the pair
`(val, nextPos)` where `val` has Aiur type `(repOf P cert (scanFeatures P) sh).aiurTyOf`
and `nextPos = posVar + consumed`. Introduces no local variable bindings that can shadow
`posVar`. -/
def genReadExpr (P : Program) (cert : ShapeCert) (sh : Shape) (posVar : String) : Lower.Expr :=
  let feat := scanFeatures P
  match sh with
  | .irr => .tuple [.tuple [], vE posVar]
  | .nat => .tuple [callE genReadU56Name [vE posVar], addE (vE posVar) (litE 1)]
  | .natLt b =>
    match repOf P cert feat (.natLt b) with
    | .w32 => .tuple [callE genReadU32Name [vE posVar], addE (vE posVar) (litE 4)]
    | .w64 => .tuple [callE genReadU64Name [vE posVar], addE (vE posVar) (litE 8)]
    | _ =>
      if b < natLimit then
        .tuple [callE genReadNatLtName [vE posVar, litE b], addE (vE posVar) (litE 1)]
      else
        .tuple [callE genReadU56Name [vE posVar], addE (vE posVar) (litE 1)]
  | .word .w8 => .tuple [callE genReadU8Name [vE posVar], addE (vE posVar) (litE 1)]
  | .word .w16 => .tuple [callE genReadU16Name [vE posVar], addE (vE posVar) (litE 1)]
  | .word .w32 => .tuple [callE genReadU32Name [vE posVar], addE (vE posVar) (litE 4)]
  | .word .w64 => .tuple [callE genReadU64Name [vE posVar], addE (vE posVar) (litE 8)]
  | .enum ind =>
    let arms := ((cert.enum? ind).getD []).zipIdx.filterMap fun (k, tag) =>
      (Lower.ctorEntry? P k).map fun (idx, entry) =>
        (.literal tag,
         .tuple [.construct (TypedRep.enumName ind) (some []) (ctorNameOf idx entry.key) [],
                 addE (vE posVar) (litE 1)])
    matchE (callE genReadRawName [vE posVar]) arms
  | .data d => callE (genReaderName d) [vE posVar]
  | _ => .tuple [.tuple [], vE posVar]

/-- Sequentially read a list of shaped fields `fl` starting at slot index `k` (with current
stream cursor in `genPosVar k`), binding decoded values to `genFieldVar k ..` and final cursor
to `genPosVar (k + fl.length)`, then evaluating `cont`. -/
def genReadFieldsSeq (P : Program) (cert : ShapeCert) :
    Nat → List Shape → Lower.Expr → Lower.Expr
  | _, [], cont => cont
  | k, sh :: rest, cont =>
    .letValue (.tuple [.bind (genFieldVar k), .bind (genPosVar (k + 1))])
      (genReadExpr P cert sh (genPosVar k))
      (genReadFieldsSeq P cert (k + 1) rest cont)

/-- Body of `Prog::_ixvm_gen_read_D<d>(pos : Field) -> (<ty of .data d>, Field)`:
reads constructor tag at `pos`, dispatches across `D.ctors`, recursively reads each field,
boxes fields per `dataFieldNeedsPtr` and the result per `dataIsPtr`, and returns `(val, nextPos)`. -/
def genDataReaderBody (P : Program) (cert : ShapeCert) (d : Nat)
    (D : DataDecl CtorKey) : Lower.Expr :=
  let feat := scanFeatures P
  let arms := D.ctors.zipIdx.filterMap fun ((k, fl), tag) =>
    (Lower.ctorEntry? P k).map fun (idx, entry) =>
      let fieldArgs := fl.zipIdx.map fun (sh, j) =>
        wrapStore (dataFieldNeedsPtr P cert feat d (repOf P cert feat sh)) (vE (genFieldVar j))
      let constructed := wrapStore (dataIsPtr P cert feat d)
        (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldArgs)
      (.literal tag,
       genReadFieldsSeq P cert 0 fl (.tuple [constructed, vE (genPosVar fl.length)]))
  letE (genPosVar 0) (addE (vE "pos") (litE 1)) <|
  matchE (callE genReadRawName [vE "pos"]) arms

/-- `Prog::_ixvm_gen_read_D<d>` function definition for a single `DataDecl`. -/
def genDataReaderFn (P : Program) (cert : ShapeCert) (d : Nat)
    (D : DataDecl CtorKey) : Lower.Fn :=
  let feat := scanFeatures P
  { name := genReaderName d
    params := [("pos", .field)]
    result := .tuple [(Rep.data d).aiurTyOf P cert feat, .field]
    isInline := false
    body := genDataReaderBody P cert d D }

/-- Scalar and word stream-reader helpers emitted for `(P, cert)`. -/
def genScalarReaderFns (P : Program) (cert : ShapeCert) : List Lower.Fn :=
  [genReadRawFn, genCheckU56Fn, genReadU8Fn, genReadU16Fn, genReadU56Fn, genReadNatLtFn] ++
  (if certUsesW32 P cert then [genReadU32Fn] else []) ++
  (if certUsesW64 P cert then [genReadU64Fn] else [])

/-- Recursive `DataDecl` reader functions emitted for every valid data entry in `cert.datas`. -/
def genDataReaderFns (P : Program) (cert : ShapeCert) : List Lower.Fn :=
  cert.datas.zipIdx.filterMap fun (D, d) =>
    if TypedRep.validData P cert d then some (genDataReaderFn P cert d D) else none

/-- **All generated generic structured-input reader functions (`genReaderFns`)**:
scalar/word stream readers plus one recursive reader `_ixvm_gen_read_D<d>` per valid `DataDecl`. -/
def genReaderFns (P : Program) (cert : ShapeCert) : List (Aiur.Generic.Function Nat) :=
  genScalarReaderFns P cert ++ genDataReaderFns P cert

/-- Body of `genParamsEntry` for exported function `root`: initializes cursor `_gp0 := 0`,
reads every parameter of `(cert.fn root).params` via `genReadFieldsSeq`, calls `Prog::f<root>`,
and returns its result. -/
def genParamsEntryBody (P : Program) (cert : ShapeCert) (root : FunId) : Lower.Expr :=
  let pShapes := (cert.fn root).params
  let argVars := (List.range pShapes.length).map fun i => vE (genFieldVar i)
  letE (genPosVar 0) (litE 0) <|
  genReadFieldsSeq P cert 0 pShapes (callE (funName root) argVars)

/-- **Generic `ShapeCert`-driven structured parameter entry wrapper for an arbitrary function ID
`root`** (works even when `P.exports = []`, e.g., when `TypedLower.lowerProgram` lowers a program
whose structured root is entered exclusively via this generated decoder wrapper). -/
def genParamsEntryFor (P : Program) (cert : ShapeCert) (root : FunId) :
    Aiur.Generic.Function Nat :=
  let feat := scanFeatures P
  { name := genParamsEntryName root
    params := []
    result := (repOf P cert feat (cert.fn root).ret).aiurTyOf P cert feat
    isInline := false
    body := genParamsEntryBody P cert root }

/-- **Generic `ShapeCert`-driven structured parameter entry wrapper (`genParamsEntry`)**:
reads every parameter of `P.exports[rootIdx]` from `WitnessIO` using `genReaderFns`, calls
`Prog::f<root>`, and returns the result directly (for any return shape!). -/
def genParamsEntry (P : Program) (cert : ShapeCert) (rootIdx : Nat) :
    Aiur.Generic.Function Nat :=
  let feat := scanFeatures P
  match P.exports[rootIdx]? with
  | some root =>
    { name := genParamsEntryName rootIdx
      params := []
      result := (repOf P cert feat (cert.fn root).ret).aiurTyOf P cert feat
      isInline := false
      body := genParamsEntryBody P cert root }
  | none =>
    { name := genParamsEntryName rootIdx
      params := []
      result := .tuple []
      isInline := false
      body := .tuple [] }

/-- All generic reader functions plus `genParamsEntry P cert rootIdx`. -/
def genParamsEntryWithReaders (P : Program) (cert : ShapeCert) (rootIdx : Nat) :
    List Lower.Fn :=
  genReaderFns P cert ++ [genParamsEntry P cert rootIdx]

/-- Install `genParamsEntry P cert rootIdx` and all its `genReaderFns` helpers into a
`TypedLower.LoweredProgram`, preserving all other functions, enums, and `tier`. -/
def installGenParamsEntry (lp : TypedLower.LoweredProgram) (P : Program) (cert : ShapeCert)
    (rootIdx : Nat) : TypedLower.LoweredProgram :=
  let added := genParamsEntryWithReaders P cert rootIdx
  let addedNames := added.map (·.name)
  let kept := lp.program.functions.filter fun f => !addedNames.contains f.name
  { lp with program := { lp.program with functions := kept ++ added } }

/-! ### Section 9.3: Plainness, Name Qualification, Variable Disjointness & World Specs -/

theorem isPlainExpr_genReadRawBody : isPlainExpr genReadRawBody = true := rfl
theorem isPlainExpr_genCheckU56Body : isPlainExpr genCheckU56Body = true := rfl
theorem isPlainExpr_genReadU8Body : isPlainExpr genReadU8Body = true := rfl
theorem isPlainExpr_genReadU16Body : isPlainExpr genReadU16Body = true := rfl
theorem isPlainExpr_genReadU56Body : isPlainExpr genReadU56Body = true := rfl
theorem isPlainExpr_genReadNatLtBody : isPlainExpr genReadNatLtBody = true := rfl
theorem isPlainExpr_genReadU32Body : isPlainExpr genReadU32Body = true := rfl
theorem isPlainExpr_genReadU64Body : isPlainExpr genReadU64Body = true := rfl

theorem isPlainExpr_genReadExpr (P : Program) (cert : ShapeCert) (sh : Shape)
    (posVar : String) : isPlainExpr (genReadExpr P cert sh posVar) = true := by
  cases sh with
  | irr | nat | any | «fn» _ _ | inter _ _ | arr _ _ | data _ => rfl
  | natLt b =>
    unfold genReadExpr
    dsimp only
    cases repOf P cert (scanFeatures P) (.natLt b) with
    | w32 | w64 => rfl
    | _ =>
      by_cases hlt : b < natLimit <;> simp [hlt] <;> rfl
  | word w =>
    cases w <;> rfl
  | «enum» ind =>
    simp only [genReadExpr, matchE, callE, vE, isPlainExpr, isPlainList, Bool.and_true,
      Bool.true_and, Lower.isPlainArms_iff]
    intro a ha
    rw [List.mem_filterMap] at ha
    obtain ⟨⟨k, tag⟩, _, hmap⟩ := ha
    cases hce : Lower.ctorEntry? P k with
    | none => rw [hce] at hmap; cases hmap
    | some p =>
      rw [hce] at hmap
      simp only [Option.map_some, Option.some.injEq] at hmap
      subst hmap
      rfl

theorem isPlainExpr_genReadFieldsSeq (P : Program) (cert : ShapeCert) :
    ∀ (k : Nat) (fl : List Shape) (cont : Lower.Expr),
      isPlainExpr cont = true →
      isPlainExpr (genReadFieldsSeq P cert k fl cont) = true
  | _, [], cont, hc => hc
  | k, sh :: rest, cont, hc => by
    simp only [genReadFieldsSeq, isPlainExpr, Bool.and_eq_true]
    exact ⟨isPlainExpr_genReadExpr P cert sh (genPosVar k),
      isPlainExpr_genReadFieldsSeq P cert (k + 1) rest cont hc⟩

theorem isPlainExpr_genDataReaderBody (P : Program) (cert : ShapeCert) (d : Nat)
    (D : DataDecl CtorKey) :
    isPlainExpr (genDataReaderBody P cert d D) = true := by
  simp only [genDataReaderBody, letE, addE, vE, litE, matchE, callE, isPlainExpr,
    isPlainList, Bool.and_true, Bool.true_and, Lower.isPlainArms_iff]
  intro a ha
  rw [List.mem_filterMap] at ha
  obtain ⟨⟨⟨k, fl⟩, tag⟩, _, hmap⟩ := ha
  cases hce : Lower.ctorEntry? P k with
  | none => rw [hce] at hmap; cases hmap
  | some p =>
    rw [hce] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    refine isPlainExpr_genReadFieldsSeq P cert 0 fl _ ?_
    simp only [isPlainExpr, isPlainList, Bool.and_true, isPlainExpr_wrapStore,
      Lower.isPlainList_iff]
    intro e he
    rw [List.mem_map] at he
    obtain ⟨⟨sh, j⟩, _, rfl⟩ := he
    rw [isPlainExpr_wrapStore]
    rfl

theorem isPlainExpr_genParamsEntryBody (P : Program) (cert : ShapeCert) (root : FunId) :
    isPlainExpr (genParamsEntryBody P cert root) = true := by
  simp only [genParamsEntryBody, letE, litE, isPlainExpr, Bool.true_and]
  refine isPlainExpr_genReadFieldsSeq P cert 0 _ _ ?_
  simp only [callE, isPlainExpr, Lower.isPlainList_iff]
  intro e he
  rw [List.mem_map] at he
  obtain ⟨_, _, rfl⟩ := he
  rfl

private theorem enumName_no_colon (ind : IxCC.Src.CId) :
    ∀ c ∈ (TypedRep.enumName ind).toList, c ≠ ':' := by
  intro c hc
  simp only [TypedRep.enumName, String.toList_ofList, List.mem_cons] at hc
  rcases hc with rfl | htl
  · decide
  · exact natDigits_no_colon_pe ind c htl

theorem hasDoubleColon_enumName (ind : IxCC.Src.CId) :
    hasDoubleColon (TypedRep.enumName ind).toList = false :=
  hasDoubleColon_false_of_no_colon (enumName_no_colon ind)

theorem qualifyName_enumName (ind : IxCC.Src.CId) :
    qualifyName (TypedRep.enumName ind) = TypedRep.enumQName ind := by
  simp only [qualifyName, hasDoubleColon_enumName, Bool.false_eq_true, ↓reduceIte,
    TypedRep.enumQName]

private theorem qualifyName_genReadRaw :
    qualifyName genReadRawName = qualified genReadRawName := by decide
private theorem qualifyName_genCheckU56 :
    qualifyName genCheckU56Name = qualified genCheckU56Name := by decide
private theorem qualifyName_genReadU8 :
    qualifyName genReadU8Name = qualified genReadU8Name := by decide
private theorem qualifyName_genReadU16 :
    qualifyName genReadU16Name = qualified genReadU16Name := by decide
private theorem qualifyName_genReadU56 :
    qualifyName genReadU56Name = qualified genReadU56Name := by decide
private theorem qualifyName_genReadNatLt :
    qualifyName genReadNatLtName = qualified genReadNatLtName := by decide
private theorem qualifyName_genReadU32 :
    qualifyName genReadU32Name = qualified genReadU32Name := by decide
private theorem qualifyName_genReadU64 :
    qualifyName genReadU64Name = qualified genReadU64Name := by decide

private theorem qualifyName_genReaderName (d : Nat) :
    qualifyName (genReaderName d) = qualified (genReaderName d) :=
  qualifyName_append_dataName "_ixvm_gen_read_" (by simp) d

private theorem genPosVar_ne_genFieldVar (i j : Nat) : genPosVar i ≠ genFieldVar j := by
  intro h
  have hL := congrArg String.toList h
  simp only [genPosVar, genFieldVar, String.toList_append, String.toList_ofList] at hL
  cases hL

private theorem genFieldVar_inj {i j : Nat} (h : genFieldVar i = genFieldVar j) : i = j := by
  have hL := congrArg String.toList h
  simp only [genFieldVar, String.toList_append, String.toList_ofList] at hL
  have hD : natDigits i = natDigits j := List.append_cancel_left hL
  have hLoc : Lower.localName i = Lower.localName j := by
    unfold Lower.localName
    rw [hD]
  exact Lower.localName_inj hLoc

private theorem genPosVar_inj {i j : Nat} (h : genPosVar i = genPosVar j) : i = j := by
  have hL := congrArg String.toList h
  simp only [genPosVar, String.toList_append, String.toList_ofList] at hL
  have hD : natDigits i = natDigits j := List.append_cancel_left hL
  have hLoc : Lower.localName i = Lower.localName j := by
    unfold Lower.localName
    rw [hD]
  exact Lower.localName_inj hLoc

private theorem genPosVar_ne_pos (i : Nat) : genPosVar i ≠ "pos" := by
  intro h
  have hL := congrArg String.toList h
  simp only [genPosVar, String.toList_append, String.toList_ofList] at hL
  cases hL

section GenWorldSpecs

variable {F : Type} [Field F] [DecidableEq F]

/-- World hypothesis binding all generated generic parameter-reader helpers in `world`,
together with `WitnessByteContracts` (available from `IxVMIOWorld.bytes`) and guarded
`UInt32::from_fields` / `UInt64::from_fields` contracts when `certUsesW32` / `certUsesW64`. -/
structure GenReadersWorld (world : World F) (P : Program) (cert : ShapeCert) : Prop where
  bytes : WitnessIO.WitnessByteContracts world
  readRaw :
    WorldHasFn world (qualified genReadRawName) ["pos"] (qualifyExprF F genReadRawBody)
  checkU56 :
    WorldHasFn world (qualified genCheckU56Name) ["x"] (qualifyExprF F genCheckU56Body)
  readU8 :
    WorldHasFn world (qualified genReadU8Name) ["pos"] (qualifyExprF F genReadU8Body)
  readU16 :
    WorldHasFn world (qualified genReadU16Name) ["pos"] (qualifyExprF F genReadU16Body)
  readU56 :
    WorldHasFn world (qualified genReadU56Name) ["pos"] (qualifyExprF F genReadU56Body)
  readNatLt :
    WorldHasFn world (qualified genReadNatLtName) ["pos", "bound"]
      (qualifyExprF F genReadNatLtBody)
  readU32 : certUsesW32 P cert = true →
    WorldHasFn world (qualified genReadU32Name) ["pos"] (qualifyExprF F genReadU32Body) ∧
    (∀ v0 v1 v2 v3 h r h',
      EvalFn world "UInt32::from_fields" [.tuple [v0, v1, v2, v3]] h r h' →
      ∃ b0 b1 b2 b3 : Nat,
        b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
        v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
        v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
        TypedGadgets.isU32Val (U32.pack b0 b1 b2 b3) r ∧ h' = h)
  readU64 : certUsesW64 P cert = true →
    WorldHasFn world (qualified genReadU64Name) ["pos"] (qualifyExprF F genReadU64Body) ∧
    (∀ v0 v1 v2 v3 v4 v5 v6 v7 h r h',
      EvalFn world "UInt64::from_fields"
        [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
        b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
        b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
        v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
        v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
        v4 = .field (b4 : F) ∧ v5 = .field (b5 : F) ∧
        v6 = .field (b6 : F) ∧ v7 = .field (b7 : F) ∧
        Gadgets.isU64Val (U64.pack b0 b1 b2 b3 b4 b5 b6 b7) r ∧ h' = h)
  dataReader : ∀ d D, cert.data? d = some D → TypedRep.validData P cert d = true →
    WorldHasFn world (qualified (genReaderName d)) ["pos"]
      (qualifyExprF F (genDataReaderBody P cert d D))

/-- Executable check that all generated generic reader helpers for `(P, cert)` are bound in `s`
with their exact elaborated bodies. -/
def checkGenReadersWorld (s : Generic.Source F) (P : Program) (cert : ShapeCert) : Bool :=
  (genReaderFns P cert).all fun f =>
    checkFnBodyPE s (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body)

/-- Executable check that `genParamsEntry P cert rootIdx` is bound in `s`. -/
def checkGenParamsEntry (s : Generic.Source F) (P : Program) (cert : ShapeCert)
    (rootIdx : Nat) : Bool :=
  let f := genParamsEntry P cert rootIdx
  checkFnBodyPE s (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body)

/-- **Soundness of `checkGenReadersWorld`**: discharges `GenReadersWorld s.world P cert`. -/
theorem genReadersWorld_of_check {s : Generic.Source F} {P : Program} {cert : ShapeCert}
    (hbytes : WitnessIO.WitnessByteContracts s.world)
    (hu32 : certUsesW32 P cert = true →
      ∀ v0 v1 v2 v3 h r h',
        EvalFn s.world "UInt32::from_fields" [.tuple [v0, v1, v2, v3]] h r h' →
        ∃ b0 b1 b2 b3 : Nat,
          b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
          v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
          v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
          TypedGadgets.isU32Val (U32.pack b0 b1 b2 b3) r ∧ h' = h)
    (hu64 : certUsesW64 P cert = true →
      ∀ v0 v1 v2 v3 v4 v5 v6 v7 h r h',
        EvalFn s.world "UInt64::from_fields"
          [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
          b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
          b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
          v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
          v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
          v4 = .field (b4 : F) ∧ v5 = .field (b5 : F) ∧
          v6 = .field (b6 : F) ∧ v7 = .field (b7 : F) ∧
          Gadgets.isU64Val (U64.pack b0 b1 b2 b3 b4 b5 b6 b7) r ∧ h' = h)
    (hchk : checkGenReadersWorld s P cert = true) :
    GenReadersWorld s.world P cert := by
  have hall := List.all_eq_true.mp hchk
  have hfn : ∀ f ∈ genReaderFns P cert,
      WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) :=
    fun f hf => worldHasFn_of_check s (qualified_head_ne_dollar _) (hall f hf)
  refine
    { bytes := hbytes
      readRaw := hfn genReadRawFn (by simp [genReaderFns, genScalarReaderFns])
      checkU56 := hfn genCheckU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readU8 := hfn genReadU8Fn (by simp [genReaderFns, genScalarReaderFns])
      readU16 := hfn genReadU16Fn (by simp [genReaderFns, genScalarReaderFns])
      readU56 := hfn genReadU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readNatLt := hfn genReadNatLtFn (by simp [genReaderFns, genScalarReaderFns])
      readU32 := fun hw =>
        ⟨hfn genReadU32Fn (by simp [genReaderFns, genScalarReaderFns, hw]), hu32 hw⟩
      readU64 := fun hw =>
        ⟨hfn genReadU64Fn (by simp [genReaderFns, genScalarReaderFns, hw]), hu64 hw⟩
      dataReader := fun d D hdata hvd => ?_ }
  have hmem : genDataReaderFn P cert d D ∈ genDataReaderFns P cert := by
    unfold genDataReaderFns
    rw [List.mem_filterMap]
    have hlt : d < cert.datas.length := by
      cases hget : cert.datas[d]? with
      | none => simp [ShapeCert.data?, hget] at hdata
      | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
    refine ⟨(D, d), ?_, by simp [hvd]⟩
    have hzip : (D, d) = (cert.datas[d], d) := by
      have hget : cert.datas[d]? = some D := hdata
      have heq := (List.getElem?_eq_some_iff.mp hget).2
      rw [heq]
    rw [hzip]
    have hgetZ : (cert.datas.zipIdx)[d]? = some (cert.datas[d], d) := by
      simp [hlt]
    exact List.mem_of_getElem? hgetZ
  exact hfn (genDataReaderFn P cert d D) (List.mem_append_right _ hmem)

/-- **Soundness of `checkGenParamsEntry`**: discharges `WorldHasFn` for `genParamsEntry`. -/
theorem genParamsEntry_of_check {s : Generic.Source F} {P : Program} {cert : ShapeCert}
    {rootIdx : Nat} (h : checkGenParamsEntry s P cert rootIdx = true) :
    WorldHasFn s.world (qualified (genParamsEntryName rootIdx)) []
      (qualifyExprF F (genParamsEntry P cert rootIdx).body) := by
  unfold checkGenParamsEntry at h
  dsimp only at h
  have hnm : (genParamsEntry P cert rootIdx).name = genParamsEntryName rootIdx := by
    unfold genParamsEntry; cases P.exports[rootIdx]? <;> rfl
  have hps : ((genParamsEntry P cert rootIdx).params.map Prod.fst) = [] := by
    unfold genParamsEntry; cases P.exports[rootIdx]? <;> rfl
  rw [hnm, hps] at h
  exact worldHasFn_of_check s (qualified_head_ne_dollar _) h

/-- Constructive converse of `WorldHasFn` specialized to raw `Field` arguments (satisfied by
every generated generic reader function and entry wrapper on any prepared `Generic.Source`). -/
def GenWorldProvidesFieldFn (world : World F) (name : String) (paramNames : List String)
    (body : Aiur.Generic.Expr F) : Prop :=
  ∀ (xs : List F), xs.length = paramNames.length →
    world.prepare name (xs.map .field) = .ok ([], paramNames.zip (xs.map .field), body)

/-- Stream-faithful forward contract for `Prog::_ixvm_gen_read_raw` on a concrete witness stream
`stream : List Nat`: reading slot `idx` when `stream[idx]? = some n` returns `.field (n : F)`
without modifying the heap. -/
def GenStreamFwd (world : World F) (stream : List Nat) : Prop :=
  ∀ (idx n : Nat) (h : Heap F), stream[idx]? = some n →
    EvalFn world (qualified genReadRawName) [.field (idx : F)] h (.field (n : F)) h

/-- Discharge `GenStreamFwd` for ANY stream `stream : List Nat` directly from
`GenWorldProvidesFieldFn` on `genReadRawName` and `world.typed .field`. -/
theorem genStreamFwd_of_provides {world : World F}
    (hRaw : GenWorldProvidesFieldFn world (qualified genReadRawName) ["pos"]
      (qualifyExprF F genReadRawBody))
    (hTyped : ∀ x : F, world.typed .field (.field x) = true)
    (stream : List Nat) :
    GenStreamFwd world stream := by
  intro idx n h _
  have hprep := hRaw [(idx : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genReadRawBody, vE, qualifyExprF, qualifyExpr, qualifyTy, Aiur.Generic.Expr.map]
  have evPos : SourceSemantics.EvalExpr world [] [("pos", .field (idx : F))]
      (.var "pos") h (.field (idx : F)) h := SourceSemantics.EvalExpr.var rfl
  have hT : world.typed (Aiur.Generic.Ty.subst [] .field).toCore (.field (n : F)) = true := by
    simpa [Ty.subst, Aiur.Generic.Ty.toCore] using hTyped (n : F)
  simpa [Constant.toValue, Value.mapAddress] using
    SourceSemantics.EvalExpr.hint (t := .field) (channel := "ixvm.gen.stream")
      (value := (.field (n : F) : Constant F)) evPos hT

/-- Forward operational contracts for all generated generic parameter-reader helpers in `world`. -/
structure GenReadersFwdWorld (world : World F) (P : Program) (cert : ShapeCert) : Prop where
  typedBytes8 : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : F),
    world.typed (Aiur.Generic.Ty.array .field 8).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7]) = true
  u8_from_field_fwd : ∀ (b : Nat) (h : Heap F), b < 256 →
    EvalFn world "UInt8::from_field" [.field (b : F)] h (.field (b : F)) h
  u8_from_fields_fwd : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
    EvalFn world "UInt8::from_fields" [.field (a : F), .field (b : F)] h
      (.tuple [.field (a : F), .field (b : F)]) h
  checkU56 :
    GenWorldProvidesFieldFn world (qualified genCheckU56Name) ["x"]
      (qualifyExprF F genCheckU56Body)
  readU8 :
    GenWorldProvidesFieldFn world (qualified genReadU8Name) ["pos"]
      (qualifyExprF F genReadU8Body)
  readU16 :
    GenWorldProvidesFieldFn world (qualified genReadU16Name) ["pos"]
      (qualifyExprF F genReadU16Body)
  readU56 :
    GenWorldProvidesFieldFn world (qualified genReadU56Name) ["pos"]
      (qualifyExprF F genReadU56Body)
  readNatLt :
    GenWorldProvidesFieldFn world (qualified genReadNatLtName) ["pos", "bound"]
      (qualifyExprF F genReadNatLtBody)
  readU32 : certUsesW32 P cert = true →
    GenWorldProvidesFieldFn world (qualified genReadU32Name) ["pos"]
      (qualifyExprF F genReadU32Body) ∧
    (∀ (n : Nat) (w : SourceValue F) (h : Heap F), TypedGadgets.isU32Val n w →
      EvalFn world "UInt32::from_fields" [w] h w h)
  readU64 : certUsesW64 P cert = true →
    GenWorldProvidesFieldFn world (qualified genReadU64Name) ["pos"]
      (qualifyExprF F genReadU64Body) ∧
    (∀ (n : Nat) (w : SourceValue F) (h : Heap F), Gadgets.isU64Val n w →
      EvalFn world "UInt64::from_fields" [w] h w h)
  dataReader : ∀ d D, cert.data? d = some D → TypedRep.validData P cert d = true →
    GenWorldProvidesFieldFn world (qualified (genReaderName d)) ["pos"]
      (qualifyExprF F (genDataReaderBody P cert d D))

end GenWorldSpecs

/-! ### Section 9.4: Generic Backward Soundness (`genReadExpr_backward_sound`, `genParamsEntry_backward_sound`) -/

section GenBackwardSound

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExprN_let_array8_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .bind x4, .bind x5, .bind x6, .bind x7]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExprN world d types
        ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) ::
         (x4, v4) :: (x5, v5) :: (x6, v6) :: (x7, v7) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_array8_wild6_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.bind x0, .bind x1, .wildcard, .wildcard,
                          .wildcard, .wildcard, .wildcard, .wildcard]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExprN world d types ((x0, v0) :: (x1, v1) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple [e1, e2]) h r h') :
    ∃ v1 v2 hm,
      EvalExprN world d types locals e1 h v1 hm ∧
      EvalExprN world d types locals e2 hm v2 h' ∧
      r = .tuple [v1, v2] := by
  cases ev with
  | tuple hargs =>
    cases hargs with | cons ev1 t1 =>
    cases t1 with | cons ev2 t2 =>
    cases t2
    exact ⟨_, _, _, ev1, ev2, rfl⟩

private theorem evalExprN_array4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons ev0 t0 =>
    cases t0 with | cons ev1 t1 =>
    cases t1 with | cons ev2 t2 =>
    cases t2 with | cons ev3 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, _, _, ev0, ev1, ev2, ev3, rfl⟩

private theorem evalExprN_array8_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.array [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h4 ∧
      EvalExprN world d types locals e4 h4 v4 h5 ∧
      EvalExprN world d types locals e5 h5 v5 h6 ∧
      EvalExprN world d types locals e6 h6 v6 h7 ∧
      EvalExprN world d types locals e7 h7 v7 h' ∧
      r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons ev0 t0 =>
    cases t0 with | cons ev1 t1 =>
    cases t1 with | cons ev2 t2 =>
    cases t2 with | cons ev3 t3 =>
    cases t3 with | cons ev4 t4 =>
    cases t4 with | cons ev5 t5 =>
    cases t5 with | cons ev6 t6 =>
    cases t6 with | cons ev7 t7 =>
    cases t7
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, rfl⟩

omit [Field F] in
private theorem selectArm_literal_arms_inv {world : World F} {types : Types} {h : Heap F}
    {v : SourceValue F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {bindings : Environment F Nat} {body : Aiur.Generic.Expr F},
      (∀ p b, (p, b) ∈ arms → ∃ c : F, p = .literal c) →
      SourceSemantics.selectArm world types h v arms = .ok (some (bindings, body)) →
      bindings = [] ∧ ∃ c : F, (.literal c, body) ∈ arms ∧ v = .field c
  | [], _, _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (pat, armBody) :: rest, bindings, body, hall, hsel => by
    obtain ⟨c, rfl⟩ := hall pat armBody List.mem_cons_self
    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
      pure, Except.pure] at hsel
    cases v with
    | field y =>
      by_cases hcy : c = y
      · subst hcy
        simp only [Aiur.Pattern.bindings, ↓reduceIte, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨rfl, c, List.mem_cons_self, rfl⟩
      · simp only [Aiur.Pattern.bindings, hcy, ↓reduceIte] at hsel
        obtain ⟨rfl, c', hmem, hvEq⟩ :=
          selectArm_literal_arms_inv (fun p b hm => hall p b (List.mem_cons_of_mem _ hm)) hsel
        exact ⟨rfl, c', List.mem_cons_of_mem _ hmem, hvEq⟩
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp only [Aiur.Pattern.bindings] at hsel
      obtain ⟨rfl, c', hmem, hvEq⟩ :=
        selectArm_literal_arms_inv (fun p b hm => hall p b (List.mem_cons_of_mem _ hm)) hsel
      exact ⟨rfl, c', List.mem_cons_of_mem _ hmem, hvEq⟩

private theorem evalExprN_match_literal_arms_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {scr : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (hall : ∀ p b, (p, b) ∈ arms → ∃ c : F, p = .literal c)
    (ev : EvalExprN world d types locals (.matchValue scr arms) h r h') :
    ∃ (hm : Heap F) (c : F) (body : Aiur.Generic.Expr F),
      EvalExprN world d types locals scr h (.field c) hm ∧
      (.literal c, body) ∈ arms ∧
      EvalExprN world d types locals body hm r h' := by
  cases ev with
  | matchValue evScr hsel evBody =>
    obtain ⟨rfl, c, hmem, rfl⟩ := selectArm_literal_arms_inv hall hsel
    exact ⟨_, c, _, evScr, hmem, evBody⟩

/-! #### Scalar & Word Stream Reader Backward Soundness -/

private theorem genReadRaw_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (hrw : GenReadersWorld world P cert)
    {d : Nat} {vpos r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genReadRawName) [vpos] h r h') :
    h' = h := by
  have hPlain : isPlainExpr (qualifyExprF F genReadRawBody) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genReadRawBody
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readRaw hPlain ev
  simp only [genReadRawBody, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at body
  exact evalExprN_hint_var_heap body

private theorem genCheckU56_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (hrw : GenReadersWorld world P cert)
    {d : Nat} {vx r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genCheckU56Name) [vx] h r h') :
    h' = h ∧ ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧ r = .field (n : F) := by
  have hPlain : isPlainExpr (qualifyExprF F genCheckU56Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genCheckU56Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.checkU56 hPlain ev
  simp only [genCheckU56Body, seqE, letE, callE, vE, litE, addE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, Nat.cast_zero] at body
  have hqU8s : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := by decide
  have hqU8 : qualifyName "UInt8::from_field" = "UInt8::from_field" := by decide
  rw [hqU8s, hqU8] at body
  obtain ⟨vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7, h1, evHint, b1⟩ :=
    evalExprN_let_array8_inv body
  have hh1 : h1 = h := evalExprN_hint_var_heap evHint; subst h1
  -- Pair (b0, b1)
  obtain ⟨_, h2, evC01, b2⟩ := evalExprN_let_wildcard_inv b1
  obtain ⟨_, _, _, _, _, _, e0, e1, hc01⟩ := evalExprN_call2_inv evC01
  obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst hl0
  obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst hl1
  obtain ⟨_, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ := hrw.bytes.u8_from_fields _ _ _ _ _ hc01.toEvalFn
  -- Pair (b2, b3)
  obtain ⟨_, h3, evC23, b3⟩ := evalExprN_let_wildcard_inv b2
  obtain ⟨_, _, _, _, _, _, e2, e3, hc23⟩ := evalExprN_call2_inv evC23
  obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2; simp at hl2; subst hl2
  obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3; simp at hl3; subst hl3
  obtain ⟨_, rfl, a2, a3, ha2, ha3, rfl, rfl⟩ := hrw.bytes.u8_from_fields _ _ _ _ _ hc23.toEvalFn
  -- Pair (b4, b5)
  obtain ⟨_, h4, evC45, b4⟩ := evalExprN_let_wildcard_inv b3
  obtain ⟨_, _, _, _, _, _, e4, e5, hc45⟩ := evalExprN_call2_inv evC45
  obtain ⟨hl4, rfl⟩ := evalExprN_var_inv e4; simp at hl4; subst hl4
  obtain ⟨hl5, rfl⟩ := evalExprN_var_inv e5; simp at hl5; subst hl5
  obtain ⟨_, rfl, a4, a5, ha4, ha5, rfl, rfl⟩ := hrw.bytes.u8_from_fields _ _ _ _ _ hc45.toEvalFn
  -- Byte b6
  obtain ⟨_, h5, evC6, b5⟩ := evalExprN_let_wildcard_inv b4
  obtain ⟨_, _, _, _, e6, hc6⟩ := evalExprN_call1_inv evC6
  obtain ⟨hl6, rfl⟩ := evalExprN_var_inv e6; simp at hl6; subst hl6
  obtain ⟨_, rfl, a6, ha6, rfl⟩ := hrw.bytes.u8_from_field _ _ _ _ hc6.toEvalFn
  -- Assert b7 = 0
  obtain ⟨_, h6, evA7, b6⟩ := evalExprN_let_wildcard_inv b5
  obtain ⟨_, _, e7, e0z, _⟩ := evalExprN_assertEq_inv evA7
  obtain ⟨hl7, rfl⟩ := evalExprN_var_inv e7; simp at hl7; subst hl7
  obtain ⟨_, rfl⟩ := evalExprN_literal_inv e0z
  -- Horner recomposition
  obtain ⟨vRec, h7, evRec, b7⟩ := evalExprN_let_bind_inv b6
  obtain ⟨_, _, _, er0, em0, hopA0⟩ := evalExprN_binary_inv evRec
  obtain ⟨hlr0, rfl⟩ := evalExprN_var_inv er0; simp at hlr0; subst hlr0
  obtain ⟨_, _, _, el0, ea1, hopM0⟩ := evalExprN_binary_inv em0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el0
  obtain ⟨_, _, _, er1, em1, hopA1⟩ := evalExprN_binary_inv ea1
  obtain ⟨hlr1, rfl⟩ := evalExprN_var_inv er1; simp at hlr1; subst hlr1
  obtain ⟨_, _, _, el1, ea2, hopM1⟩ := evalExprN_binary_inv em1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el1
  obtain ⟨_, _, _, er2, em2, hopA2⟩ := evalExprN_binary_inv ea2
  obtain ⟨hlr2, rfl⟩ := evalExprN_var_inv er2; simp at hlr2; subst hlr2
  obtain ⟨_, _, _, el2, ea3, hopM2⟩ := evalExprN_binary_inv em2
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el2
  obtain ⟨_, _, _, er3, em3, hopA3⟩ := evalExprN_binary_inv ea3
  obtain ⟨hlr3, rfl⟩ := evalExprN_var_inv er3; simp at hlr3; subst hlr3
  obtain ⟨_, _, _, el3, ea4, hopM3⟩ := evalExprN_binary_inv em3
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el3
  obtain ⟨_, _, _, er4, em4, hopA4⟩ := evalExprN_binary_inv ea4
  obtain ⟨hlr4, rfl⟩ := evalExprN_var_inv er4; simp at hlr4; subst hlr4
  obtain ⟨_, _, _, el4, ea5, hopM4⟩ := evalExprN_binary_inv em4
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el4
  obtain ⟨_, _, _, er5, em5, hopA5⟩ := evalExprN_binary_inv ea5
  obtain ⟨hlr5, rfl⟩ := evalExprN_var_inv er5; simp at hlr5; subst hlr5
  obtain ⟨_, _, _, el5, er6, hopM5⟩ := evalExprN_binary_inv em5
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el5
  obtain ⟨hlr6, rfl⟩ := evalExprN_var_inv er6; simp at hlr6; subst hlr6
  simp only [evalBinOp, Except.ok.injEq] at hopM5; subst hopM5
  simp only [evalBinOp, Except.ok.injEq] at hopA5; subst hopA5
  simp only [evalBinOp, Except.ok.injEq] at hopM4; subst hopM4
  simp only [evalBinOp, Except.ok.injEq] at hopA4; subst hopA4
  simp only [evalBinOp, Except.ok.injEq] at hopM3; subst hopM3
  simp only [evalBinOp, Except.ok.injEq] at hopA3; subst hopA3
  simp only [evalBinOp, Except.ok.injEq] at hopM2; subst hopM2
  simp only [evalBinOp, Except.ok.injEq] at hopA2; subst hopA2
  simp only [evalBinOp, Except.ok.injEq] at hopM1; subst hopM1
  simp only [evalBinOp, Except.ok.injEq] at hopA1; subst hopA1
  simp only [evalBinOp, Except.ok.injEq] at hopM0; subst hopM0
  simp only [evalBinOp, Except.ok.injEq] at hopA0; subst hopA0
  -- Assert rec = x and return x
  obtain ⟨_, h8, evARec, evRet⟩ := evalExprN_let_wildcard_inv b7
  obtain ⟨_, _, eRecV, eXV, _⟩ := evalExprN_assertEq_inv evARec
  obtain ⟨hlRec, rfl⟩ := evalExprN_var_inv eRecV; simp at hlRec; subst hlRec
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv eXV; simp at hlX
  obtain ⟨hlRet, rfl⟩ := evalExprN_var_inv evRet; simp at hlRet
  refine ⟨rfl,
    a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))))),
    by unfold natLimit; omega, ?_, ?_⟩
  · rw [hlX]; congr 1; push_cast; ring
  · rw [← hlRet, hlX]; congr 1; push_cast; ring

private theorem genReadU8_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (hrw : GenReadersWorld world P cert)
    {d : Nat} {vpos r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genReadU8Name) [vpos] h r h') :
    h' = h ∧ ∃ n : Nat, n < 256 ∧ r = .field (n : F) := by
  have hPlain : isPlainExpr (qualifyExprF F genReadU8Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genReadU8Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readU8 hPlain ev
  simp only [genReadU8Body, letE, seqE, callE, vE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_genReadRaw] at body
  have hqU8 : qualifyName "UInt8::from_field" = "UInt8::from_field" := by decide
  rw [hqU8] at body
  obtain ⟨vx, h1, evRaw, b1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, ePos, fcRaw⟩ := evalExprN_call1_inv evRaw
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
  have hh1 := genReadRaw_sound_N hrw fcRaw; subst hh1
  obtain ⟨_, h2, evU8, evRet⟩ := evalExprN_let_wildcard_inv b1
  obtain ⟨_, _, _, _, eX, fcU8⟩ := evalExprN_call1_inv evU8
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv eX; simp at hlX; subst hlX
  obtain ⟨_, rfl, n, hn, rfl⟩ := hrw.bytes.u8_from_field _ _ _ _ fcU8.toEvalFn
  obtain ⟨hlRet, rfl⟩ := evalExprN_var_inv evRet; simp at hlRet; subst hlRet
  exact ⟨rfl, n, hn, rfl⟩

private theorem genReadU16_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (hrw : GenReadersWorld world P cert)
    {d : Nat} {vpos r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genReadU16Name) [vpos] h r h') :
    h' = h ∧ ∃ n : Nat, n < 65536 ∧ r = .field (n : F) := by
  have hPlain : isPlainExpr (qualifyExprF F genReadU16Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genReadU16Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readU16 hPlain ev
  simp only [genReadU16Body, letE, seqE, callE, vE, litE, addE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_genReadRaw] at body
  have hqU8s : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := by decide
  rw [hqU8s] at body
  obtain ⟨vx, h1, evRaw, b1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, ePos, fcRaw⟩ := evalExprN_call1_inv evRaw
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
  have hh1 := genReadRaw_sound_N hrw fcRaw; subst hh1
  obtain ⟨vb0, vb1, _, _, _, _, _, _, h2, evHint, b2⟩ := evalExprN_let_array8_wild6_inv b1
  have hh2 := evalExprN_hint_var_heap evHint; subst hh2
  obtain ⟨_, h3, evC01, b3⟩ := evalExprN_let_wildcard_inv b2
  obtain ⟨_, _, _, _, _, _, e0, e1, hc01⟩ := evalExprN_call2_inv evC01
  obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst hl0
  obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst hl1
  obtain ⟨_, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ := hrw.bytes.u8_from_fields _ _ _ _ _ hc01.toEvalFn
  obtain ⟨vRec, h4, evRec, b4⟩ := evalExprN_let_bind_inv b3
  obtain ⟨_, _, _, er0, em0, hopA0⟩ := evalExprN_binary_inv evRec
  obtain ⟨hlr0, rfl⟩ := evalExprN_var_inv er0; simp at hlr0; subst hlr0
  obtain ⟨_, _, _, el256, er1, hopM0⟩ := evalExprN_binary_inv em0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el256
  obtain ⟨hlr1, rfl⟩ := evalExprN_var_inv er1; simp at hlr1; subst hlr1
  simp only [evalBinOp, Except.ok.injEq] at hopM0; subst hopM0
  simp only [evalBinOp, Except.ok.injEq] at hopA0; subst hopA0
  obtain ⟨_, h5, evA, evRet⟩ := evalExprN_let_wildcard_inv b4
  obtain ⟨_, _, eRecV, eXV, _⟩ := evalExprN_assertEq_inv evA
  obtain ⟨hlRec, rfl⟩ := evalExprN_var_inv eRecV; simp at hlRec; subst hlRec
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv eXV; simp at hlX
  obtain ⟨hlRet, rfl⟩ := evalExprN_var_inv evRet; simp at hlRet
  refine ⟨rfl, a0 + 256 * a1, by omega, ?_⟩
  rw [← hlRet, hlX]; congr 1; push_cast; ring

private theorem genReadU56_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (hrw : GenReadersWorld world P cert)
    {d : Nat} {vpos r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genReadU56Name) [vpos] h r h') :
    h' = h ∧ ∃ n : Nat, n < natLimit ∧ r = .field (n : F) := by
  have hPlain : isPlainExpr (qualifyExprF F genReadU56Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genReadU56Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readU56 hPlain ev
  simp only [genReadU56Body, letE, callE, vE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_genReadRaw,
    qualifyName_genCheckU56] at body
  obtain ⟨vx, h1, evRaw, b1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, ePos, fcRaw⟩ := evalExprN_call1_inv evRaw
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
  have hh1 := genReadRaw_sound_N hrw fcRaw; subst hh1
  obtain ⟨_, _, _, _, eX, fcChk⟩ := evalExprN_call1_inv b1
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv eX; simp at hlX; subst hlX
  obtain ⟨rfl, n, hn, _, rfl⟩ := genCheckU56_sound_N hrw fcChk
  exact ⟨rfl, n, hn, rfl⟩

private theorem genReadNatLt_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hrw : GenReadersWorld world P cert)
    {d b : Nat} (hb : b ≤ natLimit) {vpos r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genReadNatLtName) [vpos, .field (b : F)] h r h') :
    h' = h ∧ ∃ n : Nat, n < b ∧ r = .field (n : F) := by
  have hPlain : isPlainExpr (qualifyExprF F genReadNatLtBody) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genReadNatLtBody
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readNatLt hPlain ev
  simp only [genReadNatLtBody, letE, seqE, callE, vE, litE, subE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_genReadU56,
    qualifyName_genCheckU56, Nat.cast_one] at body
  obtain ⟨vx, h1, evX, b1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, ePos, fcX⟩ := evalExprN_call1_inv evX
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
  obtain ⟨rfl, n, hn, rfl⟩ := genReadU56_sound_N hrw fcX
  obtain ⟨vd, h2, evD, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, _, evSub1, eOne, hopSub2⟩ := evalExprN_binary_inv evD
  obtain ⟨_, _, _, eBnd, eXV, hopSub1⟩ := evalExprN_binary_inv evSub1
  obtain ⟨hlB, rfl⟩ := evalExprN_var_inv eBnd; simp at hlB; subst hlB
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv eXV; simp at hlX; subst hlX
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv eOne
  simp only [evalBinOp, Except.ok.injEq] at hopSub1; subst hopSub1
  simp only [evalBinOp, Except.ok.injEq] at hopSub2; subst hopSub2
  obtain ⟨_, h3, evChkD, evRet⟩ := evalExprN_let_wildcard_inv b2
  obtain ⟨_, _, _, _, eDV, fcChkD⟩ := evalExprN_call1_inv evChkD
  obtain ⟨hlD, rfl⟩ := evalExprN_var_inv eDV; simp at hlD; subst hlD
  obtain ⟨rfl, m, hm, hDEq, _⟩ := genCheckU56_sound_N hrw fcChkD
  obtain ⟨hlRet, rfl⟩ := evalExprN_var_inv evRet; simp at hlRet; subst hlRet
  injection hDEq with hFEq
  have hSumF : ((n + 1 + m : Nat) : F) = (b : F) := by
    push_cast
    calc
      (n : F) + 1 + (m : F) = (n : F) + 1 + ((b : F) - (n : F) - 1) := by rw [← hFEq]
      _ = (b : F) := by ring
  have hSumNat : n + 1 + m = b :=
    fc.toFieldCompatible.natCast_inj
      (by unfold natLimit at hn hm; omega)
      (by unfold natLimit at hb; omega)
      hSumF
  exact ⟨rfl, n, by omega, rfl⟩

private theorem genReadU32_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (hrw : GenReadersWorld world P cert) (hw : certUsesW32 P cert = true)
    {d : Nat} {vpos r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genReadU32Name) [vpos] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 32 ∧ TypedGadgets.isU32Val n r := by
  obtain ⟨hFnU32, hFromFields⟩ := hrw.readU32 hw
  have hPlain : isPlainExpr (qualifyExprF F genReadU32Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genReadU32Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hFnU32 hPlain ev
  simp only [genReadU32Body, letE, callE, vE, litE, addE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_genReadRaw] at body
  have hq32 : qualifyName "UInt32::from_fields" = "UInt32::from_fields" := by decide
  rw [hq32] at body
  -- b0
  obtain ⟨vb0, h1, ev0, b1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, ep0, fc0⟩ := evalExprN_call1_inv ev0
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep0
  have hh1 := genReadRaw_sound_N hrw fc0; subst hh1
  -- b1
  obtain ⟨vb1, h2, ev1, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, _, _, ep1, fc1⟩ := evalExprN_call1_inv ev1
  obtain ⟨_, _, _, ep1a, el1, _⟩ := evalExprN_binary_inv ep1
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep1a
  obtain ⟨_, rfl⟩ := evalExprN_literal_inv el1
  have hh2 := genReadRaw_sound_N hrw fc1; subst hh2
  -- b2
  obtain ⟨vb2, h3, ev2, b3⟩ := evalExprN_let_bind_inv b2
  obtain ⟨_, _, _, _, ep2, fc2⟩ := evalExprN_call1_inv ev2
  obtain ⟨_, _, _, ep2a, el2, _⟩ := evalExprN_binary_inv ep2
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep2a
  obtain ⟨_, rfl⟩ := evalExprN_literal_inv el2
  have hh3 := genReadRaw_sound_N hrw fc2; subst hh3
  -- b3
  obtain ⟨vb3, h4, ev3, b4⟩ := evalExprN_let_bind_inv b3
  obtain ⟨_, _, _, _, ep3, fc3⟩ := evalExprN_call1_inv ev3
  obtain ⟨_, _, _, ep3a, el3, _⟩ := evalExprN_binary_inv ep3
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep3a
  obtain ⟨_, rfl⟩ := evalExprN_literal_inv el3
  have hh4 := genReadRaw_sound_N hrw fc3; subst hh4
  -- UInt32::from_fields([b0, b1, b2, b3])
  obtain ⟨_, vArr, _, _, evArr, fcFF⟩ := evalExprN_call1_inv b4
  obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evArr
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e0
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e2
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e3
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, _, _, _, _, hu32, rfl⟩ :=
    hFromFields _ _ _ _ _ _ _ fcFF.toEvalFn
  exact ⟨rfl, U32.pack a0 a1 a2 a3, U32.pack_lt ha0 ha1 ha2 ha3, hu32⟩

private theorem genReadU64_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (hrw : GenReadersWorld world P cert) (hw : certUsesW64 P cert = true)
    {d : Nat} {vpos r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified genReadU64Name) [vpos] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 64 ∧ Gadgets.isU64Val n r := by
  obtain ⟨hFnU64, hFromFields⟩ := hrw.readU64 hw
  have hPlain : isPlainExpr (qualifyExprF F genReadU64Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genReadU64Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hFnU64 hPlain ev
  simp only [genReadU64Body, letE, callE, vE, litE, addE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_genReadRaw] at body
  have hq64 : qualifyName "UInt64::from_fields" = "UInt64::from_fields" := by decide
  rw [hq64] at body
  -- b0
  obtain ⟨_, h1, ev0, b1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, ep0, fc0⟩ := evalExprN_call1_inv ev0
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep0
  have hh1 := genReadRaw_sound_N hrw fc0; subst hh1
  -- b1..b7
  obtain ⟨_, h2, ev1, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, _, _, ep1, fc1⟩ := evalExprN_call1_inv ev1
  obtain ⟨_, _, _, ep1a, el1, _⟩ := evalExprN_binary_inv ep1
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep1a; obtain ⟨_, rfl⟩ := evalExprN_literal_inv el1
  have hh2 := genReadRaw_sound_N hrw fc1; subst hh2
  obtain ⟨_, h3, ev2, b3⟩ := evalExprN_let_bind_inv b2
  obtain ⟨_, _, _, _, ep2, fc2⟩ := evalExprN_call1_inv ev2
  obtain ⟨_, _, _, ep2a, el2, _⟩ := evalExprN_binary_inv ep2
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep2a; obtain ⟨_, rfl⟩ := evalExprN_literal_inv el2
  have hh3 := genReadRaw_sound_N hrw fc2; subst hh3
  obtain ⟨_, h4, ev3, b4⟩ := evalExprN_let_bind_inv b3
  obtain ⟨_, _, _, _, ep3, fc3⟩ := evalExprN_call1_inv ev3
  obtain ⟨_, _, _, ep3a, el3, _⟩ := evalExprN_binary_inv ep3
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep3a; obtain ⟨_, rfl⟩ := evalExprN_literal_inv el3
  have hh4 := genReadRaw_sound_N hrw fc3; subst hh4
  obtain ⟨_, h5, ev4, b5⟩ := evalExprN_let_bind_inv b4
  obtain ⟨_, _, _, _, ep4, fc4⟩ := evalExprN_call1_inv ev4
  obtain ⟨_, _, _, ep4a, el4, _⟩ := evalExprN_binary_inv ep4
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep4a; obtain ⟨_, rfl⟩ := evalExprN_literal_inv el4
  have hh5 := genReadRaw_sound_N hrw fc4; subst hh5
  obtain ⟨_, h6, ev5, b6⟩ := evalExprN_let_bind_inv b5
  obtain ⟨_, _, _, _, ep5, fc5⟩ := evalExprN_call1_inv ev5
  obtain ⟨_, _, _, ep5a, el5, _⟩ := evalExprN_binary_inv ep5
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep5a; obtain ⟨_, rfl⟩ := evalExprN_literal_inv el5
  have hh6 := genReadRaw_sound_N hrw fc5; subst hh6
  obtain ⟨_, h7, ev6, b7⟩ := evalExprN_let_bind_inv b6
  obtain ⟨_, _, _, _, ep6, fc6⟩ := evalExprN_call1_inv ev6
  obtain ⟨_, _, _, ep6a, el6, _⟩ := evalExprN_binary_inv ep6
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep6a; obtain ⟨_, rfl⟩ := evalExprN_literal_inv el6
  have hh7 := genReadRaw_sound_N hrw fc6; subst hh7
  obtain ⟨_, h8, ev7, b8⟩ := evalExprN_let_bind_inv b7
  obtain ⟨_, _, _, _, ep7, fc7⟩ := evalExprN_call1_inv ev7
  obtain ⟨_, _, _, ep7a, el7, _⟩ := evalExprN_binary_inv ep7
  obtain ⟨_, rfl⟩ := evalExprN_var_inv ep7a; obtain ⟨_, rfl⟩ := evalExprN_literal_inv el7
  have hh8 := genReadRaw_sound_N hrw fc7; subst hh8
  -- UInt64::from_fields([b0..b7])
  obtain ⟨_, _, _, _, evArr, fcFF⟩ := evalExprN_call1_inv b8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExprN_array8_inv evArr
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e0
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e2
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e3
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e4
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e5
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e6
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e7
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
    _, _, _, _, _, _, _, _, hu64, rfl⟩ := hFromFields _ _ _ _ _ _ _ _ _ _ _ fcFF.toEvalFn
  exact ⟨rfl, U64.pack a0 a1 a2 a3 a4 a5 a6 a7,
    U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7, hu64⟩

/-! #### Certificate & Word-Usage Propagation Lemmas -/

omit [Field F] [DecidableEq F] in
private theorem certUsesW32_of_data_field {P : Program} {cert : ShapeCert} {d : Nat}
    {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hdata : cert.data? d = some D) (hvd : TypedRep.validData P cert d = true)
    (hctor : (k, fl) ∈ D.ctors) (hsh : sh ∈ fl)
    (hr : repOf P cert (scanFeatures P) sh = .w32) :
    certUsesW32 P cert = true := by
  unfold certUsesW32
  simp only [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  have hlt : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hdata).1
  have hgetZ : (cert.datas.zipIdx)[d]? = some (D, d) := by
    have hD : cert.datas[d] = D := (List.getElem?_eq_some_iff.mp hdata).2
    simp [hlt, hD]
  refine ⟨(D, d), List.mem_of_getElem? hgetZ, ?_⟩
  simp only [hvd, Bool.true_and, List.any_eq_true]
  refine ⟨(k, fl), hctor, ?_⟩
  exact ⟨sh, hsh, by simp [hr]⟩

omit [Field F] [DecidableEq F] in
private theorem certUsesW64_of_data_field {P : Program} {cert : ShapeCert} {d : Nat}
    {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hdata : cert.data? d = some D) (hvd : TypedRep.validData P cert d = true)
    (hctor : (k, fl) ∈ D.ctors) (hsh : sh ∈ fl)
    (hr : repOf P cert (scanFeatures P) sh = .w64) :
    certUsesW64 P cert = true := by
  unfold certUsesW64
  simp only [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  have hlt : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hdata).1
  have hgetZ : (cert.datas.zipIdx)[d]? = some (D, d) := by
    have hD : cert.datas[d] = D := (List.getElem?_eq_some_iff.mp hdata).2
    simp [hlt, hD]
  refine ⟨(D, d), List.mem_of_getElem? hgetZ, ?_⟩
  simp only [hvd, Bool.true_and, List.any_eq_true]
  refine ⟨(k, fl), hctor, ?_⟩
  exact ⟨sh, hsh, by simp [hr]⟩

omit [Field F] [DecidableEq F] in
private theorem certUsesW32_of_export_param {P : Program} {cert : ShapeCert}
    {rootIdx : Nat} {root : FunId} {sh : Shape}
    (hroot : P.exports[rootIdx]? = some root) (hsh : sh ∈ (cert.fn root).params)
    (hr : repOf P cert (scanFeatures P) sh = .w32) :
    certUsesW32 P cert = true := by
  unfold certUsesW32
  simp only [Bool.or_eq_true]
  left
  rw [List.any_eq_true]
  refine ⟨root, List.mem_append_left _ (List.mem_of_getElem? hroot), ?_⟩
  rw [List.any_eq_true]
  exact ⟨sh, hsh, by simp [hr]⟩

omit [Field F] [DecidableEq F] in
private theorem certUsesW64_of_export_param {P : Program} {cert : ShapeCert}
    {rootIdx : Nat} {root : FunId} {sh : Shape}
    (hroot : P.exports[rootIdx]? = some root) (hsh : sh ∈ (cert.fn root).params)
    (hr : repOf P cert (scanFeatures P) sh = .w64) :
    certUsesW64 P cert = true := by
  unfold certUsesW64
  simp only [Bool.or_eq_true]
  left
  rw [List.any_eq_true]
  refine ⟨root, List.mem_append_left _ (List.mem_of_getElem? hroot), ?_⟩
  rw [List.any_eq_true]
  exact ⟨sh, hsh, by simp [hr]⟩

omit [Field F] [DecidableEq F] in
private theorem certUsesW32_of_fun_param {P : Program} {cert : ShapeCert}
    {root : FunId} {sh : Shape}
    (hsz : root < P.size) (hsh : sh ∈ (cert.fn root).params)
    (hr : repOf P cert (scanFeatures P) sh = .w32) :
    certUsesW32 P cert = true := by
  unfold certUsesW32
  simp only [Bool.or_eq_true]
  left
  rw [List.any_eq_true]
  refine ⟨root, List.mem_append_right _ (List.mem_range.mpr hsz), ?_⟩
  rw [List.any_eq_true]
  exact ⟨sh, hsh, by simp [hr]⟩

omit [Field F] [DecidableEq F] in
private theorem certUsesW64_of_fun_param {P : Program} {cert : ShapeCert}
    {root : FunId} {sh : Shape}
    (hsz : root < P.size) (hsh : sh ∈ (cert.fn root).params)
    (hr : repOf P cert (scanFeatures P) sh = .w64) :
    certUsesW64 P cert = true := by
  unfold certUsesW64
  simp only [Bool.or_eq_true]
  left
  rw [List.any_eq_true]
  refine ⟨root, List.mem_append_right _ (List.mem_range.mpr hsz), ?_⟩
  rw [List.any_eq_true]
  exact ⟨sh, hsh, by simp [hr]⟩

omit [Field F] [DecidableEq F] in
private theorem genCertOk_data_fields {P : Program} {cert : ShapeCert}
    (hcert : genCertOk P cert = true) {d : Nat} {D : DataDecl CtorKey}
    (hdata : cert.data? d = some D) (hvd : TypedRep.validData P cert d = true) :
    (D.ctors.map Prod.fst).Nodup ∧
    D.ctors.length < natLimit ∧
    ∀ k fl, (k, fl) ∈ D.ctors → ∀ sh ∈ fl, genShapeOk P cert sh = true := by
  unfold genCertOk at hcert
  simp only [Bool.and_eq_true] at hcert
  have hall := List.all_eq_true.mp hcert.2
  have hlt : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hdata).1
  have hD : cert.datas[d] = D := (List.getElem?_eq_some_iff.mp hdata).2
  have hgetZ : (cert.datas.zipIdx)[d]? = some (D, d) := by simp [hlt, hD]
  have hdOk := hall (D, d) (List.mem_of_getElem? hgetZ)
  simp only [hvd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hdOk
  refine ⟨(Lower.allDistinct_iff_nodup _).mp hdOk.1.1, hdOk.1.2, ?_⟩
  intro k fl hmem sh hsh
  exact List.all_eq_true.mp (List.all_eq_true.mp hdOk.2 (k, fl) hmem) sh hsh

omit [Field F] [DecidableEq F] in
private theorem genCertOk_ctors_nodup {P : Program} {cert : ShapeCert}
    (hcert : genCertOk P cert = true) :
    (P.ctors.map (·.key)).Nodup := by
  unfold genCertOk at hcert
  simp only [Bool.and_eq_true] at hcert
  exact (Lower.allDistinct_iff_nodup _).mp hcert.1

/-! #### Core Backward Soundness for `genReadExpr`, `genReadFieldsSeq`, and `genDataReaderFn` -/

private theorem genReadExpr_backward_sound_N_core {world : World F} {P : Program}
    {cert : ShapeCert} (fc : FieldCompatible64 F) (hrw : GenReadersWorld world P cert)
    {depth : Nat}
    (ihData : ∀ {d' depth' : Nat} {vpos' r' : SourceValue F} {ha hb : Heap F},
      depth' < depth → TypedRep.validData P cert d' = true →
      EvalFnN world depth' (qualified (genReaderName d')) [vpos'] ha r' hb →
      Heap.Extends ha hb ∧
      ∃ (v : Fir.Val) (w vnext : SourceValue F),
        r' = .tuple [w, vnext] ∧
        TVR P cert (scanFeatures P) hb (.data d') v w ∧
        ValOk cert dummyEnc (.data d') v ∧
        GenValFit P cert (.data d') v)
    {locals : Environment F Nat} {sh : Shape} {posVar : String}
    (hsh : genShapeOk P cert sh = true)
    (hw32 : repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (qualifyExprF F (genReadExpr P cert sh posVar)) h r h') :
    Heap.Extends h h' ∧
    ∃ (v : Fir.Val) (w vnext : SourceValue F),
      r = .tuple [w, vnext] ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) sh) v w ∧
      ValOk cert dummyEnc sh v ∧
      GenValFit P cert sh v := by
  cases sh with
  | irr =>
    simp only [genReadExpr, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
    obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv ev1
    obtain ⟨_, rfl⟩ := evalExprN_var_inv ev2
    exact ⟨Heap.Extends.refl _, .erased, .tuple [], v2, rfl, .irr, .irr, .irr⟩
  | nat =>
    simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map, List.map, qualifyName_genReadU56] at ev
    obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
    obtain ⟨_, _, _, _, ePos, fc56⟩ := evalExprN_call1_inv ev1
    obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
    obtain ⟨rfl, n, hn, rfl⟩ := genReadU56_sound_N hrw fc56
    obtain ⟨_, _, _, eP2, eL1, _⟩ := evalExprN_binary_inv ev2
    obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
    obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL1
    exact ⟨Heap.Extends.refl _, .lit (.nat n), .field (n : F), v2, rfl,
      .nat (by simp [hn]), .nat n, .nat hn⟩
  | natLt b =>
    unfold genReadExpr at ev
    dsimp only at ev
    cases hrep : repOf P cert (scanFeatures P) (.natLt b) with
    | w32 =>
      rw [hrep] at ev
      simp only [callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU32] at ev
      obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
      obtain ⟨_, _, _, _, ePos, fc32⟩ := evalExprN_call1_inv ev1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
      obtain ⟨rfl, n, hn, hu32⟩ := genReadU32_sound_N hrw (hw32 hrep) fc32
      obtain ⟨_, _, _, eP2, eL4, _⟩ := evalExprN_binary_inv ev2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL4
      have hbEq : b = 2 ^ 32 := by
        simp only [repOf] at hrep
        split at hrep
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
        · split at hrep <;> (try split at hrep) <;> cases hrep
      refine ⟨Heap.Extends.refl _, .lit (.nat n), v1, v2, rfl, .w32 hu32,
        .natLt (hbEq ▸ hn), .natLt (by rw [hrep]; exact hn)⟩
    | w64 =>
      rw [hrep] at ev
      simp only [callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU64] at ev
      obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
      obtain ⟨_, _, _, _, ePos, fc64⟩ := evalExprN_call1_inv ev1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
      obtain ⟨rfl, n, hn, hu64⟩ := genReadU64_sound_N hrw (hw64 hrep) fc64
      obtain ⟨_, _, _, eP2, eL8, _⟩ := evalExprN_binary_inv ev2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL8
      have hbEq : b = 2 ^ 64 := by
        simp only [repOf] at hrep
        split at hrep
        · cases hrep
        · split at hrep
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
          · split at hrep <;> cases hrep
      refine ⟨Heap.Extends.refl _, .lit (.nat n), v1, v2, rfl, .w64 hu64,
        .natLt (hbEq ▸ hn), .natLt (by rw [hrep]; exact hn)⟩
    | nat b' =>
      rw [hrep] at ev
      have hb'Eq : b' = min b natLimit := by
        simp only [repOf] at hrep
        split at hrep
        · cases hrep
        · split at hrep
          · cases hrep
          · split at hrep
            · injection hrep with hEq; subst hEq; omega
            · injection hrep with hEq; subst hEq; omega
      by_cases hlt : b < natLimit
      · simp only [hlt, ↓reduceIte, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
          Aiur.Generic.Expr.map, List.map, qualifyName_genReadNatLt] at ev
        obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
        obtain ⟨_, _, _, _, _, _, ePos, eBnd, fcLt⟩ := evalExprN_call2_inv ev1
        obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv eBnd
        obtain ⟨rfl, n, hn, rfl⟩ := genReadNatLt_sound_N fc hrw (Nat.le_of_lt hlt) fcLt
        obtain ⟨_, _, _, eP2, eL1, _⟩ := evalExprN_binary_inv ev2
        obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
        obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL1
        refine ⟨Heap.Extends.refl _, .lit (.nat n), .field (n : F), v2, rfl,
          .nat (by rw [hb'Eq]; omega), .natLt hn, .natLt (by rw [hrep]; omega)⟩
      · simp only [hlt, ↓reduceIte, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
          Aiur.Generic.Expr.map, List.map, qualifyName_genReadU56] at ev
        obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
        obtain ⟨_, _, _, _, ePos, fc56⟩ := evalExprN_call1_inv ev1
        obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
        obtain ⟨rfl, n, hn, rfl⟩ := genReadU56_sound_N hrw fc56
        obtain ⟨_, _, _, eP2, eL1, _⟩ := evalExprN_binary_inv ev2
        obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
        obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL1
        refine ⟨Heap.Extends.refl _, .lit (.nat n), .field (n : F), v2, rfl,
          .nat (by rw [hb'Eq]; omega), .natLt (by omega), .natLt (by rw [hrep]; omega)⟩
    | irr | w8 | w16 | «enum» _ | data _ | obj =>
      exfalso
      simp only [repOf] at hrep
      split at hrep
      · cases hrep
      · split at hrep
        · cases hrep
        · split at hrep <;> cases hrep
  | word w =>
    cases w with
    | w8 =>
      simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU8] at ev
      obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
      obtain ⟨_, _, _, _, ePos, fc8⟩ := evalExprN_call1_inv ev1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
      obtain ⟨rfl, n, hn, rfl⟩ := genReadU8_sound_N hrw fc8
      obtain ⟨_, _, _, eP2, eL1, _⟩ := evalExprN_binary_inv ev2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL1
      exact ⟨Heap.Extends.refl _, .lit (.nat n), .field (n : F), v2, rfl,
        .w8 hn, .word hn, .word hn⟩
    | w16 =>
      simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU16] at ev
      obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
      obtain ⟨_, _, _, _, ePos, fc16⟩ := evalExprN_call1_inv ev1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
      obtain ⟨rfl, n, hn, rfl⟩ := genReadU16_sound_N hrw fc16
      obtain ⟨_, _, _, eP2, eL1, _⟩ := evalExprN_binary_inv ev2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL1
      exact ⟨Heap.Extends.refl _, .lit (.nat n), .field (n : F), v2, rfl,
        .w16 hn, .word hn, .word hn⟩
    | w32 =>
      simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU32] at ev
      obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
      obtain ⟨_, _, _, _, ePos, fc32⟩ := evalExprN_call1_inv ev1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
      obtain ⟨rfl, n, hn, hu32⟩ := genReadU32_sound_N hrw (hw32 rfl) fc32
      obtain ⟨_, _, _, eP2, eL4, _⟩ := evalExprN_binary_inv ev2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL4
      exact ⟨Heap.Extends.refl _, .lit (.nat n), v1, v2, rfl,
        .w32 hu32, .word hn, .word hn⟩
    | w64 =>
      simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU64] at ev
      obtain ⟨v1, v2, hm, ev1, ev2, rfl⟩ := evalExprN_tuple2_inv ev
      obtain ⟨_, _, _, _, ePos, fc64⟩ := evalExprN_call1_inv ev1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
      obtain ⟨rfl, n, hn, hu64⟩ := genReadU64_sound_N hrw (hw64 rfl) fc64
      obtain ⟨_, _, _, eP2, eL8, _⟩ := evalExprN_binary_inv ev2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL8
      exact ⟨Heap.Extends.refl _, .lit (.nat n), v1, v2, rfl,
        .w64 hu64, .word hn, .word hn⟩
  | «enum» ind =>
    simp only [genShapeOk, Bool.and_eq_true] at hsh
    obtain ⟨hve, hksOk⟩ := hsh
    cases henum : cert.enum? ind with
    | none => rw [henum] at hksOk; cases hksOk
    | some ks =>
      have hrepE : repOf P cert (scanFeatures P) (.enum ind) = .enum ind := by
        simp [repOf, hve]
      simp only [genReadExpr, henum, Option.getD_some, matchE, callE, vE,
        qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_genReadRaw] at ev
      obtain ⟨hm0, c, body, evScr, hArmMem, evBody⟩ :=
        evalExprN_match_literal_arms_inv (by
          intro p b hm
          rw [List.mem_map] at hm
          obtain ⟨⟨p1, b1⟩, hm1, hEq1⟩ := hm
          rw [List.mem_map] at hm1
          obtain ⟨⟨p0, b0⟩, hm0, hEq0⟩ := hm1
          rw [List.mem_filterMap] at hm0
          obtain ⟨⟨k, tag⟩, _, hce⟩ := hm0
          dsimp only at hce
          cases hlook : Lower.ctorEntry? P k with
          | none => rw [hlook] at hce; cases hce
          | some pair =>
            rw [hlook] at hce
            simp only [Option.map_some, Option.some.injEq] at hce
            cases hce
            simp only [Prod.mk.injEq] at hEq0 hEq1
            rw [← hEq1.1, ← hEq0.1]
            exact ⟨(tag : F), by simp [qualifyPat, Aiur.Generic.Pattern.map]⟩) ev
      obtain ⟨_, _, _, _, ePos, fcRaw⟩ := evalExprN_call1_inv evScr
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
      have hhm0 := genReadRaw_sound_N hrw fcRaw; subst hhm0
      rw [List.mem_map] at hArmMem
      obtain ⟨⟨p1, b1⟩, hm1, hEq1⟩ := hArmMem
      rw [List.mem_map] at hm1
      obtain ⟨⟨p0, b0⟩, hm0, hEq0⟩ := hm1
      rw [List.mem_filterMap] at hm0
      obtain ⟨⟨k, tag⟩, hZipMem, hce⟩ := hm0
      dsimp only at hce
      cases hlook : Lower.ctorEntry? P k with
      | none => rw [hlook] at hce; cases hce
      | some pair =>
        rcases pair with ⟨idx, entry⟩
        rw [hlook] at hce
        simp only [Option.map_some, Option.some.injEq] at hce
        cases hce
        simp only [Prod.mk.injEq] at hEq0 hEq1
        have hBodyEq : body = Aiur.Generic.Expr.map (Nat.cast : Nat → F) (qualifyExpr
            (.tuple [.construct (TypedRep.enumName ind) (some []) (ctorNameOf idx entry.key) [],
                     addE (vE posVar) (litE 1)])) := by
          rw [← hEq1.2, ← hEq0.2]; rfl
        subst hBodyEq
        simp only [addE, vE, litE, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_enumName] at evBody
        obtain ⟨v1, v2, hm1, evCtor, evPos2, rfl⟩ := evalExprN_tuple2_inv evBody
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evCtor
        cases hargs
        obtain ⟨_, _, _, eP2, eL1, _⟩ := evalExprN_binary_inv evPos2
        obtain ⟨_, rfl⟩ := evalExprN_var_inv eP2
        obtain ⟨_, rfl⟩ := evalExprN_literal_inv eL1
        have hkMem : k ∈ ks := by
          have hpair := List.mem_zipIdx hZipMem
          have hget : ks[tag]? = some k := by
            have hlt : tag < ks.length := by omega
            have := hpair.2
            simp [List.getElem?_eq_getElem hlt, this]
          exact List.mem_of_getElem? hget
        obtain ⟨atIdx, keyEq⟩ := Lower.ctorEntry?_sound hlook
        have harity : entry.arity = 0 := by
          unfold TypedRep.validEnum at hve
          rw [henum] at hve
          simp only [Bool.and_eq_true, List.all_eq_true] at hve
          have hkAll := hve.2 k hkMem
          rw [hlook] at hkAll
          exact beq_iff_eq.mp hkAll
        have hCtorKey : (ctorInfoAt P idx).key = k := by
          simp [ctorInfoAt, atIdx, keyEq]
        refine ⟨Heap.Extends.refl _, .ctor (ctorInfoAt P idx) [],
          .construct (TypedRep.enumQName ind) (ctorNameOf idx entry.key) [], v2, rfl,
          ?_, .enum henum (hCtorKey.symm ▸ hkMem), .enum⟩
        rw [hrepE, keyEq, ← hCtorKey]
        exact .enumVal henum (hCtorKey.symm ▸ hkMem) atIdx (by rw [hCtorKey, keyEq]) harity
  | data d =>
    simp only [genShapeOk, Bool.and_eq_true] at hsh
    obtain ⟨hvd, _⟩ := hsh
    have hrepD : repOf P cert (scanFeatures P) (.data d) = .data d := by
      simp [repOf, hvd]
    simp only [genReadExpr, callE, vE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map, List.map, qualifyName_genReaderName] at ev
    obtain ⟨d', _, _, hlt, ePos, fcData⟩ := evalExprN_call1_inv ev
    obtain ⟨_, rfl⟩ := evalExprN_var_inv ePos
    obtain ⟨ext, v, w, vnext, rfl, htvr, hvalOk, hfit⟩ := ihData hlt hvd fcData
    rw [hrepD]
    exact ⟨ext, v, w, vnext, rfl, htvr, hvalOk, hfit⟩
  | any | «fn» _ _ | inter _ _ | arr _ _ => simp [genShapeOk] at hsh

private theorem genReadFieldsSeq_backward_sound_N {world : World F} {P : Program}
    {cert : ShapeCert} (fc : FieldCompatible64 F) (hrw : GenReadersWorld world P cert)
    {depth : Nat}
    (ihData : ∀ {d' depth' : Nat} {vpos' r' : SourceValue F} {ha hb : Heap F},
      depth' < depth → TypedRep.validData P cert d' = true →
      EvalFnN world depth' (qualified (genReaderName d')) [vpos'] ha r' hb →
      Heap.Extends ha hb ∧
      ∃ (v : Fir.Val) (w vnext : SourceValue F),
        r' = .tuple [w, vnext] ∧
        TVR P cert (scanFeatures P) hb (.data d') v w ∧
        ValOk cert dummyEnc (.data d') v ∧
        GenValFit P cert (.data d') v) :
    ∀ (fl : List Shape) (k : Nat) (cont : Lower.Expr) (locals : Environment F Nat)
      (h h' : Heap F) (r : SourceValue F),
      (∀ sh ∈ fl, genShapeOk P cert sh = true) →
      (∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true) →
      (∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true) →
      EvalExprN world depth [] locals
        (qualifyExprF F (genReadFieldsSeq P cert k fl cont)) h r h' →
      ∃ (vs : List Fir.Val) (ws : List (SourceValue F))
        (locals' : Environment F Nat) (hm : Heap F),
        Heap.Extends h hm ∧
        TVRs P cert (scanFeatures P) hm (fl.map (repOf P cert (scanFeatures P))) vs ws ∧
        ValsOk cert dummyEnc fl vs ∧
        GenValsFit P cert fl vs ∧
        (∀ j w, ws[j]? = some w →
          locals'.find? (·.1 == genFieldVar (k + j)) = some (genFieldVar (k + j), w)) ∧
        (∀ j, j < k → ∀ w, locals.find? (·.1 == genFieldVar j) = some (genFieldVar j, w) →
          locals'.find? (·.1 == genFieldVar j) = some (genFieldVar j, w)) ∧
        EvalExprN world depth [] locals' (qualifyExprF F cont) hm r h'
  | [], _, _, locals, h, _, _, _, _, _, ev =>
    ⟨[], [], locals, h, Heap.Extends.refl _, .nil, .nil, .nil,
      (fun _ _ hget => by cases hget), (fun _ _ _ hfind => hfind), ev⟩
  | sh :: rest, k, cont, locals, h, h', r, hshs, hw32s, hw64s, ev => by
    simp only [genReadFieldsSeq, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨w0, vpos1, h1, evHead, evRest⟩ := evalExprN_let_tuple2_inv ev
    obtain ⟨ext01, v0, w0', vpos1', hTupEq, htvr0, hval0, hfit0⟩ :=
      genReadExpr_backward_sound_N_core fc hrw ihData
        (hshs sh List.mem_cons_self)
        (hw32s sh List.mem_cons_self)
        (hw64s sh List.mem_cons_self)
        evHead
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
    obtain ⟨rfl, rfl⟩ := hTupEq
    let locals1 := (genFieldVar k, w0) :: (genPosVar (k + 1), vpos1) :: locals
    obtain ⟨vsRest, wsRest, locals', hm, ext1m, htvrsRest, hvalsRest, hfitsRest,
      hNewLook, hOldLook, evCont⟩ :=
      genReadFieldsSeq_backward_sound_N fc hrw ihData rest (k + 1) cont locals1 h1 h' r
        (fun s hs => hshs s (List.mem_cons_of_mem _ hs))
        (fun s hs => hw32s s (List.mem_cons_of_mem _ hs))
        (fun s hs => hw64s s (List.mem_cons_of_mem _ hs))
        evRest
    refine ⟨v0 :: vsRest, w0 :: wsRest, locals', hm, ext01.trans ext1m,
      .cons (htvr0.extend ext1m) htvrsRest,
      .cons hval0 hvalsRest,
      .cons hfit0 hfitsRest, ?_, ?_, evCont⟩
    · intro j w hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        have hloc1 : locals1.find? (·.1 == genFieldVar k) = some (genFieldVar k, w0) := by
          simp [locals1]
        simpa [Nat.add_zero] using hOldLook k (Nat.lt_succ_self k) w0 hloc1
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        have h' := hNewLook j' w hj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
    · intro j hj w hfind
      have hne1 : (genFieldVar k == genFieldVar j) = false :=
        beq_false_of_ne (fun heq => by have := genFieldVar_inj heq; omega)
      have hne2 : (genPosVar (k + 1) == genFieldVar j) = false :=
        beq_false_of_ne (genPosVar_ne_genFieldVar (k + 1) j)
      have hloc1 : locals1.find? (·.1 == genFieldVar j) = some (genFieldVar j, w) := by
        simp [locals1, hne1, hne2, hfind]
      exact hOldLook j (Nat.lt_trans hj (Nat.lt_succ_self k)) w hloc1

private theorem evalArgsN_genFieldArgs_sound {world : World F} {P : Program}
    {cert : ShapeCert} {d depth : Nat} {locals : Environment F Nat} :
    ∀ (fl : List Shape) (off : Nat) {fs : List Fir.Val} {ws ws' : List (SourceValue F)}
      {h h' : Heap F},
      TVRs P cert (scanFeatures P) h (fl.map (repOf P cert (scanFeatures P))) fs ws →
      (∀ j w, ws[j]? = some w →
        locals.find? (·.1 == genFieldVar (off + j)) = some (genFieldVar (off + j), w)) →
      EvalArgsN world depth [] locals
        ((fl.zipIdx off).map fun (sh, j) =>
          qualifyExprF F (wrapStore
            (dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh))
            (vE (genFieldVar j))))
        h ws' h' →
      Heap.Extends h h' ∧ TVRDataFields P cert (scanFeatures P) h' d fl fs ws'
  | [], _, [], [], _, h, h', .nil, _, evArgs => by
    cases evArgs
    exact ⟨Heap.Extends.refl _, .nil⟩
  | sh :: rest, off, v :: fs, w :: ws, _, h, h', .cons hHead hTail, hLook, evArgs => by
    simp only [List.zipIdx_cons, List.map_cons] at evArgs
    cases evArgs with
    | cons evHead evTail =>
      rename_i wBoxed hm wsBoxed
      have hFind0 : locals.find? (·.1 == genFieldVar off) = some (genFieldVar off, w) := by
        simpa [Nat.add_zero] using hLook 0 w rfl
      have hBox : Heap.Extends h hm ∧
          BoxedValRel
            (dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh))
            (fun h'' v' w' => TVR P cert (scanFeatures P) h'' (repOf P cert (scanFeatures P) sh) v' w')
            hm v wBoxed :=
        evalExprN_wrapStore_var_inv evHead hHead (fun ext hT => hT.extend ext) hFind0
      have hLookRest : ∀ j w', ws[j]? = some w' →
          locals.find? (·.1 == genFieldVar ((off + 1) + j)) = some (genFieldVar ((off + 1) + j), w') := by
        intro j w' hj
        have := hLook (j + 1) w' hj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      obtain ⟨extm, hFieldsRest⟩ :=
        evalArgsN_genFieldArgs_sound rest (off + 1) (hTail.extend hBox.1) hLookRest evTail
      refine ⟨hBox.1.trans extm, tvrDataFields_cons_boxed rfl ?_ hFieldsRest⟩
      exact BoxedValRel.mono extm hBox.2 (fun ext hT => hT.extend ext)

/-- **Certified depth-indexed backward soundness of `Prog::_ixvm_gen_read_D<d>`**:
for any valid `DataDecl d` in `(P, cert)` (including arbitrarily recursive or mutually
recursive ADTs), every finite evaluation extends the heap monotonically and yields a
structured `Fir.Val` satisfying BOTH `TVR (.data d)` AND `ValOk (.data d)` AND `GenValFit`. -/
theorem genDataReader_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert) :
    ∀ (depth : Nat) {d : Nat} {vpos r : SourceValue F} {h h' : Heap F},
      TypedRep.validData P cert d = true →
      EvalFnN world depth (qualified (genReaderName d)) [vpos] h r h' →
      Heap.Extends h h' ∧
      ∃ (v : Fir.Val) (w vnext : SourceValue F),
        r = .tuple [w, vnext] ∧
        TVR P cert (scanFeatures P) h' (.data d) v w ∧
        ValOk cert dummyEnc (.data d) v ∧
        GenValFit P cert (.data d) v := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro d vpos r h h' hvd ev
    cases hdata : cert.data? d with
    | none =>
      unfold TypedRep.validData at hvd
      rw [hdata] at hvd
      cases hvd
    | some D =>
      have hPlain : isPlainExpr (qualifyExprF F (genDataReaderBody P cert d D)) = true := by
        rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genDataReaderBody P cert d D
      obtain ⟨_, body⟩ := evalFnN_plain_inv (hrw.dataReader d D hdata hvd) hPlain ev
      simp only [genDataReaderBody, letE, addE, vE, litE, matchE, callE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_genReadRaw] at body
      -- `let _gp0 = pos + 1`
      obtain ⟨vpos1, h1, evAdd, bMatch⟩ := evalExprN_let_bind_inv body
      obtain ⟨_, _, _, ePosA, eLit1, _⟩ := evalExprN_binary_inv evAdd
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePosA
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1
      -- `match genReadRaw(pos) { ... }`
      obtain ⟨hm0, c, armBody, evScr, hArmMem, evArm⟩ :=
        evalExprN_match_literal_arms_inv (by
          intro p b hm
          rw [List.mem_map] at hm
          obtain ⟨⟨p1, b1⟩, hm1, hEq1⟩ := hm
          rw [List.mem_map] at hm1
          obtain ⟨⟨p0, b0⟩, hm0, hEq0⟩ := hm1
          rw [List.mem_filterMap] at hm0
          obtain ⟨⟨⟨k, fl⟩, tag⟩, _, hce⟩ := hm0
          dsimp only at hce
          cases hlook : Lower.ctorEntry? P k with
          | none => rw [hlook] at hce; cases hce
          | some pair =>
            rw [hlook] at hce
            simp only [Option.map_some, Option.some.injEq] at hce
            cases hce
            simp only [Prod.mk.injEq] at hEq0 hEq1
            rw [← hEq1.1, ← hEq0.1]
            exact ⟨(tag : F), by simp [qualifyPat, Aiur.Generic.Pattern.map]⟩) bMatch
      obtain ⟨_, _, _, _, ePosR, fcRaw⟩ := evalExprN_call1_inv evScr
      obtain ⟨_, rfl⟩ := evalExprN_var_inv ePosR
      have hhm0 := genReadRaw_sound_N hrw fcRaw; subst hhm0
      rw [List.mem_map] at hArmMem
      obtain ⟨⟨p1, b1⟩, hm1, hEq1⟩ := hArmMem
      rw [List.mem_map] at hm1
      obtain ⟨⟨p0, b0⟩, hm0, hEq0⟩ := hm1
      rw [List.mem_filterMap] at hm0
      obtain ⟨⟨⟨k, fl⟩, tag⟩, hZipMem, hce⟩ := hm0
      dsimp only at hce
      cases hlook : Lower.ctorEntry? P k with
      | none => rw [hlook] at hce; cases hce
      | some pair =>
        rcases pair with ⟨idx, entry⟩
        rw [hlook] at hce
        simp only [Option.map_some, Option.some.injEq] at hce
        cases hce
        simp only [Prod.mk.injEq] at hEq0 hEq1
        have hBodyEq : armBody = Aiur.Generic.Expr.map (Nat.cast : Nat → F) (qualifyExpr
            (genReadFieldsSeq P cert 0 fl
              (.tuple [wrapStore (dataIsPtr P cert (scanFeatures P) d)
                (.construct (dataName d) (some []) (ctorNameOf idx entry.key)
                  (fl.zipIdx.map fun (sh, j) =>
                    wrapStore (dataFieldNeedsPtr P cert (scanFeatures P) d
                      (repOf P cert (scanFeatures P) sh)) (vE (genFieldVar j)))),
                vE (genPosVar fl.length)]))) := by
          rw [← hEq1.2, ← hEq0.2]; rfl
        subst hBodyEq
        have hCtorMem : (k, fl) ∈ D.ctors := by
          have hpair := List.mem_zipIdx hZipMem
          have hlt : tag < D.ctors.length := by omega
          have hget : D.ctors[tag]? = some (k, fl) := by
            simp [List.getElem?_eq_getElem hlt, hpair.2]
          exact List.mem_of_getElem? hget
        obtain ⟨_, _, hFieldsOk⟩ := genCertOk_data_fields hcert hdata hvd
        have hShOk : ∀ sh ∈ fl, genShapeOk P cert sh = true := hFieldsOk k fl hCtorMem
        obtain ⟨fs, ws, locals', hMid, ext0m, htvrs, hvalsOk, hfits, hLook, _, evCont⟩ :=
          genReadFieldsSeq_backward_sound_N fc hrw
            (fun {d' depth' vpos' r' ha hb} hlt hvd' ev' => ih depth' hlt hvd' ev')
            fl 0 _ _ _ h' r
            hShOk
            (fun sh hsh hr => certUsesW32_of_data_field hdata hvd hCtorMem hsh hr)
            (fun sh hsh hr => certUsesW64_of_data_field hdata hvd hCtorMem hsh hr)
            evArm
        -- Evaluate `.tuple [constructed, vE (genPosVar fl.length)]`
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evCont
        obtain ⟨wCtor, vnext, hCtor, evConstructed, evPosEnd, rfl⟩ := evalExprN_tuple2_inv evCont
        obtain ⟨_, rfl⟩ := evalExprN_var_inv evPosEnd
        obtain ⟨atIdx, keyEq⟩ := Lower.ctorEntry?_sound hlook
        have harity : entry.arity = fl.length := by
          unfold TypedRep.validData at hvd
          rw [hdata] at hvd
          simp only [Bool.and_eq_true, List.all_eq_true] at hvd
          have hkAll := hvd.2 (k, fl) hCtorMem
          rw [hlook] at hkAll
          exact beq_iff_eq.mp hkAll
        have hCtorKey : (ctorInfoAt P idx).key = k := by
          simp [ctorInfoAt, atIdx, keyEq]
        have hLenEq : fs.length = entry.arity := by
          have hl := htvrs.length_eq.1
          simp only [List.length_map] at hl
          omega
        have hBox : Heap.Extends hMid h' ∧
            BoxedValRel (dataIsPtr P cert (scanFeatures P) d)
              (fun h'' (_ : Unit) w =>
                ∃ ws', w = .construct (dataQName d) (ctorNameOf idx (ctorInfoAt P idx).key) ws' ∧
                  TVRDataFields P cert (scanFeatures P) h'' d fl fs ws')
              h' () wCtor := by
          refine evalExprN_wrapStore_inv
            (fun ext ⟨ws', hw, hfs⟩ => ⟨ws', hw, hfs.extend ext⟩)
            (fun _ hC evC => ?_) evConstructed
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
            qualifyName_dataName] at evC
          obtain ⟨ws', hargs, rfl⟩ := evalExprN_construct_inv evC
          have hargs' : EvalArgsN world depth [] locals'
              ((fl.zipIdx 0).map fun (sh, j) =>
                qualifyExprF F (wrapStore
                  (dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh))
                  (vE (genFieldVar j))))
              hMid ws' hC := by
            simpa [Function.comp_def, qualifyExprF, vE] using hargs
          obtain ⟨extC, hFields⟩ :=
            evalArgsN_genFieldArgs_sound fl 0 htvrs
              (fun j w hj => by simpa [Nat.zero_add] using hLook j w hj) hargs'
          exact ⟨extC, ws', by rw [hCtorKey, keyEq], hFields⟩
        have hTvr : TVR P cert (scanFeatures P) h' (.data d) (.ctor (ctorInfoAt P idx) fs) wCtor :=
          tvr_of_boxed_data rfl hdata (hCtorKey.symm ▸ hCtorMem) atIdx
            (by rw [hCtorKey, keyEq]) hLenEq harity.symm hBox.2
        exact ⟨ext0m.trans hBox.1, .ctor (ctorInfoAt P idx) fs, wCtor, vnext, rfl,
          hTvr, .data hdata (hCtorKey.symm ▸ hCtorMem) hvalsOk,
          .data hdata (hCtorKey.symm ▸ hCtorMem) hfits⟩

/-- **Generic `genReadExpr` Backward Soundness (Depth-Indexed `EvalExprN`)**:
any accepting `EvalExprN` evaluation of `genReadExpr P cert sh posVar` extends the heap
monotonically and produces a structured `Fir.Val` satisfying `TVR`, `ValOk`, and `GenValFit`. -/
theorem genReadExpr_backward_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {depth : Nat} {locals : Environment F Nat} {sh : Shape} {posVar : String}
    (hsh : genShapeOk P cert sh = true)
    (hw32 : repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (qualifyExprF F (genReadExpr P cert sh posVar)) h r h') :
    Heap.Extends h h' ∧
    ∃ (v : Fir.Val) (w vnext : SourceValue F),
      r = .tuple [w, vnext] ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) sh) v w ∧
      ValOk cert dummyEnc sh v ∧
      GenValFit P cert sh v :=
  genReadExpr_backward_sound_N_core fc hrw
    (fun {_ depth' _ _ _ _} _ hvd' ev' => genDataReader_sound_N fc hcert hrw depth' hvd' ev')
    hsh hw32 hw64 ev

/-- **Generic `genReadExpr` Backward Soundness (Unbounded `EvalExpr`)**:
any accepting `EvalExpr` evaluation of `genReadExpr P cert sh posVar` extends the heap
monotonically and produces a structured `Fir.Val` satisfying `TVR`, `ValOk`, and `GenValFit`. -/
theorem genReadExpr_backward_sound {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {locals : Environment F Nat} {sh : Shape} {posVar : String}
    (hsh : genShapeOk P cert sh = true)
    (hw32 : repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (genReadExpr P cert sh posVar)) h r h') :
    Heap.Extends h h' ∧
    ∃ (v : Fir.Val) (w vnext : SourceValue F),
      r = .tuple [w, vnext] ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) sh) v w ∧
      ValOk cert dummyEnc sh v ∧
      GenValFit P cert sh v := by
  obtain ⟨d, evN⟩ := Backward.EvalExprN.ofEvalExpr ev
  exact genReadExpr_backward_sound_N fc hcert hrw hsh hw32 hw64 evN

/-! #### Entry Wrapper Inversion & Headline Generic Backward Soundness -/

private theorem evalArgsN_genEntryArgs_inv {world : World F} {depth : Nat}
    {locals : Environment F Nat} :
    ∀ (ws : List (SourceValue F)) (off : Nat) {ws' : List (SourceValue F)} {h h' : Heap F},
      (∀ j w, ws[j]? = some w →
        locals.find? (·.1 == genFieldVar (off + j)) = some (genFieldVar (off + j), w)) →
      EvalArgsN world depth [] locals
        ((List.range ws.length).map fun j => .var (genFieldVar (off + j))) h ws' h' →
      ws' = ws ∧ h' = h
  | [], _, _, h, _, _, evArgs => by
    cases evArgs
    exact ⟨rfl, rfl⟩
  | w :: rest, off, _, h, _, hLook, evArgs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at evArgs
    cases evArgs with
    | cons evHead evTail =>
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evHead
      have hFind0 : locals.find? (·.1 == genFieldVar (off + 0)) = some (genFieldVar (off + 0), w) :=
        hLook 0 w rfl
      rw [hFind0] at hl
      injection hl with hp; injection hp with _ hvEq; subst hvEq
      have hTailEq :
          (List.map ((fun j => (Aiur.Generic.Expr.var (genFieldVar (off + j)) : Aiur.Generic.Expr F)) ∘ Nat.succ)
            (List.range rest.length)) =
          ((List.range rest.length).map fun j => (Aiur.Generic.Expr.var (genFieldVar ((off + 1) + j)) : Aiur.Generic.Expr F)) := by
        apply List.map_congr_left
        intro j _
        simp [Nat.add_comm, Nat.add_left_comm]
      rw [hTailEq] at evTail
      have hLookRest : ∀ j w', rest[j]? = some w' →
          locals.find? (·.1 == genFieldVar ((off + 1) + j)) =
            some (genFieldVar ((off + 1) + j), w') := by
        intro j w' hj
        have := hLook (j + 1) w' hj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      obtain ⟨rfl, rfl⟩ := evalArgsN_genEntryArgs_inv rest (off + 1) hLookRest evTail
      exact ⟨rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem paramsOk_eq_map_pe {fsh : IxCC.Fir.Shape.FunShapes} :
    ∀ {ps : List IxCC.Fir.Var} {σs : List Shape},
      IxCC.Fir.Shape.ParamsOk fsh ps σs → σs = ps.map fsh.var
  | _, _, .nil => rfl
  | _, _, .cons tl => congrArg (List.cons _) (paramsOk_eq_map_pe tl)

/-- Internal inversion for `genParamsEntryBody P cert root` bound under any `entryName`. -/
private theorem genParamsEntryBody_eval_root_N {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {entryName : String} {root : FunId}
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hw32 : ∀ sh ∈ (cert.fn root).params,
      repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : ∀ sh ∈ (cert.fn root).params,
      repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    (hentry : WorldHasFn world entryName [] (qualifyExprF F (genParamsEntryBody P cert root)))
    {depth : Nat} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world depth entryName [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      TVRs P cert (scanFeatures P) h1 ((cert.fn root).params.map (repOf P cert (scanFeatures P)))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      GenValsFit P cert (cert.fn root).params args ∧
      EvalFnN world dRoot (qualified (funName root)) ws h1 r h' := by
  have hPlain : isPlainExpr (qualifyExprF F (genParamsEntryBody P cert root)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_genParamsEntryBody P cert root
  obtain ⟨_, body⟩ := evalFnN_plain_inv hentry hPlain ev
  simp only [genParamsEntryBody, letE, litE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.zip_nil_right] at body
  obtain ⟨vpos0, h0, evLit0, bSeq⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, rfl⟩ := evalExprN_literal_inv evLit0
  have hShOk : ∀ sh ∈ (cert.fn root).params, genShapeOk P cert sh = true :=
    List.all_eq_true.mp hParamsOk
  obtain ⟨args, ws, locals', h1, _, htvrs, hvalsOk, hfits, hLook, _, evCall⟩ :=
    genReadFieldsSeq_backward_sound_N fc hrw
      (fun {_ depth' _ _ _ _} _ hvd' ev' => genDataReader_sound_N fc hcert hrw depth' hvd' ev')
      (cert.fn root).params 0 _ _ [] h' r
      hShOk hw32 hw64 bSeq
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
    qualifyName_funName] at evCall
  obtain ⟨dRoot, ws', hCall, hlt, evArgs, fcRoot⟩ := evalExprN_call_inv evCall
  have hLenWs : ws.length = (cert.fn root).params.length := by
    have ⟨h1, h2⟩ := htvrs.length_eq
    simp only [List.length_map] at h1
    omega
  have hArgsEq :
      (List.map (fun x => (Aiur.Generic.Expr.var (genFieldVar x) : Aiur.Generic.Expr F))
        (List.range (cert.fn root).params.length)) =
      ((List.range ws.length).map fun j => (Aiur.Generic.Expr.var (genFieldVar (0 + j)) : Aiur.Generic.Expr F)) := by
    rw [hLenWs]
    apply List.map_congr_left
    intro j _
    simp
  have evArgs' : EvalArgsN world depth [] locals'
      ((List.range ws.length).map fun j => .var (genFieldVar (0 + j))) h1 ws' hCall := by
    rw [← hArgsEq]
    simpa [Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map] using evArgs
  obtain ⟨hwsEq, hhCall⟩ := evalArgsN_genEntryArgs_inv ws 0
    (fun j w hj => by simpa [Nat.zero_add] using hLook j w hj) evArgs'
  rw [hwsEq, hhCall] at fcRoot
  exact ⟨args, ws, h1, dRoot, hlt, htvrs, hvalsOk, hfits, fcRoot⟩

/-- **Generic entry inversion (`genParamsEntryFor_eval_root_N`)** for any function `root < P.size`
(no `P.exports` entry required). -/
theorem genParamsEntryFor_eval_root_N {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {root : FunId} (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName root)) []
      (qualifyExprF F (genParamsEntryFor P cert root).body))
    {depth : Nat} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world depth (qualified (genParamsEntryName root)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      TVRs P cert (scanFeatures P) h1 ((cert.fn root).params.map (repOf P cert (scanFeatures P)))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      GenValsFit P cert (cert.fn root).params args ∧
      EvalFnN world dRoot (qualified (funName root)) ws h1 r h' :=
  genParamsEntryBody_eval_root_N fc hcert hrw hParamsOk
    (fun _ hsh hr => certUsesW32_of_fun_param hsz hsh hr)
    (fun _ hsh hr => certUsesW64_of_fun_param hsz hsh hr)
    hentry ev

/-- **Generic entry inversion (`genParamsEntry_eval_root_N`)**: any depth-`depth` evaluation of
`genParamsEntry P cert rootIdx` decodes structured arguments `args` (`TVRs` + `ValsOk` + `GenValsFit`)
and reduces at strictly smaller depth `dRoot < depth` to `EvalFnN world dRoot (qualified (funName root))`. -/
theorem genParamsEntry_eval_root_N {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {rootIdx : Nat} {root : FunId}
    (hroot : P.exports[rootIdx]? = some root)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName rootIdx)) []
      (qualifyExprF F (genParamsEntry P cert rootIdx).body))
    {depth : Nat} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world depth (qualified (genParamsEntryName rootIdx)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      TVRs P cert (scanFeatures P) h1 ((cert.fn root).params.map (repOf P cert (scanFeatures P)))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      GenValsFit P cert (cert.fn root).params args ∧
      EvalFnN world dRoot (qualified (funName root)) ws h1 r h' := by
  have hBodyEq : (genParamsEntry P cert rootIdx).body = genParamsEntryBody P cert root := by
    simp [genParamsEntry, hroot]
  rw [hBodyEq] at hentry
  exact genParamsEntryBody_eval_root_N fc hcert hrw hParamsOk
    (fun _ hsh hr => certUsesW32_of_export_param hroot hsh hr)
    (fun _ hsh hr => certUsesW64_of_export_param hroot hsh hr)
    hentry ev

/-- **Clock-Bounded Generic Structured-Parameter Entry Backward Soundness for any `root < P.size`
(`genParamsEntryFor_backward_sound_N`)**. -/
theorem genParamsEntryFor_backward_sound_N
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {root : FunId} {fd : Fun}
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName root)) []
      (qualifyExprF F (genParamsEntryFor P cert root).body))
    {depth B : Nat} {h' : Heap F} {r : SourceValue F}
    (hbud : PtrEqClockBudget P cert sched h' (some B))
    (ev : EvalFnN world depth (qualified (genParamsEntryName root)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (k : Nat) (v : Fir.Val),
      k ≤ depth + B ∧
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      evalCall P k root args = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn root).ret) v r := by
  obtain ⟨args, ws, h1, dRoot, hlt, htvrs, hvalsOk, _, evRoot⟩ :=
    genParamsEntryFor_eval_root_N fc hcert hrw hsz hParamsOk hentry ev
  have hchk := TypedBackward.coreProgram_checked hcore
  have hParEq : (cert.fn root).params = (fd.params.map Prod.fst).map (cert.fn root).var :=
    paramsOk_eq_map_pe (hchk.funs root fd hfun).1
  have hMapEq : (cert.fn root).params.map (repOf P cert (scanFeatures P)) =
      ((fd.params.map Prod.fst).map fun x =>
        repOf P cert (scanFeatures P) ((cert.fn root).var x)) := by
    rw [hParEq, List.map_map]; rfl
  rw [hMapEq] at htvrs
  obtain ⟨k, v, hk, hrun, htvr⟩ :=
    typed_backward_sound_bounded fc lw hcore hfun hsz hbud htvrs hvalsOk evRoot
  exact ⟨args, ws, h1, k, v, by omega, htvrs, hvalsOk, hrun, htvr⟩

/-- **Unconditional Clock-Bounded Generic Entry Backward Soundness for any `root < P.size`
(`ptrEq`-Free, `genParamsEntryFor_backward_sound_noPtrEq`)**. -/
theorem genParamsEntryFor_backward_sound_noPtrEq
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    (hwraps : (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = [])
    {root : FunId} {fd : Fun}
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName root)) []
      (qualifyExprF F (genParamsEntryFor P cert root).body))
    {depth : Nat} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world depth (qualified (genParamsEntryName root)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (k : Nat) (v : Fir.Val),
      k ≤ depth ∧
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      evalCall P k root args = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn root).ret) v r := by
  obtain ⟨args, ws, h1, k, v, hk, htvrs, hvalsOk, hev, htvr⟩ :=
    genParamsEntryFor_backward_sound_N fc lw hcore hcert hrw hfun hsz hParamsOk hentry
      (ptrEqClockBudget_of_wraps_nil h' hwraps) ev
  exact ⟨args, ws, h1, k, v, by omega, htvrs, hvalsOk, hev, htvr⟩

/-- **Unbounded Generic Structured-Parameter Entry Backward Soundness for any `root < P.size`
(`genParamsEntryFor_backward_sound`)**: works on ANY `ShapeCert` program (including programs with
`P.exports = []` whose structured root uses `.data d`, `.enum ind`, `.irr`, `.word`, `.natLt`,
and `.nat` parameters). -/
theorem genParamsEntryFor_backward_sound
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {root : FunId} {fd : Fun}
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName root)) []
      (qualifyExprF F (genParamsEntryFor P cert root).body))
    {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (genParamsEntryName root)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (k : Nat) (v : Fir.Val),
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      evalCall P k root args = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn root).ret) v r := by
  obtain ⟨depth, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  obtain ⟨args, ws, h1, _, _, htvrs, hvalsOk, _, evRoot⟩ :=
    genParamsEntryFor_eval_root_N fc hcert hrw hsz hParamsOk hentry evN
  have hchk := TypedBackward.coreProgram_checked hcore
  have hParEq : (cert.fn root).params = (fd.params.map Prod.fst).map (cert.fn root).var :=
    paramsOk_eq_map_pe (hchk.funs root fd hfun).1
  have hMapEq : (cert.fn root).params.map (repOf P cert (scanFeatures P)) =
      ((fd.params.map Prod.fst).map fun x =>
        repOf P cert (scanFeatures P) ((cert.fn root).var x)) := by
    rw [hParEq, List.map_map]; rfl
  rw [hMapEq] at htvrs
  obtain ⟨k, v, hrun, htvr⟩ :=
    typed_backward_sound fc lw hcore hfun hsz htvrs hvalsOk evRoot.toEvalFn
  exact ⟨args, ws, h1, k, v, htvrs, hvalsOk, hrun, htvr⟩

/-- **Clock-Bounded Generic Structured-Parameter Entry Backward Soundness (`genParamsEntry_backward_sound_N`)**:
any accepting depth-`depth` `EvalFnN` run of `genParamsEntry P cert rootIdx` (over any valid
`GenReadersWorld` + `TypedLoweredWorld` with `PtrEqClockBudget B`) produces structured `Fir.Val`
arguments `args` satisfying `TVRs` AND `ValsOk` AND `Fir.evalCall P k root args = .ok v`
(with `k ≤ depth + B`) and `TVR`-related result `v`! -/
theorem genParamsEntry_backward_sound_N
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {rootIdx : Nat} {root : FunId} {fd : Fun}
    (hroot : P.exports[rootIdx]? = some root)
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName rootIdx)) []
      (qualifyExprF F (genParamsEntry P cert rootIdx).body))
    {depth B : Nat} {h' : Heap F} {r : SourceValue F}
    (hbud : PtrEqClockBudget P cert sched h' (some B))
    (ev : EvalFnN world depth (qualified (genParamsEntryName rootIdx)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (k : Nat) (v : Fir.Val),
      k ≤ depth + B ∧
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      evalCall P k root args = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn root).ret) v r := by
  obtain ⟨args, ws, h1, dRoot, hlt, htvrs, hvalsOk, _, evRoot⟩ :=
    genParamsEntry_eval_root_N fc hcert hrw hroot hParamsOk hentry ev
  have hchk := TypedBackward.coreProgram_checked hcore
  have hParEq : (cert.fn root).params = (fd.params.map Prod.fst).map (cert.fn root).var :=
    paramsOk_eq_map_pe (hchk.funs root fd hfun).1
  have hMapEq : (cert.fn root).params.map (repOf P cert (scanFeatures P)) =
      ((fd.params.map Prod.fst).map fun x =>
        repOf P cert (scanFeatures P) ((cert.fn root).var x)) := by
    rw [hParEq, List.map_map]; rfl
  rw [hMapEq] at htvrs
  obtain ⟨k, v, hk, hrun, htvr⟩ :=
    typed_backward_sound_bounded fc lw hcore hfun hsz hbud htvrs hvalsOk evRoot
  exact ⟨args, ws, h1, k, v, by omega, htvrs, hvalsOk, hrun, htvr⟩

/-- **Unconditional Clock-Bounded Generic Structured-Parameter Entry Backward Soundness
(`ptrEq`-Free, `k ≤ depth`)**. -/
theorem genParamsEntry_backward_sound_noPtrEq
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    (hwraps : (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = [])
    {rootIdx : Nat} {root : FunId} {fd : Fun}
    (hroot : P.exports[rootIdx]? = some root)
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName rootIdx)) []
      (qualifyExprF F (genParamsEntry P cert rootIdx).body))
    {depth : Nat} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world depth (qualified (genParamsEntryName rootIdx)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (k : Nat) (v : Fir.Val),
      k ≤ depth ∧
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      evalCall P k root args = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn root).ret) v r := by
  obtain ⟨args, ws, h1, k, v, hk, htvrs, hvalsOk, hev, htvr⟩ :=
    genParamsEntry_backward_sound_N fc lw hcore hcert hrw hroot hfun hsz hParamsOk hentry
      (ptrEqClockBudget_of_wraps_nil h' hwraps) ev
  exact ⟨args, ws, h1, k, v, by omega, htvrs, hvalsOk, hev, htvr⟩

/-- **Headline Unbounded Generic Structured-Parameter Entry Backward Soundness
(`genParamsEntry_backward_sound`)**: any accepting `EvalFn` run of `genParamsEntry P cert rootIdx`
(over any valid `GenReadersWorld` + `TypedLoweredWorld`) produces structured `Fir.Val` arguments
`args` satisfying `TVRs` AND `ValsOk` AND `Fir.evalCall P k root args = .ok v` with `TVR`-related
result `v`! -/
theorem genParamsEntry_backward_sound
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hcert : genCertOk P cert = true)
    (hrw : GenReadersWorld world P cert)
    {rootIdx : Nat} {root : FunId} {fd : Fun}
    (hroot : P.exports[rootIdx]? = some root)
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : WorldHasFn world (qualified (genParamsEntryName rootIdx)) []
      (qualifyExprF F (genParamsEntry P cert rootIdx).body))
    {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (genParamsEntryName rootIdx)) [] [] r h') :
    ∃ (args : List Fir.Val) (ws : List (SourceValue F)) (h1 : Heap F) (k : Nat) (v : Fir.Val),
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      ValsOk cert dummyEnc (cert.fn root).params args ∧
      evalCall P k root args = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn root).ret) v r := by
  obtain ⟨depth, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  obtain ⟨args, ws, h1, _, _, htvrs, hvalsOk, _, evRoot⟩ :=
    genParamsEntry_eval_root_N fc hcert hrw hroot hParamsOk hentry evN
  have hchk := TypedBackward.coreProgram_checked hcore
  have hParEq : (cert.fn root).params = (fd.params.map Prod.fst).map (cert.fn root).var :=
    paramsOk_eq_map_pe (hchk.funs root fd hfun).1
  have hMapEq : (cert.fn root).params.map (repOf P cert (scanFeatures P)) =
      ((fd.params.map Prod.fst).map fun x =>
        repOf P cert (scanFeatures P) ((cert.fn root).var x)) := by
    rw [hParEq, List.map_map]; rfl
  rw [hMapEq] at htvrs
  obtain ⟨k, v, hrun, htvr⟩ :=
    typed_backward_sound fc lw hcore hfun hsz htvrs hvalsOk evRoot.toEvalFn
  exact ⟨args, ws, h1, k, v, htvrs, hvalsOk, hrun, htvr⟩

end GenBackwardSound

/-! ### Section 9.5: Generic Forward Completeness (`genReadExpr_forward`, `genDataReader_forward`, `genParamsEntry_forward`) -/

section GenForwardSound

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem getElem?_of_drop_cons {stream rest : List Nat} {pos x : Nat}
    (h : stream.drop pos = x :: rest) :
    stream[pos]? = some x ∧ stream.drop (pos + 1) = rest := by
  constructor
  · have h0 := List.getElem?_drop (xs := stream) (i := pos) (j := 0)
    rw [h] at h0
    simpa using h0.symm
  · have h1 := List.drop_drop (l := stream) (i := 1) (j := pos)
    rw [h] at h1
    simpa [Nat.add_comm] using h1.symm

omit [Field F] [DecidableEq F] in
private theorem drop_of_drop_append {stream a rest : List Nat} {pos : Nat}
    (h : stream.drop pos = a ++ rest) :
    stream.drop (pos + a.length) = rest := by
  have h1 := List.drop_drop (l := stream) (i := a.length) (j := pos)
  rw [h, List.drop_left] at h1
  simpa [Nat.add_comm] using h1.symm

omit [Field F] [DecidableEq F] in
private theorem u32Bytes_pack {n : Nat} (hn : n < 2 ^ 32) :
    U32.pack (n % 256) ((n / 256) % 256) ((n / 65536) % 256) ((n / 16777216) % 256) = n := by
  unfold U32.pack; omega

omit [Field F] [DecidableEq F] in
private theorem u64Bytes_pack {n : Nat} (hn : n < 2 ^ 64) :
    U64.pack
      (n % 256) ((n / 256) % 256) ((n / 65536) % 256) ((n / 16777216) % 256)
      ((n / 4294967296) % 256) ((n / 1099511627776) % 256)
      ((n / 281474976710656) % 256) ((n / 72057594037927936) % 256) = n := by
  unfold U64.pack; omega

omit [Field F] [DecidableEq F] in
private theorem findKeyIdxAux_of_mem_nodup {k : CtorKey} :
    ∀ (start : Nat) (ks : List CtorKey), ks.Nodup → k ∈ ks →
      ∃ j < ks.length, findKeyIdxAux k start ks = some (start + j) ∧ ks[j]? = some k
  | _, [], _, hm => by cases hm
  | start, k0 :: rest, hnd, hm => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨0, Nat.zero_lt_succ _, by simp [findKeyIdxAux], rfl⟩
    · have hne : (k0 == k) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hm'))
      obtain ⟨j, hlt, hfind, hget⟩ := findKeyIdxAux_of_mem_nodup (start + 1) rest hnd.2 hm'
      refine ⟨j + 1, Nat.succ_lt_succ hlt, ?_, hget⟩
      simp only [findKeyIdxAux, hne, Bool.false_eq_true, ↓reduceIte]
      simpa [Nat.add_comm, Nat.add_left_comm] using hfind

omit [Field F] [DecidableEq F] in
private theorem findKeyIdx?_of_mem_nodup {k : CtorKey} {ks : List CtorKey}
    (hnd : ks.Nodup) (hm : k ∈ ks) :
    ∃ tag < ks.length, findKeyIdx? k ks = some tag ∧ ks[tag]? = some k := by
  obtain ⟨j, hlt, hfind, hget⟩ := findKeyIdxAux_of_mem_nodup 0 ks hnd hm
  exact ⟨j, hlt, by simpa [findKeyIdx?] using hfind, hget⟩

omit [Field F] [DecidableEq F] in
private theorem findDataCtorAux_of_mem_nodup {k : CtorKey} {fl : List Shape} :
    ∀ (start : Nat) (ctors : List (CtorKey × List Shape)),
      (ctors.map Prod.fst).Nodup → (k, fl) ∈ ctors →
      ∃ j < ctors.length,
        findDataCtorAux k start ctors = some (start + j, fl) ∧ ctors[j]? = some (k, fl)
  | _, [], _, hm => by cases hm
  | start, (k0, fl0) :: rest, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with hEq | hm'
    · injection hEq with hkEq hflEq
      subst hkEq; subst hflEq
      exact ⟨0, Nat.zero_lt_succ _, by simp [findDataCtorAux], rfl⟩
    · have hmemK : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(k, fl), hm', rfl⟩
      have hne : (k0 == k) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hmemK))
      obtain ⟨j, hlt, hfind, hget⟩ := findDataCtorAux_of_mem_nodup (start + 1) rest hnd.2 hm'
      refine ⟨j + 1, Nat.succ_lt_succ hlt, ?_, hget⟩
      simp only [findDataCtorAux, hne, Bool.false_eq_true, ↓reduceIte]
      simpa [Nat.add_comm, Nat.add_left_comm] using hfind

omit [Field F] [DecidableEq F] in
private theorem findDataCtor?_of_mem_nodup {k : CtorKey} {fl : List Shape}
    {ctors : List (CtorKey × List Shape)}
    (hnd : (ctors.map Prod.fst).Nodup) (hm : (k, fl) ∈ ctors) :
    ∃ tag < ctors.length,
      findDataCtor? k ctors = some (tag, fl) ∧ ctors[tag]? = some (k, fl) := by
  obtain ⟨j, hlt, hfind, hget⟩ := findDataCtorAux_of_mem_nodup 0 ctors hnd hm
  exact ⟨j, hlt, by simpa [findDataCtor?] using hfind, hget⟩

omit [Field F] [DecidableEq F] in
private theorem eq_of_mem_nodup_fst {α β : Type} {k : α} {v1 v2 : β} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup → (k, v1) ∈ l → (k, v2) ∈ l → v1 = v2
  | [], _, h1, _ => by cases h1
  | (a, b) :: rest, hnd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · injection h1' with _ e1; injection h2' with _ e2; exact e1.trans e2.symm
    · injection h1' with hk _; subst hk
      exact absurd (List.mem_map.mpr ⟨(k, v2), h2', rfl⟩) hnd.1
    · injection h2' with hk _; subst hk
      exact absurd (List.mem_map.mpr ⟨(k, v1), h1', rfl⟩) hnd.1
    · exact eq_of_mem_nodup_fst hnd.2 h1' h2'

private theorem evalExpr_assertEq_refl_fwd {world : World F} {locals : Environment F Nat}
    {a : Aiur.Assertion} {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {v : SourceValue F}
    (hpf : v.pointerFree = true)
    (ev1 : EvalExpr world [] locals e1 h v h)
    (ev2 : EvalExpr world [] locals e2 h v h) :
    EvalExpr world [] locals (.builtin (.assertEq a) [e1, e2]) h (.tuple []) h :=
  EvalExpr.builtin (.cons ev1 (.cons ev2 .nil)) (by simp [Builtin.apply, Aiur.evalAssertEq, hpf])

private theorem evalExpr_add_nat_fwd {world : World F} {locals : Environment F Nat}
    {x : String} {pos k : Nat} {h : Heap F}
    (hl : locals.find? (·.1 == x) = some (x, .field (pos : F))) :
    EvalExpr world [] locals (.binary .add (.var x) (.literal (k : F))) h
      (.field ((pos + k : Nat) : F)) h :=
  EvalExpr.binary (EvalExpr.var hl) EvalExpr.literal
    (by simp only [evalBinOp, Nat.cast_add])

private theorem evalExpr_mulAdd_fwd {world : World F} {locals : Environment F Nat}
    {x : String} {e : Aiur.Generic.Expr F} {a c b : F} {h : Heap F}
    (hl : locals.find? (·.1 == x) = some (x, .field a))
    (ev : EvalExpr world [] locals e h (.field b) h) :
    EvalExpr world [] locals (.binary .add (.var x) (.binary .mul (.literal c) e)) h
      (.field (a + c * b)) h := by
  have evMul : EvalExpr world [] locals (.binary .mul (.literal c) e) h (.field (c * b)) h :=
    EvalExpr.binary EvalExpr.literal ev (by simp [evalBinOp])
  exact EvalExpr.binary (EvalExpr.var hl) evMul (by simp [evalBinOp])

private theorem selectArm_literal_zipIdx_fwd {α : Type} {world : World F} {h : Heap F}
    (fc : FieldCompatible64 F) (f : α → Nat → Option Lower.Expr) :
    ∀ (start : Nat) (ls : List α) (j : Nat) (a : α) (body : Lower.Expr),
      start + ls.length ≤ natLimit →
      (∀ x ∈ ls, ∀ i, (f x i).isSome = true) →
      ls[j]? = some a →
      f a (start + j) = some body →
      SourceSemantics.selectArm world [] h (.field ((start + j : Nat) : F))
        (List.map (fun (arm : Lower.Pat × Lower.Expr) =>
            (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) arm.1,
             Aiur.Generic.Expr.map (Nat.cast : Nat → F) arm.2))
          (List.map (fun (arm : Lower.Pat × Lower.Expr) => (qualifyPat arm.1, qualifyExpr arm.2))
            ((ls.zipIdx start).filterMap fun (x, i) =>
              (f x i).map fun b => (Aiur.Generic.Pattern.literal i, b)))) =
        .ok (some ([], qualifyExprF F body))
  | _, [], _, _, _, _, _, hj, _ => by simp at hj
  | start, x0 :: rest, 0, a, body, _, _, hj, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [Nat.add_zero] at hf ⊢
    simp only [List.zipIdx_cons, List.filterMap_cons, hf, Option.map_some, List.map_cons,
      qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm, World.matchPattern,
      matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      qualifyExprF]
  | start, x0 :: rest, j + 1, a, body, hLen, hSome, hj, hf => by
    simp only [List.getElem?_cons_succ] at hj
    have h0Some := hSome x0 List.mem_cons_self start
    cases hf0 : f x0 start with
    | none => rw [hf0] at h0Some; cases h0Some
    | some b0 =>
      have hltJ : j < rest.length := (List.getElem?_eq_some_iff.mp hj).1
      have hne : (start : F) ≠ ((start + (j + 1) : Nat) : F) := by
        intro heq
        have hEqNat : start = start + (j + 1) :=
          fc.natCast_inj56
            (by simp only [List.length_cons] at hLen; omega)
            (by simp only [List.length_cons] at hLen; omega)
            heq
        omega
      simp only [List.zipIdx_cons, List.filterMap_cons, hf0, Option.map_some, List.map_cons,
        qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm, World.matchPattern,
        matchPatternWith, Aiur.Pattern.bindings, hne, ↓reduceIte, bind, Except.bind, pure,
        Except.pure]
      have hih := selectArm_literal_zipIdx_fwd (world := world) (h := h) fc f (start + 1) rest j a body
        (by simp only [List.length_cons] at hLen; omega)
        (fun x hx => hSome x (List.mem_cons_of_mem _ hx))
        hj
        (by simpa [Nat.add_comm, Nat.add_left_comm] using hf)
      simpa [Nat.add_comm, Nat.add_left_comm] using hih

/-! #### Scalar & Word Stream Reader Forward Evaluation -/

private theorem genCheckU56_fwd {world : World F} {P : Program} {cert : ShapeCert}
    (hfwd : GenReadersFwdWorld world P cert)
    {n : Nat} (hn : n < natLimit) (h : Heap F) :
    EvalFn world (qualified genCheckU56Name) [.field (n : F)] h (.field (n : F)) h := by
  have hprep := hfwd.checkU56 [(n : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genCheckU56Body, seqE, letE, callE, vE, litE, addE,
    qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Nat.cast_zero]
  have hqU8s : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := by decide
  have hqU8 : qualifyName "UInt8::from_field" = "UInt8::from_field" := by decide
  rw [hqU8s, hqU8]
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
  have evX : SourceSemantics.EvalExpr world [] [("x", .field (n : F))]
      (.var "x") h (.field (n : F)) h := SourceSemantics.EvalExpr.var rfl
  let cBytes : Constant F :=
    .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
            .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (0 : F)]
  have hT : world.typed (Aiur.Generic.Ty.subst [] (.array .field 8)).toCore cBytes = true := by
    simpa [Ty.subst, cBytes] using
      hfwd.typedBytes8 (a0 : F) (a1 : F) (a2 : F) (a3 : F) (a4 : F) (a5 : F) (a6 : F) (0 : F)
  have evHint : SourceSemantics.EvalExpr world [] [("x", .field (n : F))]
      (.hint (.array .field 8) (.var "x") "bytes_le") h
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
               .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (0 : F)]) h := by
    simpa [cBytes, Constant.toValue, Value.mapAddress] using
      SourceSemantics.EvalExpr.hint (t := .array .field 8) (channel := "bytes_le")
        (value := cBytes) evX hT
  refine EvalExpr.letValue evHint
    (bindings := [("b0", .field (a0 : F)), ("b1", .field (a1 : F)), ("b2", .field (a2 : F)),
                  ("b3", .field (a3 : F)), ("b4", .field (a4 : F)), ("b5", .field (a5 : F)),
                  ("b6", .field (a6 : F)), ("b7", .field (0 : F))])
    (by simp [World.matchPattern, matchPatternWith, matchListWith]) ?_
  simp only [List.cons_append, List.nil_append]
  -- UInt8::from_fields(b0, b1)
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) .nil))
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hfwd.u8_from_fields_fwd a0 a1 h ha0 ha1))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  -- UInt8::from_fields(b2, b3)
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) .nil))
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hfwd.u8_from_fields_fwd a2 a3 h ha2 ha3))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  -- UInt8::from_fields(b4, b5)
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) .nil))
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hfwd.u8_from_fields_fwd a4 a5 h ha4 ha5))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  -- UInt8::from_field(b6)
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hfwd.u8_from_field_fwd a6 h ha6))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  -- assertEq(b7, 0)
  refine EvalExpr.letValue
    (evalExpr_assertEq_refl_fwd (v := .field (0 : F)) (by simp [Value.pointerFree])
      (EvalExpr.var rfl) EvalExpr.literal)
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  -- let rec = ...
  have evRec : SourceSemantics.EvalExpr world []
      ([("b0", .field (a0 : F)), ("b1", .field (a1 : F)), ("b2", .field (a2 : F)),
        ("b3", .field (a3 : F)), ("b4", .field (a4 : F)), ("b5", .field (a5 : F)),
        ("b6", .field (a6 : F)), ("b7", .field (0 : F)), ("x", .field (n : F))])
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
    exact evalExpr_mulAdd_fwd rfl (evalExpr_mulAdd_fwd rfl (evalExpr_mulAdd_fwd rfl
      (evalExpr_mulAdd_fwd rfl (evalExpr_mulAdd_fwd rfl (evalExpr_mulAdd_fwd rfl
        (EvalExpr.var rfl))))))
  refine EvalExpr.letValue evRec
    (bindings := [("rec", .field (n : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  -- assertEq(rec, x); x
  refine EvalExpr.letValue
    (evalExpr_assertEq_refl_fwd (v := .field (n : F)) (by simp [Value.pointerFree])
      (EvalExpr.var rfl) (EvalExpr.var rfl))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact EvalExpr.var rfl

private theorem genReadU8_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {pos n : Nat} (hAt : stream[pos]? = some n) (hn : n < 256) (h : Heap F) :
    EvalFn world (qualified genReadU8Name) [.field (pos : F)] h (.field (n : F)) h := by
  have hprep := hfwd.readU8 [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genReadU8Body, letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, qualifyName_genReadRaw]
  have hqU8 : qualifyName "UInt8::from_field" = "UInt8::from_field" := by decide
  rw [hqU8]
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hStream pos n h hAt))
    (bindings := [("x", .field (n : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hfwd.u8_from_field_fwd n h hn))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact EvalExpr.var rfl

private theorem genReadU16_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {pos n : Nat} (hAt : stream[pos]? = some n) (hn : n < 65536) (h : Heap F) :
    EvalFn world (qualified genReadU16Name) [.field (pos : F)] h (.field (n : F)) h := by
  have hprep := hfwd.readU16 [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genReadU16Body, letE, seqE, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
    qualifyPat, qualifyTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    qualifyName_genReadRaw]
  have hqU8s : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := by decide
  rw [hqU8s]
  let a0 := n % 256
  let a1 := (n / 256) % 256
  have ha0 : a0 < 256 := Nat.mod_lt _ (by omega)
  have ha1 : a1 < 256 := Nat.mod_lt _ (by omega)
  have hRecompNat : a0 + 256 * a1 = n := by dsimp only [a0, a1]; omega
  have hRecompF : (a0 : F) + ((256 : Nat) : F) * (a1 : F) = (n : F) := by
    rw [← hRecompNat]; push_cast; ring
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hStream pos n h hAt))
    (bindings := [("x", .field (n : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  have evX : SourceSemantics.EvalExpr world [] [("x", .field (n : F)), ("pos", .field (pos : F))]
      (.var "x") h (.field (n : F)) h := SourceSemantics.EvalExpr.var rfl
  let cBytes : Constant F :=
    .tuple [.field (a0 : F), .field (a1 : F), .field (0 : F), .field (0 : F),
            .field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F)]
  have hT : world.typed (Aiur.Generic.Ty.subst [] (.array .field 8)).toCore cBytes = true := by
    simpa [Ty.subst, cBytes] using
      hfwd.typedBytes8 (a0 : F) (a1 : F) (0 : F) (0 : F) (0 : F) (0 : F) (0 : F) (0 : F)
  have evHint : SourceSemantics.EvalExpr world [] [("x", .field (n : F)), ("pos", .field (pos : F))]
      (.hint (.array .field 8) (.var "x") "bytes_le") h
      (.tuple [.field (a0 : F), .field (a1 : F), .field (0 : F), .field (0 : F),
               .field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F)]) h := by
    simpa [cBytes, Constant.toValue, Value.mapAddress] using
      SourceSemantics.EvalExpr.hint (t := .array .field 8) (channel := "bytes_le")
        (value := cBytes) evX hT
  refine EvalExpr.letValue evHint
    (bindings := [("b0", .field (a0 : F)), ("b1", .field (a1 : F))])
    (by simp [World.matchPattern, matchPatternWith, matchListWith]) ?_
  simp only [List.cons_append, List.nil_append]
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) .nil))
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hfwd.u8_from_fields_fwd a0 a1 h ha0 ha1))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  have evRec : SourceSemantics.EvalExpr world []
      [("b0", .field (a0 : F)), ("b1", .field (a1 : F)),
       ("x", .field (n : F)), ("pos", .field (pos : F))]
      (.binary .add (.var "b0") (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1")))
      h (.field (n : F)) h := by
    rw [← hRecompF]
    exact evalExpr_mulAdd_fwd rfl (EvalExpr.var rfl)
  refine EvalExpr.letValue evRec
    (bindings := [("rec", .field (n : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (evalExpr_assertEq_refl_fwd (v := .field (n : F)) (by simp [Value.pointerFree])
      (EvalExpr.var rfl) (EvalExpr.var rfl))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact EvalExpr.var rfl

private theorem genReadU56_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {pos n : Nat} (hAt : stream[pos]? = some n) (hn : n < natLimit) (h : Heap F) :
    EvalFn world (qualified genReadU56Name) [.field (pos : F)] h (.field (n : F)) h := by
  have hprep := hfwd.readU56 [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genReadU56Body, letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, qualifyName_genReadRaw,
    qualifyName_genCheckU56]
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hStream pos n h hAt))
    (bindings := [("x", .field (n : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
    (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
      genCheckU56_fwd hfwd hn h)

private theorem genReadNatLt_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {pos b n : Nat} (hAt : stream[pos]? = some n) (hn : n < b) (hb : b ≤ natLimit)
    (h : Heap F) :
    EvalFn world (qualified genReadNatLtName) [.field (pos : F), .field (b : F)] h
      (.field (n : F)) h := by
  have hprep := hfwd.readNatLt [(pos : F), (b : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genReadNatLtBody, letE, seqE, callE, vE, litE, subE, qualifyExprF, qualifyExpr,
    qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    qualifyName_genReadU56, qualifyName_genCheckU56, Nat.cast_one]
  let m := b - 1 - n
  have hm : m < natLimit := by omega
  have hDiffF : (b : F) - (n : F) - 1 = (m : F) := by
    have hNat : n + 1 + m = b := by omega
    have hF : ((n + 1 + m : Nat) : F) = (b : F) := congrArg (Nat.cast : Nat → F) hNat
    push_cast at hF
    rw [← hF]; ring
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        genReadU56_fwd hfwd hStream hAt (lt_of_lt_of_le hn hb) h))
    (bindings := [("x", .field (n : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  have evSub : SourceSemantics.EvalExpr world []
      [("x", .field (n : F)), ("pos", .field (pos : F)), ("bound", .field (b : F))]
      (.binary .sub (.binary .sub (.var "bound") (.var "x")) (.literal (1 : F))) h
      (.field (m : F)) h :=
    EvalExpr.binary
      (EvalExpr.binary (EvalExpr.var rfl) (EvalExpr.var rfl) (by simp only [evalBinOp]; rfl))
      EvalExpr.literal
      (by simp only [evalBinOp, hDiffF])
  refine EvalExpr.letValue evSub
    (bindings := [("d", .field (m : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        genCheckU56_fwd hfwd hm h))
    (bindings := []) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact EvalExpr.var rfl

private theorem genReadU32_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream rest : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    (hw : certUsesW32 P cert = true)
    {pos n : Nat} (hn : n < 2 ^ 32)
    (hDrop : stream.drop pos = genU32Bytes n ++ rest) (h : Heap F) :
    ∃ w : SourceValue F,
      TypedGadgets.isU32Val n w ∧
      EvalFn world (qualified genReadU32Name) [.field (pos : F)] h w h := by
  obtain ⟨hFn, hFF⟩ := hfwd.readU32 hw
  obtain ⟨hAt0, hD1⟩ := getElem?_of_drop_cons (by simpa [genU32Bytes] using hDrop)
  obtain ⟨hAt1, hD2⟩ := getElem?_of_drop_cons hD1
  obtain ⟨hAt2, hD3⟩ := getElem?_of_drop_cons hD2
  obtain ⟨hAt3, _⟩ := getElem?_of_drop_cons hD3
  let b0 := n % 256
  let b1 := (n / 256) % 256
  let b2 := (n / 65536) % 256
  let b3 := (n / 16777216) % 256
  let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hw32 : TypedGadgets.isU32Val n w :=
    ⟨b0, b1, b2, b3, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), (u32Bytes_pack hn).symm, rfl⟩
  refine ⟨w, hw32, ?_⟩
  have hprep := hFn [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genReadU32Body, letE, callE, vE, litE, addE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, qualifyName_genReadRaw]
  have hq32 : qualifyName "UInt32::from_fields" = "UInt32::from_fields" := by decide
  rw [hq32]
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hStream pos b0 h hAt0))
    (bindings := [("b0", .field (b0 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hStream (pos + 1) b1 h hAt1))
    (bindings := [("b1", .field (b1 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 2) b2 h (by simpa [Nat.add_assoc] using hAt2)))
    (bindings := [("b2", .field (b2 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 3) b3 h (by simpa [Nat.add_assoc] using hAt3)))
    (bindings := [("b3", .field (b3 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact EvalExpr.call
    (.cons (EvalExpr.array (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl)
      (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) .nil))))) .nil)
    (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
      hFF n w h hw32)

private theorem genReadU64_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {stream rest : List Nat}
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    (hw : certUsesW64 P cert = true)
    {pos n : Nat} (hn : n < 2 ^ 64)
    (hDrop : stream.drop pos = genU64Bytes n ++ rest) (h : Heap F) :
    ∃ w : SourceValue F,
      Gadgets.isU64Val n w ∧
      EvalFn world (qualified genReadU64Name) [.field (pos : F)] h w h := by
  obtain ⟨hFn, hFF⟩ := hfwd.readU64 hw
  obtain ⟨hAt0, hD1⟩ := getElem?_of_drop_cons (by simpa [genU64Bytes] using hDrop)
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
  have hw64 : Gadgets.isU64Val n w :=
    ⟨b0, b1, b2, b3, b4, b5, b6, b7,
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), (u64Bytes_pack hn).symm, rfl⟩
  refine ⟨w, hw64, ?_⟩
  have hprep := hFn [(pos : F)] rfl
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genReadU64Body, letE, callE, vE, litE, addE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, qualifyName_genReadRaw]
  have hq64 : qualifyName "UInt64::from_fields" = "UInt64::from_fields" := by decide
  rw [hq64]
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (EvalExpr.var rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hStream pos b0 h hAt0))
    (bindings := [("b0", .field (b0 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        hStream (pos + 1) b1 h hAt1))
    (bindings := [("b1", .field (b1 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 2) b2 h (by simpa [Nat.add_assoc] using hAt2)))
    (bindings := [("b2", .field (b2 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 3) b3 h (by simpa [Nat.add_assoc] using hAt3)))
    (bindings := [("b3", .field (b3 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 4) b4 h (by simpa [Nat.add_assoc] using hAt4)))
    (bindings := [("b4", .field (b4 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 5) b5 h (by simpa [Nat.add_assoc] using hAt5)))
    (bindings := [("b5", .field (b5 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 6) b6 h (by simpa [Nat.add_assoc] using hAt6)))
    (bindings := [("b6", .field (b6 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  refine EvalExpr.letValue
    (EvalExpr.call (.cons (evalExpr_add_nat_fwd rfl) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol, Nat.add_assoc] using
        hStream (pos + 7) b7 h (by simpa [Nat.add_assoc] using hAt7)))
    (bindings := [("b7", .field (b7 : F))]) (by simp [World.matchPattern, matchPatternWith]) ?_
  exact EvalExpr.call
    (.cons (EvalExpr.array (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl)
      (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl)
        (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) .nil))))))))) .nil)
    (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
      hFF n w h hw64)

/-! #### Field Boxing & Entry-Arg Forward Evaluation Helpers -/

private theorem evalArgs_genFieldArgs_fwd {world : World F} {P : Program}
    {cert : ShapeCert} {d : Nat} {locals : Environment F Nat} :
    ∀ (fl : List Shape) (off : Nat) {fs : List Fir.Val} {ws : List (SourceValue F)}
      {h : Heap F},
      TVRs P cert (scanFeatures P) h (fl.map (repOf P cert (scanFeatures P))) fs ws →
      (∀ j w, ws[j]? = some w →
        locals.find? (·.1 == genFieldVar (off + j)) = some (genFieldVar (off + j), w)) →
      ∃ (ws' : List (SourceValue F)) (h' : Heap F),
        Heap.Extends h h' ∧
        TVRDataFields P cert (scanFeatures P) h' d fl fs ws' ∧
        EvalArgs world [] locals
          ((fl.zipIdx off).map fun (sh, j) =>
            qualifyExprF F (wrapStore
              (dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh))
              (vE (genFieldVar j))))
          h ws' h'
  | [], _, [], [], h, .nil, _ => ⟨[], h, Heap.Extends.refl _, .nil, .nil⟩
  | sh :: rest, off, v :: fs, w :: ws, h, .cons hHead hTail, hLook => by
    simp only [List.zipIdx_cons, List.map_cons]
    have hFind0 : locals.find? (·.1 == genFieldVar off) = some (genFieldVar off, w) := by
      simpa [Nat.add_zero] using hLook 0 w rfl
    have hLookRest : ∀ j w', ws[j]? = some w' →
        locals.find? (·.1 == genFieldVar ((off + 1) + j)) = some (genFieldVar ((off + 1) + j), w') := by
      intro j w' hj
      have := hLook (j + 1) w' hj
      simpa [Nat.add_comm, Nat.add_left_comm] using this
    cases hPtr : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) with
    | false =>
      obtain ⟨ws', h', ext, hFields, evTail⟩ :=
        evalArgs_genFieldArgs_fwd rest (off + 1) hTail hLookRest
      refine ⟨w :: ws', h', ext, .consInline hPtr (hHead.extend ext) hFields, ?_⟩
      refine EvalArgs.cons ?_ evTail
      simp only [wrapStore, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map]
      exact EvalExpr.var hFind0
    | true =>
      let hm := h ++ [w]
      have ext0m : Heap.Extends h hm := Heap.Extends.snoc h w
      have hAt : hm[h.length]? = some w := by
        simp [hm]
      obtain ⟨ws', h', extm, hFields, evTail⟩ :=
        evalArgs_genFieldArgs_fwd rest (off + 1) (hTail.extend ext0m) hLookRest
      refine ⟨.ptr w.type h.length :: ws', h', ext0m.trans extm,
        .consPtr hPtr (extm.getElem?_eq hAt) (hHead.extend (ext0m.trans extm)) hFields, ?_⟩
      refine EvalArgs.cons ?_ evTail
      simp only [wrapStore, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact EvalExpr.store (EvalExpr.var hFind0)

private theorem evalArgs_genEntryArgs_fwd {world : World F} {locals : Environment F Nat} :
    ∀ (ws : List (SourceValue F)) (off : Nat) (h : Heap F),
      (∀ j w, ws[j]? = some w →
        locals.find? (·.1 == genFieldVar (off + j)) = some (genFieldVar (off + j), w)) →
      EvalArgs world [] locals
        ((List.range ws.length).map fun j => .var (genFieldVar (off + j))) h ws h
  | [], _, _, _ => .nil
  | w :: rest, off, h, hLook => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hFind0 : locals.find? (·.1 == genFieldVar (off + 0)) = some (genFieldVar (off + 0), w) :=
      hLook 0 w rfl
    have hTailEq :
        (List.map ((fun j => (Aiur.Generic.Expr.var (genFieldVar (off + j)) : Aiur.Generic.Expr F)) ∘ Nat.succ)
          (List.range rest.length)) =
        ((List.range rest.length).map fun j => (Aiur.Generic.Expr.var (genFieldVar ((off + 1) + j)) : Aiur.Generic.Expr F)) := by
      apply List.map_congr_left
      intro j _
      simp [Nat.add_comm, Nat.add_left_comm]
    rw [hTailEq]
    have hLookRest : ∀ j w', rest[j]? = some w' →
        locals.find? (·.1 == genFieldVar ((off + 1) + j)) = some (genFieldVar ((off + 1) + j), w') := by
      intro j w' hj
      have := hLook (j + 1) w' hj
      simpa [Nat.add_comm, Nat.add_left_comm] using this
    exact .cons (EvalExpr.var hFind0) (evalArgs_genEntryArgs_fwd rest (off + 1) h hLookRest)

/-! #### Mutual Structural Forward Simulation (`genReadExpr_forward`, `genDataReader_forward`, `genParamsEntry_forward`) -/

mutual

private theorem genReadExpr_forward_aux
    {world : World F} {P : Program} {cert : ShapeCert} {stream : List Nat}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {sh : Shape} (v : Fir.Val)
    (hValOk : ValOk cert dummyEnc sh v)
    (hFit : GenValFit P cert sh v)
    (hsh : genShapeOk P cert sh = true)
    (hw32 : repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    {locals : Environment F Nat} {posVar : String} {pos : Nat} {rest : List Nat}
    (hPosLook : locals.find? (·.1 == posVar) = some (posVar, .field (pos : F)))
    (hDrop : stream.drop pos = encodeGenVal P cert sh v ++ rest)
    (h : Heap F) :
    ∃ (w : SourceValue F) (h' : Heap F),
      Heap.Extends h h' ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) sh) v w ∧
      EvalExpr world [] locals (qualifyExprF F (genReadExpr P cert sh posVar)) h
        (.tuple [w, .field ((pos + (encodeGenVal P cert sh v).length : Nat) : F)]) h' := by
  cases sh with
  | irr =>
    cases hValOk
    simp only [encodeGenVal, List.length_nil, Nat.add_zero, genReadExpr, vE,
      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    exact ⟨.tuple [], h, Heap.Extends.refl _, .irr,
      .tuple (.cons (.tuple .nil) (.cons (EvalExpr.var hPosLook) .nil))⟩
  | nat =>
    cases hValOk with | nat n =>
    cases hFit with | nat hn =>
    simp only [encodeGenVal, repOf, List.length_singleton] at hDrop ⊢
    obtain ⟨hAt, _⟩ := getElem?_of_drop_cons (by simpa using hDrop)
    simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map, List.map, qualifyName_genReadU56]
    refine ⟨.field (n : F), h, Heap.Extends.refl _, .nat (by simp [hn]),
      .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
        (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
          genReadU56_fwd hfwd hStream hAt hn h))
        (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
  | natLt b =>
    cases hValOk with | @natLt _ n hnB =>
    cases hFit with | natLt hfit =>
    unfold genReadExpr
    dsimp only
    cases hrep : repOf P cert (scanFeatures P) (.natLt b) with
    | w32 =>
      rw [hrep] at hfit
      have hEnc : encodeGenVal P cert (.natLt b) (.lit (.nat n)) = genU32Bytes n := by
        simp [encodeGenVal, hrep]
      rw [hEnc] at hDrop ⊢
      obtain ⟨w, hw32Val, ev32⟩ := genReadU32_fwd hfwd hStream (hw32 hrep) hfit hDrop h
      simp only [genU32Bytes, List.length_cons, List.length_nil, Nat.reduceAdd,
        callE, vE, litE, addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
        qualifyName_genReadU32]
      exact ⟨w, h, Heap.Extends.refl _, .w32 hw32Val,
        .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
          (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using ev32))
          (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
    | w64 =>
      rw [hrep] at hfit
      have hEnc : encodeGenVal P cert (.natLt b) (.lit (.nat n)) = genU64Bytes n := by
        simp [encodeGenVal, hrep]
      rw [hEnc] at hDrop ⊢
      obtain ⟨w, hw64Val, ev64⟩ := genReadU64_fwd hfwd hStream (hw64 hrep) hfit hDrop h
      simp only [genU64Bytes, List.length_cons, List.length_nil, Nat.reduceAdd,
        callE, vE, litE, addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
        qualifyName_genReadU64]
      exact ⟨w, h, Heap.Extends.refl _, .w64 hw64Val,
        .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
          (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using ev64))
          (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
    | nat b' =>
      rw [hrep] at hfit
      have hb'Eq : b' = min b natLimit := by
        simp only [repOf] at hrep
        split at hrep
        · cases hrep
        · split at hrep
          · cases hrep
          · split at hrep
            · injection hrep with hEq; subst hEq; omega
            · injection hrep with hEq; subst hEq; omega
      have hEnc : encodeGenVal P cert (.natLt b) (.lit (.nat n)) = [n] := by
        simp [encodeGenVal, hrep]
      rw [hEnc] at hDrop ⊢
      obtain ⟨hAt, _⟩ := getElem?_of_drop_cons (by simpa using hDrop)
      simp only [List.length_singleton]
      by_cases hlt : b < natLimit
      · simp only [hlt, ↓reduceIte, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
          Aiur.Generic.Expr.map, List.map, qualifyName_genReadNatLt]
        exact ⟨.field (n : F), h, Heap.Extends.refl _, .nat (by rw [hb'Eq]; omega),
          .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) (.cons EvalExpr.literal .nil))
            (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
              genReadNatLt_fwd hfwd hStream hAt hnB (Nat.le_of_lt hlt) h))
            (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
      · simp only [hlt, ↓reduceIte, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
          Aiur.Generic.Expr.map, List.map, qualifyName_genReadU56]
        exact ⟨.field (n : F), h, Heap.Extends.refl _, .nat (by rw [hb'Eq]; omega),
          .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
            (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
              genReadU56_fwd hfwd hStream hAt (by omega) h))
            (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
    | irr | w8 | w16 | «enum» _ | data _ | obj =>
      exfalso
      simp only [repOf] at hrep
      split at hrep
      · cases hrep
      · split at hrep
        · cases hrep
        · split at hrep <;> cases hrep
  | word w =>
    cases hValOk with | @word _ n hn =>
    cases w with
    | w8 =>
      have hn8 : n < 256 := hn
      simp only [encodeGenVal, repOf, List.length_singleton] at hDrop ⊢
      obtain ⟨hAt, _⟩ := getElem?_of_drop_cons (by simpa using hDrop)
      simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU8]
      exact ⟨.field (n : F), h, Heap.Extends.refl _, .w8 hn8,
        .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
          (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
            genReadU8_fwd hfwd hStream hAt hn8 h))
          (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
    | w16 =>
      have hn16 : n < 65536 := hn
      simp only [encodeGenVal, repOf, List.length_singleton] at hDrop ⊢
      obtain ⟨hAt, _⟩ := getElem?_of_drop_cons (by simpa using hDrop)
      simp only [genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU16]
      exact ⟨.field (n : F), h, Heap.Extends.refl _, .w16 hn16,
        .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
          (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
            genReadU16_fwd hfwd hStream hAt hn16 h))
          (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
    | w32 =>
      have hn32 : n < 2 ^ 32 := hn
      simp only [encodeGenVal, repOf] at hDrop ⊢
      obtain ⟨w32, hw32Val, ev32⟩ := genReadU32_fwd hfwd hStream (hw32 rfl) hn32 hDrop h
      simp only [genU32Bytes, List.length_cons, List.length_nil, Nat.reduceAdd,
        genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU32]
      exact ⟨w32, h, Heap.Extends.refl _, .w32 hw32Val,
        .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
          (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using ev32))
          (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
    | w64 =>
      have hn64 : n < 2 ^ 64 := hn
      simp only [encodeGenVal, repOf] at hDrop ⊢
      obtain ⟨w64, hw64Val, ev64⟩ := genReadU64_fwd hfwd hStream (hw64 rfl) hn64 hDrop h
      simp only [genU64Bytes, List.length_cons, List.length_nil, Nat.reduceAdd,
        genReadExpr, callE, vE, litE, addE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_genReadU64]
      exact ⟨w64, h, Heap.Extends.refl _, .w64 hw64Val,
        .tuple (.cons (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
          (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using ev64))
          (.cons (evalExpr_add_nat_fwd hPosLook) .nil))⟩
  | «enum» ind =>
    cases hValOk with | @«enum» _ ks c henum hkMem =>
    simp only [genShapeOk, henum, Bool.and_eq_true, decide_eq_true_eq] at hsh
    obtain ⟨hve, hNdB, hKsLen⟩ := hsh
    have hNd : ks.Nodup := (Lower.allDistinct_iff_nodup ks).mp hNdB
    obtain ⟨tag, htagLt, hfindTag, hgetTag⟩ := findKeyIdx?_of_mem_nodup hNd hkMem
    have hEnc : encodeGenVal P cert (.enum ind) (.ctor c []) = [tag] := by
      simp [encodeGenVal, henum, hfindTag]
    rw [hEnc] at hDrop ⊢
    obtain ⟨hAt, _⟩ := getElem?_of_drop_cons (by simpa using hDrop)
    have hEveryEntry : ∀ k ∈ ks, ∃ idx entry, Lower.ctorEntry? P k = some (idx, entry) ∧ entry.arity = 0 := by
      intro k hk
      unfold TypedRep.validEnum at hve
      rw [henum] at hve
      simp only [Bool.and_eq_true, List.all_eq_true] at hve
      have hall := hve.2 k hk
      cases hce : Lower.ctorEntry? P k with
      | none => rw [hce] at hall; cases hall
      | some p =>
        rw [hce] at hall
        exact ⟨p.1, p.2, rfl, beq_iff_eq.mp hall⟩
    obtain ⟨idx, entry, hce, harity⟩ := hEveryEntry c.key hkMem
    obtain ⟨atIdx, keyEq⟩ := Lower.ctorEntry?_sound hce
    have hrepE : repOf P cert (scanFeatures P) (.enum ind) = .enum ind := by
      simp [repOf, hve]
    rw [hrepE]
    refine ⟨.construct (TypedRep.enumQName ind) (ctorNameOf idx c.key) [], h,
      Heap.Extends.refl _, .enumVal henum hkMem atIdx keyEq harity, ?_⟩
    simp only [genReadExpr, henum, Option.getD_some, matchE, callE, vE,
      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_genReadRaw,
      List.length_singleton]
    let armFn : CtorKey → Nat → Option Lower.Expr := fun k _ =>
      (Lower.ctorEntry? P k).map fun (i, e) =>
        .tuple [.construct (TypedRep.enumName ind) (some []) (ctorNameOf i e.key) [],
                addE (vE posVar) (litE 1)]
    have hSel := selectArm_literal_zipIdx_fwd (world := world) (h := h) fc armFn 0 ks tag c.key
      (.tuple [.construct (TypedRep.enumName ind) (some []) (ctorNameOf idx entry.key) [],
               addE (vE posVar) (litE 1)])
      (by omega)
      (fun k hk _ => by
        obtain ⟨i, e, hce', _⟩ := hEveryEntry k hk
        simp [armFn, hce'])
      hgetTag
      (by simp [armFn, hce])
    have hArmsEq :
        (List.filterMap (fun (x : CtorKey × Nat) =>
          (armFn x.1 x.2).map fun b => (Aiur.Generic.Pattern.literal x.2, b)) (ks.zipIdx 0)) =
        (ks.zipIdx.filterMap fun (k, t) =>
          (Lower.ctorEntry? P k).map fun (i, e) =>
            (.literal t,
             .tuple [.construct (TypedRep.enumName ind) (some []) (ctorNameOf i e.key) [],
                     addE (vE posVar) (litE 1)])) := by
      congr 1
      funext ⟨k, t⟩
      dsimp only [armFn]
      cases Lower.ctorEntry? P k <;> rfl
    rw [hArmsEq] at hSel
    rw [Nat.zero_add] at hSel
    refine EvalExpr.matchValue
      (EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
        (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
          hStream pos tag h hAt))
      hSel
      ?_
    simp only [List.nil_append, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      addE, vE, litE, qualifyName_enumName, keyEq]
    refine .tuple (.cons ?_ (.cons (evalExpr_add_nat_fwd hPosLook) .nil))
    have hInst : SourceSemantics.instanceName [] (TypedRep.enumQName ind) (some []) =
        TypedRep.enumQName ind := by
      simp [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol]
    simpa [hInst] using (EvalExpr.construct .nil (world := world) (types := []) (locals := locals)
      (name := TypedRep.enumQName ind) (args := some []) (ctor := ctorNameOf idx c.key) (before := h))
  | data d =>
    cases hValOk with | @data _ D c fl fs hdata hctor hValsOk =>
    cases hFit with | @data _ D' _ fl' _ hdata' hctor' hFits =>
    rw [hdata] at hdata'; injection hdata' with hDEq; subst hDEq
    simp only [genShapeOk, hdata, Bool.and_eq_true, decide_eq_true_eq] at hsh
    obtain ⟨hvd, hNdB, hLenLt⟩ := hsh
    have hNd : (D.ctors.map Prod.fst).Nodup := (Lower.allDistinct_iff_nodup _).mp hNdB
    have hflEq : fl' = fl := eq_of_mem_nodup_fst hNd hctor' hctor
    subst fl'
    obtain ⟨tag, htagLt, hfindTag, hgetTag⟩ := findDataCtor?_of_mem_nodup hNd hctor
    have hEnc : encodeGenVal P cert (.data d) (.ctor c fs) =
        tag :: encodeGenValFields P cert fl fs := by
      simp [encodeGenVal, hdata, hfindTag]
    rw [hEnc] at hDrop ⊢
    obtain ⟨hAtTag, hDropFields⟩ := getElem?_of_drop_cons (by simpa using hDrop)
    have hEveryEntry : ∀ p ∈ D.ctors,
        ∃ idx entry, Lower.ctorEntry? P p.1 = some (idx, entry) ∧ entry.arity = p.2.length := by
      intro p hp
      unfold TypedRep.validData at hvd
      rw [hdata] at hvd
      simp only [Bool.and_eq_true, List.all_eq_true] at hvd
      have hall := hvd.2 p hp
      cases hce : Lower.ctorEntry? P p.1 with
      | none => rw [hce] at hall; cases hall
      | some q =>
        rw [hce] at hall
        exact ⟨q.1, q.2, rfl, beq_iff_eq.mp hall⟩
    obtain ⟨idx, entry, hce, harity⟩ := hEveryEntry (c.key, fl) hctor
    obtain ⟨atIdx, keyEq⟩ := Lower.ctorEntry?_sound hce
    obtain ⟨_, _, hFieldsOk⟩ := genCertOk_data_fields hcert hdata hvd
    have hrepD : repOf P cert (scanFeatures P) (.data d) = .data d := by
      simp [repOf, hvd]
    rw [hrepD]
    -- Build the forward evaluation of `genDataReaderFn P cert d D`
    let locals0 : Environment F Nat := [(genPosVar 0, .field ((pos + 1 : Nat) : F)), ("pos", .field (pos : F))]
    have hPos0 : locals0.find? (·.1 == genPosVar 0) = some (genPosVar 0, .field ((pos + 1 : Nat) : F)) := by
      simp [locals0]
    let fieldArgsExpr : List Lower.Expr := fl.zipIdx.map fun (sh', j) =>
      wrapStore (dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh'))
        (vE (genFieldVar j))
    let constructedExpr : Lower.Expr := wrapStore (dataIsPtr P cert (scanFeatures P) d)
      (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldArgsExpr)
    let contExpr : Lower.Expr := .tuple [constructedExpr, vE (genPosVar fl.length)]
    obtain ⟨ws, locals', hMid, ext0m, htvrs, hLook, _, hPosEnd, hRunSeq⟩ :=
      genReadFieldsSeq_forward_aux fc hcert hfwd hStream fs hValsOk hFits
        (hFieldsOk c.key fl hctor)
        (fun sh' hsh' hr => certUsesW32_of_data_field hdata hvd hctor hsh' hr)
        (fun sh' hsh' hr => certUsesW64_of_data_field hdata hvd hctor hsh' hr)
        (k := 0) (cont := contExpr) (locals := locals0) hPos0 hDropFields h
    obtain ⟨ws', hCtor, extmC, hDataFields, evFieldArgs⟩ :=
      evalArgs_genFieldArgs_fwd (world := world) (d := d) fl 0 htvrs
        (fun j w hj => by simpa [Nat.zero_add] using hLook j w hj)
    have hLenFs : fs.length = entry.arity := by
      have hl := htvrs.length_eq.1
      simp only [List.length_map] at hl
      dsimp only at harity
      omega
    have hInstD : SourceSemantics.instanceName [] (dataQName d) (some []) = dataQName d := by
      simp [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol]
    have evConstruct :
        EvalExpr world [] locals'
          (qualifyExprF F (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldArgsExpr))
          hMid (.construct (dataQName d) (ctorNameOf idx c.key) ws') hCtor := by
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
        qualifyName_dataName, keyEq]
      have evFieldArgs' : EvalArgs world [] locals'
          (List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F) ∘ qualifyExpr) fieldArgsExpr)
          hMid ws' hCtor := by
        simpa [fieldArgsExpr, Function.comp_def, qualifyExprF] using evFieldArgs
      simpa [hInstD] using EvalExpr.construct evFieldArgs'
        (name := dataQName d) (args := some []) (ctor := ctorNameOf idx c.key)
    -- Box constructed value if `dataIsPtr`
    have hFinal : ∃ (w : SourceValue F) (h' : Heap F),
        Heap.Extends hMid h' ∧
        TVR P cert (scanFeatures P) h' (.data d) (.ctor c fs) w ∧
        EvalExpr world [] locals' (qualifyExprF F constructedExpr) hMid w h' := by
      cases hPtr : dataIsPtr P cert (scanFeatures P) d with
      | false =>
        refine ⟨.construct (dataQName d) (ctorNameOf idx c.key) ws', hCtor, extmC,
          .dataVal hPtr hdata hctor atIdx keyEq hLenFs harity.symm hDataFields, ?_⟩
        simpa [constructedExpr, wrapStore, hPtr] using evConstruct
      | true =>
        let hFin := hCtor ++ [.construct (dataQName d) (ctorNameOf idx c.key) ws']
        have extCF : Heap.Extends hCtor hFin := Heap.Extends.snoc hCtor _
        have hAtC : hFin[hCtor.length]? = some (.construct (dataQName d) (ctorNameOf idx c.key) ws') := by
          simp [hFin]
        refine ⟨.ptr (.enum (dataQName d)) hCtor.length, hFin, extmC.trans extCF,
          .dataPtrVal hPtr hAtC hdata hctor atIdx keyEq hLenFs harity.symm (hDataFields.extend extCF), ?_⟩
        simpa [constructedExpr, wrapStore, hPtr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          Value.type] using EvalExpr.store evConstruct
    obtain ⟨w, h', extm', hTvrW, evConstructed⟩ := hFinal
    have hPosEnd' : locals'.find? (·.1 == genPosVar fl.length) =
        some (genPosVar fl.length, .field ((pos + (tag :: encodeGenValFields P cert fl fs).length : Nat) : F)) := by
      simpa [Nat.zero_add, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hPosEnd
    have evCont : EvalExpr world [] locals' (qualifyExprF F contExpr) hMid
        (.tuple [w, .field ((pos + (tag :: encodeGenValFields P cert fl fs).length : Nat) : F)]) h' := by
      simp only [contExpr, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      exact .tuple (.cons evConstructed (.cons (EvalExpr.var hPosEnd') .nil))
    have evArm : EvalExpr world [] locals0
        (qualifyExprF F (genReadFieldsSeq P cert 0 fl contExpr)) h
        (.tuple [w, .field ((pos + (tag :: encodeGenValFields P cert fl fs).length : Nat) : F)]) h' :=
      hRunSeq _ _ evCont
    -- Wrap into `EvalFn` of `genReaderName d` and `EvalExpr.call`
    have hprep := hfwd.dataReader d D hdata hvd [(pos : F)] rfl
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hprep
    have evFnD : EvalFn world (qualified (genReaderName d)) [.field (pos : F)] h
        (.tuple [w, .field ((pos + (tag :: encodeGenValFields P cert fl fs).length : Nat) : F)]) h' := by
      refine .intro hprep ?_
      simp only [genDataReaderBody, letE, addE, vE, litE, matchE, callE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, qualifyName_genReadRaw]
      refine EvalExpr.letValue (evalExpr_add_nat_fwd rfl)
        (bindings := [(genPosVar 0, .field ((pos + 1 : Nat) : F))])
        (by simp [World.matchPattern, matchPatternWith]) ?_
      have hPosLook0 : locals0.find? (·.1 == "pos") = some ("pos", .field (pos : F)) := by
        have hne : (genPosVar 0 == "pos") = false := beq_false_of_ne (genPosVar_ne_pos 0)
        simp [locals0, hne]
      let armFn : (CtorKey × List Shape) → Nat → Option Lower.Expr := fun (k', fl') _ =>
        (Lower.ctorEntry? P k').map fun (i, e) =>
          let fArgs := fl'.zipIdx.map fun (sh', j) =>
            wrapStore (dataFieldNeedsPtr P cert (scanFeatures P) d
              (repOf P cert (scanFeatures P) sh')) (vE (genFieldVar j))
          let cstr := wrapStore (dataIsPtr P cert (scanFeatures P) d)
            (.construct (dataName d) (some []) (ctorNameOf i e.key) fArgs)
          genReadFieldsSeq P cert 0 fl' (.tuple [cstr, vE (genPosVar fl'.length)])
      have hSel := selectArm_literal_zipIdx_fwd (world := world) (h := h) fc armFn 0 D.ctors
        tag (c.key, fl) (genReadFieldsSeq P cert 0 fl contExpr)
        (by omega)
        (fun p hp _ => by
          obtain ⟨i, e, hce', _⟩ := hEveryEntry p hp
          simp [armFn, hce'])
        hgetTag
        (by simp [armFn, hce, contExpr, constructedExpr, fieldArgsExpr])
      have hArmsEq :
          (List.filterMap (fun (x : (CtorKey × List Shape) × Nat) =>
            (armFn x.1 x.2).map fun b => (Aiur.Generic.Pattern.literal x.2, b)) (D.ctors.zipIdx 0)) =
          (D.ctors.zipIdx.filterMap fun ((k', fl'), t) =>
            (Lower.ctorEntry? P k').map fun (i, e) =>
              let fArgs := fl'.zipIdx.map fun (sh', j) =>
                wrapStore (dataFieldNeedsPtr P cert (scanFeatures P) d
                  (repOf P cert (scanFeatures P) sh')) (vE (genFieldVar j))
              let cstr := wrapStore (dataIsPtr P cert (scanFeatures P) d)
                (.construct (dataName d) (some []) (ctorNameOf i e.key) fArgs)
              (.literal t,
               genReadFieldsSeq P cert 0 fl' (.tuple [cstr, vE (genPosVar fl'.length)]))) := by
        congr 1
        funext ⟨⟨k', fl'⟩, t⟩
        dsimp only [armFn]
        cases Lower.ctorEntry? P k' <;> rfl
      rw [hArmsEq] at hSel
      rw [Nat.zero_add] at hSel
      refine EvalExpr.matchValue
        (EvalExpr.call (.cons (EvalExpr.var hPosLook0) .nil)
          (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
            hStream pos tag h hAtTag))
        hSel
        ?_
      simpa [locals0, List.nil_append] using evArm
    refine ⟨w, h', ext0m.trans extm', hTvrW, ?_⟩
    simp only [genReadExpr, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map, qualifyName_genReaderName]
    exact EvalExpr.call (.cons (EvalExpr.var hPosLook) .nil)
      (by simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using evFnD)
  | any | «fn» _ _ | inter _ _ | arr _ _ => simp [genShapeOk] at hsh
termination_by sizeOf v

private theorem genReadFieldsSeq_forward_aux
    {world : World F} {P : Program} {cert : ShapeCert} {stream : List Nat}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {fl : List Shape} (vs : List Fir.Val)
    (hValsOk : ValsOk cert dummyEnc fl vs)
    (hFits : GenValsFit P cert fl vs)
    (hfl : ∀ sh ∈ fl, genShapeOk P cert sh = true)
    (hw32 : ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    {k : Nat} {cont : Lower.Expr} {locals : Environment F Nat} {pos : Nat} {rest : List Nat}
    (hPosLook : locals.find? (·.1 == genPosVar k) = some (genPosVar k, .field (pos : F)))
    (hDrop : stream.drop pos = encodeGenValFields P cert fl vs ++ rest)
    (h : Heap F) :
    ∃ (ws : List (SourceValue F)) (locals' : Environment F Nat) (hm : Heap F),
      Heap.Extends h hm ∧
      TVRs P cert (scanFeatures P) hm (fl.map (repOf P cert (scanFeatures P))) vs ws ∧
      (∀ j w, ws[j]? = some w →
        locals'.find? (·.1 == genFieldVar (k + j)) = some (genFieldVar (k + j), w)) ∧
      (∀ j, j < k → ∀ w, locals.find? (·.1 == genFieldVar j) = some (genFieldVar j, w) →
        locals'.find? (·.1 == genFieldVar j) = some (genFieldVar j, w)) ∧
      locals'.find? (·.1 == genPosVar (k + fl.length)) =
        some (genPosVar (k + fl.length),
          .field ((pos + (encodeGenValFields P cert fl vs).length : Nat) : F)) ∧
      (∀ r h', EvalExpr world [] locals' (qualifyExprF F cont) hm r h' →
        EvalExpr world [] locals (qualifyExprF F (genReadFieldsSeq P cert k fl cont)) h r h') := by
  cases hValsOk with
  | nil =>
    cases hFits
    exact ⟨[], locals, h, Heap.Extends.refl _, .nil,
      (fun _ _ hj => by cases hj),
      (fun _ _ _ hf => hf),
      (by simpa [encodeGenValFields] using hPosLook),
      (fun _ _ ev => ev)⟩
  | @cons sh v0 flRest vsRest hVal0 hValsRest =>
    cases hFits with | cons hFit0 hFitsRest =>
    simp only [encodeGenValFields, List.append_assoc] at hDrop
    obtain ⟨w0, h1, ext01, htvr0, evHead⟩ :=
      genReadExpr_forward_aux fc hcert hfwd hStream v0 hVal0 hFit0
        (hfl sh List.mem_cons_self)
        (hw32 sh List.mem_cons_self)
        (hw64 sh List.mem_cons_self)
        hPosLook hDrop h
    let pos1 := pos + (encodeGenVal P cert sh v0).length
    let locals1 : Environment F Nat :=
      (genFieldVar k, w0) :: (genPosVar (k + 1), .field (pos1 : F)) :: locals
    have hPos1Look : locals1.find? (·.1 == genPosVar (k + 1)) =
        some (genPosVar (k + 1), .field (pos1 : F)) := by
      have hne : (genFieldVar k == genPosVar (k + 1)) = false :=
        beq_false_of_ne (Ne.symm (genPosVar_ne_genFieldVar (k + 1) k))
      simp [locals1, hne]
    have hDrop1 : stream.drop pos1 = encodeGenValFields P cert flRest vsRest ++ rest :=
      drop_of_drop_append hDrop
    obtain ⟨wsRest, locals', hm, ext1m, htvrsRest, hNewLook, hOldLook, hPosEnd, hRunRest⟩ :=
      genReadFieldsSeq_forward_aux fc hcert hfwd hStream vsRest hValsRest hFitsRest
        (fun s hs => hfl s (List.mem_cons_of_mem _ hs))
        (fun s hs => hw32 s (List.mem_cons_of_mem _ hs))
        (fun s hs => hw64 s (List.mem_cons_of_mem _ hs))
        (k := k + 1) (cont := cont) (locals := locals1) hPos1Look hDrop1 h1
    refine ⟨w0 :: wsRest, locals', hm, ext01.trans ext1m,
      .cons (htvr0.extend ext1m) htvrsRest, ?_, ?_, ?_, ?_⟩
    · intro j w hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        have hloc1 : locals1.find? (·.1 == genFieldVar k) = some (genFieldVar k, w0) := by
          simp [locals1]
        simpa [Nat.add_zero] using hOldLook k (Nat.lt_succ_self k) w0 hloc1
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        simpa [Nat.add_comm, Nat.add_left_comm] using hNewLook j' w hj
    · intro j hj w hfind
      have hne1 : (genFieldVar k == genFieldVar j) = false :=
        beq_false_of_ne (fun heq => by have := genFieldVar_inj heq; omega)
      have hne2 : (genPosVar (k + 1) == genFieldVar j) = false :=
        beq_false_of_ne (genPosVar_ne_genFieldVar (k + 1) j)
      have hloc1 : locals1.find? (·.1 == genFieldVar j) = some (genFieldVar j, w) := by
        simp [locals1, hne1, hne2, hfind]
      exact hOldLook j (Nat.lt_trans hj (Nat.lt_succ_self k)) w hloc1
    · simpa [encodeGenValFields, List.length_append, pos1, List.length_cons,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hPosEnd
    · intro r h' evCont
      simp only [genReadFieldsSeq, qualifyExprF, qualifyExpr, qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
      have hRest' := hRunRest r h' evCont
      exact EvalExpr.letValue
        (bindings := [(genFieldVar k, w0), (genPosVar (k + 1), .field (pos1 : F))])
        evHead
        (by simp [World.matchPattern, matchPatternWith, matchListWith, pos1])
        (by simpa [locals1, List.cons_append, List.nil_append, qualifyExprF] using hRest')
termination_by sizeOf vs

end

/-- **Generic `genReadExpr` Forward Completeness (`genReadExpr_forward`)**:
for any shaped `Fir.Val` (`ValOk` + `GenValFit`) and any witness stream whose slice at `pos`
starts with `encodeGenVal P cert sh v`, `genReadExpr` constructively evaluates (`EvalExpr`)
to `(w, pos + (encodeGenVal P cert sh v).length)` with `TVR P cert feat h' (repOf sh) v w`. -/
theorem genReadExpr_forward
    {world : World F} {P : Program} {cert : ShapeCert} {stream : List Nat}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {sh : Shape} {v : Fir.Val}
    (hValOk : ValOk cert dummyEnc sh v) (hFit : GenValFit P cert sh v)
    (hsh : genShapeOk P cert sh = true)
    (hw32 : repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    {locals : Environment F Nat} {posVar : String} {pos : Nat} {rest : List Nat}
    (hPosLook : locals.find? (·.1 == posVar) = some (posVar, .field (pos : F)))
    (hDrop : stream.drop pos = encodeGenVal P cert sh v ++ rest)
    (h : Heap F) :
    ∃ (w : SourceValue F) (h' : Heap F),
      Heap.Extends h h' ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) sh) v w ∧
      EvalExpr world [] locals (qualifyExprF F (genReadExpr P cert sh posVar)) h
        (.tuple [w, .field ((pos + (encodeGenVal P cert sh v).length : Nat) : F)]) h' :=
  genReadExpr_forward_aux fc hcert hfwd hStream v hValOk hFit hsh hw32 hw64 hPosLook hDrop h

/-- **Generic `genReaderName d` Forward Completeness (`genDataReader_forward`)**:
given any structured `Fir.Val` of shape `.data d` (`ValOk` + `GenValFit`), on any witness
stream whose slice at `pos` starts with `encodeGenVal P cert (.data d) v`,
`Prog::_ixvm_gen_read_D<d>(pos)` constructively evaluates (`EvalFn`) to
`(w, pos + (encodeGenVal P cert (.data d) v).length)` with `TVR (.data d) v w`. -/
theorem genDataReader_forward
    {world : World F} {P : Program} {cert : ShapeCert} {stream : List Nat}
    (fc : FieldCompatible64 F) (hcert : genCertOk P cert = true)
    (hfwd : GenReadersFwdWorld world P cert) (hStream : GenStreamFwd world stream)
    {d : Nat} {v : Fir.Val}
    (hValOk : ValOk cert dummyEnc (.data d) v) (hFit : GenValFit P cert (.data d) v)
    (hd : genShapeOk P cert (.data d) = true)
    {pos : Nat} {rest : List Nat}
    (hDrop : stream.drop pos = encodeGenVal P cert (.data d) v ++ rest)
    (h : Heap F) :
    ∃ (w : SourceValue F) (h' : Heap F),
      Heap.Extends h h' ∧
      TVR P cert (scanFeatures P) h' (.data d) v w ∧
      EvalFn world (qualified (genReaderName d)) [.field (pos : F)] h
        (.tuple [w, .field ((pos + (encodeGenVal P cert (.data d) v).length : Nat) : F)]) h' := by
  have hvd : TypedRep.validData P cert d = true := by
    simp only [genShapeOk, Bool.and_eq_true] at hd; exact hd.1
  have hrepD : repOf P cert (scanFeatures P) (.data d) = .data d := by simp [repOf, hvd]
  obtain ⟨w, h', ext, htvr, evExpr⟩ :=
    genReadExpr_forward fc hcert hfwd hStream hValOk hFit hd
      (fun hr => by rw [hrepD] at hr; cases hr)
      (fun hr => by rw [hrepD] at hr; cases hr)
      (locals := [("pos", .field (pos : F))]) (posVar := "pos") rfl hDrop h
  rw [hrepD] at htvr
  simp only [genReadExpr, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
    List.map, Option.map_some, qualifyName_genReaderName] at evExpr
  cases evExpr with
  | call hargs hcal =>
    cases hargs with | cons evPos hnil =>
    cases hnil
    cases evPos with | var hlk =>
    simp at hlk; subst hlk
    have hInst : SourceSemantics.instanceName [] (qualified (genReaderName d)) (some []) =
        qualified (genReaderName d) := by
      simp [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol]
    rw [hInst] at hcal
    exact ⟨w, h', ext, htvr, hcal⟩

/-- Internal forward completeness for `genParamsEntryBody P cert root` bound under any `entryName`. -/
private theorem genParamsEntryBody_forward
    {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcore : coreProgram P cert = true)
    (hcert : genCertOk P cert = true)
    (hfwd : GenReadersFwdWorld world P cert)
    {entryName : String} {root : FunId} {fd : Fun}
    (hfun : P.fun? root = some fd)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hw32 : ∀ sh ∈ (cert.fn root).params,
      repOf P cert (scanFeatures P) sh = .w32 → certUsesW32 P cert = true)
    (hw64 : ∀ sh ∈ (cert.fn root).params,
      repOf P cert (scanFeatures P) sh = .w64 → certUsesW64 P cert = true)
    (hentry : GenWorldProvidesFieldFn world entryName []
      (qualifyExprF F (genParamsEntryBody P cert root)))
    {args : List Fir.Val}
    (hValsOk : ValsOk cert dummyEnc (cert.fn root).params args)
    (hFits : GenValsFit P cert (cert.fn root).params args)
    (hStream : GenStreamFwd world (encodeGenVals P cert (cert.fn root).params args)) :
    ∃ (ws : List (SourceValue F)) (h1 : Heap F),
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      (∀ (r : SourceValue F) (h2 : Heap F),
        EvalFn world (qualified (funName root)) ws h1 r h2 →
        EvalFn world entryName [] [] r h2) := by
  have hShOk : ∀ sh ∈ (cert.fn root).params, genShapeOk P cert sh = true :=
    List.all_eq_true.mp hParamsOk
  let argVars : List Lower.Expr :=
    (List.range (cert.fn root).params.length).map fun i => vE (genFieldVar i)
  let locals0 : Environment F Nat := [(genPosVar 0, .field ((0 : Nat) : F))]
  obtain ⟨ws, locals', h1, _, htvrs, hLook, _, _, hRunSeq⟩ :=
    genReadFieldsSeq_forward_aux fc hcert hfwd hStream args hValsOk hFits
      hShOk hw32 hw64
      (k := 0) (cont := callE (funName root) argVars) (locals := locals0)
      (pos := 0) (rest := [])
      (by simp [locals0])
      (by simp [encodeGenVals])
      []
  have hchk := TypedBackward.coreProgram_checked hcore
  have hParEq : (cert.fn root).params = (fd.params.map Prod.fst).map (cert.fn root).var :=
    paramsOk_eq_map_pe (hchk.funs root fd hfun).1
  have hMapEq : (cert.fn root).params.map (repOf P cert (scanFeatures P)) =
      ((fd.params.map Prod.fst).map fun x =>
        repOf P cert (scanFeatures P) ((cert.fn root).var x)) := by
    rw [hParEq, List.map_map]; rfl
  refine ⟨ws, h1, hMapEq ▸ htvrs, ?_⟩
  intro r h2 evRoot
  have hprep := hentry [] rfl
  simp only [List.map_nil, List.zip_nil_right] at hprep
  refine .intro hprep ?_
  simp only [genParamsEntryBody, letE, litE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  refine EvalExpr.letValue (EvalExpr.literal (value := ((0 : Nat) : F)))
    (bindings := [(genPosVar 0, .field ((0 : Nat) : F))])
    (by simp [World.matchPattern, matchPatternWith]) ?_
  simp only [List.cons_append, List.nil_append]
  refine hRunSeq r h2 ?_
  simp only [argVars, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
    List.map_map, qualifyName_funName]
  have hLenWs : ws.length = (cert.fn root).params.length := by
    have ⟨hl1, hl2⟩ := htvrs.length_eq
    simp only [List.length_map] at hl1
    omega
  have hArgsEq :
      (List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F) ∘ qualifyExpr ∘
        fun i => Aiur.Generic.Expr.var (genFieldVar i))
        (List.range (cert.fn root).params.length)) =
      ((List.range ws.length).map fun j => (Aiur.Generic.Expr.var (genFieldVar (0 + j)) : Aiur.Generic.Expr F)) := by
    rw [hLenWs]
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map]
  rw [hArgsEq]
  refine EvalExpr.call
    (evalArgs_genEntryArgs_fwd ws 0 h1 (fun j w hj => by simpa [Nat.zero_add] using hLook j w hj))
    ?_
  simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using evRoot

/-- **Generic Structured-Parameter Entry Forward Completeness for any `root < P.size`
(`genParamsEntryFor_forward`)**: works on ANY `ShapeCert` program (including structured-input
programs lowered with `P.exports = []`). -/
theorem genParamsEntryFor_forward
    {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcore : coreProgram P cert = true)
    (hcert : genCertOk P cert = true)
    (hfwd : GenReadersFwdWorld world P cert)
    {root : FunId} {fd : Fun}
    (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : GenWorldProvidesFieldFn world (qualified (genParamsEntryName root)) []
      (qualifyExprF F (genParamsEntryFor P cert root).body))
    {args : List Fir.Val}
    (hValsOk : ValsOk cert dummyEnc (cert.fn root).params args)
    (hFits : GenValsFit P cert (cert.fn root).params args)
    (hStream : GenStreamFwd world (encodeGenVals P cert (cert.fn root).params args)) :
    ∃ (ws : List (SourceValue F)) (h1 : Heap F),
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      (∀ (r : SourceValue F) (h2 : Heap F),
        EvalFn world (qualified (funName root)) ws h1 r h2 →
        EvalFn world (qualified (genParamsEntryName root)) [] [] r h2) :=
  genParamsEntryBody_forward fc hcore hcert hfwd hfun hParamsOk
    (fun _ hsh hr => certUsesW32_of_fun_param hsz hsh hr)
    (fun _ hsh hr => certUsesW64_of_fun_param hsz hsh hr)
    hentry hValsOk hFits hStream

/-- **Headline Generic Structured-Parameter Entry Forward Completeness (`genParamsEntry_forward`)**:
given any shaped structured `Fir.Val` arguments `args` (`ValsOk` + `GenValsFit`), on the exact
`WitnessIO` stream `encodeGenVals P cert (cert.fn root).params args`, the generated readers
`genReaderFns` constructively evaluate (`EvalFn` / `EvalExpr`) to `TVRs`-related Aiur values `ws`
on heap `h1`, and for ANY accepting evaluation of `Prog::f<root>` on `ws` returning `r`,
`genParamsEntry P cert rootIdx` constructively evaluates (`EvalFn`) to `r`! -/
theorem genParamsEntry_forward
    {world : World F} {P : Program} {cert : ShapeCert}
    (fc : FieldCompatible64 F) (hcore : coreProgram P cert = true)
    (hcert : genCertOk P cert = true)
    (hfwd : GenReadersFwdWorld world P cert)
    {rootIdx : Nat} {root : FunId} {fd : Fun}
    (hroot : P.exports[rootIdx]? = some root)
    (hfun : P.fun? root = some fd)
    (hParamsOk : (cert.fn root).params.all (genShapeOk P cert) = true)
    (hentry : GenWorldProvidesFieldFn world (qualified (genParamsEntryName rootIdx)) []
      (qualifyExprF F (genParamsEntry P cert rootIdx).body))
    {args : List Fir.Val}
    (hValsOk : ValsOk cert dummyEnc (cert.fn root).params args)
    (hFits : GenValsFit P cert (cert.fn root).params args)
    (hStream : GenStreamFwd world (encodeGenVals P cert (cert.fn root).params args)) :
    ∃ (ws : List (SourceValue F)) (h1 : Heap F),
      TVRs P cert (scanFeatures P) h1
        ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
        args ws ∧
      (∀ (r : SourceValue F) (h2 : Heap F),
        EvalFn world (qualified (funName root)) ws h1 r h2 →
        EvalFn world (qualified (genParamsEntryName rootIdx)) [] [] r h2) := by
  have hBodyEq : (genParamsEntry P cert rootIdx).body = genParamsEntryBody P cert root := by
    simp [genParamsEntry, hroot]
  rw [hBodyEq] at hentry
  exact genParamsEntryBody_forward fc hcore hcert hfwd hfun hParamsOk
    (fun _ hsh hr => certUsesW32_of_export_param hroot hsh hr)
    (fun _ hsh hr => certUsesW64_of_export_param hroot hsh hr)
    hentry hValsOk hFits hStream

/-! #### Well-Shaped `GenShapeVal` & Equivalence Between `encodeGenShapeVal` and `encodeGenVal` -/

mutual

/-- Well-shapedness of a `GenShapeVal` against `cert` at shape `sh`. -/
inductive GenShapeVal.WellShaped (cert : ShapeCert) : Shape → GenShapeVal → Prop where
  | irr : GenShapeVal.WellShaped cert .irr .irr
  | nat (n : Nat) : GenShapeVal.WellShaped cert .nat (.nat n)
  | natLt (b n : Nat) : GenShapeVal.WellShaped cert (.natLt b) (.natLt b n)
  | word (w : IxCC.Src.Width) (n : Nat) : GenShapeVal.WellShaped cert (.word w) (.word w n)
  | enum {ind : IxCC.Src.CId} {tag : Nat} {ks : List CtorKey} {k : CtorKey}
      (henum : cert.enum? ind = some ks) (hget : ks[tag]? = some k) :
      GenShapeVal.WellShaped cert (.enum ind) (.enum ind tag)
  | data {d tag : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape}
      {fs : List GenShapeVal}
      (hdata : cert.data? d = some D) (hget : D.ctors[tag]? = some (k, fl))
      (hfs : GenShapeVal.WellShapedList cert fl fs) :
      GenShapeVal.WellShaped cert (.data d) (.data d tag fs)

/-- Elementwise well-shapedness of a list of `GenShapeVal`s against field shapes `fl`. -/
inductive GenShapeVal.WellShapedList (cert : ShapeCert) :
    List Shape → List GenShapeVal → Prop where
  | nil : GenShapeVal.WellShapedList cert [] []
  | cons {sh : Shape} {g : GenShapeVal} {fl : List Shape} {fs : List GenShapeVal} :
      GenShapeVal.WellShaped cert sh g → GenShapeVal.WellShapedList cert fl fs →
      GenShapeVal.WellShapedList cert (sh :: fl) (g :: fs)

end

omit [Field F] [DecidableEq F] in
mutual

/-- Whenever a well-shaped `GenShapeVal` `g` converts via `g.toFir? P cert = some v` under
`genCertOk` + `genShapeOk`, `encodeGenVal` produces the exact same stream as `encodeGenShapeVal`. -/
theorem encodeGenVal_eq_encodeGenShapeVal {P : Program} {cert : ShapeCert}
    (hcert : genCertOk P cert = true) :
    ∀ {sh : Shape} (g : GenShapeVal) {v : Fir.Val},
      GenShapeVal.WellShaped cert sh g →
      genShapeOk P cert sh = true →
      g.toFir? P cert = some v →
      encodeGenVal P cert sh v = encodeGenShapeVal P cert g
  | _, .irr, _, .irr, _, hto => by
    simp only [GenShapeVal.toFir?, Option.some.injEq] at hto; subst hto; rfl
  | _, .nat n, _, .nat _, _, hto => by
    simp only [GenShapeVal.toFir?, Option.some.injEq] at hto; subst hto
    simp [encodeGenVal, encodeGenShapeVal, repOf]
  | _, .natLt b n, _, .natLt _ _, _, hto => by
    simp only [GenShapeVal.toFir?, Option.some.injEq] at hto; subst hto
    simp only [encodeGenVal, encodeGenShapeVal]
    cases hrep : repOf P cert (scanFeatures P) (.natLt b) with
    | irr =>
      exfalso; simp only [repOf] at hrep
      split at hrep
      · cases hrep
      · split at hrep
        · cases hrep
        · split at hrep <;> cases hrep
    | _ => rfl
  | _, .word w n, _, .word _ _, _, hto => by
    simp only [GenShapeVal.toFir?, Option.some.injEq] at hto; subst hto
    cases w <;> simp [encodeGenVal, encodeGenShapeVal, repOf]
  | _, .enum ind tag, _, @GenShapeVal.WellShaped.enum _ _ _ ks k henum hget, hsh, hto => by
    simp only [genShapeOk, henum, Bool.and_eq_true] at hsh
    simp only [GenShapeVal.toFir?, henum, hget, bind, Option.bind] at hto
    cases hce : Lower.ctorEntry? P k with
    | none => rw [hce] at hto; cases hto
    | some p =>
      rw [hce] at hto
      simp only [Option.some.injEq] at hto; subst hto
      obtain ⟨atIdx, keyEq⟩ := Lower.ctorEntry?_sound hce
      have hCtorKey : (ctorInfoAt P p.1).key = k := by simp [ctorInfoAt, atIdx, keyEq]
      have hNd : ks.Nodup := (Lower.allDistinct_iff_nodup ks).mp hsh.2.1
      obtain ⟨tag', htag'Lt, hfind, hget'⟩ :=
        findKeyIdx?_of_mem_nodup hNd (List.mem_of_getElem? hget)
      have htagLt : tag < ks.length := (List.getElem?_eq_some_iff.mp hget).1
      have hEq : tag' = tag := by
        have h1 : ks[tag'] = k := (List.getElem?_eq_some_iff.mp hget').2
        have h2 : ks[tag] = k := (List.getElem?_eq_some_iff.mp hget).2
        exact (List.Nodup.getElem_inj_iff hNd).mp (h1.trans h2.symm)
      subst hEq
      simp [encodeGenVal, encodeGenShapeVal, henum, hCtorKey, hfind]
  | _, .data d tag fs, _, @GenShapeVal.WellShaped.data _ _ _ D k fl _ hdata hget hfs, hsh, hto => by
    simp only [genShapeOk, hdata, Bool.and_eq_true] at hsh
    simp only [GenShapeVal.toFir?, hdata, hget, bind, Option.bind] at hto
    cases hce : Lower.ctorEntry? P k with
    | none => rw [hce] at hto; cases hto
    | some q =>
      rw [hce] at hto
      cases hvs : GenShapeVal.toFirList? P cert fs with
      | none => rw [hvs] at hto; cases hto
      | some vs =>
        rw [hvs] at hto
        simp only [Option.some.injEq] at hto; subst hto
        obtain ⟨atIdx, keyEq⟩ := Lower.ctorEntry?_sound hce
        have hCtorKey : (ctorInfoAt P q.1).key = k := by simp [ctorInfoAt, atIdx, keyEq]
        have hNd : (D.ctors.map Prod.fst).Nodup := (Lower.allDistinct_iff_nodup _).mp hsh.2.1
        have hmem : (k, fl) ∈ D.ctors := List.mem_of_getElem? hget
        obtain ⟨tag', htag'Lt, hfind, hget'⟩ := findDataCtor?_of_mem_nodup hNd hmem
        have htagLt : tag < D.ctors.length := (List.getElem?_eq_some_iff.mp hget).1
        have htag'LtM : tag' < (D.ctors.map Prod.fst).length := by simp [htag'Lt]
        have htagLtM : tag < (D.ctors.map Prod.fst).length := by simp [htagLt]
        have hEq : tag' = tag := by
          have h1 : (D.ctors.map Prod.fst)[tag']'htag'LtM = k := by
            have := (List.getElem?_eq_some_iff.mp hget').2
            simp [this]
          have h2 : (D.ctors.map Prod.fst)[tag]'htagLtM = k := by
            have := (List.getElem?_eq_some_iff.mp hget).2
            simp [this]
          exact (List.Nodup.getElem_inj_iff hNd).mp (h1.trans h2.symm)
        subst hEq
        obtain ⟨_, _, hFieldsOk⟩ := genCertOk_data_fields hcert hdata hsh.1
        have hTail := encodeGenValFields_eq_encodeGenShapeValList hcert fs hfs (hFieldsOk _ _ hmem) hvs
        simp [encodeGenVal, encodeGenShapeVal, hdata, hCtorKey, hfind, hTail]

theorem encodeGenValFields_eq_encodeGenShapeValList {P : Program} {cert : ShapeCert}
    (hcert : genCertOk P cert = true) :
    ∀ {fl : List Shape} (fs : List GenShapeVal) {vs : List Fir.Val},
      GenShapeVal.WellShapedList cert fl fs →
      (∀ sh ∈ fl, genShapeOk P cert sh = true) →
      GenShapeVal.toFirList? P cert fs = some vs →
      encodeGenValFields P cert fl vs = encodeGenShapeValList P cert fs
  | [], [], _, .nil, _, hto => by
    simp only [GenShapeVal.toFirList?, Option.some.injEq] at hto; subst hto; rfl
  | sh :: fl, g :: fs, _, .cons hhd htl, hflOk, hto => by
    simp only [GenShapeVal.toFirList?, bind, Option.bind] at hto
    cases hg : g.toFir? P cert with
    | none => rw [hg] at hto; cases hto
    | some v =>
      rw [hg] at hto
      cases hvs : GenShapeVal.toFirList? P cert fs with
      | none => rw [hvs] at hto; cases hto
      | some vs =>
        rw [hvs] at hto
        simp only [Option.some.injEq] at hto; subst hto
        simp only [encodeGenValFields, encodeGenShapeValList]
        rw [encodeGenVal_eq_encodeGenShapeVal hcert g hhd (hflOk sh List.mem_cons_self) hg,
            encodeGenValFields_eq_encodeGenShapeValList hcert fs htl
              (fun s hs => hflOk s (List.mem_cons_of_mem _ hs)) hvs]

end

end GenForwardSound

/-! ### Section 9.6: Concrete Compile-Time Non-Vacuity Examples & Axiom Fences -/

section GenNonVacuity

private abbrev ExF := U32.Goldilocks.F

/-- Minimal executable `World U32.Goldilocks.F` providing sound checked `UInt8::from_field` /
`UInt8::from_fields` (enforcing `x.val < 256`) together with every function in `fns` under its
qualified name `Prog::<name>`. -/
private def mkExWorld (fns : List Lower.Fn) : World ExF where
  prepare := fun name args =>
    if name == "U8Byte::check" then
      match args with
      | [.field x] =>
        if x.val < 256 then .ok ([], [], .tuple [])
        else .error .patternMismatch
      | _ => .error .patternMismatch
    else if name == "UInt8::from_field" then
      match args with
      | [.field x] =>
        if x.val < 256 then .ok ([], [("a", .field x)], .var "a")
        else .error .patternMismatch
      | _ => .error .patternMismatch
    else if name == "UInt8::from_fields" then
      match args with
      | [.field x, .field y] =>
        if x.val < 256 && y.val < 256 then
          .ok ([], [("a", .field x), ("b", .field y)], .tuple [.var "a", .var "b"])
        else .error .patternMismatch
      | _ => .error .patternMismatch
    else
      match fns.find? (fun f => qualified f.name == name) with
      | some f =>
        if args.length == f.params.length then
          .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF ExF f.body)
        else .error .patternMismatch
      | none => .error (.unknownFunction name)
  typed := fun _ _ => true

private theorem qualified_ne_u8_byte_check (s : String) :
    qualified s ≠ "U8Byte::check" := by
  intro h
  have hlen := congrArg (fun t : String => t.toList.head?) h
  simp [qualified, moduleName] at hlen

private theorem qualified_ne_u8_from_field (s : String) :
    qualified s ≠ "UInt8::from_field" := by
  intro h
  have hlen := congrArg (fun t : String => t.toList.head?) h
  simp [qualified, moduleName] at hlen

private theorem qualified_ne_u8_from_fields (s : String) :
    qualified s ≠ "UInt8::from_fields" := by
  intro h
  have hlen := congrArg (fun t : String => t.toList.head?) h
  simp [qualified, moduleName] at hlen

private theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  unfold qualified at h
  have hl : (moduleName ++ "::" ++ a).toList = (moduleName ++ "::" ++ b).toList :=
    congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at hl
  exact String.ext_iff.mpr hl

private theorem find?_qualified_of_nodup :
    ∀ {fns : List Lower.Fn} {f : Lower.Fn},
      (fns.map (·.name)).Nodup → f ∈ fns →
      fns.find? (fun g => qualified g.name == qualified f.name) = some f
  | [], _, _, hmem => nomatch hmem
  | g :: gs, f, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [List.find?]
    · have hne : g.name ≠ f.name := fun heq =>
        hnd.1 (heq ▸ List.mem_map_of_mem hmem')
      have hqne : (qualified g.name == qualified f.name) = false :=
        beq_false_of_ne (fun hq => hne (qualified_inj hq))
      simp only [List.find?, hqne]
      exact find?_qualified_of_nodup hnd.2 hmem'

private theorem mkExWorld_u8ByteSpec (fns : List Lower.Fn) :
    TypedWorld.U8ByteSpec (mkExWorld fns) := by
  intro v h r h' ev
  cases ev with
  | intro hprep hbody =>
    simp only [mkExWorld, beq_self_eq_true, ↓reduceIte] at hprep
    cases v with
    | field x =>
      dsimp only at hprep
      split at hprep
      · rename_i hlt
        simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        cases hbody with
        | tuple hargs =>
          cases hargs
          exact ⟨rfl, rfl, x.val, hlt, by rw [ZMod.natCast_zmod_val]⟩
      · cases hprep
    | _ => cases hprep
  | returned hprep hexit =>
    simp only [mkExWorld, beq_self_eq_true, ↓reduceIte] at hprep
    cases v with
    | field x =>
      dsimp only at hprep
      split at hprep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        cases hexit with
        | fromTuple hax => cases hax
      · cases hprep
    | _ => cases hprep

private theorem mkExWorld_bytes (fns : List Lower.Fn) :
    WitnessIO.WitnessByteContracts (mkExWorld fns) where
  u8_from_field := by
    intro v h r h' ev
    have hne0 : ("UInt8::from_field" == "U8Byte::check") = false := by decide
    cases ev with
    | intro hprep hbody =>
      simp only [mkExWorld, hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hprep
      cases v with
      | field x =>
        dsimp only at hprep
        split at hprep
        · rename_i hlt
          simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, rfl, rfl⟩ := hprep
          cases hbody with
          | var hlk =>
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
            exact ⟨hlk.2.symm, rfl, x.val, hlt, by rw [ZMod.natCast_zmod_val]⟩
        · cases hprep
      | _ => cases hprep
    | returned hprep hexit =>
      simp only [mkExWorld, hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hprep
      cases v with
      | field x =>
        dsimp only at hprep
        split at hprep
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, rfl, rfl⟩ := hprep
          cases hexit
        · cases hprep
      | _ => cases hprep
  u8_from_fields := by
    intro v1 v2 h r h' ev
    have hne0 : ("UInt8::from_fields" == "U8Byte::check") = false := by decide
    have hne1 : ("UInt8::from_fields" == "UInt8::from_field") = false := by decide
    cases ev with
    | intro hprep hbody =>
      simp only [mkExWorld, hne0, hne1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hprep
      cases v1 with
      | field x =>
        cases v2 with
        | field y =>
          dsimp only at hprep
          split at hprep
          · rename_i hlt
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
            simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            cases hbody with
            | tuple hargs =>
              cases hargs with | cons e1 hargs1 =>
              cases hargs1 with | cons e2 hnil =>
              cases hnil
              cases e1 with | var hlk1 =>
              cases e2 with | var hlk2 =>
              simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk1
              have hab : ("a" == "b") = false := by decide
              simp only [List.find?, hab, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk2
              exact ⟨by rw [← hlk1.2, ← hlk2.2], rfl, x.val, y.val, hlt.1, hlt.2,
                by rw [ZMod.natCast_zmod_val], by rw [ZMod.natCast_zmod_val]⟩
          · cases hprep
        | _ => cases hprep
      | _ => cases hprep
    | returned hprep hexit =>
      simp only [mkExWorld, hne0, hne1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hprep
      cases v1 with
      | field x =>
        cases v2 with
        | field y =>
          dsimp only at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            cases hexit with
            | fromTuple hax =>
              cases hax with
              | head h1 => cases h1
              | tail _ h2 =>
                cases h2 with
                | head h3 => cases h3
                | tail _ h4 => cases h4
          · cases hprep
        | _ => cases hprep
      | _ => cases hprep

private theorem mkExWorld_u8_from_field_fwd (fns : List Lower.Fn)
    (b : Nat) (h : Heap ExF) (hb : b < 256) :
    EvalFn (mkExWorld fns) "UInt8::from_field" [.field (b : ExF)] h (.field (b : ExF)) h := by
  have hval : ((b : ExF).val) = b :=
    ZMod.val_natCast_of_lt (by unfold U32.Goldilocks.modulus; omega)
  have hprep : (mkExWorld fns).prepare "UInt8::from_field" [.field (b : ExF)] =
      .ok ([], [("a", .field (b : ExF))], .var "a") := by
    simp [mkExWorld, hval, hb]
  exact .intro hprep (EvalExpr.var rfl)

private theorem mkExWorld_u8_from_fields_fwd (fns : List Lower.Fn)
    (a b : Nat) (h : Heap ExF) (ha : a < 256) (hb : b < 256) :
    EvalFn (mkExWorld fns) "UInt8::from_fields" [.field (a : ExF), .field (b : ExF)] h
      (.tuple [.field (a : ExF), .field (b : ExF)]) h := by
  have hvala : ((a : ExF).val) = a :=
    ZMod.val_natCast_of_lt (by unfold U32.Goldilocks.modulus; omega)
  have hvalb : ((b : ExF).val) = b :=
    ZMod.val_natCast_of_lt (by unfold U32.Goldilocks.modulus; omega)
  have hprep : (mkExWorld fns).prepare "UInt8::from_fields" [.field (a : ExF), .field (b : ExF)] =
      .ok ([], [("a", .field (a : ExF)), ("b", .field (b : ExF))], .tuple [.var "a", .var "b"]) := by
    simp [mkExWorld, hvala, hvalb, ha, hb]
  exact .intro hprep (EvalExpr.tuple (.cons (EvalExpr.var rfl) (.cons (EvalExpr.var rfl) .nil)))

private theorem mkExWorld_hasFn {fns : List Lower.Fn} {f : Lower.Fn}
    (hnd : (fns.map (·.name)).Nodup) (hmem : f ∈ fns) :
    WorldHasFn (mkExWorld fns) (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF ExF f.body) := by
  intro args types locals expr hprep
  have hne0 : (qualified f.name == "U8Byte::check") = false :=
    beq_false_of_ne (qualified_ne_u8_byte_check f.name)
  have hne1 : (qualified f.name == "UInt8::from_field") = false :=
    beq_false_of_ne (qualified_ne_u8_from_field f.name)
  have hne2 : (qualified f.name == "UInt8::from_fields") = false :=
    beq_false_of_ne (qualified_ne_u8_from_fields f.name)
  have hfind := find?_qualified_of_nodup hnd hmem
  simp only [mkExWorld, hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hfind] at hprep
  split at hprep
  · rename_i hlen
    simp only [beq_iff_eq] at hlen
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    exact ⟨rfl, by simp [hlen], rfl, rfl⟩
  · cases hprep

private theorem mkExWorld_providesFieldFn {fns : List Lower.Fn} {f : Lower.Fn}
    (hnd : (fns.map (·.name)).Nodup) (hmem : f ∈ fns) :
    GenWorldProvidesFieldFn (mkExWorld fns) (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF ExF f.body) := by
  intro xs hlen
  have hne0 : qualified f.name ≠ "U8Byte::check" := qualified_ne_u8_byte_check f.name
  have hne1 : qualified f.name ≠ "UInt8::from_field" := qualified_ne_u8_from_field f.name
  have hne2 : qualified f.name ≠ "UInt8::from_fields" := qualified_ne_u8_from_fields f.name
  have hfind := find?_qualified_of_nodup hnd hmem
  simp only [List.length_map] at hlen
  simp [mkExWorld, hne0, hne1, hne2, hfind, hlen]

/-- Concrete multi-shape `Fir.Program` exercising:
* `Bool` (`.enum 10`),
* `Option Nat` (`.data 0`, unboxed inline ADT),
* `Pair Nat Bool` (`.data 1`, unboxed struct with nested enum),
* `List Nat` (`.data 2`, recursive heap-allocated ADT),
* `.irr` (erased 0-read parameter), and
* `.natLt 100` (bounded `Nat` parameter).
Root function `f0` destructures its `Option Nat` argument and returns its payload (or `0`).
Lowered with `exports := []` so `TypedLower.lowerProgram` emits `f0` directly without flat-`Field`
entry coercions, and entered exclusively via `genParamsEntryFor`. -/
private def exOptBoolFd0 : Fir.Fun :=
  { key := .const 100 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj), (4, .erased), (5, .tobj)]
    body := .case 0
      [ .mk (.src 2) (.ret (.lit (.nat 0))),
        .mk (.src 3) (.bind 6 (.proj 0 (.src 3) 0) (.ret (.var 6))) ]
      none
    vars := 7
    joins := 0 }

private def exOptBoolProg : Fir.Program :=
  { funs := IxCC.Src.NatMap.ofList [(0, exOptBoolFd0)]
    size := 1
    exports := []
    ctors :=
      [ { key := .src 0, tag := 0, arity := 0 },  -- Bool.false
        { key := .src 1, tag := 1, arity := 0 },  -- Bool.true
        { key := .src 2, tag := 0, arity := 0 },  -- Option.none
        { key := .src 3, tag := 1, arity := 1 },  -- Option.some
        { key := .src 4, tag := 0, arity := 2 },  -- Pair.mk
        { key := .src 5, tag := 0, arity := 0 },  -- List.nil
        { key := .src 6, tag := 1, arity := 2 } ] -- List.cons
    known := {} }

/-- Matching `ShapeCert` for `exOptBoolProg`. -/
private def exOptBoolCert : ShapeCert :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, { params := [.data 0, .enum 10, .data 1, .data 2, .irr, .natLt 100]
             ret := .nat
             vars := IxCC.Src.NatMap.ofList
               [(0, .data 0), (1, .enum 10), (2, .data 1), (3, .data 2),
                (4, .irr), (5, .natLt 100), (6, .nat)]
             joins := .leaf })]
    datas :=
      [ { ind := 20, params := [.nat], ctors := [(.src 2, []), (.src 3, [.nat])], struct := false },
        { ind := 21, params := [.nat, .enum 10], ctors := [(.src 4, [.nat, .enum 10])], struct := true },
        { ind := 22, params := [.nat], ctors := [(.src 5, []), (.src 6, [.nat, .data 2])], struct := false } ]
    enums := [(10, [.src 0, .src 1])] }

private def exOptBoolLp : TypedLower.LoweredProgram :=
  match TypedLower.lowerProgram exOptBoolProg exOptBoolCert {} with
  | .ok lp => lp
  | .error _ =>
    { program := { functions := [], structs := [], enums := [] }
      tier := .none
      exportReps := []
      demand := {}
      cert := exOptBoolCert }

private theorem natDigits_lt10 (n : Nat) (h : n < 10) : natDigits n = [Nat.digitChar n] := by
  rw [natDigits]; simp [h]

private theorem allDistinct_objCtorNames_exOptBool :
    Lower.allDistinct (Lower.objCtorNames exOptBoolProg) = true := by
  have h0 : natDigits 0 = ['0'] := natDigits_lt10 0 (by omega)
  have h1 : natDigits 1 = ['1'] := natDigits_lt10 1 (by omega)
  have h2 : natDigits 2 = ['2'] := natDigits_lt10 2 (by omega)
  have h3 : natDigits 3 = ['3'] := natDigits_lt10 3 (by omega)
  have h4 : natDigits 4 = ['4'] := natDigits_lt10 4 (by omega)
  have h5 : natDigits 5 = ['5'] := natDigits_lt10 5 (by omega)
  have h6 : natDigits 6 = ['6'] := natDigits_lt10 6 (by omega)
  simp only [Lower.objCtorNames, exOptBoolProg, List.zipIdx, List.map, ctorNameOf,
    h0, h1, h2, h3, h4, h5, h6]
  decide

private theorem exOptBool_lowered :
    TypedLower.lowerProgram exOptBoolProg exOptBoolCert {} = .ok exOptBoolLp := by
  unfold exOptBoolLp
  have h1 : Lower.allDistinct (exOptBoolProg.ctors.map (·.key)) = true := by decide
  unfold TypedLower.lowerProgram
  simp only [h1, allDistinct_objCtorNames_exOptBool, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rfl

private theorem exOptBool_tier : exOptBoolLp.tier = .none := by
  unfold exOptBoolLp
  have h1 : Lower.allDistinct (exOptBoolProg.ctors.map (·.key)) = true := by decide
  unfold TypedLower.lowerProgram
  simp only [h1, allDistinct_objCtorNames_exOptBool, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rfl

private theorem exOptBool_core : coreProgram exOptBoolProg exOptBoolCert = true := by decide

private theorem exOptBool_certOk : genCertOk exOptBoolProg exOptBoolCert = true := by decide

private theorem exOptBool_paramsOk :
    (exOptBoolCert.fn 0).params.all (genShapeOk exOptBoolProg exOptBoolCert) = true := by decide

private theorem exOptBool_noW32 : certUsesW32 exOptBoolProg exOptBoolCert = false := by decide

private theorem exOptBool_noW64 : certUsesW64 exOptBoolProg exOptBoolCert = false := by decide

private def exOptBoolFns : List Lower.Fn :=
  exOptBoolLp.program.functions ++
  genReaderFns exOptBoolProg exOptBoolCert ++
  [genParamsEntryFor exOptBoolProg exOptBoolCert 0]

set_option maxHeartbeats 800000 in
private theorem exOptBoolFns_nodup : (exOptBoolFns.map (·.name)).Nodup := by
  have h1 : Lower.allDistinct (exOptBoolProg.ctors.map (·.key)) = true := by decide
  have hnd0 : natDigits 0 = ['0'] := natDigits_lt10 0 (by omega)
  have hnd1 : natDigits 1 = ['1'] := natDigits_lt10 1 (by omega)
  have hnd2 : natDigits 2 = ['2'] := natDigits_lt10 2 (by omega)
  have hnames : exOptBoolFns.map (·.name) =
      ["f0", "_ixvm_gen_read_raw", "_ixvm_gen_check_u56", "_ixvm_gen_read_u8",
       "_ixvm_gen_read_u16", "_ixvm_gen_read_u56", "_ixvm_gen_read_nat_lt",
       "_ixvm_gen_read_D0", "_ixvm_gen_read_D1", "_ixvm_gen_read_D2",
       "_ixvm_gen_entry_0"] := by
    unfold exOptBoolFns exOptBoolLp TypedLower.lowerProgram
    simp only [h1, allDistinct_objCtorNames_exOptBool, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure]
    change [funName 0, genReadRawName, genCheckU56Name, genReadU8Name, genReadU16Name,
      genReadU56Name, genReadNatLtName, genReaderName 0, genReaderName 1, genReaderName 2,
      genParamsEntryName 0] = _
    simp only [funName, genReadRawName, genCheckU56Name, genReadU8Name, genReadU16Name,
      genReadU56Name, genReadNatLtName, genReaderName, genParamsEntryName, dataName,
      hnd0, hnd1, hnd2]
    decide
  rw [hnames]; decide

private theorem exOptBool_peep_sym (a b c dn d2 d3 : String) :
    Peephole.rewriteExpr
      (.matchValue (.var a)
        [(.construct (.named dn []) d2 [], .literal 0),
         (.construct (.named dn []) d3 [.wildcard],
          .letValue (.bind c)
            (.matchValue (.var a)
              [(.construct (.named dn []) d3 [.bind b], .var b)])
            (.var c))]) =
    .matchValue (.var a)
      [(.construct (.named dn []) d2 [], .literal 0),
       (.construct (.named dn []) d3 [.wildcard],
        .letValue (.bind c)
          (.matchValue (.var a)
            [(.construct (.named dn []) d3 [.bind b], .var b)])
          (.var c))] := by
  simp [Peephole.rewriteExpr, Peephole.fuseExpr, Peephole.fuseArms,
    Peephole.lowerByteShifts, Peephole.lowerByteShiftsArms,
    Peephole.envRemove, Peephole.extractU32Const?, Peephole.tryFuseLet,
    Peephole.tryDropDeadConst, Peephole.tryFuseLetAdd3, Peephole.tryFuseLetRotr,
    Peephole.tryFuseLetXorRotr4, Peephole.tryFuseLetXorRotrHalf,
    Peephole.matchAdd, Peephole.matchXor,
    Peephole.matchShiftConst]

private theorem exOptBool_f0_mem :
    ∃ (n0 : Nat) (f0 : Lower.Fn), f0 ∈ exOptBoolLp.program.functions ∧
      f0.name = funName 0 ∧
      f0.params.map Prod.fst =
        [Lower.localName (n0 + 0), Lower.localName (n0 + 1), Lower.localName (n0 + 2),
         Lower.localName (n0 + 3), Lower.localName (n0 + 4), Lower.localName (n0 + 5)] ∧
      f0.body =
        .matchValue (.var (Lower.localName (n0 + 0)))
          [(.construct (.named (dataName 0) []) (ctorNameOf 2 (.src 2)) [], .literal 0),
           (.construct (.named (dataName 0) []) (ctorNameOf 3 (.src 3)) [.wildcard],
            .letValue (.bind (Lower.localName (n0 + 7)))
              (.matchValue (.var (Lower.localName (n0 + 0)))
                [(.construct (.named (dataName 0) []) (ctorNameOf 3 (.src 3))
                  [.bind (Lower.localName (n0 + 6))],
                  .var (Lower.localName (n0 + 6)))])
              (.var (Lower.localName (n0 + 7))))] := by
  obtain ⟨_, _, stDatas, stFuns, stFinal, fnGroups, entries, _, hfunGroups, _,
    _, _, _, _, hFnsEq⟩ := TypedBackward.typedLowerProgram_inv exOptBool_lowered
  have hFunList : exOptBoolProg.funList = [(0, exOptBoolFd0)] := rfl
  have hWraps : (PtrEqReflect.discoverPtrEqPlan exOptBoolProg exOptBoolCert
      (scanFeatures exOptBoolProg) {}).wraps = [] := rfl
  rw [hFunList, hWraps] at hfunGroups
  simp only [List.find?, List.mapM, List.mapM.loop, bind, StateT.bind, pure, StateT.pure] at hfunGroups
  cases htf : TypedLower.tFunE
      { P := exOptBoolProg, cert := exOptBoolCert,
        feat := scanFeatures exOptBoolProg, sched := {} }
      0 exOptBoolFd0 none stDatas with
  | error e => rw [htf] at hfunGroups; cases hfunGroups
  | ok p =>
    rw [htf] at hfunGroups
    simp only [Except.bind, Except.pure, List.reverse_cons, List.reverse_nil, List.nil_append,
      Except.ok.injEq, Prod.mk.injEq] at hfunGroups
    obtain ⟨rfl, rfl⟩ := hfunGroups
    obtain ⟨_, stIn, stOut, body, hnl, hlf, _, hcode, _, hfnsEq, _⟩ := TypedBackward.tFunE_spec htf
    cases stIn with | mk nl nj lf dm =>
    dsimp only at hnl hlf
    subst hnl hlf
    have hbody : body =
        .matchValue (.var (Lower.localName (stDatas.nextLocal + 0)))
          [(.construct (.named (dataName 0) []) (ctorNameOf 2 (.src 2)) [], .literal 0),
           (.construct (.named (dataName 0) []) (ctorNameOf 3 (.src 3)) [.wildcard],
            .letValue (.bind (Lower.localName (stDatas.nextLocal + 7)))
              (.matchValue (.var (Lower.localName (stDatas.nextLocal + 0)))
                [(.construct (.named (dataName 0) []) (ctorNameOf 3 (.src 3))
                  [.bind (Lower.localName (stDatas.nextLocal + 6))],
                  .var (Lower.localName (stDatas.nextLocal + 6)))])
              (.var (Lower.localName (stDatas.nextLocal + 7))))] := by
      have hcode' : (Except.ok (
          Aiur.Generic.Expr.matchValue (.var (Lower.localName (stDatas.nextLocal + 0)))
            [(.construct (.named (dataName 0) []) (ctorNameOf 2 (.src 2)) [], .literal 0),
             (.construct (.named (dataName 0) []) (ctorNameOf 3 (.src 3)) [.wildcard],
              .letValue (.bind (Lower.localName (stDatas.nextLocal + 6 + 1)))
                (.matchValue (.var (Lower.localName (stDatas.nextLocal + 0)))
                  [(.construct (.named (dataName 0) []) (ctorNameOf 3 (.src 3))
                    [.bind (Lower.localName (stDatas.nextLocal + 6))],
                    .var (Lower.localName (stDatas.nextLocal + 6)))])
                (.var (Lower.localName (stDatas.nextLocal + 6 + 1))))],
          { nextLocal := stDatas.nextLocal + 6 + 1 + 1, nextJp := nj, lifted := [], demand := dm }) :
          Except String (Lower.Expr × TypedLower.TState)) = .ok (body, stOut) := hcode
      simp only [Except.ok.injEq, Prod.mk.injEq, Nat.add_assoc] at hcode'
      exact hcode'.1.symm
    cases hps : p.1 with
    | nil => rw [hps] at hfnsEq; simp [TypedLower.tFunBuildFns] at hfnsEq
    | cons fRaw rest =>
      rw [hps] at hfnsEq
      simp only [TypedLower.tFunBuildFns, List.cons.injEq] at hfnsEq
      obtain ⟨hfRaw, _⟩ := hfnsEq
      refine ⟨stDatas.nextLocal, Peephole.rewriteFn fRaw, ?_, ?_, ?_, ?_⟩
      · rw [hFnsEq]
        apply List.mem_append_left
        apply List.mem_append_right
        apply List.mem_map_of_mem
        rw [List.mem_flatten]
        exact ⟨p.1, List.mem_cons_self, by rw [hps]; exact List.mem_cons_self⟩
      · rw [hfRaw]; rfl
      · rw [hfRaw]
        simp [Peephole.rewriteFn, List.range, List.range.loop, exOptBoolFd0]
      · rw [hfRaw]; simp only [Peephole.rewriteFn, hbody]
        exact exOptBool_peep_sym _ _ _ _ _ _

private def exOptBoolWorld : World ExF := mkExWorld exOptBoolFns

private theorem exOptBool_typedLoweredWorld :
    TypedLoweredWorld exOptBoolProg exOptBoolCert {} exOptBoolLp exOptBoolWorld where
  lowered := ⟨_, exOptBool_lowered⟩
  byteCheck := fun h => False.elim (h exOptBool_tier)
  u64 := fun h => by rw [exOptBool_tier] at h; cases h
  u32Lib := fun h => by rw [exOptBool_tier] at h; cases h
  hasFn := fun g hg =>
    mkExWorld_hasFn exOptBoolFns_nodup (List.mem_append_left _ (List.mem_append_left _ hg))

private theorem exOptBool_genReadersWorld :
    GenReadersWorld exOptBoolWorld exOptBoolProg exOptBoolCert := by
  have hfn : ∀ f ∈ genReaderFns exOptBoolProg exOptBoolCert,
      WorldHasFn exOptBoolWorld (qualified f.name) (f.params.map Prod.fst)
        (qualifyExprF ExF f.body) :=
    fun f hf =>
      mkExWorld_hasFn exOptBoolFns_nodup (List.mem_append_left _ (List.mem_append_right _ hf))
  refine
    { bytes := mkExWorld_bytes exOptBoolFns
      readRaw := hfn genReadRawFn (by simp [genReaderFns, genScalarReaderFns])
      checkU56 := hfn genCheckU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readU8 := hfn genReadU8Fn (by simp [genReaderFns, genScalarReaderFns])
      readU16 := hfn genReadU16Fn (by simp [genReaderFns, genScalarReaderFns])
      readU56 := hfn genReadU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readNatLt := hfn genReadNatLtFn (by simp [genReaderFns, genScalarReaderFns])
      readU32 := fun hw => by rw [exOptBool_noW32] at hw; cases hw
      readU64 := fun hw => by rw [exOptBool_noW64] at hw; cases hw
      dataReader := fun d D hdata hvd => ?_ }
  have hmem : genDataReaderFn exOptBoolProg exOptBoolCert d D ∈
      genDataReaderFns exOptBoolProg exOptBoolCert := by
    unfold genDataReaderFns
    rw [List.mem_filterMap]
    have hlt : d < exOptBoolCert.datas.length := by
      cases hget : exOptBoolCert.datas[d]? with
      | none => simp [ShapeCert.data?, hget] at hdata
      | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
    refine ⟨(D, d), ?_, by simp [hvd]⟩
    have hzip : (D, d) = (exOptBoolCert.datas[d], d) := by
      have hget : exOptBoolCert.datas[d]? = some D := hdata
      rw [(List.getElem?_eq_some_iff.mp hget).2]
    rw [hzip]
    exact List.mem_of_getElem? (show (exOptBoolCert.datas.zipIdx)[d]? =
      some (exOptBoolCert.datas[d], d) by simp [hlt])
  exact hfn (genDataReaderFn exOptBoolProg exOptBoolCert d D) (List.mem_append_right _ hmem)

private theorem exOptBool_genReadersFwdWorld :
    GenReadersFwdWorld exOptBoolWorld exOptBoolProg exOptBoolCert := by
  have hfn : ∀ f ∈ genReaderFns exOptBoolProg exOptBoolCert,
      GenWorldProvidesFieldFn exOptBoolWorld (qualified f.name) (f.params.map Prod.fst)
        (qualifyExprF ExF f.body) :=
    fun f hf =>
      mkExWorld_providesFieldFn exOptBoolFns_nodup
        (List.mem_append_left _ (List.mem_append_right _ hf))
  refine
    { typedBytes8 := fun _ _ _ _ _ _ _ _ => rfl
      u8_from_field_fwd := mkExWorld_u8_from_field_fwd exOptBoolFns
      u8_from_fields_fwd := mkExWorld_u8_from_fields_fwd exOptBoolFns
      checkU56 := hfn genCheckU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readU8 := hfn genReadU8Fn (by simp [genReaderFns, genScalarReaderFns])
      readU16 := hfn genReadU16Fn (by simp [genReaderFns, genScalarReaderFns])
      readU56 := hfn genReadU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readNatLt := hfn genReadNatLtFn (by simp [genReaderFns, genScalarReaderFns])
      readU32 := fun hw => by rw [exOptBool_noW32] at hw; cases hw
      readU64 := fun hw => by rw [exOptBool_noW64] at hw; cases hw
      dataReader := fun d D hdata hvd => ?_ }
  have hmem : genDataReaderFn exOptBoolProg exOptBoolCert d D ∈
      genDataReaderFns exOptBoolProg exOptBoolCert := by
    unfold genDataReaderFns
    rw [List.mem_filterMap]
    have hlt : d < exOptBoolCert.datas.length := by
      cases hget : exOptBoolCert.datas[d]? with
      | none => simp [ShapeCert.data?, hget] at hdata
      | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
    refine ⟨(D, d), ?_, by simp [hvd]⟩
    have hzip : (D, d) = (exOptBoolCert.datas[d], d) := by
      have hget : exOptBoolCert.datas[d]? = some D := hdata
      rw [(List.getElem?_eq_some_iff.mp hget).2]
    rw [hzip]
    exact List.mem_of_getElem? (show (exOptBoolCert.datas.zipIdx)[d]? =
      some (exOptBoolCert.datas[d], d) by simp [hlt])
  exact hfn (genDataReaderFn exOptBoolProg exOptBoolCert d D) (List.mem_append_right _ hmem)

/-- Concrete structured `GenShapeVal` inputs covering `Option.some 42`, `Bool.true`,
`Pair.mk 7 Bool.false`, `List.cons 1 (List.cons 2 List.nil)`, `.irr`, and `.natLt 100 99`. -/
private def exOptBoolGenVals : List GenShapeVal :=
  [ .data 0 1 [.nat 42],
    .enum 10 1,
    .data 1 0 [.nat 7, .enum 10 0],
    .data 2 1 [.nat 1, .data 2 1 [.nat 2, .data 2 0 []]],
    .irr,
    .natLt 100 99 ]

private def exOptBoolArgs : List Fir.Val :=
  [ .ctor { key := .src 3, tag := 1, nobj := 1, fieldKinds := [.shared] } [.lit (.nat 42)],
    .ctor { key := .src 1, tag := 1, nobj := 0, fieldKinds := [] } [],
    .ctor { key := .src 4, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
      [.lit (.nat 7), .ctor { key := .src 0, tag := 0, nobj := 0, fieldKinds := [] } []],
    .ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
      [.lit (.nat 1),
       .ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
         [.lit (.nat 2),
          .ctor { key := .src 5, tag := 0, nobj := 0, fieldKinds := [] } []]],
    .erased,
    .lit (.nat 99) ]

-- Compile-time checks exercising `genReaderFns`, `genParamsEntryFor`, `encodeGenVals`,
-- `encodeGenShapeVal` (including `.word .w8/.w16/.w32/.w64`), and `GenShapeVal.toFirList?`.
#guard (genReaderFns exOptBoolProg exOptBoolCert).length == 9
#guard Lower.isPlainExpr (genParamsEntryFor exOptBoolProg exOptBoolCert 0).body == true
#guard GenShapeVal.toFirList? exOptBoolProg exOptBoolCert exOptBoolGenVals == some exOptBoolArgs
#guard encodeGenVals exOptBoolProg exOptBoolCert (exOptBoolCert.fn 0).params exOptBoolArgs ==
  [1, 42, 1, 0, 7, 0, 1, 1, 1, 2, 0, 99]
#guard encodeGenShapeValList exOptBoolProg exOptBoolCert exOptBoolGenVals ==
  [1, 42, 1, 0, 7, 0, 1, 1, 1, 2, 0, 99]
#guard encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w8 255) == [255]
#guard encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w16 0x1234) == [0x1234]
#guard encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w32 0x04030201) == [1, 2, 3, 4]
#guard encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w64 0x0807060504030201) ==
  [1, 2, 3, 4, 5, 6, 7, 8]

/-- **Compile-Time Non-Vacuity Round-Trip #1 (`Option Nat` + `Bool` + `Pair Nat Bool` +
recursive `List Nat` + `.irr` + `.natLt 100`)**: constructively runs `genParamsEntryFor_forward`
on the `WitnessIO` stream `[1, 42, 1, 0, 7, 0, 1, 1, 1, 2, 0, 99]` over `U32.Goldilocks.F`,
executes the lowered root `Prog::f0` to obtain an actual `EvalFn` returning `42`, and feeds that
exact `EvalFn` into `genParamsEntryFor_backward_sound` to recover `Fir.evalCall` returning
`.lit (.nat 42)`. -/
example :
    ∃ (args : List Fir.Val) (ws : List (SourceValue ExF)) (h1 h' : Heap ExF) (k : Nat) (v : Fir.Val),
      EvalFn exOptBoolWorld (qualified (genParamsEntryName 0)) [] [] (.field (42 : ExF)) h' ∧
      ValsOk exOptBoolCert dummyEnc (exOptBoolCert.fn 0).params args ∧
      TVRs exOptBoolProg exOptBoolCert (scanFeatures exOptBoolProg) h1
        ([0, 1, 2, 3, 4, 5].map fun x =>
          repOf exOptBoolProg exOptBoolCert (scanFeatures exOptBoolProg) ((exOptBoolCert.fn 0).var x))
        args ws ∧
      evalCall exOptBoolProg k 0 args = .ok v ∧
      v = .lit (.nat 42) := by
  have hValsOk : ValsOk exOptBoolCert dummyEnc (exOptBoolCert.fn 0).params exOptBoolArgs := by
    have hv0 : ValOk exOptBoolCert dummyEnc (.data 0)
        (.ctor { key := .src 3, tag := 1, nobj := 1, fieldKinds := [.shared] } [.lit (.nat 42)]) :=
      .data rfl (by simp) (.cons (.nat 42) .nil)
    have hv1 : ValOk exOptBoolCert dummyEnc (.enum 10)
        (.ctor { key := .src 1, tag := 1, nobj := 0, fieldKinds := [] } []) :=
      .enum rfl (by simp)
    have hv2 : ValOk exOptBoolCert dummyEnc (.data 1)
        (.ctor { key := .src 4, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
          [.lit (.nat 7), .ctor { key := .src 0, tag := 0, nobj := 0, fieldKinds := [] } []]) :=
      .data (fl := [.nat, .enum 10]) rfl (by simp) (.cons (.nat 7) (.cons (.enum rfl (by simp)) .nil))
    have hv3nil : ValOk exOptBoolCert dummyEnc (.data 2)
        (.ctor { key := .src 5, tag := 0, nobj := 0, fieldKinds := [] } []) :=
      .data (fl := []) rfl (by simp) .nil
    have hv3c2 : ValOk exOptBoolCert dummyEnc (.data 2)
        (.ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
          [.lit (.nat 2), .ctor { key := .src 5, tag := 0, nobj := 0, fieldKinds := [] } []]) :=
      .data (fl := [.nat, .data 2]) rfl (by simp) (.cons (.nat 2) (.cons hv3nil .nil))
    have hv3 : ValOk exOptBoolCert dummyEnc (.data 2)
        (.ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
          [.lit (.nat 1),
           .ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
             [.lit (.nat 2),
              .ctor { key := .src 5, tag := 0, nobj := 0, fieldKinds := [] } []]]) :=
      .data (fl := [.nat, .data 2]) rfl (by simp) (.cons (.nat 1) (.cons hv3c2 .nil))
    exact .cons hv0 (.cons hv1 (.cons hv2 (.cons hv3 (.cons .irr (.cons (.natLt (by omega)) .nil)))))
  have hFits : GenValsFit exOptBoolProg exOptBoolCert (exOptBoolCert.fn 0).params exOptBoolArgs := by
    have hf0 : GenValFit exOptBoolProg exOptBoolCert (.data 0)
        (.ctor { key := .src 3, tag := 1, nobj := 1, fieldKinds := [.shared] } [.lit (.nat 42)]) :=
      .data (fl := [.nat]) rfl (by simp) (.cons (.nat (by unfold natLimit; omega)) .nil)
    have hf2 : GenValFit exOptBoolProg exOptBoolCert (.data 1)
        (.ctor { key := .src 4, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
          [.lit (.nat 7), .ctor { key := .src 0, tag := 0, nobj := 0, fieldKinds := [] } []]) :=
      .data (fl := [.nat, .enum 10]) rfl (by simp)
        (.cons (.nat (by unfold natLimit; omega)) (.cons .enum .nil))
    have hf3nil : GenValFit exOptBoolProg exOptBoolCert (.data 2)
        (.ctor { key := .src 5, tag := 0, nobj := 0, fieldKinds := [] } []) :=
      .data (fl := []) rfl (by simp) .nil
    have hf3c2 : GenValFit exOptBoolProg exOptBoolCert (.data 2)
        (.ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
          [.lit (.nat 2), .ctor { key := .src 5, tag := 0, nobj := 0, fieldKinds := [] } []]) :=
      .data (fl := [.nat, .data 2]) rfl (by simp)
        (.cons (.nat (by unfold natLimit; omega)) (.cons hf3nil .nil))
    have hf3 : GenValFit exOptBoolProg exOptBoolCert (.data 2)
        (.ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
          [.lit (.nat 1),
           .ctor { key := .src 6, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
             [.lit (.nat 2),
              .ctor { key := .src 5, tag := 0, nobj := 0, fieldKinds := [] } []]]) :=
      .data (fl := [.nat, .data 2]) rfl (by simp)
        (.cons (.nat (by unfold natLimit; omega)) (.cons hf3c2 .nil))
    have hf5 : GenValFit exOptBoolProg exOptBoolCert (.natLt 100) (.lit (.nat 99)) :=
      .natLt (by
        have hr : repOf exOptBoolProg exOptBoolCert (scanFeatures exOptBoolProg) (.natLt 100) =
            .nat 100 := rfl
        rw [hr]; unfold natLimit; omega)
    exact .cons hf0 (.cons .enum (.cons hf2 (.cons hf3 (.cons .irr (.cons hf5 .nil)))))
  have hRawFwd : GenWorldProvidesFieldFn exOptBoolWorld (qualified genReadRawName) ["pos"]
      (qualifyExprF ExF genReadRawBody) :=
    mkExWorld_providesFieldFn (f := genReadRawFn) exOptBoolFns_nodup
      (List.mem_append_left _ (List.mem_append_right _ (by simp [genReaderFns, genScalarReaderFns])))
  have hEntryFwd : GenWorldProvidesFieldFn exOptBoolWorld (qualified (genParamsEntryName 0)) []
      (qualifyExprF ExF (genParamsEntryFor exOptBoolProg exOptBoolCert 0).body) :=
    mkExWorld_providesFieldFn (f := genParamsEntryFor exOptBoolProg exOptBoolCert 0) exOptBoolFns_nodup
      (List.mem_append_right _ List.mem_cons_self)
  have hEntryHas : WorldHasFn exOptBoolWorld (qualified (genParamsEntryName 0)) []
      (qualifyExprF ExF (genParamsEntryFor exOptBoolProg exOptBoolCert 0).body) :=
    mkExWorld_hasFn (f := genParamsEntryFor exOptBoolProg exOptBoolCert 0) exOptBoolFns_nodup
      (List.mem_append_right _ List.mem_cons_self)
  -- Step 1 (Forward): decode `encodeGenVals ... exOptBoolArgs` into `TVRs`-related `ws`
  obtain ⟨ws, h1, htvrs, hRunEntry⟩ :=
    genParamsEntryFor_forward TypedGadgets.fieldCompatible64_goldilocks
      exOptBool_core exOptBool_certOk exOptBool_genReadersFwdWorld
      (root := 0) rfl (by decide) exOptBool_paramsOk hEntryFwd
      hValsOk hFits
      (genStreamFwd_of_provides hRawFwd (fun _ => rfl) _)
  -- Step 2: evaluate the lowered root `Prog::f0` on `ws` to get `42`
  cases htvrs with | @cons _ _ _ _ w0 _ h0 htvrs1 =>
  cases htvrs1 with | @cons _ _ _ _ w1 _ _ htvrs2 =>
  cases htvrs2 with | @cons _ _ _ _ w2 _ _ htvrs3 =>
  cases htvrs3 with | @cons _ _ _ _ w3 _ _ htvrs4 =>
  cases htvrs4 with | @cons _ _ _ _ w4 _ _ htvrs5 =>
  cases htvrs5 with | @cons _ _ _ _ w5 _ _ htvrs6 =>
  cases htvrs6 with | nil =>
  have hw0 : w0 = .construct (dataQName 0) (ctorNameOf 3 (.src 3)) [.field (42 : ExF)] := by
    cases h0 with
    | dataPtrVal hptr => exact False.elim (absurd hptr (by decide))
    | @dataVal _ D _ fl idx entry _ ws0 _ hdata hctor atIdx keyEq _ _ hfs =>
      have hD : D = exOptBoolCert.datas[0] := Option.some.inj hdata.symm
      subst hD
      simp only [exOptBoolCert, List.getElem_cons_zero, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hctor
      have hfl : fl = [.nat] := by
        rcases hctor with ⟨hEq, _⟩ | ⟨_, hEq⟩
        · cases hEq
        · exact hEq
      subst hfl
      have hidx : idx = 3 := by
        match idx with
        | 0 | 1 | 2 | 4 | 5 | 6 => simp [exOptBoolProg] at atIdx; subst atIdx; cases keyEq
        | 3 => rfl
        | n + 7 => simp [exOptBoolProg] at atIdx
      subst hidx
      cases hfs with
      | consPtr hptr => exact False.elim (absurd hptr (by decide))
      | consInline _ hhead htail =>
        cases htail
        cases hhead
        rfl
  obtain ⟨n0, f0, hf0In, hf0Name, hf0Params, hf0Body⟩ := exOptBool_f0_mem
  have hF0Prep : exOptBoolWorld.prepare (qualified (funName 0)) [w0, w1, w2, w3, w4, w5] =
      .ok ([], [(Lower.localName (n0 + 0), w0), (Lower.localName (n0 + 1), w1),
                (Lower.localName (n0 + 2), w2), (Lower.localName (n0 + 3), w3),
                (Lower.localName (n0 + 4), w4), (Lower.localName (n0 + 5), w5)],
        qualifyExprF ExF f0.body) := by
    have hne0 : (qualified f0.name == "U8Byte::check") = false :=
      beq_false_of_ne (qualified_ne_u8_byte_check f0.name)
    have hne1 : (qualified f0.name == "UInt8::from_field") = false :=
      beq_false_of_ne (qualified_ne_u8_from_field f0.name)
    have hne2 : (qualified f0.name == "UInt8::from_fields") = false :=
      beq_false_of_ne (qualified_ne_u8_from_fields f0.name)
    have hfind := find?_qualified_of_nodup exOptBoolFns_nodup
      (List.mem_append_left _ (List.mem_append_left _ hf0In))
    have hlen : f0.params.length = 6 := by
      have := congrArg List.length hf0Params; simpa using this
    rw [← hf0Name]
    simp only [exOptBoolWorld, mkExWorld, hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hfind,
      List.length_cons, List.length_nil, hlen, beq_self_eq_true, hf0Params, List.zip_cons_cons,
      List.zip_nil_right]
  have evRoot : EvalFn exOptBoolWorld (qualified (funName 0)) [w0, w1, w2, w3, w4, w5] h1
      (.field (42 : ExF)) h1 := by
    refine .intro hF0Prep ?_
    rw [hf0Body]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, qualifyName_dataName]
    have evL0 : SourceSemantics.EvalExpr exOptBoolWorld []
        [(Lower.localName (n0 + 0), w0), (Lower.localName (n0 + 1), w1),
         (Lower.localName (n0 + 2), w2), (Lower.localName (n0 + 3), w3),
         (Lower.localName (n0 + 4), w4), (Lower.localName (n0 + 5), w5)]
        (.var (Lower.localName (n0 + 0))) h1 w0 h1 := EvalExpr.var (by simp)
    have hSelOuter : SourceSemantics.selectArm exOptBoolWorld [] h1 w0
        [(.construct (.named (dataQName 0) []) (ctorNameOf 2 (.src 2)) [], .literal (0 : ExF)),
         (.construct (.named (dataQName 0) []) (ctorNameOf 3 (.src 3)) [.wildcard],
          .letValue (.bind (Lower.localName (n0 + 7)))
            (.matchValue (.var (Lower.localName (n0 + 0)))
              [(.construct (.named (dataQName 0) []) (ctorNameOf 3 (.src 3))
                  [.bind (Lower.localName (n0 + 6))],
                .var (Lower.localName (n0 + 6)))])
            (.var (Lower.localName (n0 + 7))))] =
        .ok (some ([],
          .letValue (.bind (Lower.localName (n0 + 7)))
            (.matchValue (.var (Lower.localName (n0 + 0)))
              [(.construct (.named (dataQName 0) []) (ctorNameOf 3 (.src 3))
                  [.bind (Lower.localName (n0 + 6))],
                .var (Lower.localName (n0 + 6)))])
            (.var (Lower.localName (n0 + 7))))) := by
      rw [hw0]
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith,
        SourceSemantics.constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol,
        dataQName]
    refine EvalExpr.matchValue evL0 hSelOuter ?_
    simp only [List.nil_append]
    have hSelInner : SourceSemantics.selectArm exOptBoolWorld [] h1 w0
        [(.construct (.named (dataQName 0) []) (ctorNameOf 3 (.src 3))
            [.bind (Lower.localName (n0 + 6))],
          .var (Lower.localName (n0 + 6)))] =
        .ok (some ([(Lower.localName (n0 + 6), .field (42 : ExF))],
          .var (Lower.localName (n0 + 6)))) := by
      rw [hw0]
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith,
        SourceSemantics.constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol,
        dataQName]
    have evProj : SourceSemantics.EvalExpr exOptBoolWorld []
        [(Lower.localName (n0 + 0), w0), (Lower.localName (n0 + 1), w1),
         (Lower.localName (n0 + 2), w2), (Lower.localName (n0 + 3), w3),
         (Lower.localName (n0 + 4), w4), (Lower.localName (n0 + 5), w5)]
        (.matchValue (.var (Lower.localName (n0 + 0)))
          [(.construct (.named (dataQName 0) []) (ctorNameOf 3 (.src 3))
              [.bind (Lower.localName (n0 + 6))],
            .var (Lower.localName (n0 + 6)))])
        h1 (.field (42 : ExF)) h1 :=
      EvalExpr.matchValue evL0 hSelInner (EvalExpr.var (by simp))
    refine EvalExpr.letValue evProj
      (bindings := [(Lower.localName (n0 + 7), .field (42 : ExF))])
      (by simp [World.matchPattern, matchPatternWith]) (EvalExpr.var (by simp))
  have evEntry : EvalFn exOptBoolWorld (qualified (genParamsEntryName 0)) [] []
      (.field (42 : ExF)) h1 := hRunEntry (.field (42 : ExF)) h1 evRoot
  -- Step 3 (Backward): extract `Fir.evalCall` back from `evEntry`
  obtain ⟨args, ws', h1', k, v, htvrs', hvalsOk', hcall, htvrRes⟩ :=
    genParamsEntryFor_backward_sound TypedGadgets.fieldCompatible64_goldilocks
      exOptBool_typedLoweredWorld exOptBool_core exOptBool_certOk exOptBool_genReadersWorld
      (root := 0) rfl (by decide) exOptBool_paramsOk hEntryHas evEntry
  have hv42 : v = .lit (.nat 42) := by
    have hrepRet : repOf exOptBoolProg exOptBoolCert (scanFeatures exOptBoolProg)
        (exOptBoolCert.fn 0).ret = .nat natLimit := rfl
    rw [hrepRet] at htvrRes
    generalize hwRes : (.field (42 : ExF) : SourceValue ExF) = wRes at htvrRes
    cases htvrRes with
    | nat hlt =>
      rename_i n
      have hEqF : (n : ExF) = (42 : ExF) := Value.field.inj hwRes.symm
      have hn42 : n = 42 :=
        TypedGadgets.fieldCompatible64_goldilocks.natCast_inj56
          (by omega) (by unfold natLimit; omega) hEqF
      rw [hn42]
  exact ⟨args, ws', h1', h1, k, v, evEntry, hvalsOk', htvrs', hcall, hv42⟩

/-- Concrete exported `Fir.Program` (`exports := [0]`) demonstrating non-vacuous round-trip
instantiation of `genParamsEntry_forward` and `genParamsEntry_backward_sound` (with `tier = .byte256`). -/
private def exExportProg : Fir.Program :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, { key := .const 200 []
             params := [(0, .tobj), (1, .tobj)]
             body := .ret (.var 0)
             vars := 2
             joins := 0 })]
    size := 1
    exports := [0]
    ctors := []
    known := {} }

private def exExportCert : ShapeCert :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, { params := [.natLt 100, .nat]
             ret := .nat
             vars := IxCC.Src.NatMap.ofList [(0, .natLt 100), (1, .nat)]
             joins := .leaf })]
    datas := []
    enums := [] }

private def exExportLp : TypedLower.LoweredProgram :=
  match TypedLower.lowerProgram exExportProg exExportCert {} with
  | .ok lp => lp
  | .error _ =>
    { program := { functions := [], structs := [], enums := [] }
      tier := .none
      exportReps := []
      demand := {}
      cert := exExportCert }

private theorem exExport_lowered :
    TypedLower.lowerProgram exExportProg exExportCert {} = .ok exExportLp := rfl

private theorem exExport_tier : exExportLp.tier = .byte256 := rfl

private theorem exExport_core : coreProgram exExportProg exExportCert = true := by decide

private theorem exExport_certOk : genCertOk exExportProg exExportCert = true := by decide

private theorem exExport_paramsOk :
    (exExportCert.fn 0).params.all (genShapeOk exExportProg exExportCert) = true := by decide

private theorem exExport_noW32 : certUsesW32 exExportProg exExportCert = false := by decide

private theorem exExport_noW64 : certUsesW64 exExportProg exExportCert = false := by decide

private def exExportFns : List Lower.Fn :=
  exExportLp.program.functions ++
  genReaderFns exExportProg exExportCert ++
  [genParamsEntry exExportProg exExportCert 0]

private theorem exExportFns_nodup : (exExportFns.map (·.name)).Nodup := by
  have hnd0 : natDigits 0 = ['0'] := natDigits_lt10 0 (by omega)
  have hnames : exExportFns.map (·.name) =
      ["main0", "f0", "check_u8", "check_u56",
       "_ixvm_gen_read_raw", "_ixvm_gen_check_u56", "_ixvm_gen_read_u8",
       "_ixvm_gen_read_u16", "_ixvm_gen_read_u56", "_ixvm_gen_read_nat_lt",
       "_ixvm_gen_entry_0"] := by
    change [Lower.entryName 0, funName 0, "check_u8", "check_u56",
      genReadRawName, genCheckU56Name, genReadU8Name, genReadU16Name,
      genReadU56Name, genReadNatLtName, genParamsEntryName 0] = _
    simp only [Lower.entryName, funName, genReadRawName, genCheckU56Name, genReadU8Name,
      genReadU16Name, genReadU56Name, genReadNatLtName, genParamsEntryName, hnd0]
    decide
  rw [hnames]; decide

private def exExportWorld : World ExF := mkExWorld exExportFns

private theorem exExport_typedLoweredWorld :
    TypedLoweredWorld exExportProg exExportCert {} exExportLp exExportWorld where
  lowered := ⟨_, exExport_lowered⟩
  byteCheck := fun _ => by
    rw [exExport_tier]
    exact mkExWorld_u8ByteSpec exExportFns
  u64 := fun h => by rw [exExport_tier] at h; cases h
  u32Lib := fun h => by rw [exExport_tier] at h; cases h
  hasFn := fun g hg =>
    mkExWorld_hasFn exExportFns_nodup (List.mem_append_left _ (List.mem_append_left _ hg))

private theorem exExport_genReadersWorld :
    GenReadersWorld exExportWorld exExportProg exExportCert := by
  have hfn : ∀ f ∈ genReaderFns exExportProg exExportCert,
      WorldHasFn exExportWorld (qualified f.name) (f.params.map Prod.fst)
        (qualifyExprF ExF f.body) :=
    fun f hf =>
      mkExWorld_hasFn exExportFns_nodup (List.mem_append_left _ (List.mem_append_right _ hf))
  exact
    { bytes := mkExWorld_bytes exExportFns
      readRaw := hfn genReadRawFn (by simp [genReaderFns, genScalarReaderFns])
      checkU56 := hfn genCheckU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readU8 := hfn genReadU8Fn (by simp [genReaderFns, genScalarReaderFns])
      readU16 := hfn genReadU16Fn (by simp [genReaderFns, genScalarReaderFns])
      readU56 := hfn genReadU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readNatLt := hfn genReadNatLtFn (by simp [genReaderFns, genScalarReaderFns])
      readU32 := fun hw => by rw [exExport_noW32] at hw; cases hw
      readU64 := fun hw => by rw [exExport_noW64] at hw; cases hw
      dataReader := fun d _ hdata _ => by simp [ShapeCert.data?, exExportCert] at hdata }

private theorem exExport_genReadersFwdWorld :
    GenReadersFwdWorld exExportWorld exExportProg exExportCert := by
  have hfn : ∀ f ∈ genReaderFns exExportProg exExportCert,
      GenWorldProvidesFieldFn exExportWorld (qualified f.name) (f.params.map Prod.fst)
        (qualifyExprF ExF f.body) :=
    fun f hf =>
      mkExWorld_providesFieldFn exExportFns_nodup
        (List.mem_append_left _ (List.mem_append_right _ hf))
  exact
    { typedBytes8 := fun _ _ _ _ _ _ _ _ => rfl
      u8_from_field_fwd := mkExWorld_u8_from_field_fwd exExportFns
      u8_from_fields_fwd := mkExWorld_u8_from_fields_fwd exExportFns
      checkU56 := hfn genCheckU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readU8 := hfn genReadU8Fn (by simp [genReaderFns, genScalarReaderFns])
      readU16 := hfn genReadU16Fn (by simp [genReaderFns, genScalarReaderFns])
      readU56 := hfn genReadU56Fn (by simp [genReaderFns, genScalarReaderFns])
      readNatLt := hfn genReadNatLtFn (by simp [genReaderFns, genScalarReaderFns])
      readU32 := fun hw => by rw [exExport_noW32] at hw; cases hw
      readU64 := fun hw => by rw [exExport_noW64] at hw; cases hw
      dataReader := fun d _ hdata _ => by simp [ShapeCert.data?, exExportCert] at hdata }

/-- **Compile-Time Non-Vacuity Round-Trip #2 (`genParamsEntry_forward` →
`genParamsEntry_backward_sound` on exported root `P.exports[0]? = some 0`)**:
constructively runs `genParamsEntry` forward on `[77, 1234]` and extracts `Fir.evalCall` returning
`.lit (.nat 77)` back via `genParamsEntry_backward_sound`. -/
example :
    ∃ (args : List Fir.Val) (ws : List (SourceValue ExF)) (h1 h' : Heap ExF) (k : Nat) (v : Fir.Val),
      EvalFn exExportWorld (qualified (genParamsEntryName 0)) [] [] (.field (77 : ExF)) h' ∧
      ValsOk exExportCert dummyEnc (exExportCert.fn 0).params args ∧
      TVRs exExportProg exExportCert (scanFeatures exExportProg) h1
        ([0, 1].map fun x =>
          repOf exExportProg exExportCert (scanFeatures exExportProg) ((exExportCert.fn 0).var x))
        args ws ∧
      evalCall exExportProg k 0 args = .ok v ∧
      v = .lit (.nat 77) := by
  have hValsOk : ValsOk exExportCert dummyEnc (exExportCert.fn 0).params
      [.lit (.nat 77), .lit (.nat 1234)] :=
    .cons (.natLt (by omega)) (.cons (.nat 1234) .nil)
  have hFits : GenValsFit exExportProg exExportCert (exExportCert.fn 0).params
      [.lit (.nat 77), .lit (.nat 1234)] := by
    have hf0 : GenValFit exExportProg exExportCert (.natLt 100) (.lit (.nat 77)) :=
      .natLt (by
        have hr : repOf exExportProg exExportCert (scanFeatures exExportProg) (.natLt 100) =
            .nat 100 := rfl
        rw [hr]; unfold natLimit; omega)
    exact .cons hf0 (.cons (.nat (by unfold natLimit; omega)) .nil)
  have hRawFwd : GenWorldProvidesFieldFn exExportWorld (qualified genReadRawName) ["pos"]
      (qualifyExprF ExF genReadRawBody) :=
    mkExWorld_providesFieldFn (f := genReadRawFn) exExportFns_nodup
      (List.mem_append_left _ (List.mem_append_right _ (by simp [genReaderFns, genScalarReaderFns])))
  have hEntryFwd : GenWorldProvidesFieldFn exExportWorld (qualified (genParamsEntryName 0)) []
      (qualifyExprF ExF (genParamsEntry exExportProg exExportCert 0).body) :=
    mkExWorld_providesFieldFn (f := genParamsEntry exExportProg exExportCert 0) exExportFns_nodup
      (List.mem_append_right _ List.mem_cons_self)
  have hEntryHas : WorldHasFn exExportWorld (qualified (genParamsEntryName 0)) []
      (qualifyExprF ExF (genParamsEntry exExportProg exExportCert 0).body) :=
    mkExWorld_hasFn (f := genParamsEntry exExportProg exExportCert 0) exExportFns_nodup
      (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨ws, h1, htvrs, hRunEntry⟩ :=
    genParamsEntry_forward TypedGadgets.fieldCompatible64_goldilocks
      exExport_core exExport_certOk exExport_genReadersFwdWorld
      (rootIdx := 0) (root := 0) rfl rfl exExport_paramsOk hEntryFwd
      hValsOk hFits
      (genStreamFwd_of_provides hRawFwd (fun _ => rfl) _)
  cases htvrs with | @cons _ _ _ _ w0 _ h0 htvrs1 =>
  cases htvrs1 with | @cons _ _ _ _ w1 _ _ htvrs2 =>
  cases htvrs2 with | nil =>
  have hw0 : w0 = .field (77 : ExF) := by cases h0; rfl
  have hf0Mem : ∃ f0 ∈ exExportLp.program.functions,
      f0.name = funName 0 ∧
      f0.params.map Prod.fst = ["l0", "l1"] ∧
      f0.body = .var "l0" := by
    have hnd0 : natDigits 0 = ['0'] := natDigits_lt10 0 (by omega)
    have hnd1 : natDigits 1 = ['1'] := natDigits_lt10 1 (by omega)
    refine ⟨(exExportLp.program.functions[1]'(by decide)), List.getElem_mem _, rfl, ?_, ?_⟩
    · change [Lower.localName 0, Lower.localName 1] = _
      simp only [Lower.localName, hnd0, hnd1]
    · change Aiur.Generic.Expr.var (Lower.localName 0) = _
      simp only [Lower.localName, hnd0]
  obtain ⟨f0, hf0In, hf0Name, hf0Params, hf0Body⟩ := hf0Mem
  have hF0Prep : exExportWorld.prepare (qualified (funName 0)) [w0, w1] =
      .ok ([], [("l0", w0), ("l1", w1)], qualifyExprF ExF f0.body) := by
    have hne0 : (qualified f0.name == "U8Byte::check") = false :=
      beq_false_of_ne (qualified_ne_u8_byte_check f0.name)
    have hne1 : (qualified f0.name == "UInt8::from_field") = false :=
      beq_false_of_ne (qualified_ne_u8_from_field f0.name)
    have hne2 : (qualified f0.name == "UInt8::from_fields") = false :=
      beq_false_of_ne (qualified_ne_u8_from_fields f0.name)
    have hfind := find?_qualified_of_nodup exExportFns_nodup
      (List.mem_append_left _ (List.mem_append_left _ hf0In))
    have hlen : f0.params.length = 2 := by
      have := congrArg List.length hf0Params; simpa using this
    rw [← hf0Name]
    simp only [exExportWorld, mkExWorld, hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hfind,
      List.length_cons, List.length_nil, hlen, beq_self_eq_true, hf0Params, List.zip_cons_cons,
      List.zip_nil_right]
  have evRoot : EvalFn exExportWorld (qualified (funName 0)) [w0, w1] h1 (.field (77 : ExF)) h1 := by
    refine .intro hF0Prep ?_
    rw [hf0Body, hw0]
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    exact EvalExpr.var rfl
  have evEntry : EvalFn exExportWorld (qualified (genParamsEntryName 0)) [] []
      (.field (77 : ExF)) h1 := hRunEntry (.field (77 : ExF)) h1 evRoot
  obtain ⟨args, ws', h1', k, v, htvrs', hvalsOk', hcall, htvrRes⟩ :=
    genParamsEntry_backward_sound TypedGadgets.fieldCompatible64_goldilocks
      exExport_typedLoweredWorld exExport_core exExport_certOk exExport_genReadersWorld
      (rootIdx := 0) (root := 0) rfl rfl (by decide) exExport_paramsOk hEntryHas evEntry
  have hv77 : v = .lit (.nat 77) := by
    have hrepRet : repOf exExportProg exExportCert (scanFeatures exExportProg)
        (exExportCert.fn 0).ret = .nat natLimit := rfl
    rw [hrepRet] at htvrRes
    generalize hwRes : (.field (77 : ExF) : SourceValue ExF) = wRes at htvrRes
    cases htvrRes with
    | nat hlt =>
      rename_i n
      have hEqF : (n : ExF) = (77 : ExF) := Value.field.inj hwRes.symm
      have hn77 : n = 77 :=
        TypedGadgets.fieldCompatible64_goldilocks.natCast_inj56
          (by omega) (by unfold natLimit; omega) hEqF
      rw [hn77]
  exact ⟨args, ws', h1', h1, k, v, evEntry, hvalsOk', htvrs', hcall, hv77⟩

end GenNonVacuity

end IxCC.AiurBackend.ParamsEntry

/-! ### Exact Axiom Fences for Generic `ShapeCert` Parameter Decoder (`S4-07`) -/

/--
info: 'IxCC.AiurBackend.ParamsEntry.genReadExpr_backward_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genReadExpr_backward_sound_N

/--
info: 'IxCC.AiurBackend.ParamsEntry.genReadExpr_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genReadExpr_backward_sound

/--
info: 'IxCC.AiurBackend.ParamsEntry.genDataReader_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genDataReader_sound_N

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_backward_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_backward_sound_N

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_backward_sound_noPtrEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_backward_sound_noPtrEq

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_backward_sound

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntry_backward_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntry_backward_sound_N

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntry_backward_sound_noPtrEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntry_backward_sound_noPtrEq

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntry_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntry_backward_sound

/--
info: 'IxCC.AiurBackend.ParamsEntry.genReadExpr_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genReadExpr_forward

/--
info: 'IxCC.AiurBackend.ParamsEntry.genDataReader_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genDataReader_forward

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntryFor_forward

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntry_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.genParamsEntry_forward

/--
info: 'IxCC.AiurBackend.ParamsEntry.encodeGenVal_eq_encodeGenShapeVal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.ParamsEntry.encodeGenVal_eq_encodeGenShapeVal
