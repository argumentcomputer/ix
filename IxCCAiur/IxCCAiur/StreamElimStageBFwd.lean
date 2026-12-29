import IxCCAiur.StreamElimStageBMirrors
import Batteries.Tactic.OpenPrivate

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

open private mulE evalExprN_var_inv_sb evalExprN_tuple2_inv_sb evalExprN_tuple3_inv_sb evalExprN_tuple4_inv_sb evalExprN_tuple5_inv_sb evalExprN_matchValue_nil_sb isFieldExpr_map isCodecPure_map fieldVarsAgree_of_codecEnvRel_fwd from IxCCAiur.StreamElimStageBComb
open private codecWorld_fn_read_u64_le codecWorld_fn_read_tag_u64_add codecWorld_fn_read_tag_wide codecWorld_fn_read_tag_tail codecWorld_fn_read_tag0 codecWorld_fn_read_tag2 codecWorld_fn_read_tag4 codecWorld_fn_read_addr32 codecWorld_fn_read_bytes_slice codecWorld_fn_skip_bytes_n vCodecWorld_prep_read_u64_le vCodecWorld_prep_read_tag_u64_add vCodecWorld_prep_read_tag_wide vCodecWorld_prep_read_tag_tail vCodecWorld_prep_read_tag0 vCodecWorld_prep_read_tag2 vCodecWorld_prep_read_tag4 vCodecWorld_prep_read_addr32 vCodecWorld_prep_skip_bytes_n vCodecWorld_prep_read_bytes_slice evalExprN_u8ToF_to_fromF_fwd evalExprN_pack2_fwd evalExprN_pack3_fwd evalExprN_pack4_fwd evalExprN_pack7_fwd evalExprN_pack_val_field_sb from IxCCAiur.StreamElimStageBMirrors

section VCodecMirrors

variable {F : Type} [Field F] [DecidableEq F]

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

private theorem evalExprN_let_hint_tuple2_inv_fwd {w : World F} {d : Nat}
    {loc : Environment F Nat} {x y ch : String} {t : Generic.Ty}
    {key body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc
      (.letValue (.tuple [.bind x, .bind y]) (.hint t key ch) body) h r h') :
    ∃ (kw : SourceValue F) (hm : Heap F) (cw : Constant F) (vx vy : SourceValue F),
      EvalExprN w d [] loc key h kw hm ∧
      w.typed (t.subst []).toCore cw = true ∧
      cw.toValue = .tuple [vx, vy] ∧
      EvalExprN w d [] ((x, vx) :: (y, vy) :: loc) body hm r h' := by
  cases ev with
  | letValue evH hmH evB =>
    cases evH with
    | hint evK hty =>
      rename_i cw
      cases hcw : cw.toValue with
      | field _ | ptr _ _ | construct _ _ _ =>
        rw [hcw] at hmH; simp [World.matchPattern, matchPatternWith] at hmH
      | tuple vs =>
        rw [hcw] at hmH
        rcases vs with _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩ <;>
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmH
        subst hmH
        exact ⟨_, _, cw, vx, vy, evK, hty, hcw, evB⟩

private theorem evalExprN_let_tuple2_wild2_inv_fwd {w : World F} {d : Nat}
    {loc : Environment F Nat} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue (.tuple [.wildcard, .wildcard]) e body) h r h') :
    ∃ (v0 v1 : SourceValue F) (hm : Heap F),
      EvalExprN w d [] loc e h (.tuple [v0, v1]) hm ∧
      EvalExprN w d [] loc body hm r h' := by
  cases ev with
  | letValue evE hmE evB =>
    rename_i inp _ _
    cases inp with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmE
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmE
      subst hmE
      exact ⟨v0, v1, _, evE, evB⟩

/-- 7. Forward lockstep: `IxCodec::read_tag4` → `vCodecQual d "read_tag4"` (`ixcc.divmod` bit-split, 0 `.store`s). -/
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
      rcases popped with _ | ⟨bHd, _ | _⟩
      · cases hBinds
      case cons.cons => cases hBinds with | cons _ hrest => cases hrest
      cases hBinds with | cons hB0 _ =>
      rcases hB0 with ⟨hSB, hDB⟩
      simp only [letE, seqE, callE, vE, litE, subE, CodecPrimSpec.u8ToF, CodecPrimSpec.mulE, matchE,
        elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evC
      -- 1. bf = UInt8::to_field(b) ↔ UInt8::from_field(b)
      obtain ⟨vBf, _, evBfS, ev1⟩ := Backward.evalExprN_let_bind_inv evC
      obtain ⟨rfl, rfl, evBfD⟩ := evalExprN_u8ToF_to_fromF_fwd (hD := hD) hCodecS.base hu8 hSB hDB evBfS
      have hmBfD : wD.matchPattern [] hD (.bind "bf") (.field (bHd.toNat : F)) =
          .ok (some [("bf", .field (bHd.toNat : F))]) := by
        simp [World.matchPattern, matchPatternWith, pure, Except.pure]
      -- 2. (flag, rem16) = hint(bf, 16)
      obtain ⟨_, _, w1, vFlag, vRem16, evK1, hty1, hw1, ev2⟩ := evalExprN_let_hint_tuple2_inv_fwd ev1
      obtain ⟨_, _, _, rfl, eBf1, e16⟩ := evalExprN_tuple2_inv_sb evK1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf1 (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e16
      have evH1D : EvalExprN wD dSub [] (("bf", .field (bHd.toNat : F)) :: lD)
          (.hint (.tuple [.field, .field]) (.tuple [.var "bf", .literal ((16 : Nat) : F)]) "ixcc.divmod")
          hD w1.toValue hD :=
        .hint (.tuple (.cons (.var (value := .field (bHd.toNat : F)) (by simp)) (.cons .literal .nil)))
          (hHF.typed_eq ▸ hty1)
      have hmH1D : wD.matchPattern [] hD (.tuple [.bind "flag", .bind "rem16"]) w1.toValue =
          .ok (some [("flag", vFlag), ("rem16", vRem16)]) := by
        rw [hw1]
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
      -- 3. (k3, _low) = hint(rem16, 8)
      obtain ⟨_, _, w2, vK3, vLowH, evK2, hty2, hw2, ev3⟩ := evalExprN_let_hint_tuple2_inv_fwd ev2
      obtain ⟨_, _, _, rfl, eRem, e8⟩ := evalExprN_tuple2_inv_sb evK2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eRem (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
      have evH2D : EvalExprN wD dSub []
          (("flag", vFlag) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
          (.hint (.tuple [.field, .field]) (.tuple [.var "rem16", .literal ((8 : Nat) : F)]) "ixcc.divmod")
          hD w2.toValue hD :=
        .hint (.tuple (.cons (.var (value := vRem16) (by simp)) (.cons .literal .nil)))
          (hHF.typed_eq ▸ hty2)
      have hmH2D : wD.matchPattern [] hD (.tuple [.bind "k3", .bind "_low"]) w2.toValue =
          .ok (some [("k3", vK3), ("_low", vLowH)]) := by
        rw [hw2]
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
      -- 4. low = (bf - 16 * flag) - 8 * k3
      obtain ⟨vLo, _, evLo, ev4⟩ := Backward.evalExprN_let_bind_inv ev3
      obtain ⟨_, _, _, eSub1, eMul8, opSub2⟩ := Backward.evalExprN_binary_inv evLo
      obtain ⟨_, _, _, eBf2, eMul16, opSub1⟩ := Backward.evalExprN_binary_inv eSub1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf2 (by simp; rfl)
      obtain ⟨_, vFlag', _, e16', eFl, opMul16⟩ := Backward.evalExprN_binary_inv eMul16
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e16'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eFl (by simp; rfl)
      cases vFlag with
      | ptr _ _ | tuple _ | construct _ _ _ => simp [evalBinOp] at opMul16
      | field flF =>
        simp only [evalBinOp, Except.ok.injEq] at opMul16; subst opMul16
        simp only [evalBinOp, Except.ok.injEq] at opSub1; subst opSub1
        obtain ⟨_, vK3', _, e8', eK3, opMul8⟩ := Backward.evalExprN_binary_inv eMul8
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK3 (by simp; rfl)
        cases vK3 with
        | ptr _ _ | tuple _ | construct _ _ _ => simp [evalBinOp] at opMul8
        | field k3F =>
          simp only [evalBinOp, Except.ok.injEq] at opMul8; subst opMul8
          simp only [evalBinOp, Except.ok.injEq] at opSub2; subst opSub2
          set loF : F := (bHd.toNat : F) - ((16 : Nat) : F) * flF - ((8 : Nat) : F) * k3F
          have evLoD : EvalExprN wD dSub []
              (("k3", .field k3F) :: ("_low", vLowH) :: ("flag", .field flF) :: ("rem16", vRem16) ::
               ("bf", .field (bHd.toNat : F)) :: lD)
              (.binary .sub
                (.binary .sub (.var "bf") (.binary .mul (.literal ((16 : Nat) : F)) (.var "flag")))
                (.binary .mul (.literal ((8 : Nat) : F)) (.var "k3")))
              hD (.field loF) hD :=
            .binary
              (.binary (.var (value := .field (bHd.toNat : F)) (by simp))
                (.binary .literal (.var (value := .field flF) (by simp)) rfl) rfl)
              (.binary .literal (.var (value := .field k3F) (by simp)) rfl) rfl
          have hmLoD : wD.matchPattern [] hD (.bind "low") (.field loF) =
              .ok (some [("low", .field loF)]) := by
            simp [World.matchPattern, matchPatternWith, pure, Except.pure]
          -- 5. (_, _) = UInt8::from_fields(32 * low, flag)
          obtain ⟨vFF0, vFF1, _, evFF, ev5⟩ := evalExprN_let_tuple2_wild2_inv_fwd ev4
          cases evFF with
          | call hltFF haFF calFF =>
            cases haFF with | cons eA1 t1 =>
            cases t1 with | cons eA2 t2 =>
            cases t2
            obtain ⟨_, _, _, e32, eLow1, op32⟩ := Backward.evalExprN_binary_inv eA1
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e32
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLow1 (by simp; rfl)
            simp only [evalBinOp, Except.ok.injEq] at op32; subst op32
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eA2 (by simp; rfl)
            simp only [instanceName, Option.getD_some, List.map_nil, Instance.symbol,
              List.isEmpty_nil, ↓reduceIte] at calFF
            obtain ⟨rfl, calFFD⟩ := hHF.u8 "UInt8::from_fields" (by decide) (h2 := hD) calFF
            have evFFD : EvalExprN wD dSub []
                (("low", .field loF) :: ("k3", .field k3F) :: ("_low", vLowH) ::
                 ("flag", .field flF) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
                (.call "UInt8::from_fields" (some [])
                  [.binary .mul (.literal ((32 : Nat) : F)) (.var "low"), .var "flag"])
                hD (.tuple [vFF0, vFF1]) hD :=
              .call hltFF
                (.cons (.binary .literal (.var (value := .field loF) (by simp)) rfl)
                  (.cons (.var (value := .field flF) (by simp)) .nil)) calFFD
            have hmFFD : wD.matchPattern [] hD (.tuple [.wildcard, .wildcard]) (.tuple [vFF0, vFF1]) =
                .ok (some []) := by
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
            -- 6. assertEq(k3 * (k3 - 1), 0)
            obtain ⟨vAss, _, evAss, evM⟩ := Backward.evalExprN_let_wildcard_inv ev5
            cases evAss with
            | builtin haAss happ =>
              cases haAss with | cons eAssL t1 =>
              cases t1 with | cons eAssR t2 =>
              cases t2
              obtain ⟨_, _, _, eK3a, eSubK, opMulK⟩ := Backward.evalExprN_binary_inv eAssL
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK3a (by simp; rfl)
              obtain ⟨_, _, _, eK3b, eOne, opSubK⟩ := Backward.evalExprN_binary_inv eSubK
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK3b (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eOne
              simp only [evalBinOp, Except.ok.injEq] at opSubK; subst opSubK
              simp only [evalBinOp, Except.ok.injEq] at opMulK; subst opMulK
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eAssR
              have evAssD : EvalExprN wD dSub []
                  (("low", .field loF) :: ("k3", .field k3F) :: ("_low", vLowH) ::
                   ("flag", .field flF) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
                  (.builtin (.assertEq (Lower.assertion "codec.read_tag4: k3 bool"))
                    [.binary .mul (.var "k3") (.binary .sub (.var "k3") (.literal ((1 : Nat) : F))),
                     .literal ((0 : Nat) : F)])
                  hD vAss hD :=
                .builtin
                  (.cons (.binary (.var (value := .field k3F) (by simp))
                    (.binary (.var (value := .field k3F) (by simp)) .literal rfl) rfl)
                    (.cons .literal .nil)) happ
              have hmAssD : wD.matchPattern [] hD .wildcard vAss = .ok (some []) := by
                simp [World.matchPattern, matchPatternWith, pure, Except.pure]
              -- 7. match k3
              obtain ⟨vk3', _, _, _, evK3m, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evK3m (by simp; rfl)
              have wrapD : ∀ {rD' : SourceValue F},
                  EvalExprN wD dSub []
                    (("low", .field loF) :: ("k3", .field k3F) :: ("_low", vLowH) ::
                     ("flag", .field flF) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
                    (.matchValue (.var "k3")
                      [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
                      , (.wildcard,
                         .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                           (.call (vCodecQual d "read_tag_tail") (some [])
                             [.var "low", .literal ((4 : Nat) : F), .var "rest"])
                           (.matchValue (.var "ok")
                             [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                             , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) ])
                    hD rD' hD →
                  EvalExprN wD dSub [] lD
                    (.letValue (.bind "bf") (u8FromFF (.var "b")) <|
                     .letValue (.tuple [.bind "flag", .bind "rem16"])
                       (.hint (.tuple [.field, .field]) (.tuple [.var "bf", .literal ((16 : Nat) : F)]) "ixcc.divmod") <|
                     .letValue (.tuple [.bind "k3", .bind "_low"])
                       (.hint (.tuple [.field, .field]) (.tuple [.var "rem16", .literal ((8 : Nat) : F)]) "ixcc.divmod") <|
                     .letValue (.bind "low")
                       (.binary .sub
                         (.binary .sub (.var "bf") (.binary .mul (.literal ((16 : Nat) : F)) (.var "flag")))
                         (.binary .mul (.literal ((8 : Nat) : F)) (.var "k3"))) <|
                     .letValue (.tuple [.wildcard, .wildcard])
                       (.call "UInt8::from_fields" (some [])
                         [.binary .mul (.literal ((32 : Nat) : F)) (.var "low"), .var "flag"]) <|
                     .letValue .wildcard
                       (.builtin (.assertEq (Lower.assertion "codec.read_tag4: k3 bool"))
                         [.binary .mul (.var "k3") (.binary .sub (.var "k3") (.literal ((1 : Nat) : F))),
                          .literal ((0 : Nat) : F)]) <|
                     .matchValue (.var "k3")
                       [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
                       , (.wildcard,
                          .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                            (.call (vCodecQual d "read_tag_tail") (some [])
                              [.var "low", .literal ((4 : Nat) : F), .var "rest"])
                            (.matchValue (.var "ok")
                              [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                              , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) ])
                    hD rD' hD := fun hM =>
                .letValue evBfD hmBfD
                  (.letValue evH1D hmH1D
                    (.letValue evH2D hmH2D
                      (.letValue evLoD hmLoD
                        (.letValue evFFD hmFFD
                          (.letValue evAssD hmAssD
                            (by simpa only [List.nil_append, List.cons_append] using hM))))))
              rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hno0, hselW⟩
              · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
                split at hm0; swap; · cases hm0
                next hk0 =>
                simp only [Except.ok.injEq, Option.some.injEq] at hm0; subst hm0
                rw [List.nil_append] at evArm
                obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e0, e1, e2, e3, e4⟩ :=
                  evalExprN_tuple5_inv_sb evArm
                obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb e1 (by simp; rfl)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb e2 (by simp; rfl)
                obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e3
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb e4 (by simp [hRS]; rfl)
                have hk0' : k3F = 0 := by simpa [Nat.cast_zero] using hk0.symm
                have hselD : SourceSemantics.selectArm wD [] hD (.field k3F)
                    [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
                    , (.wildcard,
                       .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                         (.call (vCodecQual d "read_tag_tail") (some [])
                           [.var "low", .literal ((4 : Nat) : F), .var "rest"])
                         (.matchValue (.var "ok")
                           [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                           , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ])) ] =
                    .ok (some ([], .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])) := by
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, hk0', bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
                have evArmD : EvalExprN wD dSub []
                    (("low", .field loF) :: ("k3", .field k3F) :: ("_low", vLowH) ::
                     ("flag", .field flF) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
                    (.tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
                    hD (.tuple [.field 1, .field flF, .field loF, .field 0, vR]) hD :=
                  .tuple (.cons .literal (.cons (.var (by simp)) (.cons (.var (by simp))
                    (.cons .literal (.cons (.var (by simp [hRD])) .nil)))))
                exact ⟨_, hD, ⟨rfl, rfl, by
                    simpa [Nat.cast_zero, Nat.cast_one] using
                      (CodecValRel.tuple (.cons (.field _) (.cons (.field _) (.cons (.field _)
                        (.cons (.field _) (.cons (.stream hsR hdR) .nil))))))⟩,
                  wrapD (.matchValue (.var (by simp)) hselD (by simpa only [List.nil_append] using evArmD))⟩
              · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselE⟩
                · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                    Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
                  rw [List.nil_append] at evArm
                  have hne0 : k3F ≠ (0 : F) := by
                    simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                      pure, Except.pure] at hno0
                    split at hno0
                    · cases hno0
                    · next h => exact by simpa [Nat.cast_zero] using Ne.symm h
                  cases evArm with
                  | letValue evTail hmTup evM2 =>
                    cases evTail with
                    | call hltTail haTail calTail =>
                      cases haTail with | cons eLowT t1 =>
                      cases t1 with | cons e4T t2 =>
                      cases t2 with | cons eRestT t3 =>
                      cases t3
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLowT (by simp; rfl)
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e4T
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eRestT (by simp [hRS]; rfl)
                      simp only [instanceName, Option.getD_some, List.map_nil, Instance.symbol,
                        List.isEmpty_nil, ↓reduceIte] at calTail
                      obtain ⟨rfl, vTailD, hrTail, calTailD⟩ :=
                        vCodec_read_tag_tail_fwd fc hneCtor hCodecS hHF hu8 hVC hsR hdR calTail
                      cases hrTail with
                      | field _ => simp [World.matchPattern, matchPatternWith] at hmTup
                      | stream hsT _ => cases hsT <;> simp [World.matchPattern, matchPatternWith] at hmTup
                      | tuple items =>
                        rcases items with _ | ⟨hrOk, _ | ⟨hrLo, _ | ⟨hrHi, _ | ⟨hrR, _ | _⟩⟩⟩⟩
                        all_goals try (simp [World.matchPattern, matchPatternWith] at hmTup)
                        rename_i vOkS vOkD vLoS vLoD vHiS vHiD vRS vRD
                        simp [matchPatternWith, matchListWith,
                          bind, Except.bind, pure, Except.pure] at hmTup
                        subst hmTup
                        have hmTupD : wD.matchPattern [] hD
                            (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
                            (.tuple [vOkD, vLoD, vHiD, vRD]) =
                            .ok (some [("ok", vOkD), ("lo", vLoD), ("hi", vHiD), ("r", vRD)]) := by
                          simp [World.matchPattern, matchPatternWith, matchListWith,
                            bind, Except.bind, pure, Except.pure]
                        have evTailD : EvalExprN wD dSub []
                            (("low", .field loF) :: ("k3", .field k3F) :: ("_low", vLowH) ::
                             ("flag", .field flF) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
                            (.call (vCodecQual d "read_tag_tail") (some [])
                              [.var "low", .literal ((4 : Nat) : F), .var "rest"])
                            hD (.tuple [vOkD, vLoD, vHiD, vRD]) hD :=
                          .call hltTail
                            (.cons (.var (by simp)) (.cons .literal (.cons (.var (by simp [hRD])) .nil)))
                            calTailD
                        obtain ⟨vOk', _, _, _, evOk', hsel2, evArm2⟩ :=
                          KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append] using evM2)
                        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk' (by simp; rfl)
                        have hselD : SourceSemantics.selectArm wD [] hD (.field k3F)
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
                          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                            Aiur.Pattern.bindings, hne0.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
                        rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm1, rfl⟩ | ⟨hno1, hsel2W⟩
                        · cases vOkS with
                          | ptr _ _ | tuple _ | construct _ _ _ =>
                            simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hm1
                          | field okF =>
                            have hOkDEq := hrOk.field_inv_fwd; subst hOkDEq
                            simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                              pure, Except.pure] at hm1
                            split at hm1; swap; · cases hm1
                            next hok1 =>
                            simp only [Except.ok.injEq, Option.some.injEq] at hm1; subst hm1
                            rw [List.nil_append] at evArm2
                            obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e0, e1, e2, e3, e4⟩ :=
                              evalExprN_tuple5_inv_sb evArm2
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb e1 (by simp; rfl)
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb e2 (by simp; rfl)
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb e3 (by simp; rfl)
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb e4 (by simp; rfl)
                            have hok1' : okF = 1 := by simpa [Nat.cast_one] using hok1.symm
                            have hsel2D : SourceSemantics.selectArm wD [] hD (.field okF)
                                [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                                , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ] =
                                .ok (some ([], .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])) := by
                              simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                                Aiur.Pattern.bindings, hok1', bind, Except.bind, pure, Except.pure, eq_self, ↓reduceIte]
                            have evArm2D : EvalExprN wD dSub []
                                (("ok", .field okF) :: ("lo", vLoD) :: ("hi", vHiD) :: ("r", vRD) ::
                                 ("low", .field loF) :: ("k3", .field k3F) :: ("_low", vLowH) ::
                                 ("flag", .field flF) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
                                (.tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                                hD (.tuple [.field 1, .field flF, vLoD, vHiD, vRD]) hD :=
                              .tuple (.cons .literal (.cons (.var (by simp)) (.cons (.var (by simp))
                                (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)))))
                            exact ⟨_, hD, ⟨rfl, rfl, by
                                simpa [Nat.cast_one] using
                                  (CodecValRel.tuple (.cons (.field _) (.cons (.field _) (.cons hrLo
                                    (.cons hrHi (.cons hrR .nil))))))⟩,
                              wrapD (.matchValue (.var (by simp)) hselD
                                (.letValue evTailD hmTupD
                                  (.matchValue (.var (by simp)) hsel2D
                                    (by simpa only [List.nil_append, List.cons_append] using evArm2D))))⟩
                        · rcases Blake3Spec.selectArm_cons_inv hsel2W with ⟨hm2W, rfl⟩ | ⟨_, hsel2E⟩
                          · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                              Except.ok.injEq, Option.some.injEq] at hm2W; subst hm2W
                            rw [List.nil_append] at evArm2
                            obtain ⟨_, _, _, _, vSS, _, _, _, _, rfl, e0, e1, e2, e3, eS⟩ :=
                              evalExprN_tuple5_inv_sb evArm2
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e3
                            obtain ⟨hfS, rfl⟩ := Backward.evalExprN_var_inv eS
                            have hfS0 : lS.find? (·.1 == "s") = some ("s", vSS) := by
                              simpa using hfS
                            obtain ⟨vSD, hfD0, hrS⟩ := he.find?_fwd (by decide) hfS0
                            have hsel2D : SourceSemantics.selectArm wD [] hD vOkD
                                [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
                                , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) ] =
                                .ok (some ([], .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"])) := by
                              cases hrOk with
                              | field okF =>
                                have hne1 : okF ≠ (1 : F) := by
                                  simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                                    pure, Except.pure] at hno1
                                  split at hno1
                                  · cases hno1
                                  · next h => exact by simpa [Nat.cast_one] using Ne.symm h
                                simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                                  Aiur.Pattern.bindings, hne1.symm, bind, Except.bind, pure, Except.pure, ↓reduceIte]
                              | tuple _ =>
                                simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                                  Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
                              | stream _ hdOk =>
                                cases hdOk <;>
                                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                                    Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure]
                            have evArm2D : EvalExprN wD dSub []
                                (("ok", vOkD) :: ("lo", vLoD) :: ("hi", vHiD) :: ("r", vRD) ::
                                 ("low", .field loF) :: ("k3", .field k3F) :: ("_low", vLowH) ::
                                 ("flag", .field flF) :: ("rem16", vRem16) :: ("bf", .field (bHd.toNat : F)) :: lD)
                                (.tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"])
                                hD (.tuple [.field 0, .field 0, .field 0, .field 0, vSD]) hD :=
                              .tuple (.cons .literal (.cons .literal (.cons .literal
                                (.cons .literal (.cons (.var (by simp [hfD0])) .nil)))))
                            exact ⟨_, hD, ⟨rfl, rfl, by
                                simpa [Nat.cast_zero] using
                                  (CodecValRel.tuple (.cons (.field _) (.cons (.field _) (.cons (.field _)
                                    (.cons (.field _) (.cons hrS .nil))))))⟩,
                              wrapD (.matchValue (.var (by simp)) hselD
                                (.letValue evTailD hmTupD
                                  (.matchValue (.var (by simp)) hsel2D
                                    (by simpa only [List.nil_append, List.cons_append] using evArm2D))))⟩
                          · exact False.elim (Blake3Spec.selectArm_nil_inv hsel2E)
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


end VCodecMirrors

end IxCC.AiurBackend.StreamElimStageB
