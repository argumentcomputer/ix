import IxCCAiur.CodecBytesBoundRel
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecBytesBoundSound

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower
  (natLimit qualified qualifyName qualifyPat qualifyExpr qualifyExprF
   hasDoubleColon hasDoubleColon_false_of_no_colon natDigits
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF ctorNameOf)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible WorldHasFn
   evalFn_plain_inv evalExpr_var_inv evalExpr_literal_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv)
open IxCC.AiurBackend.Backward
  (EvalFnN evalFnN_plain_inv evalExprN_var_inv evalExprN_load_inv evalExprN_store_inv)
open IxCC.AiurBackend.KernelPrimSpec (evalExprN_call1_inv evalExprN_match_inv)
open IxCC.AiurBackend.Blake3Spec
  (bv byteStreamEnum evalExpr_load_inv evalExpr_store_inv evalExpr_match_inv
   evalExpr_match_lit_wild_inv evalExpr_call5_inv selectArm_cons_inv)
open IxCC.AiurBackend.TypedRep
  (Rep repOf scanFeatures dataName dataQName enumQName dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRs TVRDataFields TVRDataNode
   TVR_nat_inv TVR_w8_inv TVR_data_noPtr_inv TVR_data_ptr_inv)
open IxCC.AiurBackend.BoundLink
  (funParamReps funRetRep ChipSpec BoundSound BoundSound.ofChipAndBody
   DigestWordsLayout firDigestWords TVR_firDigestWords_unboxed TVR_firDigestWords_boxed)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel)
open IxCC.AiurBackend.BytesPrimSpec
  (BytesPrimContracts checkBytesPrimWorld digestWordsVal
   words8ToDigest64 words32ToBlock128 digest64LoWords digest64HiWords)
open IxCC.AiurBackend.CodecPrimSpec
  (CodecPrimBaseContracts CodecPrimContracts checkCodecPrimWorld
   checkCodecPrimBaseTables checkCodecPrimBaseFns codecPrimBaseContracts_of_check
   split56 u64Limit decodeTagN0 decodeTagN2 decodeTagN4 decodeU64LE decodeAddr32
   takeBytesSlice skipBytesN encodeU32LE encodeTagN0 encodeTagN4)
open IxCC.AiurBackend.CodecPrimLink
  (MonoByteListDesc codecDataByteListToStreamName codecStreamToDataByteListName
   codecDataByteListToStreamBody codecStreamToDataByteListBody
   eval_codecStreamToDataByteList_sound)
open IxCC.AiurBackend.ContainerPrimSpec
  (ContainerPrimContracts checkContainerPrimWorld
   AddrRefRel addressOfWords8 RadixMap RepRadixMap
   radixNodeEnum addrBucketEnum genericFnSym)

open private evalExpr_var_eq evalExpr_construct_some_nil_inv from IxCCAiur.CodecBytesBoundCore
open private OptionOutLayout.eval_wrapExpr_arm_inv find?_behind_extEnv from IxCCAiur.CodecBytesBoundContainer

/-! ## Section 8: Headline `BigNatChainBridge.BigBoundSoundRelative` Certifiers (`C3b-1`, `C3b-2`, `C3b-3`, `H7`)

Bridges all 41 binding templates (7 `BytesPrim` + 2 `Blake3` stream-hash incl. pure `Blake3::hash` +
10 `CodecPrim` + 5 `ContainerPrim` + 17 `KernelPrim`) directly into the headline theorem's exact
`IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative` predicate, with genuine `EvalFnN`
depth-indexed input-size / traversal-step bounds proved from the operational chip definitions for
all 12 recursive binding templates. -/

section HeadlineBigBoundSoundRelative

open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast BTVR BTVRs paramBigReps retBigRep)
open IxCC.AiurBackend.BigNatChainBridge
  (BigChipSpecN BigBoundSoundRelative evalFnN_redirect_of_le)
open IxCC.AiurBackend.TypedBackward (dummyEnc)
open IxCC.Fir.Shape (ValsOk)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.KernelPrimSpec
  (RepLimbs RepLimbsC RepSignedNat KernelPrimIxCKContracts KernelPrimIxCKContractsN
   checkKernelPrimWorld bytesCommonPrefixLen)

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Section 8.0: Generic Conversion `BigBoundCallRel` → `BigBoundSoundRelative` (`C3b-1`) -/

/-- **Direct Bridge (`C3b-1`):** Every `BigBoundCallRel` proof at linear call-relative budget
`fun d' => (slope + 1) * (d' + 1) + slack` immediately yields the headline theorem's exact
`BigNatChainBridge.BigBoundSoundRelative P cert plan world g chip slope slack`. -/
theorem BigBoundCallRel.toBigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    (hb : BigBoundCallRel P cert plan world g chip (fun d' => (slope + 1) * (d' + 1) + slack)) :
    BigBoundSoundRelative P cert plan world g chip slope slack := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  refine ⟨firSpec, hchip, ?_, evalFnN_redirect_of_le hred⟩
  intro d' vs v hspec
  exact hbody d' vs v hspec

/-- Lift any depth-indexed `BoundLink.ChipSpecN` + `BigSlotBridge` directly into
`BigNatChainBridge.BigBoundSoundRelative`. -/
theorem BigBoundSoundRelative.ofChipSpecN {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BoundLink.ChipSpecN P cert world g chip firSpec)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hbody : ∀ d' vs v, firSpec d' vs v →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  BigBoundSoundRelative.ofChipAndBodyLe
    { chip_specN := fun fd hfun d' vs ws h r h' hbtvrs hvsOk evN => by
        obtain ⟨v, hsp, htvr⟩ :=
          hchip.chip_specN fd hfun d' vs ws h r h'
            (hslots.params_to_tvr fd hfun h vs ws hbtvrs) hvsOk evN
        exact ⟨v, hsp, hslots.ret_to_btvr h' v r htvr⟩ }
    hbody hred

/-- Lift an O(1) depth-independent `BoundLink.ChipSpec` + `BigSlotBridge` directly into
`BigNatChainBridge.BigBoundSoundRelative` (only for non-recursive chips whose Fir clock is
uniformly bounded by `slack`). -/
theorem BigBoundSoundRelative.ofChipSpecConst {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hbody : ∀ vs v, firSpec vs v → ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  BigBoundSoundRelative.ofChipSpecN hchip.toChipSpecN hslots
    (fun _ vs v hs => let ⟨k, hk, hrun⟩ := hbody vs v hs; ⟨k, by omega, hrun⟩)
    hred

/-! ### Section 8.1: Genuine `EvalFnN` Depth-Indexed Operational Bounds (`C3b-2`) -/

/-! #### 8.1.1 `CodecPrim`: `IxCodec::skip_bytes_n` and `IxCodec::read_bytes_slice` -/

omit [Field F] in
private theorem selectArm_lit_step_loc {world : World F} {h : Heap F} {x k : F}
    {body : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hsel : selectArm world [] h (.field x) ((.literal k, body) :: rest) = .ok (some (bs, arm))) :
    (x = k ∧ bs = [] ∧ arm = body) ∨
    (x ≠ k ∧ selectArm world [] h (.field x) rest = .ok (some (bs, arm))) := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, hrest⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      pure, Except.pure] at hm
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at hm
      exact .inl ⟨hkx.symm, hm.symm, rfl⟩
    · simp only [hkx, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at hm
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      pure, Except.pure] at hno
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at hno
    · exact .inr ⟨Ne.symm hkx, hrest⟩

omit [Field F] in
private theorem selectArm_wild_only_loc {world : World F} {h : Heap F} {v : SourceValue F}
    {body : Aiur.Generic.Expr F} {bs : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hsel : selectArm world [] h v [(.wildcard, body)] = .ok (some (bs, arm))) :
    bs = [] ∧ arm = body := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, _⟩
  · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hm
    exact ⟨hm.symm, rfl⟩
  · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hno

private theorem evalExprN_popOne_stream_loc {world : World F} {d : Nat}
    {locals : Environment F Nat} {bs : List UInt8} {sPtr : SourceValue F}
    {curNm bVar rVar : String} {failExpr contExpr : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == curNm) = some (curNm, sPtr))
    (hbs : ByteStreamRel h bs sPtr)
    (ev : Backward.EvalExprN world d [] locals
      (.matchValue (.load (.var curNm))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar], contExpr)])
      h r h') :
    bs = [] ∨
    (∃ hd tl vhd vtl, bs = hd :: tl ∧ ByteStreamRel h tl vtl ∧
      Backward.EvalExprN world d [] ((bVar, vhd) :: (rVar, vtl) :: locals) contExpr h r h') := by
  rcases KernelPrimSpec.evalExprN_match_list_var_inv hlook hbs ev with
    ⟨hNil, _⟩ | ⟨hd, tl, vhd, vtl, hbsEq, _, htl, evCont⟩
  · exact .inl hNil
  · exact .inr ⟨hd, tl, vhd, vtl, hbsEq, htl, evCont⟩

private theorem evalExprN_pop8_stream_loc {world : World F} {d : Nat}
    {locals : Environment F Nat} {bs : List UInt8} {sPtr : SourceValue F}
    {failExpr contExpr : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == "s") = some ("s", sPtr))
    (hbs : ByteStreamRel h bs sPtr)
    (ev : Backward.EvalExprN world d [] locals
      (.matchValue (.load (.var "s"))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b0", .bind "b0_r"],
          .matchValue (.load (.var "b0_r"))
            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b1", .bind "b1_r"],
              .matchValue (.load (.var "b1_r"))
                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b2", .bind "b2_r"],
                  .matchValue (.load (.var "b2_r"))
                    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b3", .bind "b3_r"],
                      .matchValue (.load (.var "b3_r"))
                        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b4", .bind "b4_r"],
                          .matchValue (.load (.var "b4_r"))
                            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b5", .bind "b5_r"],
                              .matchValue (.load (.var "b5_r"))
                                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b6", .bind "b6_r"],
                                  .matchValue (.load (.var "b6_r"))
                                    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                                     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b7", .bind "r8"],
                                      contExpr)])])])])])])])])
      h r h') :
    bs.length < 8 ∨
    (∃ tl r8Ptr pfx, bs.length = 8 + tl.length ∧ ByteStreamRel h tl r8Ptr ∧
      (∀ p ∈ pfx, p.1 ∈ ["b0", "b0_r", "b1", "b1_r", "b2", "b2_r", "b3", "b3_r",
        "b4", "b4_r", "b5", "b5_r", "b6", "b6_r", "b7", "r8"]) ∧
      (pfx ++ locals).find? (·.1 == "r8") = some ("r8", r8Ptr) ∧
      Backward.EvalExprN world d [] (pfx ++ locals) contExpr h r h') := by
  rcases evalExprN_popOne_stream_loc hlook hbs ev with rfl | ⟨_, tl0, vb0, vr0, rfl, htl0, ev1⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl0 ev1 with rfl | ⟨_, tl1, vb1, vr1, rfl, htl1, ev2⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl1 ev2 with rfl | ⟨_, tl2, vb2, vr2, rfl, htl2, ev3⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl2 ev3 with rfl | ⟨_, tl3, vb3, vr3, rfl, htl3, ev4⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl3 ev4 with rfl | ⟨_, tl4, vb4, vr4, rfl, htl4, ev5⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl4 ev5 with rfl | ⟨_, tl5, vb5, vr5, rfl, htl5, ev6⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl5 ev6 with rfl | ⟨_, tl6, vb6, vr6, rfl, htl6, ev7⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl6 ev7 with rfl | ⟨_, tl7, vb7, vr8, rfl, htl7, ev8⟩
  · exact .inl (by simp)
  refine .inr ⟨tl7, vr8,
    [("b7", vb7), ("r8", vr8), ("b6", vb6), ("b6_r", vr6), ("b5", vb5), ("b5_r", vr5),
     ("b4", vb4), ("b4_r", vr4), ("b3", vb3), ("b3_r", vr3), ("b2", vb2), ("b2_r", vr2),
     ("b1", vb1), ("b1_r", vr1), ("b0", vb0), ("b0_r", vr0)],
    by simp only [List.length_cons]; omega, htl7, ?_, rfl, ev8⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private def pop8StreamNat (failExpr contExpr : Lower.Expr) : Lower.Expr :=
  .matchValue (.load (.var "s"))
    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b0", .bind "b0_r"],
      .matchValue (.load (.var "b0_r"))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b1", .bind "b1_r"],
          .matchValue (.load (.var "b1_r"))
            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b2", .bind "b2_r"],
              .matchValue (.load (.var "b2_r"))
                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b3", .bind "b3_r"],
                  .matchValue (.load (.var "b3_r"))
                    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b4", .bind "b4_r"],
                      .matchValue (.load (.var "b4_r"))
                        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b5", .bind "b5_r"],
                          .matchValue (.load (.var "b5_r"))
                            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b6", .bind "b6_r"],
                              .matchValue (.load (.var "b6_r"))
                                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b7", .bind "r8"],
                                  contExpr)])])])])])])]) ]

omit [DecidableEq F] in
private theorem pop8StreamNat_map (failExpr contExpr : Lower.Expr) :
    (pop8StreamNat failExpr contExpr).map (Nat.cast : Nat → F) =
    .matchValue (.load (.var "s"))
      [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
       (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b0", .bind "b0_r"],
        .matchValue (.load (.var "b0_r"))
          [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
           (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b1", .bind "b1_r"],
            .matchValue (.load (.var "b1_r"))
              [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
               (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b2", .bind "b2_r"],
                .matchValue (.load (.var "b2_r"))
                  [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                   (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b3", .bind "b3_r"],
                    .matchValue (.load (.var "b3_r"))
                      [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                       (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b4", .bind "b4_r"],
                        .matchValue (.load (.var "b4_r"))
                          [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                           (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b5", .bind "b5_r"],
                            .matchValue (.load (.var "b5_r"))
                              [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                               (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b6", .bind "b6_r"],
                                .matchValue (.load (.var "b6_r"))
                                  [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                                   (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b7", .bind "r8"],
                                    contExpr.map (Nat.cast : Nat → F))])])])])])])]) ] := by
  simp only [pop8StreamNat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]

private def skipWildFailNat : Lower.Expr :=
  .tuple [.literal 0, .var "s"]

private def skipWildContNat : Lower.Expr :=
  .letValue (.tuple [.bind "ok", .bind "rest"])
    (.call "IxCodec::skip_bytes_n" (some []) [.binary .sub (.var "n") (.literal 8), .var "r8"])
    (.matchValue (.var "ok")
      [(.literal 1, .tuple [.literal 1, .var "rest"]),
       (.wildcard, skipWildFailNat)])

private def readCons8Nat : Lower.Expr :=
  ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"].foldr
    (fun b acc => .store (.construct "Lists::Node" (some [.field]) "Cons" [.var b, acc]))
    (.var "tl")

private def readWildFailNat : Lower.Expr :=
  .tuple [.literal 0, .store (.construct "Lists::Node" (some [.field]) "Nil" []), .var "s"]

private def readWildContNat : Lower.Expr :=
  .letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
    (.call "IxCodec::read_bytes_slice" (some []) [.binary .sub (.var "n") (.literal 8), .var "r8"])
    (.matchValue (.var "ok")
      [(.literal 1, .tuple [.literal 1, readCons8Nat, .var "rest"]),
       (.wildcard, .tuple [.literal 0, .var "tl", .var "s"])])

private theorem codecWorld_skip_bytes_n_fn {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    WorldHasFn world "IxCodec::skip_bytes_n" ["n", "s"]
      ((CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field).map
        (Nat.cast : Nat → F)) :=
  w.hasFn _ (by
    apply List.mem_map_of_mem
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))))))))

private theorem codecWorld_read_bytes_slice_fn {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    WorldHasFn world "IxCodec::read_bytes_slice" ["n", "s"]
      ((CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field).map
        (Nat.cast : Nat → F)) :=
  w.hasFn _ (by
    apply List.mem_map_of_mem
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))

/-- **Depth-indexed input-size bound for `IxCodec::skip_bytes_n` (`C3b-2`):**
any `EvalFnN world d` call on `(n, bs)` with `n < natLimit` satisfies
`Nat.min n bs.length ≤ 8 * (d + 1)`. -/
theorem eval_skip_bytes_n_N_bound (fc : FieldCompatible F) {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    ∀ (d : Nat) {n : Nat} (_ : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F}
      {h h' : Heap F},
      ByteStreamRel h bs sPtr →
      EvalFnN world d "IxCodec::skip_bytes_n" [.field (n : F), sPtr] h r h' →
      Nat.min n bs.length ≤ 8 * (d + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro n hn bs sPtr r h h' hbs ev
    have hfn := codecWorld_skip_bytes_n_fn w
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
    simp only [CodecPrimSpec.codecSkipBytesNBody, Lower.matchE, Lower.vE, Lower.litE,
      Lower.subE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evN
    rcases selectArm_lit_step_loc hsel with ⟨hn0, _, _⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn0
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel1 with ⟨hn1, _, _⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn1
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel2 with ⟨hn2, _, _⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn2
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel3 with ⟨hn3, _, _⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn3
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel4 with ⟨hn4, _, _⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn4
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel5 with ⟨hn5, _, _⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn5
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel6 with ⟨hn6, _, _⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn6
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel7 with ⟨hn7, _, _⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn7
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    obtain ⟨rfl, rfl⟩ := selectArm_wild_only_loc hselW
    rw [List.nil_append] at evArm
    have hnGe8 : 8 ≤ n := by
      have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
        ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
         fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
         fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
      omega
    change Backward.EvalExprN world d [] [("n", .field (n : F)), ("s", sPtr)]
      ((pop8StreamNat skipWildFailNat skipWildContNat).map (Nat.cast : Nat → F)) h r h' at evArm
    rw [pop8StreamNat_map] at evArm
    rcases evalExprN_pop8_stream_loc rfl hbs evArm with
      hlt8 | ⟨tl, r8Ptr, pfx, hlenEq, htl, hpfx, hr8, evCont⟩
    · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
    · simp only [skipWildContNat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evCont
      have hN' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "n") =
          some ("n", .field (n : F)) := by
        rw [find?_behind_extEnv hpfx (by decide)]; simp
      obtain ⟨_, _, _, evRec, _⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv evCont
      obtain ⟨d', vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
      obtain ⟨_, _, _, eNv, e8, opSub⟩ := Backward.evalExprN_binary_inv eSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hN' eNv
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
      simp only [evalBinOp, Except.ok.injEq] at opSub
      subst opSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hr8 eR8
      have hsubEq : (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) := by rw [Nat.cast_sub hnGe8]
      rw [hsubEq] at calRec
      have hrec := ih d' hlt (n := n - 8) (by omega) htl calRec
      simp only [Nat.min_def] at hrec ⊢
      split at hrec <;> split <;> omega

private theorem evalExprN_let_tuple3_val_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ v hm, Backward.EvalExprN world d types locals e h v hm := by
  cases ev with
  | letValue evE _ _ => exact ⟨_, _, evE⟩

/-- **Depth-indexed input-size bound for `IxCodec::read_bytes_slice` (`C3b-2`):**
any `EvalFnN world d` call on `(n, bs)` with `n < natLimit` satisfies
`Nat.min n bs.length ≤ 8 * (d + 1)`. -/
theorem eval_read_bytes_slice_N_bound (fc : FieldCompatible F) {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    ∀ (d : Nat) {n : Nat} (_ : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F}
      {h h' : Heap F},
      ByteStreamRel h bs sPtr →
      EvalFnN world d "IxCodec::read_bytes_slice" [.field (n : F), sPtr] h r h' →
      Nat.min n bs.length ≤ 8 * (d + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro n hn bs sPtr r h h' hbs ev
    have hfn := codecWorld_read_bytes_slice_fn w
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
    simp only [CodecPrimSpec.codecReadBytesSliceBody, Lower.matchE, Lower.vE, Lower.litE,
      Lower.subE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evN
    rcases selectArm_lit_step_loc hsel with ⟨hn0, _, _⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn0
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel1 with ⟨hn1, _, _⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn1
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel2 with ⟨hn2, _, _⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn2
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel3 with ⟨hn3, _, _⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn3
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel4 with ⟨hn4, _, _⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn4
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel5 with ⟨hn5, _, _⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn5
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel6 with ⟨hn6, _, _⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn6
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel7 with ⟨hn7, _, _⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn7
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    obtain ⟨rfl, rfl⟩ := selectArm_wild_only_loc hselW
    rw [List.nil_append] at evArm
    have hnGe8 : 8 ≤ n := by
      have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
        ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
         fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
         fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
      omega
    change Backward.EvalExprN world d [] [("n", .field (n : F)), ("s", sPtr)]
      ((pop8StreamNat readWildFailNat readWildContNat).map (Nat.cast : Nat → F)) h r h' at evArm
    rw [pop8StreamNat_map] at evArm
    rcases evalExprN_pop8_stream_loc rfl hbs evArm with
      hlt8 | ⟨tl, r8Ptr, pfx, hlenEq, htl, hpfx, hr8, evCont⟩
    · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
    · simp only [readWildContNat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evCont
      have hN' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "n") =
          some ("n", .field (n : F)) := by
        rw [find?_behind_extEnv hpfx (by decide)]; simp
      obtain ⟨_, _, evRec⟩ := evalExprN_let_tuple3_val_inv evCont
      obtain ⟨d', vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
      obtain ⟨_, _, _, eNv, e8, opSub⟩ := Backward.evalExprN_binary_inv eSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hN' eNv
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
      simp only [evalBinOp, Except.ok.injEq] at opSub
      subst opSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hr8 eR8
      have hsubEq : (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) := by rw [Nat.cast_sub hnGe8]
      rw [hsubEq] at calRec
      have hrec := ih d' hlt (n := n - 8) (by omega) htl calRec
      simp only [Nat.min_def] at hrec ⊢
      split at hrec <;> split <;> omega

/-! #### 8.1.2 `Blake3`: `Blake3::hash_blocks` and `Blake3::hash` -/

private abbrev b3GByte (n : Nat) : Aiur.Generic.Expr F :=
  .global s!"UInt8::BYTE_{n}" (some .field)

private def b3NilPat : Aiur.Generic.Pattern F :=
  .construct (.named "Lists::Node" [.field]) "Nil" []

private def b3HashBlocksBody : Aiur.Generic.Expr F :=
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
           [(b3NilPat, .literal (1 : F)), (.wildcard, .literal (0 : F))]) <|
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

private def b3HashBody : Aiur.Generic.Expr F :=
  .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
  .call "Blake3::compress_layer" (some [])
    [.call "Blake3::hash_blocks" (some [])
      [.var "input", .literal (0 : F),
       .store (.repeat (b3GByte 0) 8),
       .store (.var "IV"),
       .store (.construct "Blake3::LayerNode" (some []) "Nil" [])]]

omit [Field F] in
private theorem match_tuple2_lw_loc (world : World F) (h : Heap F) (a x : F) (y : SourceValue F) :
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
private theorem match_tuple2_wl_val_loc (world : World F) (h : Heap F) (b : F) (x y : SourceValue F)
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
private theorem match_tuple2_ww_loc (world : World F) (h : Heap F) (x y : SourceValue F) :
    world.matchPattern [] h (.tuple [.wildcard, .wildcard]) (.tuple [x, y]) = .ok (some []) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  rfl

private theorem evalFnN_noControl_inv {world : World F} {d : Nat} {name : String}
    {paramNames : List String} {body : Aiur.Generic.Expr F} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hfn : WorldHasFn world name paramNames body)
    (hnc : Blake3Spec.hasNoControl body = true)
    (ev : EvalFnN world d name args h r h') :
    args.length = paramNames.length ∧
    Backward.EvalExprN world d [] (paramNames.zip args) body h r h' := by
  cases ev with
  | intro hprep hev =>
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hfn _ _ _ _ hprep
    exact ⟨hlen, hev⟩
  | returned hprep hex =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn _ _ _ _ hprep
    exact False.elim (Blake3Spec.no_evalExit_of_noControl hnc hex.toEvalExit)

/-- **Depth-indexed input-size bound for `Blake3::hash_blocks` (`C3b-2`):**
every `EvalFnN world d` call to `Blake3::hash_blocks` on a byte stream `bytes` satisfies
`bytes.length ≤ 64 * (d + 1)`. -/
theorem eval_blake3_hash_blocks_N_bound {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) :
    ∀ (d : Nat) {bytes : List UInt8} {inp vBlockNo vChunkCount vCV vLayer r : SourceValue F}
      {h h' : Heap F},
      ByteStreamRel h bytes inp →
      EvalFnN world d "Blake3::hash_blocks" [inp, vBlockNo, vChunkCount, vCV, vLayer] h r h' →
      bytes.length ≤ 64 * (d + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro bytes inp vBlockNo vChunkCount vCV vLayer r h h' hs ev
    have hfn : WorldHasFn world "Blake3::hash_blocks"
        ["input", "block_no", "chunk_count", "cv", "layer"] b3HashBlocksBody :=
      lib.blake3_hash_blocks
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn rfl ev
    obtain ⟨vTB, hTB, bsTB, armTB, evTB, hselTB, dbTB⟩ := evalExprN_match_inv body
    obtain ⟨_, vinp', _, _, evinp', calTB⟩ := evalExprN_call1_inv evTB
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evinp'
    obtain ⟨rfl, hTBRes⟩ := Blake3Spec.eval_take_block lib hs calTB.toEvalFn
    rcases hTBRes with ⟨hlt64, _⟩ | ⟨hle64, tailPtr, rfl, htail⟩
    · omega
    · rcases selectArm_cons_inv hselTB with ⟨hm1, _⟩ | ⟨_, hselTB2⟩
      · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
          Instance.symbol] at hm1
      · rcases selectArm_cons_inv hselTB2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
            Instance.symbol, matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨_, _, evCS, k1⟩ := Backward.evalExprN_let_bind_inv dbTB
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evCS
          obtain ⟨_, _, evCE, k2⟩ := Backward.evalExprN_let_bind_inv k1
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evCE
          obtain ⟨_, _, evRT, k3⟩ := Backward.evalExprN_let_bind_inv k2
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evRT
          obtain ⟨vEm, _, evEm, k4⟩ := Backward.evalExprN_let_bind_inv k3
          rcases KernelPrimSpec.evalExprN_match_list_nil_wild_var_inv rfl htail evEm with
            ⟨hDropNil, _⟩ | ⟨_, evZero⟩
          · have hDropLen : (bytes.drop 64).length = 0 := by simp [hDropNil]
            rw [List.length_drop] at hDropLen
            omega
          · obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evZero
            obtain ⟨vAt, h5, ev5, k5⟩ := Backward.evalExprN_let_bind_inv k4
            obtain ⟨_, h6, ev6, k6⟩ := Backward.evalExprN_let_bind_inv k5
            obtain ⟨_, h7, ev7, k7⟩ := Backward.evalExprN_let_bind_inv k6
            obtain ⟨_, h8, ev8, k8⟩ := Backward.evalExprN_let_bind_inv k7
            obtain ⟨_, h9, ev9, k9⟩ := Backward.evalExprN_let_bind_inv k8
            obtain ⟨_, h10, ev10, k10⟩ := Backward.evalExprN_let_bind_inv k9
            have ext10 :=
              ((((ev5.heap_extends.trans ev6.heap_extends).trans ev7.heap_extends).trans
                ev8.heap_extends).trans ev9.heap_extends).trans ev10.heap_extends
            obtain ⟨vsc, _, bsSc, armSc, evSc, hselSc, dbSc⟩ := evalExprN_match_inv k10
            obtain ⟨vem', vat', _, evem', evat', rfl⟩ := KernelPrimSpec.evalExprN_tuple2_inv evSc
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evem'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evat'
            rcases selectArm_cons_inv hselSc with ⟨hmc1, _⟩ | ⟨_, hselSc2⟩
            · rw [match_tuple2_lw_loc] at hmc1
              simp [one_ne_zero] at hmc1
            · rcases selectArm_cons_inv hselSc2 with ⟨hmc2, rfl⟩ | ⟨_, hselSc3⟩
              · have hbsNil : bsSc = [] := match_tuple2_wl_val_loc _ _ _ _ _ hmc2
                subst hbsNil
                simp only [List.nil_append] at dbSc
                obtain ⟨_, _, evIV, k11⟩ := Backward.evalExprN_let_bind_inv dbSc
                obtain ⟨d', vs, hCall, hlt, hArgs, calRec⟩ := Backward.evalExprN_call_inv k11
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
                have hrec := ih d' hlt (htail.mono extAll) calRec
                rw [List.length_drop] at hrec
                omega
              · rcases selectArm_cons_inv hselSc3 with ⟨hmc3, rfl⟩ | ⟨_, hselSc4⟩
                · rw [match_tuple2_ww_loc] at hmc3
                  cases hmc3
                  simp only [List.nil_append] at dbSc
                  obtain ⟨d', vs, hCall, hlt, hArgs, calRec⟩ := Backward.evalExprN_call_inv dbSc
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
                  have hrec := ih d' hlt (htail.mono extAll) calRec
                  rw [List.length_drop] at hrec
                  omega
                · exact False.elim (Blake3Spec.selectArm_nil_inv hselSc4)
        · exfalso
          simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
            Instance.symbol, matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Depth-indexed input-size bound for `Blake3::hash` (`C3b-2` / `C3b-3`):**
every `EvalFnN world d` call to `Blake3::hash` on a byte stream `bytes` satisfies
`bytes.length ≤ 64 * d` (hence `bytes.length ≤ 64 * (d + 1)`). -/
theorem eval_blake3_hash_N_bound {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) {d : Nat}
    {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : ByteStreamRel h bytes inp)
    (ev : EvalFnN world d "Blake3::hash" [inp] h r h') :
    bytes.length ≤ 64 * d := by
  have hfn : WorldHasFn world "Blake3::hash" ["input"] b3HashBody := lib.blake3_hash
  obtain ⟨_, body⟩ := evalFnN_noControl_inv hfn rfl ev
  obtain ⟨_, _, evIV, k1⟩ := Backward.evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, evLay, _⟩ := evalExprN_call1_inv k1
  obtain ⟨d', vs, hCall, hlt, hArgs, calHB⟩ := Backward.evalExprN_call_inv evLay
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
  have hrec := eval_blake3_hash_blocks_N_bound lib d' (hs.mono extAll) calHB
  omega

/-! #### 8.1.3 `ContainerPrim`: Bucket & Radix-Trie Traversal Step Bounds -/

/-- Exact number of bucket-list comparison steps performed before hitting `q` or `Nil`. -/
def bucketSearchSteps {α : Type*} (q : Aiur.Library.Bytes.Address) :
    List (Aiur.Library.Bytes.Address × α) → Nat
  | [] => 0
  | (ek, _) :: rest => if ek = q then 0 else bucketSearchSteps q rest + 1

/-- Exact number of radix-branch descents plus bucket-list steps performed for key `q` starting at
radix depth `depth` (`depth ≤ 4`). -/
def radixSearchStepsGo {α : Type*} (depth : Nat) :
    RadixMap α → Aiur.Library.Bytes.Address → Nat
  | .empty, _ => 0
  | .leaf _ _, _ => 0
  | .branch cs, q =>
    if depth < 4 then
      radixSearchStepsGo (depth + 1)
        (cs ⟨ContainerPrimSpec.addrNibble q depth, ContainerPrimSpec.addrNibble_lt16 q depth⟩) q + 1
    else 0
  | .bucket es, q => bucketSearchSteps q es

/-- Total radix + bucket traversal steps for key `q` in `t : RadixMap α`. -/
def radixSearchSteps {α : Type*} (t : RadixMap α) (q : Aiur.Library.Bytes.Address) : Nat :=
  radixSearchStepsGo 0 t q

private def cpQualLoc : String → String
  | "pick4" => "ContainerPrim::pick4"
  | "set4" => "ContainerPrim::set4"
  | "branch_pick" => "ContainerPrim::branch_pick"
  | "branch_set" => "ContainerPrim::branch_set"
  | "nibble_bits" => "ContainerPrim::nibble_bits"
  | "addr_head2" => "ContainerPrim::addr_head2"
  | "AddrBucket" => "ContainerPrim::AddrBucket"
  | "RadixNode" => "ContainerPrim::RadixNode"
  | "bucket_find" => "ContainerPrim::bucket_find"
  | "bucket_insert" => "ContainerPrim::bucket_insert"
  | "addr_empty" => "ContainerPrim::addr_empty"
  | "addr_find_go" => "ContainerPrim::addr_find_go"
  | "addr_find" => "ContainerPrim::addr_find"
  | "addr_find_or_default" => "ContainerPrim::addr_find_or_default"
  | "addr_mk_branch" => "ContainerPrim::addr_mk_branch"
  | "addr_split_leaf" => "ContainerPrim::addr_split_leaf"
  | "addr_insert_go" => "ContainerPrim::addr_insert_go"
  | "addr_insert" => "ContainerPrim::addr_insert"
  | nm => "ContainerPrim::" ++ nm

private theorem evalFnN_generic_plain_inv {world : World F} {d : Nat} {name tp : String}
    {paramNames : List String} {body : Aiur.Generic.Expr F} {ty : Aiur.Generic.Ty}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hfn : ContainerPrimSpec.WorldHasGenericFn world name tp paramNames body)
    (hplain : isPlainExpr body = true)
    (ev : EvalFnN world d (genericFnSym name ty) args h r h') :
    args.length = paramNames.length ∧
      Backward.EvalExprN world d [(tp, ty)] (paramNames.zip args) body h r h' := by
  cases ev with
  | intro hprep hev =>
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hfn ty args _ _ _ hprep
    exact ⟨hlen, hev⟩
  | returned hprep hex =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn ty args _ _ _ hprep
    exact False.elim (Gadgets.no_evalExit_of_plain hplain hex.toEvalExit)

private theorem evalExprN_gcall1_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0]) h r h') :
    ∃ d' v0 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0
    exact ⟨_, _, _, hlt, h0, hcal⟩

private theorem evalExprN_gcall2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1
    exact ⟨_, _, _, _, _, hlt, h0, h1, hcal⟩

private theorem evalExprN_gcall3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h1 h2 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 h2 ∧
      Backward.EvalExprN world d types locals e2 h2 v2 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    exact ⟨_, _, _, _, _, _, _, hlt, h0, h1, h2, hcal⟩

private theorem evalExprN_gcall5_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1, e2, e3, e4]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 h1 h2 h3 h4 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 h2 ∧
      Backward.EvalExprN world d types locals e2 h2 v2 h3 ∧
      Backward.EvalExprN world d types locals e3 h3 v3 h4 ∧
      Backward.EvalExprN world d types locals e4 h4 v4 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3, v4] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3 with | cons h4 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, h0, h1, h2, h3, h4, hcal⟩

private theorem evalExprN_gcall6_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1, e2, e3, e4, e5]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 h2 ∧
      Backward.EvalExprN world d types locals e2 h2 v2 h3 ∧
      Backward.EvalExprN world d types locals e3 h3 v3 h4 ∧
      Backward.EvalExprN world d types locals e4 h4 v4 h5 ∧
      Backward.EvalExprN world d types locals e5 h5 v5 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3, v4, v5] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3 with | cons h4 t4 =>
    cases t4 with | cons h5 t5 =>
    cases t5
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlt, h0, h1, h2, h3, h4, h5, hcal⟩

omit [Field F] [DecidableEq F] in
private theorem cpProjTuple_eq {vs : List (SourceValue F)} {i : Nat} {v w : SourceValue F}
    (hget : vs[i]? = some v) (hp : projectValue (.tuple vs) i = .ok w) : w = v := by
  simp only [projectValue, hget, pure, Except.pure, Except.ok.injEq] at hp
  exact hp.symm

private theorem cpWorld_mono {world : World F} (w : ContainerPrimSpec.ContainerPrimWorld world)
    {nm : String} {ps : List String} {body : Lower.Expr}
    (hmem : (nm, ps, body) ∈ ContainerPrimSpec.expectedMonoContainerFnsNat) :
    WorldHasFn world nm ps (body.map (Nat.cast : Nat → F)) := by
  have hIn : (nm, ps, body.map (Nat.cast : Nat → F)) ∈ ContainerPrimSpec.expectedMonoContainerFns := by
    rw [ContainerPrimSpec.expectedMonoContainerFns]
    generalize ContainerPrimSpec.expectedMonoContainerFnsNat = xs at hmem ⊢
    exact List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩
  exact w.hasMono _ hIn

private theorem mem_map_quad_loc {α β γ δ ε : Type*} (f : δ → ε)
    {l : List (α × β × γ × δ)} {a : α} {b : β} {c : γ} {d : δ}
    (h : (a, b, c, d) ∈ l) :
    (a, b, c, f d) ∈ l.map (fun e => (e.1, e.2.1, e.2.2.1, f e.2.2.2)) :=
  List.mem_map.mpr ⟨(a, b, c, d), h, rfl⟩

private theorem cpWorld_gen {world : World F} (w : ContainerPrimSpec.ContainerPrimWorld world)
    {nm tp : String} {ps : List String} {body : Lower.Expr}
    (hmem : (nm, tp, ps, body) ∈ ContainerPrimSpec.expectedGenericContainerFnsNat) :
    ContainerPrimSpec.WorldHasGenericFn world nm tp ps (body.map (Nat.cast : Nat → F)) :=
  w.hasGeneric (nm, tp, ps, body.map (Nat.cast : Nat → F))
    (mem_map_quad_loc (fun e : Lower.Expr => e.map (Nat.cast : Nat → F)) hmem)

private theorem cpGenLen_eq : ContainerPrimSpec.expectedGenericContainerFnsNat.length = 26 := rfl

private theorem cpWorld_gen_at {world : World F} (w : ContainerPrimSpec.ContainerPrimWorld world)
    (i : Nat) (hi : i < ContainerPrimSpec.expectedGenericContainerFnsNat.length)
    {nm tp : String} {ps : List String} {body : Lower.Expr}
    (heq : ContainerPrimSpec.expectedGenericContainerFnsNat[i]'hi = (nm, tp, ps, body)) :
    ContainerPrimSpec.WorldHasGenericFn world nm tp ps (body.map (Nat.cast : Nat → F)) :=
  cpWorld_gen w (heq ▸ List.getElem_mem hi)

private theorem eval_cp_addr_head2 {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world)
    {a : Aiur.Library.Bytes.Address} {pa r : SourceValue F} {h h' : Heap F}
    (ha : AddrRefRel h a pa)
    (ev : EvalFn world "ContainerPrim::addr_head2" [pa] h r h') :
    h' = h ∧ r = .tuple [bv a[0], bv a[1]] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : WorldHasFn world "ContainerPrim::addr_head2" ["key"]
      (ContainerPrimSpec.cpAddrHead2Body.map (Nat.cast : Nat → F)) :=
    cpWorld_mono w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrHead2Body, Lower.letE, Lower.vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨varr, _, evLd, k1⟩ := Backward.evalExprN_let_bind_inv body
  obtain ⟨vpa', evpa', hld⟩ := evalExprN_load_inv evLd
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evpa'
  rw [ContainerPrimSpec.addrRefRel_load ha, Except.ok.injEq] at hld; subst hld
  obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := KernelPrimSpec.evalExprN_tuple2_inv k1
  obtain ⟨_, ea0, p0⟩ := KernelPrimSpec.evalExprN_index_inv ev0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl ea0
  rw [Blake3Spec.proj_digestV a 0 (by omega), Except.ok.injEq] at p0; subst p0
  obtain ⟨_, ea1, p1⟩ := KernelPrimSpec.evalExprN_index_inv ev1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl ea1
  rw [Blake3Spec.proj_digestV a 1 (by omega), Except.ok.injEq] at p1; subst p1
  exact ⟨rfl, rfl⟩

private theorem eval_cp_pick4 {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {v0 v1 v2 v3 r : SourceValue F} {b0 b1 : Nat} (hb0 : b0 < 2) (hb1 : b1 < 2)
    {h h' : Heap F}
    (ev : EvalFn world (genericFnSym "ContainerPrim::pick4" ty)
      [.tuple [v0, v1, v2, v3], .field (b0 : F), .field (b1 : F)] h r h') :
    h' = h ∧
    r = match b0 + 2 * b1 with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3 := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::pick4" "T"
      ["q", "b0", "b1"] (ContainerPrimSpec.cpPick4Body.map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 0 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpPick4Body, Lower.matchE, Lower.vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨vp0, vp1, hm, evM0, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨vb0, _, evb0, hcase0⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv evM0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0
  have hmid : hm = h ∧ ((b0 = 0 ∧ vp0 = v0 ∧ vp1 = v2) ∨ (b0 = 1 ∧ vp0 = v1 ∧ vp1 = v3)) := by
    rcases hcase0 with ⟨h0, evT⟩ | ⟨hne, evT⟩
    · have hb0z : b0 = 0 := by
        rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
        · rfl
        · exact absurd (by simpa using Value.field.inj h0) (one_ne_zero (α := F))
      subst hb0z
      obtain ⟨xa, xb, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evT
      obtain ⟨_, evqa, pa⟩ := KernelPrimSpec.evalExprN_index_inv eva
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqa
      obtain rfl := cpProjTuple_eq rfl pa
      obtain ⟨_, evqb, pb⟩ := KernelPrimSpec.evalExprN_index_inv evb
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqb
      obtain rfl := cpProjTuple_eq rfl pb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inl ⟨rfl, ht.1, ht.2⟩⟩
    · have hb0o : b0 = 1 := by
        rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
        · exact absurd (by simp) hne
        · rfl
      subst hb0o
      obtain ⟨xa, xb, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evT
      obtain ⟨_, evqa, pa⟩ := KernelPrimSpec.evalExprN_index_inv eva
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqa
      obtain rfl := cpProjTuple_eq rfl pa
      obtain ⟨_, evqb, pb⟩ := KernelPrimSpec.evalExprN_index_inv evb
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqb
      obtain rfl := cpProjTuple_eq rfl pb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inr ⟨rfl, ht.1, ht.2⟩⟩
  obtain ⟨rfl, hpair⟩ := hmid
  obtain ⟨vb1, _, evb1, hcase1⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv k1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1
  rcases hcase1 with ⟨h1, evRes⟩ | ⟨hne1, evRes⟩
  · have hb1z : b1 = 0 := by
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
      · rfl
      · exact absurd (by simpa using Value.field.inj h1) (one_ne_zero (α := F))
    subst hb1z
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evRes
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · have hb1o : b1 = 1 := by
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
      · exact absurd (by simp) hne1
      · rfl
    subst hb1o
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evRes
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem eval_cp_branch_pick {α : Type*} {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {elemCoreTy : Aiur.Ty} {R : Heap F → α → SourceValue F → Prop}
    {c : Fin 16 → α} {qs r : SourceValue F} {b0 b1 b2 b3 : Nat}
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2) {h h' : Heap F}
    (hbr : ContainerPrimSpec.RepBranch16 elemCoreTy R h c qs)
    (ev : EvalFn world (genericFnSym "ContainerPrim::branch_pick" ty)
      [qs, .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]] h r h') :
    h' = h ∧ R h (c ⟨b0 + 2 * b1 + 4 * b2 + 8 * b3, by omega⟩) r := by
  obtain ⟨q0, q1, q2, q3, rfl, hq0, hq1, hq2, hq3⟩ := hbr
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::branch_pick" "T"
      ["qs", "nib"] ((ContainerPrimSpec.cpBranchPickBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 2 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpBranchPickBody, Lower.letE, Lower.vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨vqp, hQp, evQp, k1⟩ := Backward.evalExprN_let_bind_inv body
  obtain ⟨_, vqs', vb2', vb3', ha, hb, hc, _, evqs', evb2', evb3', calP1⟩ := evalExprN_gcall3_inv evQp
  obtain ⟨rfl, hha⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqs'; subst ha
  obtain ⟨_, en2, pn2⟩ := KernelPrimSpec.evalExprN_index_inv evb2'
  obtain ⟨rfl, hhb⟩ := KernelPrimSpec.evalExprN_var_eq rfl en2; subst hb
  obtain rfl := cpProjTuple_eq rfl pn2
  obtain ⟨_, en3, pn3⟩ := KernelPrimSpec.evalExprN_index_inv evb3'
  obtain ⟨rfl, hhc⟩ := KernelPrimSpec.evalExprN_var_eq rfl en3; subst hc
  obtain rfl := cpProjTuple_eq rfl pn3
  have hInst1 : instanceName [("T", ty)] "ContainerPrim::pick4" (some [.ptr (.array (.param "T") 4)]) =
      genericFnSym "ContainerPrim::pick4" (.ptr (.array ty 4)) := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world _ (instanceName [("T", ty)] "ContainerPrim::pick4"
    (some [.ptr (.array (.param "T") 4)])) _ _ _ _ at calP1
  rw [hInst1] at calP1
  obtain ⟨hhQp, hvqp⟩ := eval_cp_pick4 w (.ptr (.array ty 4)) hb2 hb3 calP1.toEvalFn
  subst hQp
  obtain ⟨_, vqLoad, vb0', vb1', ha2, hb2h, hc2, _, evqLoad, evb0', evb1', calP2⟩ := evalExprN_gcall3_inv k1
  obtain ⟨vqp', evqp', hld⟩ := evalExprN_load_inv evqLoad
  obtain ⟨rfl, hha2⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqp'; subst ha2
  obtain ⟨_, en0, pn0⟩ := KernelPrimSpec.evalExprN_index_inv evb0'
  obtain ⟨rfl, hhb2h⟩ := KernelPrimSpec.evalExprN_var_eq rfl en0; subst hb2h
  obtain rfl := cpProjTuple_eq rfl pn0
  obtain ⟨_, en1, pn1⟩ := KernelPrimSpec.evalExprN_index_inv evb1'
  obtain ⟨rfl, hhc2⟩ := KernelPrimSpec.evalExprN_var_eq rfl en1; subst hc2
  obtain rfl := cpProjTuple_eq rfl pn1
  have hInst2 : instanceName [("T", ty)] "ContainerPrim::pick4" (some [.param "T"]) =
      genericFnSym "ContainerPrim::pick4" ty := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world _ (instanceName [("T", ty)] "ContainerPrim::pick4"
    (some [.param "T"])) _ _ _ _ at calP2
  rw [hInst2] at calP2
  have hqSel : ∀ (k : Nat) (hk : k < 4) (hqk : ContainerPrimSpec.RepQuad4Ptr elemCoreTy R h
      (fun j => c ⟨4 * k + j.1, by omega⟩) vqp),
      h' = h ∧ R h (c ⟨b0 + 2 * b1 + 4 * k, by omega⟩) r := by
    intro k hk hqk
    obtain ⟨addr, e0, e1, e2, e3, rfl, hcell, ht0, ht1, ht2, ht3, hr0, hr1, hr2, hr3⟩ := hqk
    obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell
      (by simp [ContainerPrimSpec.quadCoreTy, ht0, ht1, ht2, ht3]) hld
    obtain ⟨rfl, rfl⟩ := eval_cp_pick4 w ty hb0 hb1 calP2.toEvalFn
    refine ⟨rfl, ?_⟩
    rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
    · simpa using hr0
    · simpa [Nat.add_comm] using hr2
    · simpa [Nat.add_comm] using hr1
    · simpa [Nat.add_comm] using hr3
  rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
    rcases (by omega : b3 = 0 ∨ b3 = 1) with rfl | rfl
  · subst hvqp; simpa using hqSel 0 (by omega) hq0
  · subst hvqp; simpa using hqSel 2 (by omega) hq2
  · subst hvqp; simpa using hqSel 1 (by omega) hq1
  · subst hvqp; simpa using hqSel 3 (by omega) hq3

private theorem eval_cp_nibble_bits (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world)
    {b0 b1 : UInt8} {depth : Nat} (hd : depth < 4) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "ContainerPrim::nibble_bits" [bv b0, bv b1, .field (depth : F)] h r h') :
    h' = h ∧
    ∃ c0 c1 c2 c3 : Nat, c0 < 2 ∧ c1 < 2 ∧ c2 < 2 ∧ c3 < 2 ∧
      c0 + 2 * c1 + 4 * c2 + 8 * c3 = ContainerPrimSpec.nibble2 b0 b1 depth ∧
      r = .tuple [.field (c0 : F), .field (c1 : F), .field (c2 : F), .field (c3 : F)] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : WorldHasFn world "ContainerPrim::nibble_bits" ["b0", "b1", "depth"]
      (ContainerPrimSpec.cpNibbleBitsBody.map (Nat.cast : Nat → F)) :=
    cpWorld_mono w List.mem_cons_self
  obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpNibbleBitsBody, Lower.matchE, Lower.letE, Lower.vE, Lower.litE,
    Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vbyte, vhi, hm, evM0, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨vdep, _, _, _, evDep, hsel0, evArm0⟩ := evalExprN_match_inv evM0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evDep
  have hbyteHi : ∃ (selB : UInt8) (hi : Nat),
      vbyte = bv selB ∧ vhi = .field (hi : F) ∧ hi < 2 ∧
      (if hi = 0 then selB.toNat % 16 else selB.toNat / 16) =
        ContainerPrimSpec.nibble2 b0 b1 depth ∧ hm = h := by
    have hne : ∀ a b : Nat, a < 4 → b < 4 → a ≠ b → (a : F) ≠ (b : F) := fun a b ha hb hab e =>
      hab (fc.natCast_inj (by omega) (by omega) e)
    interval_cases depth
    · rcases selectArm_lit_step_loc hsel0 with ⟨_, rfl, rfl⟩ | ⟨h0, _⟩
      · rw [List.nil_append] at evArm0
        obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
        exact ⟨b0, 0, ht.1, ht.2, by omega, rfl, rfl⟩
      · exact absurd rfl h0
    · rcases selectArm_lit_step_loc hsel0 with ⟨h10, _, _⟩ | ⟨_, hsel1⟩
      · exact absurd h10 (hne 1 0 (by omega) (by omega) (by omega))
      · rcases selectArm_lit_step_loc hsel1 with ⟨_, rfl, rfl⟩ | ⟨h1, _⟩
        · rw [List.nil_append] at evArm0
          obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
          exact ⟨b0, 1, ht.1, ht.2, by omega, rfl, rfl⟩
        · exact absurd rfl h1
    · rcases selectArm_lit_step_loc hsel0 with ⟨h20, _, _⟩ | ⟨_, hsel1⟩
      · exact absurd h20 (hne 2 0 (by omega) (by omega) (by omega))
      · rcases selectArm_lit_step_loc hsel1 with ⟨h21, _, _⟩ | ⟨_, hsel2⟩
        · exact absurd h21 (hne 2 1 (by omega) (by omega) (by omega))
        · rcases selectArm_lit_step_loc hsel2 with ⟨_, rfl, rfl⟩ | ⟨h2, _⟩
          · rw [List.nil_append] at evArm0
            obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
            exact ⟨b1, 0, ht.1, ht.2, by omega, rfl, rfl⟩
          · exact absurd rfl h2
    · rcases selectArm_lit_step_loc hsel0 with ⟨h30, _, _⟩ | ⟨_, hsel1⟩
      · exact absurd h30 (hne 3 0 (by omega) (by omega) (by omega))
      · rcases selectArm_lit_step_loc hsel1 with ⟨h31, _, _⟩ | ⟨_, hsel2⟩
        · exact absurd h31 (hne 3 1 (by omega) (by omega) (by omega))
        · rcases selectArm_lit_step_loc hsel2 with ⟨h32, _, _⟩ | ⟨_, hsel3⟩
          · exact absurd h32 (hne 3 2 (by omega) (by omega) (by omega))
          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_loc hsel3
            rw [List.nil_append] at evArm0
            obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
            exact ⟨b1, 1, ht.1, ht.2, by omega, rfl, rfl⟩
  obtain ⟨selB, hi, rfl, rfl, hhi, hnibEq, rfl⟩ := hbyteHi
  obtain ⟨vbits, _, evBD, k2⟩ := Backward.evalExprN_let_bind_inv k1
  obtain ⟨_, vba, _, _, evba, calBD⟩ := evalExprN_gcall1_inv evBD
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evba
  have hInstBD : instanceName [] "UInt8::bit_decomposition" (some []) = "UInt8::bit_decomposition" := by
    simp [instanceName, Instance.symbol]
  rw [hInstBD] at calBD
  obtain ⟨rfl, bn, hbn, hbeq, rfl⟩ := w.base.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
  have hbnEq : bn = selB.toNat :=
    fc.natCast_inj (by omega) (by have := selB.toNat_lt; omega) (Value.field.inj hbeq).symm
  subst hbnEq
  obtain ⟨vhi', _, evhi', hcaseHi⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv k2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evhi'
  have hProjBit : ∀ (i : Nat), i < 8 →
      projectValue (.tuple ((List.range 8).map fun j =>
        (Value.field (((selB.toNat / 2 ^ j) % 2 : Nat) : F) : SourceValue F))) i =
        .ok (.field (((selB.toNat / 2 ^ i) % 2 : Nat) : F)) := by
    intro i hi8
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [hr8]; interval_cases i <;> rfl
  rcases hcaseHi with ⟨hhi0, evA⟩ | ⟨hhiNe, evA⟩
  · have hhiz : hi = 0 := by
      rcases (by omega : hi = 0 ∨ hi = 1) with rfl | rfl
      · rfl
      · exact absurd (by simpa using Value.field.inj hhi0) (one_ne_zero (α := F))
    subst hhiz
    obtain ⟨c0, c1, c2, c3, _, _, _, e0, e1, e2, e3, rfl⟩ := KernelPrimSpec.evalExprN_array4_inv evA
    obtain ⟨_, eb0, p0⟩ := KernelPrimSpec.evalExprN_index_inv e0
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb0
    rw [hProjBit 0 (by omega), Except.ok.injEq] at p0; subst p0
    obtain ⟨_, eb1, p1⟩ := KernelPrimSpec.evalExprN_index_inv e1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb1
    rw [hProjBit 1 (by omega), Except.ok.injEq] at p1; subst p1
    obtain ⟨_, eb2, p2⟩ := KernelPrimSpec.evalExprN_index_inv e2
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb2
    rw [hProjBit 2 (by omega), Except.ok.injEq] at p2; subst p2
    obtain ⟨_, eb3, p3⟩ := KernelPrimSpec.evalExprN_index_inv e3
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb3
    rw [hProjBit 3 (by omega), Except.ok.injEq] at p3; subst p3
    have hlt256 : selB.toNat < 256 := selB.toNat_lt
    exact ⟨rfl, _, _, _, _, by omega, by omega, by omega, by omega, by simp at hnibEq; omega, rfl⟩
  · have hhio : hi = 1 := by
      rcases (by omega : hi = 0 ∨ hi = 1) with rfl | rfl
      · exact absurd rfl hhiNe
      · rfl
    subst hhio
    obtain ⟨c0, c1, c2, c3, _, _, _, e0, e1, e2, e3, rfl⟩ := KernelPrimSpec.evalExprN_array4_inv evA
    obtain ⟨_, eb0, p0⟩ := KernelPrimSpec.evalExprN_index_inv e0
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb0
    rw [hProjBit 4 (by omega), Except.ok.injEq] at p0; subst p0
    obtain ⟨_, eb1, p1⟩ := KernelPrimSpec.evalExprN_index_inv e1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb1
    rw [hProjBit 5 (by omega), Except.ok.injEq] at p1; subst p1
    obtain ⟨_, eb2, p2⟩ := KernelPrimSpec.evalExprN_index_inv e2
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb2
    rw [hProjBit 6 (by omega), Except.ok.injEq] at p2; subst p2
    obtain ⟨_, eb3, p3⟩ := KernelPrimSpec.evalExprN_index_inv e3
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb3
    rw [hProjBit 7 (by omega), Except.ok.injEq] at p3; subst p3
    have hlt256 : selB.toNat < 256 := selB.toNat_lt
    exact ⟨rfl, _, _, _, _, by omega, by omega, by omega, by omega, by simp at hnibEq; omega, rfl⟩

private theorem evalExprN_match_addrBucket_inv {world : World F} {d : Nat} {valTy : Generic.Ty}
    {locals : Environment F Nat} {varNm : String}
    {bNil bCons : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d [("V", valTy)] locals
      (.matchValue (.load (.var varNm))
        [(.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Nil" [], bNil),
         (.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Cons"
            [.bind "ek", .bind "ev", .bind "rest"], bCons)])
      h r h') :
    ∃ v hm bs body,
      Backward.EvalExprN world d [("V", valTy)] locals (.load (.var varNm)) h v hm ∧
      selectArm world [("V", valTy)] hm v
        [(.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Nil" [], bNil),
         (.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Cons"
            [.bind "ek", .bind "ev", .bind "rest"], bCons)] = .ok (some (bs, body)) ∧
      Backward.EvalExprN world d [("V", valTy)] (bs ++ locals) body hm r h' :=
  evalExprN_match_inv ev

private theorem evalExprN_match_radixNode_inv {world : World F} {d : Nat} {valTy : Generic.Ty}
    {locals : Environment F Nat} {varNm : String}
    {bEmpty bLeaf bBranch bBucket : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d [("V", valTy)] locals
      (.matchValue (.load (.var varNm))
        [(.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Empty" [], bEmpty),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Leaf"
            [.bind "ek", .bind "ev"], bLeaf),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Branch"
            [.bind "qs"], bBranch),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Bucket"
            [.bind "es"], bBucket)])
      h r h') :
    ∃ v hm bs body,
      Backward.EvalExprN world d [("V", valTy)] locals (.load (.var varNm)) h v hm ∧
      selectArm world [("V", valTy)] hm v
        [(.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Empty" [], bEmpty),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Leaf"
            [.bind "ek", .bind "ev"], bLeaf),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Branch"
            [.bind "qs"], bBranch),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Bucket"
            [.bind "es"], bBucket)] = .ok (some (bs, body)) ∧
      Backward.EvalExprN world d [("V", valTy)] (bs ++ locals) body hm r h' :=
  evalExprN_match_inv ev

/-- **Depth-indexed step bound for `ContainerPrim::bucket_find<V>` (`C3b-2`):**
`bucketSearchSteps q es ≤ d`. -/
theorem eval_bucket_find_N_bound {α : Type*} {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {es : List (Aiur.Library.Bytes.Address × α)} {q : Aiur.Library.Bytes.Address}
      {pes pq r : SourceValue F} {h h' : Heap F},
      ContainerPrimSpec.RepAddrBucket (addrBucketEnum valTy) R h es pes → AddrRefRel h q pq →
      EvalFnN world d (genericFnSym "ContainerPrim::bucket_find" valTy) [pes, pq] h r h' →
      bucketSearchSteps q es ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro es q pes pq r h h' hes hq evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::bucket_find" "V"
        ["es", "key"] ((ContainerPrimSpec.cpBucketFindBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 16 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpBucketFindBody, Lower.matchE, Lower.vE, Lower.callE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::AddrBucket" [.param "V"]) =
        addrBucketEnum valTy := by
      simp [constructorName, addrBucketEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_addrBucket_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases hes with
    | nil _ => exact Nat.zero_le _
    | @cons _ ek evVal rest vek vev vrest hcell hek _ hrest =>
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨veq, _, evEq, hcase⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv evArm
          obtain ⟨_, vek', vq', _, _, _, evek', evq', calEq⟩ := evalExprN_gcall2_inv evEq
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evek'
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
          have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
              "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
          rw [hInstEq] at calEq
          obtain ⟨rfl, rfl⟩ := w.base.bytes_address_eq ek q vek pq _ _ _ hek hq calEq.toEvalFn
          unfold bucketSearchSteps
          rcases hcase with ⟨h1, _⟩ | ⟨hne, evRec⟩
          · have heq : ek = q := by
              by_contra h
              simp only [h, ↓reduceIte, Value.field.injEq] at h1
              exact zero_ne_one h1
            simp [heq]
          · have hne' : ek ≠ q := fun h => hne (by simp [h])
            obtain ⟨d', vr', vq'', _, _, hlt, evr', evq'', calRec⟩ := evalExprN_gcall2_inv evRec
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evr'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq''
            have hInstRec : instanceName [("V", valTy)] "ContainerPrim::bucket_find" (some [.param "V"]) =
                genericFnSym "ContainerPrim::bucket_find" valTy := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_find"
              (some [.param "V"])) _ _ _ _ at calRec
            rw [hInstRec] at calRec
            have hrec := ih d' hlt hrest hq calRec
            simp only [hne', ↓reduceIte]; omega
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Depth-indexed step bound for `ContainerPrim::bucket_insert<V>` (`C3b-2`):**
`bucketSearchSteps k es ≤ d`. -/
theorem eval_bucket_insert_N_bound {α : Type*} {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {es : List (Aiur.Library.Bytes.Address × α)}
      {k : Aiur.Library.Bytes.Address} {pes pk pv r : SourceValue F} {h h' : Heap F},
      ContainerPrimSpec.RepAddrBucket (addrBucketEnum valTy) R h es pes → AddrRefRel h k pk →
      EvalFnN world d (genericFnSym "ContainerPrim::bucket_insert" valTy) [pes, pk, pv] h r h' →
      bucketSearchSteps k es ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro es k pes pk pv r h h' hes hk evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::bucket_insert" "V"
        ["es", "key", "val"] ((ContainerPrimSpec.cpBucketInsertBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 17 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpBucketInsertBody, Lower.matchE, Lower.vE, Lower.callE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::AddrBucket" [.param "V"]) =
        addrBucketEnum valTy := by
      simp [constructorName, addrBucketEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_addrBucket_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases hes with
    | nil _ => exact Nat.zero_le _
    | @cons _ ek evVal rest vek vev vrest hcell hek _ hrest =>
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨veq, hEq, evEq, hcase⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv evArm
          obtain ⟨_, vek', vk', ha, hb, _, evek', evk', calEq⟩ := evalExprN_gcall2_inv evEq
          obtain ⟨rfl, hha⟩ := KernelPrimSpec.evalExprN_var_eq rfl evek'; subst ha
          obtain ⟨rfl, hhb⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'; subst hb
          have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
              "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
          rw [hInstEq] at calEq
          obtain ⟨rfl, hhEq⟩ := w.base.bytes_address_eq ek k vek pk _ _ _ hek hk calEq.toEvalFn
          subst hEq
          unfold bucketSearchSteps
          rcases hcase with ⟨h1, _⟩ | ⟨hne, evMiss⟩
          · have heq : ek = k := by
              by_contra h
              simp only [h, ↓reduceIte, Value.field.injEq] at h1
              exact zero_ne_one h1
            simp [heq]
          · have hne' : ek ≠ k := fun h => hne (by simp [h])
            obtain ⟨_, _, evC, _, _⟩ := evalExprN_store_inv evMiss
            cases evC with
            | construct hargs =>
              cases hargs with | cons evek'' r1 =>
              cases r1 with | cons evev'' r2 =>
              cases r2 with | cons evRec r3 =>
              cases r3
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evek''
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evev''
              obtain ⟨d', vr', vk'', vv'', _, _, _, hlt, evr', evk'', evv'', calRec⟩ :=
                evalExprN_gcall3_inv evRec
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evr'
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk''
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv''
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::bucket_insert" (some [.param "V"]) =
                  genericFnSym "ContainerPrim::bucket_insert" valTy := by
                simp [instanceName, genericFnSym, Generic.Ty.subst]
              change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_insert"
                (some [.param "V"])) _ _ _ _ at calRec
              rw [hInstRec] at calRec
              have hrec := ih d' hlt hrest hk calRec
              simp only [hne', ↓reduceIte]; omega
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno2

private theorem eval_addr_find_go_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {pref : Nat → Nat} {depth : Nat} {t : RadixMap α}
      {q : Aiur.Library.Bytes.Address} {p pq r : SourceValue F} {h h' : Heap F},
      RadixMap.Wf pref depth t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p → AddrRefRel h q pq →
      EvalFnN world d (genericFnSym "ContainerPrim::addr_find_go" valTy)
        [p, pq, bv q[0], bv q[1], .field (depth : F)] h r h' →
      radixSearchStepsGo depth t q ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth t q p pq r h h' hwf ht hq evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_find_go" "V"
        ["node", "key", "b0", "b1", "depth"]
        ((ContainerPrimSpec.cpAddrFindGoBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 19 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpAddrFindGoBody, Lower.matchE, Lower.letE, Lower.vE,
      Lower.addE, Lower.litE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, cpQualLoc] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::RadixNode" [.param "V"]) =
        radixNodeEnum valTy := by
      simp [constructorName, radixNodeEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_radixNode_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases t with
    | empty => exact Nat.zero_le _
    | leaf _ _ => exact Nat.zero_le _
    | branch cs =>
      obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
      change ContainerPrimSpec.RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
        (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h cs vqs at hbr
      obtain ⟨hd4, hwfCs⟩ := hwf
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm3
            subst hm3
            obtain ⟨vnib, _, evNib, k1⟩ := Backward.evalExprN_let_bind_inv evArm
            obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ :=
              evalExprN_gcall3_inv evNib
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd'
            have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []))
              _ _ _ _ at calNib
            rw [hInstNib] at calNib
            obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
              eval_cp_nibble_bits fc w hd4 calNib.toEvalFn
            obtain ⟨vch, _, evPick, k2⟩ := Backward.evalExprN_let_bind_inv k1
            obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqs'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evnib'
            have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])]) =
                genericFnSym "ContainerPrim::branch_pick"
                  (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::branch_pick"
              (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])])) _ _ _ _ at calPick
            rw [hInstPick] at calPick
            obtain ⟨rfl, hch⟩ := eval_cp_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
            obtain ⟨d', vch', vq', vb0'', vb1'', vd'', _, _, _, _, _, hlt,
              evch', evq', evb0'', evb1'', evd'', calRec⟩ := evalExprN_gcall5_inv k2
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evch'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1''
            obtain ⟨vd1, v1', _, evd1, ev1', opa⟩ := Backward.evalExprN_binary_inv evd''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd1
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev1'
            simp only [evalBinOp, Except.ok.injEq] at opa
            subst opa
            have hInstRec : instanceName [("V", valTy)] "ContainerPrim::addr_find_go" (some [.param "V"]) =
                genericFnSym "ContainerPrim::addr_find_go" valTy := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_find_go"
              (some [.param "V"])) _ _ _ _ at calRec
            rw [hInstRec, show (depth : F) + ((1 : Nat) : F) = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
            have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) =
                ⟨ContainerPrimSpec.addrNibble q depth, ContainerPrimSpec.addrNibble_lt16 q depth⟩ :=
              Fin.ext hnibEq
            rw [hIdxEq] at hch
            have hrec := ih d' hlt (hwfCs _) hch hq calRec
            simp only [radixSearchStepsGo, hd4, ↓reduceIte]
            omega
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno3
    | bucket es =>
      obtain ⟨addr, ves, rfl, hcell, hes⟩ := ht
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, _⟩ | ⟨_, hsel4⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm3
          · rcases selectArm_cons_inv hsel4 with ⟨hm4, rfl⟩ | ⟨hno4, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm4
              subst hm4
              obtain ⟨d', ves', vq', _, _, hlt, eves', evq', calBF⟩ := evalExprN_gcall2_inv evArm
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eves'
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
              have hInstBF : instanceName [("V", valTy)] "ContainerPrim::bucket_find" (some [.param "V"]) =
                  genericFnSym "ContainerPrim::bucket_find" valTy := by
                simp [instanceName, genericFnSym, Generic.Ty.subst]
              change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_find"
                (some [.param "V"])) _ _ _ _ at calBF
              rw [hInstBF] at calBF
              have hbf := eval_bucket_find_N_bound w valTy d' hes hq calBF
              simp only [radixSearchStepsGo]; omega
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno4

/-- **Depth-indexed step bound for `ContainerPrim::addr_find<V>` (`C3b-2`):**
`radixSearchSteps t q ≤ d`. -/
theorem eval_addr_find_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {q : Aiur.Library.Bytes.Address}
    {d : Nat} {p pq r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hq : AddrRefRel h q pq)
    (evN : EvalFnN world d (genericFnSym "ContainerPrim::addr_find" valTy) [p, pq] h r h') :
    radixSearchSteps t q ≤ d := by
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_find" "V"
      ["node", "key"] ((ContainerPrimSpec.cpAddrFindBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 20 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrFindBody, Lower.vE, Lower.litE, Lower.callE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨vb0, vb1, _, evH2, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨_, vq', _, _, evq', calH2⟩ := evalExprN_gcall1_inv evH2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
  have hInstH2 : instanceName [("V", valTy)] "ContainerPrim::addr_head2" (some []) =
      "ContainerPrim::addr_head2" := by simp [instanceName, Instance.symbol]
  rw [hInstH2] at calH2
  obtain ⟨rfl, htup⟩ := eval_cp_addr_head2 w hq calH2.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨d', vp', vq'', vb0', vb1', v0', _, _, _, _, _, hlt,
    evp', evq'', evb0', evb1', ev0', calGo⟩ := evalExprN_gcall5_inv k1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq''
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::addr_find_go" (some [.param "V"]) =
      genericFnSym "ContainerPrim::addr_find_go" valTy := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_find_go"
    (some [.param "V"])) _ _ _ _ at calGo
  rw [hInstGo] at calGo
  have hgo := eval_addr_find_go_N_bound fc w valTy d' hwf ht hq calGo
  unfold radixSearchSteps; omega

/-- **Depth-indexed step bound for `ContainerPrim::addr_find_or_default<V>` (`C3b-2`):**
`radixSearchSteps t q ≤ d`. -/
theorem eval_addr_find_or_default_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {q : Aiur.Library.Bytes.Address}
    {d : Nat} {p pq pd r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hq : AddrRefRel h q pq)
    (evN : EvalFnN world d (genericFnSym "ContainerPrim::addr_find_or_default" valTy)
      [p, pq, pd] h r h') :
    radixSearchSteps t q ≤ d := by
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_find_or_default" "V"
      ["node", "key", "default"]
      ((ContainerPrimSpec.cpAddrFindOrDefaultBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 21 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrFindOrDefaultBody, Lower.matchE, Lower.vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨_, _, _, _, evFind, _, _⟩ := evalExprN_match_inv body
  obtain ⟨d', vp', vq', _, _, hlt, evp', evq', calFind⟩ := evalExprN_gcall2_inv evFind
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
  have hInstF : instanceName [("V", valTy)] "ContainerPrim::addr_find" (some [.param "V"]) =
      genericFnSym "ContainerPrim::addr_find" valTy := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_find"
    (some [.param "V"])) _ _ _ _ at calFind
  rw [hInstF] at calFind
  have hf := eval_addr_find_N_bound fc w valTy hwf ht hq calFind
  omega

private theorem eval_addr_insert_go_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {pref : Nat → Nat} {depth : Nat} {t : RadixMap α}
      {k : Aiur.Library.Bytes.Address} {p pk pv r : SourceValue F} {h h' : Heap F},
      RadixMap.Wf pref depth t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p → AddrRefRel h k pk →
      EvalFnN world d (genericFnSym "ContainerPrim::addr_insert_go" valTy)
        [p, pk, pv, bv k[0], bv k[1], .field (depth : F)] h r h' →
      radixSearchStepsGo depth t k ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth t k p pk pv r h h' hwf ht hk evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_insert_go" "V"
        ["node", "key", "val", "b0", "b1", "depth"]
        ((ContainerPrimSpec.cpAddrInsertGoBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 24 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpAddrInsertGoBody, Lower.matchE, Lower.letE, Lower.vE,
      Lower.addE, Lower.litE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, cpQualLoc] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::RadixNode" [.param "V"]) =
        radixNodeEnum valTy := by
      simp [constructorName, radixNodeEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_radixNode_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases t with
    | empty => exact Nat.zero_le _
    | leaf _ _ => exact Nat.zero_le _
    | branch cs =>
      obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
      change ContainerPrimSpec.RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
        (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h cs vqs at hbr
      obtain ⟨hd4, hwfCs⟩ := hwf
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm3
            subst hm3
            obtain ⟨vnib, _, evNib, k1⟩ := Backward.evalExprN_let_bind_inv evArm
            obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ :=
              evalExprN_gcall3_inv evNib
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd'
            have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []))
              _ _ _ _ at calNib
            rw [hInstNib] at calNib
            obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
              eval_cp_nibble_bits fc w hd4 calNib.toEvalFn
            obtain ⟨vold, _, evPick, k2⟩ := Backward.evalExprN_let_bind_inv k1
            obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqs'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evnib'
            have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])]) =
                genericFnSym "ContainerPrim::branch_pick"
                  (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::branch_pick"
              (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])])) _ _ _ _ at calPick
            rw [hInstPick] at calPick
            obtain ⟨rfl, hold⟩ := eval_cp_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
            obtain ⟨_, _, evRec, _⟩ := Backward.evalExprN_let_bind_inv k2
            obtain ⟨d', vo', vk', vv', vb0'', vb1'', vd'', _, _, _, _, _, _, hlt,
              evo', evk', evv', evb0'', evb1'', evd'', calRec⟩ := evalExprN_gcall6_inv evRec
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evo'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1''
            obtain ⟨vd1, v1', _, evd1, ev1', opa⟩ := Backward.evalExprN_binary_inv evd''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd1
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev1'
            simp only [evalBinOp, Except.ok.injEq] at opa
            subst opa
            have hInstRec : instanceName [("V", valTy)] "ContainerPrim::addr_insert_go" (some [.param "V"]) =
                genericFnSym "ContainerPrim::addr_insert_go" valTy := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_insert_go"
              (some [.param "V"])) _ _ _ _ at calRec
            rw [hInstRec, show (depth : F) + ((1 : Nat) : F) = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
            have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) =
                ⟨ContainerPrimSpec.addrNibble k depth, ContainerPrimSpec.addrNibble_lt16 k depth⟩ :=
              Fin.ext hnibEq
            rw [hIdxEq] at hold
            have hrec := ih d' hlt (hwfCs _) hold hk calRec
            simp only [radixSearchStepsGo, hd4, ↓reduceIte]
            omega
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno3
    | bucket es =>
      obtain ⟨addr, ves, rfl, hcell, hes⟩ := ht
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, _⟩ | ⟨_, hsel4⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm3
          · rcases selectArm_cons_inv hsel4 with ⟨hm4, rfl⟩ | ⟨hno4, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm4
              subst hm4
              obtain ⟨_, _, evCB, _, _⟩ := evalExprN_store_inv evArm
              cases evCB with
              | construct hargs =>
                cases hargs with | cons evBI r1 =>
                cases r1
                obtain ⟨d', ves', vk', vv', _, _, _, hlt, eves', evk', evv', calBI⟩ :=
                  evalExprN_gcall3_inv evBI
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eves'
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv'
                have hInstBI : instanceName [("V", valTy)] "ContainerPrim::bucket_insert" (some [.param "V"]) =
                    genericFnSym "ContainerPrim::bucket_insert" valTy := by
                  simp [instanceName, genericFnSym, Generic.Ty.subst]
                change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_insert"
                  (some [.param "V"])) _ _ _ _ at calBI
                rw [hInstBI] at calBI
                have hbi := eval_bucket_insert_N_bound w valTy d' hes hk calBI
                simp only [radixSearchStepsGo]; omega
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno4

/-- **Depth-indexed step bound for `ContainerPrim::addr_insert<V>` (`C3b-2`):**
`radixSearchSteps t k ≤ d`. -/
theorem eval_addr_insert_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {k : Aiur.Library.Bytes.Address}
    {d : Nat} {p pk pv r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hk : AddrRefRel h k pk)
    (evN : EvalFnN world d (genericFnSym "ContainerPrim::addr_insert" valTy) [p, pk, pv] h r h') :
    radixSearchSteps t k ≤ d := by
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_insert" "V"
      ["node", "key", "val"] ((ContainerPrimSpec.cpAddrInsertBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 25 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrInsertBody, Lower.vE, Lower.litE, Lower.callE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨vb0, vb1, _, evH2, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨_, vk', _, _, evk', calH2⟩ := evalExprN_gcall1_inv evH2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'
  have hInstH2 : instanceName [("V", valTy)] "ContainerPrim::addr_head2" (some []) =
      "ContainerPrim::addr_head2" := by simp [instanceName, Instance.symbol]
  rw [hInstH2] at calH2
  obtain ⟨rfl, htup⟩ := eval_cp_addr_head2 w hk calH2.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨d', vp', vk'', vv', vb0', vb1', v0', _, _, _, _, _, _, hlt,
    evp', evk'', evv', evb0', evb1', ev0', calGo⟩ := evalExprN_gcall6_inv k1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk''
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::addr_insert_go" (some [.param "V"]) =
      genericFnSym "ContainerPrim::addr_insert_go" valTy := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_insert_go"
    (some [.param "V"])) _ _ _ _ at calGo
  rw [hInstGo] at calGo
  have hgo := eval_addr_insert_go_N_bound fc w valTy d' hwf ht hk calGo
  unfold radixSearchSteps; omega

/-! ### Section 8.2: All 24 `BytesPrim` / `Blake3` / `CodecPrim` / `ContainerPrim` `BigBoundSoundRelative` Theorems -/

/-- 1. `BigBoundSoundRelative` for `ixvm.bytes.digest_words_eq` (`BytesPrim::digest_words_eq`, O(1)). -/
theorem bytesPrim_digest_words_eq_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip aNm bNm : String}
    {slope slack : Nat} {rBool : Rep} {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool)
    (hBody : ∀ (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
          .ok (LBool.firBool (decide (nsA = nsB))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_digest_words_eq_bigBoundCallRel fc hbp hslots hlay LBool hab hbFresh hwf hParam hRet
    (fun _ cA cB nsA nsB hA hB hlA hlB hbA hbB =>
      let ⟨k, hk, hrun⟩ := hBody cA cB nsA nsB hA hB hlA hlB hbA hbB
      ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 2. `BigBoundSoundRelative` for `ixvm.bytes.byte_crumbs4` (`BytesPrim::byte_crumbs4`, O(1)). -/
theorem bytesPrim_byte_crumbs4_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat), n < 256 →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n)] =
          .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_byte_crumbs4_bigBoundCallRel fc hbp hslots hlay hIn hwf hParam hRet
    (fun _ n hn => let ⟨k, hk, hrun⟩ := hBody n hn; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 3. `BigBoundSoundRelative` for `ixvm.bytes.digest_to_stream` (`BytesPrim::digest_to_stream`, O(1)). -/
theorem bytesPrim_digest_to_stream_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (sOut.firOut (Blake3.Pure.cvBytes ws).toList))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (bytesPrim_digest_to_stream_bigBoundCallRel fc hchk hslots hlay sOut hwf hParam hRet
    (fun _ c' ws hk => let ⟨k, hkl, hrun⟩ := hBody c' ws hk; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 4. `BigBoundSoundRelative` for `ixvm.bytes.prepend_digest` (`BytesPrim::prepend_digest`, O(1)). -/
theorem bytesPrim_prepend_digest_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip dNm tNm : String}
    {slope slack : Nat} {rTail rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      c'.key = cIn.key → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
          .ok (sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (bytesPrim_prepend_digest_bigBoundCallRel fc hchk hslots hlay sIn sOut hdt htFresh hwf hParam hRet
    (fun _ c' ws vT tailBs hk hfb =>
      let ⟨k, hkl, hrun⟩ := hBody c' ws vT tailBs hk hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 5. `BigBoundSoundRelative` for `blake3.hash_leaf33` (`BytesPrim::blake3_hash_leaf33`, O(1)). -/
theorem bytesPrim_blake3_hash_leaf33_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip dNm : String}
    {slope slack : Nat} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_blake3_hash_leaf33_bigBoundCallRel fc hbp hslots hIn hOut hwf hParam hRet
    (fun _ c' ws hk => let ⟨k, hkl, hrun⟩ := hBody c' ws hk; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 6. `BigBoundSoundRelative` for `blake3.hash_node65` (`BytesPrim::blake3_hash_node65`, O(1)). -/
theorem bytesPrim_blake3_hash_node65_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip lNm rNm : String}
    {slope slack : Nat} {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel
            ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_blake3_hash_node65_bigBoundCallRel fc hbp hslots hL hR hOut hlr hrFresh hwf hParam hRet
    (fun _ cL' cR' wsL wsR hkL hkR =>
      let ⟨k, hkl, hrun⟩ := hBody cL' cR' wsL wsR hkL hkR; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 7. `BigBoundSoundRelative` for `blake3.hash_proj` (`BytesPrim::blake3_hash_proj`, O(1)). -/
theorem bytesPrim_blake3_hash_proj_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId}
    {chip tbNm iNm hcNm cNm bNm : String} {slope slack : Nat}
    {rTb rI rHc rC : Rep} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn s.world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
           .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
           firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (bytesPrim_blake3_hash_proj_bigBoundCallRel fc hchk hslots hIn hOut hRepTb hRepI hRepHc hRepC
    hNodup hFresh hwf hParam hRet
    (fun _ tb ib cb hasCidx c' ws hk =>
      let ⟨k, hkl, hrun⟩ := hBody tb ib cb hasCidx c' ws hk; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 7b. `BigBoundSoundRelative` for `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`, O(1)). -/
theorem bytesPrim_pack_16bytes_mod_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16) (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
            (fun b => IxCC.Fir.Val.lit (.nat b.toNat))) =
          .ok (firQuad4 cOut
            (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
            (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
            (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
            (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_pack_16bytes_mod_bigBoundCallRel fc hbp hslots hlay hPLen hPND hRLen hRIns hwf hParam hRet
    (fun _ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
      let ⟨k, hk, hrun⟩ := hBody b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 7c. `BigBoundSoundRelative` for `b2m16.compress64` (`BytesPrim::b2m16_compress64`, O(1)). -/
theorem bytesPrim_b2m16_compress64_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String} {slope slack : Nat}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
        (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
      cHL'.key = cHL.key → cHH'.key = cHH.key →
      cM0'.key = cM0.key → cM1'.key = cM1.key → cM2'.key = cM2.key → cM3'.key = cM3.key →
      tLoN < natLimit → tHiN < natLimit → isLastN < natLimit →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
          , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
          , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
          , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
          , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
          , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
          , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] =
          .ok (firAddr64 cOut cLo cHi
            (Cryptix.CertiBlake2b.compress
              (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
              (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_b2m16_compress64_bigBoundCallRel fc hbp hslots
    hHL hHH hM0 hM1 hM2 hM3 hOut hRepTL hRepTH hRepIL hNodup hFresh hwf hParam hRet
    (fun _ cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
      hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast =>
      let ⟨k, hk, hrun⟩ := hBody cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
        hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast
      ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 8. **Legacy `blake3.hash` Stream Template (`IxVMIO::address_to_stream`):**
Legacy `BigBoundSoundRelative` template matching the zero-copy `IxVMIO::address_to_stream`
fallback (`CompressionIntrinsics.lean:798-799`). Note: this template takes an explicit universal
`hNative` hypothesis (`∀ v0 bytes, ... → Blake3.Pure.NativeInput bytes`), which is unprovable
for unbounded `List UInt8` inputs (`C3d-4`). For the sound certified-linker template matching
`CompressionIntrinsics.lean:791-794` (`Blake3::address_to_fields` + `fields32ToDataByteListExpr`)
with zero false `hNative` hypothesis, use `blake3_hash_certified_bigBoundSoundRelative` or
`blake3_hash_certified_bigBoundSoundRelativeBelow` in Section 9. -/
theorem blake3_hash_stream_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rIn rOut : Rep}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hix : WitnessIO.IxVMIOWorld s.world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr (.call "IxVMIO::address_to_stream" (some [])
        [.call "Blake3::digest_bytes" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = rOut)
    (hNative : ∀ v0 bytes, sIn.firBytes v0 bytes → Blake3.Pure.NativeInput bytes)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      Blake3.Pure.NativeInput bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (sOut.firOut (Blake3.Pure.digest bytes).toList))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧
        Blake3.Pure.NativeInput bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        v = sOut.firOut (Blake3.Pure.digest bytes).toList)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hnat, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hnat hlen)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplain : isPlainExpr (sOut.wrapExpr (.call "IxVMIO::address_to_stream" (some [])
      [.call "Blake3::digest_bytes" (some [])
        [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])) = true :=
    sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨sPtr, h1, evA2SExpr, hWrap⟩ := sOut.eval_wrapN d' [(argNm, _)] _ evBody
  obtain ⟨_, vDig, h2, _, evDigExpr, calA2S⟩ := evalExprN_call1_inv evA2SExpr
  obtain ⟨_, vHash, h3, _, evHashExpr, calDig⟩ := evalExprN_call1_inv evDigExpr
  obtain ⟨dHash, vStream, h4, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHashExpr
  obtain ⟨_, bytes, hfb, hStream⟩ :=
    sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have h1 := eval_blake3_hash_N_bound lib hStream calHash
    omega
  have hnat := hNative _ bytes hfb
  obtain ⟨_, rfl, hdig⟩ := hb3.hash_digest hStream hnat calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes calDig.toEvalFn
  rw [hdig] at calA2S
  obtain ⟨_, hOutStream⟩ :=
    WitnessIO.ixvmIo_address_to_stream_sound hix (by simp) calA2S.toEvalFn
  obtain ⟨_, htvrOut⟩ := hWrap _ hOutStream
  rw [hRet]
  exact ⟨sOut.firOut (Blake3.Pure.digest bytes).toList,
    ⟨_, bytes, rfl, hfb, hnat, hLenBound, rfl⟩, htvrOut⟩

/-- 9. **Legacy `blake3.hash_words` Template (`BoundLink.blake3HashWordsBody`):**
Legacy `BigBoundSoundRelative` template matching a bare `.var argNm` input stream and taking an
explicit universal `NativeInput` hypothesis inside `hInput` (`C3d-4`). For the sound
certified-linker template matching `CompressionIntrinsics.lean:809-812` (`StreamInBridge` +
`WitnessIO.fields8ToDigestWordsExpr`) with zero false `NativeInput` hypothesis, use
`blake3_hash_words_certified_bigBoundSoundRelative` or
`blake3_hash_words_certified_bigBoundSoundRelativeBelow` in Section 9. -/
theorem blake3_hash_words_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {firBytes : IxCC.Fir.Val → List UInt8 → Prop}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hwf : WorldHasFn s.world chip [argNm]
      (BoundLink.blake3HashWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) argNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hInput : ∀ (v0 : IxCC.Fir.Val) (w0 : SourceValue F) (h : Heap F),
      TVR P cert (scanFeatures P) h rIn v0 w0 →
      ∃ bytes, firBytes v0 bytes ∧ Blake3Spec.Stream h bytes w0 ∧ Blake3.Pure.NativeInput bytes)
    (hBody : ∀ d' v0 bytes, firBytes v0 bytes → Blake3.Pure.NativeInput bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ firBytes v0 bytes ∧ Blake3.Pure.NativeInput bytes ∧
        bytes.length ≤ 64 * (d' + 1) ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hnat, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hnat hlen)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 t0 =>
  cases t0
  obtain ⟨bytes, hfb, hstr, hnat⟩ := hInput v0 w0 h htvr0
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf
    (BoundLink.isPlainExpr_blake3HashWordsBody dOut (ctorNameOf idx cOut.key) _ argNm) evN
  unfold BoundLink.blake3HashWordsBody at evBody
  obtain ⟨_, h1, evCall, evNode⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, _, _, _, evHashExpr, calPack⟩ := evalExprN_call1_inv evCall
  obtain ⟨dHash, _, _, hltHash, evVar, calHash⟩ := evalExprN_call1_inv evHashExpr
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (v := w0) (by simp) evVar
  have hLen : bytes.length ≤ 64 * (d' + 1) := by
    have h1 := eval_blake3_hash_N_bound lib hstr calHash
    omega
  obtain ⟨_, rfl, _⟩ :=
    BoundLink.blake3_hash_pack_digest_eval hb3 hstr hnat calHash.toEvalFn calPack.toEvalFn
  set xs : List (SourceValue F) :=
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  have hNodeEval : ∀ {hA hB : Heap F} {rN : SourceValue F},
      EvalExpr s.world [] [("_b3_out", .tuple xs), (argNm, w0)]
        (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          ((List.range 8).map fun i => .index (.var "_b3_out") i)) hA rN hB →
      hB = hA ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key) xs := by
    intro hA hB rN evC
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    have hidx : ∀ (is : List Nat) {vs : List (SourceValue F)} {hX hY : Heap F},
        (∀ i ∈ is, i < xs.length) →
        EvalArgs s.world [] [("_b3_out", .tuple xs), (argNm, w0)]
          (is.map fun i => Aiur.Generic.Expr.index (.var "_b3_out") i) hX vs hY →
        hY = hX ∧ vs = is.map fun i => xs.getD i (.tuple []) := by
      intro is
      induction is with
      | nil => intro _ _ _ _ ha; cases ha; exact ⟨rfl, rfl⟩
      | cons i rest ih =>
        intro _ _ _ hlt ha
        cases ha with | cons hd tl =>
        obtain ⟨_, evV, hproj⟩ := evalExpr_index_inv hd
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evV
        have hi : i < xs.length := hlt i List.mem_cons_self
        simp only [projectValue, List.getElem?_eq_getElem hi, pure, Except.pure,
          Except.ok.injEq] at hproj
        subst hproj
        obtain ⟨rfl, rfl⟩ := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) tl
        simp [List.getD_eq_getElem?_getD, hi]
    obtain ⟨rfl, rfl⟩ := hidx (List.range 8) (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
    refine ⟨rfl, congrArg (Aiur.Value.construct (dataQName dOut) (ctorNameOf idx cOut.key)) ?_⟩
    apply List.ext_getElem (by simp [hxsLen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hRet]
  cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
    obtain ⟨rfl, rfl⟩ := hNodeEval evNode.toEvalExpr
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
      ⟨v0, bytes, rfl, hfb, hnat, hLen, rfl⟩,
      TVR_firDigestWords_unboxed hlay hptr _ (Aiur.Library.Blake3.hashModel bytes)⟩
  | true =>
    simp only [hptr, ↓reduceIte] at evNode
    obtain ⟨_, hm, evC, rfl, rfl⟩ := evalExpr_store_inv evNode.toEvalExpr
    obtain ⟨heqH, rfl⟩ := hNodeEval evC
    subst hm
    have hat : (h1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs])[h1.length]? =
        some (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by simp
    have htvrOut := TVR_firDigestWords_boxed hlay hptr _ (Aiur.Library.Blake3.hashModel bytes) hat
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
      ⟨v0, bytes, rfl, hfb, hnat, hLen, rfl⟩, by simpa [Value.type] using htvrOut⟩

/-- 10. `BigBoundSoundRelative` for `ixvm.codec.read_tag0` (`IxCodec::read_tag0`, O(1)). -/
theorem codecPrim_read_tag0_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN0 bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_tag0_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 11. `BigBoundSoundRelative` for `ixvm.codec.read_tag2` (`IxCodec::read_tag2`, O(1)). -/
theorem codecPrim_read_tag2_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN2 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_tag2_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 12. `BigBoundSoundRelative` for `ixvm.codec.read_tag4` (`IxCodec::read_tag4`, O(1)). -/
theorem codecPrim_read_tag4_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN4 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_tag4_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 13. `BigBoundSoundRelative` for `ixvm.codec.read_u64_le` (`IxCodec::read_u64_le`, O(1)). -/
theorem codecPrim_read_u64_le_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip nNm sNm : String}
    {slope slack : Nat} {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo} {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match decodeU64LE n bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_u64_le_bigBoundCallRel fc hchk hslots sIn sOut L hns hwf hParam hRet
    (fun _ n vS bs hnLt hfb => let ⟨k, hk, hrun⟩ := hBody n vS bs hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 14. `BigBoundSoundRelative` for `ixvm.codec.read_addr32` (`IxCodec::read_addr32`, O(1)). -/
theorem codecPrim_read_addr32_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx dWords idxW bW : Nat}
    {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeAddr32 bs with
         | some (ws, restBs) =>
           .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_addr32_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 15. **Depth-Indexed `ixvm.codec.read_bytes_slice` (`C3b-2`):**
`BigBoundSoundRelative` for `IxCodec::read_bytes_slice`, exposing the `EvalFnN`-derived
input-size bound `Nat.min n bs.length ≤ 8 * (d' + 1)` directly inside `hBody`. -/
theorem codecPrim_read_bytes_slice_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip nNm sNm : String}
    {slope slack : Nat} {bIn : Nat} {rIn rOk rSlice rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      Nat.min n bs.length ≤ 8 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match takeBytesSlice n bs with
         | some (slBs, restBs) =>
           .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := CodecPrimSpec.codecPrimWorld_of_check hchk
  have hc := CodecPrimContracts.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        Nat.min n bs.length ≤ 8 * (d' + 1) ∧
        v = match takeBytesSlice n bs with
            | some (slBs, restBs) =>
              .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
            | none =>
              .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs])
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hmin, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb hmin)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  have hplain : isPlainExpr
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"] : Aiur.Generic.Expr F) = true := by
    have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
    have hSl := sSlice.isPlain_wrap (.var "_c_sl") rfl
    have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hSl, hRest]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vOk, vSl, vRest, h1, evCall, evPost⟩ :
      ∃ vOk vSl vRest h1,
        Backward.EvalExprN s.world d' [] [(nNm, .field (n : F)), (sNm, _)]
          (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm])
          h (.tuple [vOk, vSl, vRest]) h1 ∧
        EvalExpr s.world [] [("_c_ok", vOk), ("_c_sl", vSl), ("_c_rest", vRest),
            (nNm, .field (n : F)), (sNm, _)]
          (.letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
           .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
           .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
           .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
             [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]) h1 r h' := by
    cases evBody with
    | letValue evC hm evR =>
      rename_i inp _ _
      cases inp with
      | tuple xs =>
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
          simp [World.matchPattern, matchPatternWith, matchListWith] at hm
        subst hm
        exact ⟨a, b, c, _, evC, evR.toEvalExpr⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm
  obtain ⟨dSub, vn, sPtr, _, hS1, hltSub, evN', evUnwrap, calSlice⟩ :=
    KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (v := .field (n : F)) (by simp) evN'
  obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
    (by simp [beq_false_of_ne hns]) htvrS evUnwrap.toEvalExpr
  have hMinBound : Nat.min n bs.length ≤ 8 * (d' + 1) := by
    have hB := eval_read_bytes_slice_N_bound fc w dSub hnLt hStr calSlice
    exact Nat.le_trans hB (by omega)
  obtain ⟨ext1, hDec⟩ := hc.read_bytes_slice n bs sPtr hS1 _ h1 hnLt hStr calSlice.toEvalFn
  have hBuild : ∀ (ok : Bool) (slBs restBs : List UInt8) (slPtr restPtr : SourceValue F),
      vOk = .field (if ok then (1 : F) else 0) → vSl = slPtr → vRest = restPtr →
      ByteStreamRel h1 slBs slPtr → ByteStreamRel h1 restBs restPtr →
      TVR P cert (scanFeatures P) h' (.data dOut)
        (.ctor cOut [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs]) r := by
    intro ok slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr
    subst hvOk; subst hvSl; subst hvRest
    obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
    obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨wSl, h2, evSl, evPost3⟩ := evalExpr_let_bind_inv evPost2
    obtain ⟨_, _, evVarSl, hWrapSl⟩ := sSlice.eval_wrap _ _ evSl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarSl
    obtain ⟨ext2, htvrSl⟩ := hWrapSl slBs hSlStr
    obtain ⟨wRest, h3, evRest, evC⟩ := evalExpr_let_bind_inv evPost3
    obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
    obtain ⟨ext3, htvrRest⟩ := hWrapRest restBs (ByteStreamRel.mono ext2 hRestStr)
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    cases hargs with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
    have hFields : TVRDataFields P cert (scanFeatures P) h3 dOut [L.sOk, L.sSlice, L.sRest]
        [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs] [wOk, wSl, wRest] :=
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
        (by rw [L.hOkRep]; exact htvrOk.extend (ext2.trans ext3)) <|
      .consInline (by rw [L.hSliceRep]; exact L.hSliceFieldNoPtr)
        (by rw [L.hSliceRep]; exact htvrSl.extend ext3) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
        (by rw [L.hRestRep]; exact htvrRest) .nil
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
      (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
  rw [hRet]
  cases hD : takeBytesSlice n bs with
  | none =>
    rw [hD] at hDec
    obtain ⟨emptyPtr, hEmptyStr, hTup⟩ := hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild false [] bs emptyPtr sPtr hvOk hvSl hvRest hEmptyStr (ByteStreamRel.mono ext1 hStr)⟩
  | some p =>
    rcases p with ⟨slBs, restBs⟩
    rw [hD] at hDec
    obtain ⟨slPtr, restPtr, hSlStr, hRestStr, hTup⟩ := hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild true slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr⟩

/-- 16. **Depth-Indexed `ixvm.codec.skip_bytes_n` (`C3b-2`):**
`BigBoundSoundRelative` for `IxCodec::skip_bytes_n`, exposing the `EvalFnN`-derived
input-size bound `Nat.min n bs.length ≤ 8 * (d' + 1)` directly inside `hBody`. -/
theorem codecPrim_skip_bytes_n_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip nNm sNm : String}
    {slope slack : Nat} {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      Nat.min n bs.length ≤ 8 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match skipBytesN n bs with
         | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
         | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := CodecPrimSpec.codecPrimWorld_of_check hchk
  have hc := CodecPrimContracts.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        Nat.min n bs.length ≤ 8 * (d' + 1) ∧
        v = match skipBytesN n bs with
            | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
            | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs])
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hmin, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb hmin)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  have hplain : isPlainExpr
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"] : Aiur.Generic.Expr F) = true := by
    have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
    have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hRest]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vOk, vRest, h1, evCall, evPostN⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv evBody
  have evPost := evPostN.toEvalExpr
  obtain ⟨dSub, vn, sPtr, _, hS1, hltSub, evN', evUnwrap, calSkip⟩ :=
    KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (v := .field (n : F)) (by simp) evN'
  obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
    (by simp [beq_false_of_ne hns]) htvrS evUnwrap.toEvalExpr
  have hMinBound : Nat.min n bs.length ≤ 8 * (d' + 1) := by
    have hB := eval_skip_bytes_n_N_bound fc w dSub hnLt hStr calSkip
    exact Nat.le_trans hB (by omega)
  obtain ⟨rfl, hDec⟩ := hc.skip_bytes_n n bs sPtr hS1 _ h1 hnLt hStr calSkip.toEvalFn
  have hBuild : ∀ (ok : Bool) (restBs : List UInt8) (restPtr : SourceValue F),
      vOk = .field (if ok then (1 : F) else 0) → vRest = restPtr →
      ByteStreamRel h1 restBs restPtr →
      TVR P cert (scanFeatures P) h' (.data dOut)
        (.ctor cOut [L.okL.firBool ok, sRest.firOut restBs]) r := by
    intro ok restBs restPtr hvOk hvRest hRStr
    subst hvOk; subst hvRest
    obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
    obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨wRest, h2, evRest, evC⟩ := evalExpr_let_bind_inv evPost2
    obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
    obtain ⟨ext2, htvrRest⟩ := hWrapRest restBs hRStr
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    cases hargs with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
    have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut [L.sOk, L.sRest]
        [L.okL.firBool ok, sRest.firOut restBs] [wOk, wRest] :=
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
        (by rw [L.hOkRep]; exact htvrOk.extend ext2) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
        (by rw [L.hRestRep]; exact htvrRest) .nil
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
      (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
  rw [hRet]
  cases hD : skipBytesN n bs with
  | none =>
    rw [hD] at hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
    obtain ⟨hvOk, hvRest⟩ := hDec
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild false bs sPtr hvOk hvRest hStr⟩
  | some restBs =>
    rw [hD] at hDec
    obtain ⟨restPtr, hRStr, hTup⟩ := hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hvOk, hvRest⟩ := hTup
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild true restBs restPtr hvOk hvRest hRStr⟩

/-- 17. `BigBoundSoundRelative` for `ixvm.codec.write_u32_le` (`IxCodec::write_u32_le`, O(1)). -/
theorem codecPrim_write_u32_le_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip wNm tNm : String}
    {slope slack : Nat} {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < 4294967296 → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeU32LE n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_write_u32_le_bigBoundCallRel fc hchk hslots sIn sOut hwt hwf hParam hRet
    (fun _ n vT tailBs hnLt hfb => let ⟨k, hk, hrun⟩ := hBody n vT tailBs hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 18. `BigBoundSoundRelative` for `ixvm.codec.write_tag0` (`IxCodec::write_tag0`, O(1)). -/
theorem codecPrim_write_tag0_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip vNm tNm : String}
    {slope slack : Nat} {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeTagN0 n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_write_tag0_bigBoundCallRel fc hchk hslots sIn sOut hvt hwf hParam hRet
    (fun _ n vT tailBs hnLt hfb => let ⟨k, hk, hrun⟩ := hBody n vT tailBs hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 19. `BigBoundSoundRelative` for `ixvm.codec.write_tag4` (`IxCodec::write_tag4`, O(1)). -/
theorem codecPrim_write_tag4_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip fNm vNm tNm : String}
    {slope slack : Nat} {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn s.world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      fl < 16 → n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat fl), .lit (.nat n), vTail] =
          .ok (sOut.firOut (encodeTagN4 fl n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_write_tag4_bigBoundCallRel fc hchk hslots sIn sOut hNodup hwf hParam hRet
    (fun _ fl n vT tailBs hflLt hnLt hfb =>
      let ⟨k, hk, hrun⟩ := hBody fl n vT tailBs hflLt hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 20. `BigBoundSoundRelative` for `ixvm.map.addr_empty<valTy>` (`ContainerPrim::addr_empty`, O(1)). -/
theorem containerPrim_addr_empty_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip : String}
    {slope slack : Nat} {rMap rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn s.world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [] = .ok (mB.firMapOut .empty))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (containerPrim_addr_empty_bigBoundCallRel fc hchk hslots mB hwf hParam hRet
    (fun _ => let ⟨k, hk, hrun⟩ := hBody; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 21. **Depth-Indexed `ixvm.map.addr_insert<valTy>` (`C3b-2`):**
`BigBoundSoundRelative` for `ContainerPrim::addr_insert`, exposing the `EvalFnN`-derived
radix + bucket traversal step bound `radixSearchSteps t k ≤ d'` directly inside `hBody`. -/
theorem containerPrim_addr_insert_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm vNm : String}
    {slope slack : Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ d' vMap vKey vVal t t' k,
      mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      (∀ q, t'.find q = if q = k then some vVal else t.find q) →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey, vVal] = .ok (mB.firMapOut t'))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey vVal t t' k,
        vs = [vMap, vKey, vVal] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = mB.firMapOut t' ∧
        ∀ q, t'.find q = if q = k then some vVal else t.find q)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, vV, t, t', k, hvs, hfm, hfa, hst, hv, hFindEq⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vV t t' k hfm hfa hst hFindEq)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2 with | @cons _ _ vV _ wV _ htvrV t3 =>
  cases t3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  obtain ⟨⟨hmk, hmv⟩, hkv, _⟩ := hNodup
  have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
      [.var mNm, kB.keyExpr kNm, .var vNm])) = true :=
    kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨dSub, pm, pk, pv, _, h2, _, hltSub, evM, evK, evV, calIns⟩ := evalExprN_gcall3_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  have hLookV : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == vNm) = some (vNm, wV) := by
    rw [find?_behind_extEnv hBound hvFresh]
    simp [beq_false_of_ne hmv, beq_false_of_ne hkv]
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookV evV
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert rVal
  have hInst : instanceName [] "ContainerPrim::addr_insert" (some [valTy]) =
      genericFnSym "ContainerPrim::addr_insert" valTy := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calIns
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_insert_N_bound fc w valTy hwfT (hRepT.mono hMono ext1) hAddr calIns
    omega
  obtain ⟨t', _, hRepT', hwfT', hFindEq⟩ := hc.addr_insert valTy
    (fun h v w => TVR P cert (scanFeatures P) h rVal v w) hMono pref t k vV wM pk wV h2 r h'
    hwfT (hRepT.mono hMono ext1) hAddr (htvrV.extend ext1) calIns.toEvalFn
  rw [hRet]
  exact ⟨mB.firMapOut t', ⟨vM, vK, vV, t, t', k, rfl, hfm, hfa, hSteps, rfl, hFindEq⟩,
    mB.ofRadix h' pref t' r hwfT' hRepT'⟩

/-- 22. **Depth-Indexed `ixvm.map.addr_find<valTy>` (`C3b-2`):**
`BigBoundSoundRelative` for `ContainerPrim::addr_find`, exposing `radixSearchSteps t k ≤ d'`
directly inside `hBody`. -/
theorem containerPrim_addr_find_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {slope slack : Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey] = .ok (oL.firOption (t.find k)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey t k, vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = oL.firOption (t.find k))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hst, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa hst)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2
  have hplain : isPlainExpr (kB.wrapKey kNm (oL.wrapExpr valTy
      (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))) = true :=
    kB.isPlain_wrap _ _ (oL.isPlain_wrapExpr valTy (by simp [isPlainExpr, isPlainList, kB.isPlain_key]))
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evOptN, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨vRaw, hRaw, evCall, hWrapOpt⟩ := oL.eval_wrapExprN_inv valTy evOptN
  obtain ⟨dSub, pm, pk, _, h2, hltSub, evM, evK, calFind⟩ := evalExprN_gcall2_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert rVal
  have hInst : instanceName [] "ContainerPrim::addr_find" (some [valTy]) =
      genericFnSym "ContainerPrim::addr_find" valTy := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calFind
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_find_N_bound fc w valTy hwfT (hRepT.mono hMono ext1) hAddr calFind
    omega
  obtain ⟨rfl, hOptRep⟩ := hc.addr_find valTy
    (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k wM pk h2 vRaw hRaw
    hwfT (hRepT.mono hMono ext1) hAddr calFind.toEvalFn
  obtain ⟨_, hOptTvr⟩ := hWrapOpt (t.find k) hOptRep
  rw [hRet]
  exact ⟨oL.firOption (t.find k), ⟨vM, vK, t, k, rfl, hfm, hfa, hSteps, rfl⟩, hOptTvr⟩

/-- 23. **Depth-Indexed 3-Arg `ixvm.map.addr_find_or_default<valTy>` (`C3b-2`):**
`BigBoundSoundRelative` for 3-arg `ContainerPrim::addr_find_or_default`, exposing
`radixSearchSteps t k ≤ d'` directly inside `hBody`. -/
theorem containerPrim_addr_find_or_default_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm dNm : String}
    {slope slack : Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal)
    (hBody : ∀ d' vMap vKey vDef t k, mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey, vDef] = .ok ((t.find k).getD vDef))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey vDef t k, vs = [vMap, vKey, vDef] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = (t.find k).getD vDef)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, vD, t, k, hvs, hfm, hfa, hst, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vD t k hfm hfa hst)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2 with | @cons _ _ vD _ wD _ htvrD t3 =>
  cases t3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  obtain ⟨⟨hmk, hmd⟩, hkd, _⟩ := hNodup
  have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
      (some [valTy]) [.var mNm, kB.keyExpr kNm, .var dNm])) = true :=
    kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨dSub, pm, pk, pd, _, h2, _, hltSub, evM, evK, evD, calFind⟩ := evalExprN_gcall3_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  have hLookD : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == dNm) = some (dNm, wD) := by
    rw [find?_behind_extEnv hBound hdFresh]
    simp [beq_false_of_ne hmd, beq_false_of_ne hkd]
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookD evD
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert rVal
  have hInst : instanceName [] "ContainerPrim::addr_find_or_default" (some [valTy]) =
      genericFnSym "ContainerPrim::addr_find_or_default" valTy := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calFind
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_find_or_default_N_bound fc w valTy hwfT (hRepT.mono hMono ext1) hAddr calFind
    omega
  obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default valTy
    (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k vD wM pk wD h2 r h'
    hwfT (hRepT.mono hMono ext1) hAddr (htvrD.extend ext1) calFind.toEvalFn
  rw [hRet]
  exact ⟨(t.find k).getD vD, ⟨vM, vK, vD, t, k, rfl, hfm, hfa, hSteps, rfl⟩, htvrOut⟩

/-- 24. **Depth-Indexed 2-Arg Zero-Default `ixvm.map.addr_find_or_default<Field>` (`C3b-2`):**
`BigBoundSoundRelative` for `addrNatLookup`, exposing `radixSearchSteps t k ≤ d'` inside `hBody`. -/
theorem containerPrim_addr_find_or_zero_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {slope slack : Nat} {rMap rKey : Rep} {bVal : Nat}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey] = .ok ((t.find k).getD (.lit (.nat 0))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey t k, vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = (t.find k).getD (.lit (.nat 0)))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hst, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa hst)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2
  have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
      (some [.field]) [.var mNm, kB.keyExpr kNm, .literal (0 : F)])) = true :=
    kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨dSub, pm, pk, pd, _, h2, h3, hltSub, evM, evK, ev0, calFind⟩ := evalExprN_gcall3_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨rfl, h3Eq⟩ := Backward.evalExprN_literal_inv ev0
  rw [h3Eq] at calFind
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert (.nat bVal)
  have hZeroTVR : TVR P cert (scanFeatures P) h2 (.nat bVal) (.lit (.nat 0)) (.field (0 : F)) := by
    have hlt : 0 < min bVal natLimit := by unfold natLimit; omega
    simpa using TVR.nat (F := F) (P := P) (cert := cert) (feat := scanFeatures P) (h := h2) hlt
  have hInst : instanceName [] "ContainerPrim::addr_find_or_default" (some [.field]) =
      genericFnSym "ContainerPrim::addr_find_or_default" .field := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calFind
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_find_or_default_N_bound fc w .field hwfT (hRepT.mono hMono ext1) hAddr calFind
    omega
  obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default .field
    (fun h v w => TVR P cert (scanFeatures P) h (.nat bVal) v w) pref t k (.lit (.nat 0))
    wM pk (.field (0 : F)) h2 r h' hwfT (hRepT.mono hMono ext1) hAddr hZeroTVR calFind.toEvalFn
  rw [hRet]
  exact ⟨(t.find k).getD (.lit (.nat 0)), ⟨vM, vK, t, k, rfl, hfm, hfa, hSteps, rfl⟩, htvrOut⟩

/-! ### Section 8.3: All 17 `ixvm.prim.*` `BigBoundSoundRelative` Theorems (`C3b-1`, `C3b-2`, `H7`) -/

/-- 25. `BigBoundSoundRelative` for `ixvm.prim.int_neg` (`KernelPrim::int_neg`, O(1) in `Fir`). -/
theorem kernelPrim_int_neg_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (iB.firOut (Ix.Kernel.primIntNeg a)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_neg" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_neg" slope slack :=
  (kernelPrim_int_neg_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a ha => let ⟨k, hk, hrun⟩ := hBody vA a ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 26. `BigBoundSoundRelative` for `ixvm.prim.int_nat_abs` (`KernelPrim::int_nat_abs`, O(1) in `Fir`). -/
theorem kernelPrim_int_nat_abs_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_nat_abs" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_nat_abs" slope slack :=
  (kernelPrim_int_nat_abs_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a ha => let ⟨k, hk, hrun⟩ := hBody vA a ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 27. `BigBoundSoundRelative` for `ixvm.prim.int_add` (`KernelPrim::int_add`, O(1) in `Fir`). -/
theorem kernelPrim_int_add_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntAdd a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_add" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_add" slope slack :=
  (kernelPrim_int_add_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 28. `BigBoundSoundRelative` for `ixvm.prim.int_sub` (`KernelPrim::int_sub`, O(1) in `Fir`). -/
theorem kernelPrim_int_sub_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntSub a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_sub" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_sub" slope slack :=
  (kernelPrim_int_sub_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 29. `BigBoundSoundRelative` for `ixvm.prim.int_mul` (`KernelPrim::int_mul`, O(1) in `Fir`). -/
theorem kernelPrim_int_mul_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntMul a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_mul" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_mul" slope slack :=
  (kernelPrim_int_mul_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 30. `BigBoundSoundRelative` for `ixvm.prim.int_ediv` (`KernelPrim::int_ediv`, O(1) in `Fir`). -/
theorem kernelPrim_int_ediv_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEdiv a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_ediv" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_ediv" slope slack :=
  (kernelPrim_int_ediv_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 31. `BigBoundSoundRelative` for `ixvm.prim.int_emod` (`KernelPrim::int_emod`, O(1) in `Fir`). -/
theorem kernelPrim_int_emod_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEmod a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_emod" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_emod" slope slack :=
  (kernelPrim_int_emod_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 32. `BigBoundSoundRelative` for `ixvm.prim.int_bdiv` (`KernelPrim::int_bdiv`, O(1) in `Fir`). -/
theorem kernelPrim_int_bdiv_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBdiv a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bdiv" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_bdiv" slope slack :=
  (kernelPrim_int_bdiv_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a m ha => let ⟨k, hk, hrun⟩ := hBody vA a m ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 33. `BigBoundSoundRelative` for `ixvm.prim.int_bmod` (`KernelPrim::int_bmod`, O(1) in `Fir`). -/
theorem kernelPrim_int_bmod_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBmod a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bmod" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_bmod" slope slack :=
  (kernelPrim_int_bmod_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a m ha => let ⟨k, hk, hrun⟩ := hBody vA a m ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 34. `BigBoundSoundRelative` for `ixvm.prim.int_pow` (`KernelPrim::int_pow`, O(1) in `Fir`). -/
theorem kernelPrim_int_pow_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a e, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat e)] = .ok (iB.firOut (Ix.Kernel.primIntPow a e)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_pow" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_pow" slope slack :=
  (kernelPrim_int_pow_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a e ha => let ⟨k, hk, hrun⟩ := hBody vA a e ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 35. `BigBoundSoundRelative` for `ixvm.prim.bitvec_to_nat` (`KernelPrim::bitvec_to_nat`, O(1) in `Fir`). -/
theorem kernelPrim_bitvec_to_nat_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ w n,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat n)] = .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_to_nat" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bitvec_to_nat" slope slack :=
  (kernelPrim_bitvec_to_nat_bigBoundCallRel fc hchk hParam hRet
    (fun _ w n => let ⟨k, hk, hrun⟩ := hBody w n; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 36. `BigBoundSoundRelative` for `ixvm.prim.bitvec_ult` (`KernelPrim::bitvec_ult`, O(1) in `Fir`). -/
theorem kernelPrim_bitvec_ult_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w l r_,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
          .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_ult" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bitvec_ult" slope slack :=
  (kernelPrim_bitvec_ult_bigBoundCallRel fc hchk bOut hParam hRet
    (fun _ w l r_ => let ⟨k, hk, hrun⟩ := hBody w l r_; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 37. **Depth-Indexed `ixvm.prim.str_eq` (`C3b-2`):**
`BigBoundSoundRelative` for `KernelPrim::bytestream_eq`, exposing the `EvalFnN`-derived
matching prefix bound `bytesCommonPrefixLen sa sb ≤ d'` directly inside `hBody`. -/
theorem kernelPrim_str_eq_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rStream rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      bytesCommonPrefixLen sa sb ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (bOut.firBool (Ix.Kernel.primBytesEq sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_eq" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bytestream_eq" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
        bytesCommonPrefixLen sa sb ≤ d' ∧ v = bOut.firBool (Ix.Kernel.primBytesEq sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hpref, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hpref)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨rfl, rfl, hpref⟩ := kc.primBytesEq_N d' sa sb _ _ h r h' hsA hsB evN
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBytesEq sa sb),
    ⟨_, _, sa, sb, rfl, ha, hb, hpref, rfl⟩, bOut.ofBool h' _⟩

/-- 38. **Depth-Indexed `ixvm.prim.str_append` (`C3b-2`):**
`BigBoundSoundRelative` for `KernelPrim::bytestream_concat`, exposing `sa.length ≤ d'`
directly inside `hBody`. -/
theorem kernelPrim_str_append_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (sB.firOut (Ix.Kernel.primBytesAppend sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_concat" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bytestream_concat" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
        sa.length ≤ d' ∧ v = sB.firOut (Ix.Kernel.primBytesAppend sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hlen)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨_, hsOut, hlen⟩ := kc.primBytesAppend_N d' sa sb _ _ h r h' hsA hsB evN
  rw [hRet]
  exact ⟨sB.firOut (Ix.Kernel.primBytesAppend sa sb),
    ⟨_, _, sa, sb, rfl, ha, hb, hlen, rfl⟩, sB.ofStream h' _ r hsOut⟩

/-- 39. **Legacy `ixvm.prim.str_byte_size` Template (canonical `.base (.nat bOut)`):**
Legacy `BigBoundSoundRelative` template for unadapted `KernelPrim::bytestream_len` taking an
explicit universal `hLenBound` hypothesis (`∀ h sa pa, ByteStreamRel h sa pa → sa.length < min bOut natLimit`),
which is unprovable for unbounded `List UInt8` (`C3d-5`). For sound depth-capped templates with
zero false `hLenBound` hypothesis (supporting both `.bigNat` via `KernelPrim::klimbs_of_field`
and `.base (.nat bOut)` under `d' < maxDepth`), use
`kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow` or
`kernelPrim_str_byte_size_field_adapted_bigBoundSoundRelativeBelow` in Section 9. -/
theorem kernelPrim_str_byte_size_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hLenBound : ∀ (h : Heap F) (sa : List UInt8) (pa : SourceValue F),
      ByteStreamRel h sa pa → Ix.Kernel.primBytesLen sa < min bOut natLimit)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA sa, sB.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_len" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bytestream_len" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA sa, vs = [vA] ∧ sB.firBytes vA sa ∧ sa.length ≤ d' ∧
        v = .lit (.nat (Ix.Kernel.primBytesLen sa)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, sa, hvs, ha, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA sa ha hlen)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, rfl, hlen⟩ := kc.primBytesLen_N d' sa _ h r h' hsA evN
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, ha, hlen, rfl⟩,
    .nat (hLenBound h' sa _ hsA)⟩

/-- 40. **Depth-Indexed `ixvm.prim.str_last_char` (`C3b-2`):**
`BigBoundSoundRelative` for `KernelPrim::utf8_last_codepoint`, exposing
`∃ cs, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d'`
directly inside `hBody`. -/
theorem kernelPrim_str_last_char_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hbOut : 1114112 ≤ bOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA bs, sB.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_last_codepoint" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::utf8_last_codepoint" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA bs, vs = [vA] ∧ sB.firBytes vA bs ∧
        (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') ∧
        v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA bs ha hutf)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨bs, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩ := kc.primUtf8LastChar_N d' bs _ h r h' hsA evN
  have hltMax : Ix.Kernel.primUtf8LastChar bs < 1114112 := by
    have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
    have hba : (String.ofList cs).toByteArray.data.toList = bs := by
      rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
    rw [hba, String.toList_ofList] at hs
    rw [hs]
    exact KernelPrimSpec.char_toNat_lt (cs.getLastD 'A')
  have hlt : Ix.Kernel.primUtf8LastChar bs < min bOut natLimit := by
    have hnl : 1114112 < natLimit := by decide
    omega
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ⟨_, bs, rfl, ha, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩, .nat hlt⟩

/-- 41. `BigBoundSoundRelative` for `ixvm.prim.str_utf8_encode`
(`KernelPrim::utf8_encode_prepend`, O(1) in `Fir`). -/
theorem kernelPrim_str_utf8_encode_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rCh rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (cB : CharBigInBridge (F := F) P cert plan rCh)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ vCh vTl (ch : Char) bs, cB.firChar vCh ch → sB.firBytes vTl bs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [vCh, vTl] = .ok (sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_encode_prepend" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::utf8_encode_prepend" slope slack :=
  (kernelPrim_str_utf8_encode_bigBoundCallRel fc hchk cB sB hParam hRet
    (fun _ vCh vTl ch bs hc hb => let ⟨k, hk, hrun⟩ := hBody vCh vTl ch bs hc hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

end HeadlineBigBoundSoundRelative

/-! ### Section 8.4: Mechanical Axiom Fences for `BigBoundSoundRelative` (Section 8) -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.BigBoundCallRel.toBigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BigBoundCallRel.toBigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_skip_bytes_n_N_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_skip_bytes_n_N_bound

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_blake3_hash_N_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_blake3_hash_N_bound

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_addr_insert_N_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_addr_insert_N_bound

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_stream_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_stream_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_words_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_bytes_slice_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_bytes_slice_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_skip_bytes_n_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_skip_bytes_n_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_insert_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_insert_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_find_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_find_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_eq_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_eq_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_last_char_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_last_char_bigBoundSoundRelative


end IxCC.AiurBackend.CodecBytesBoundSound
