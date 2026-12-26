import IxCCAiur.StreamElimTransport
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

open private projectValue_rel_se from IxCCAiur.StreamElimTransport

section VirtualToStream64

variable {F : Type} [Field F] [DecidableEq F]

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


end IxCC.AiurBackend.StreamElimBridge
