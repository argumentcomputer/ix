import IxCCAiur.Compression.Refine.SysDes.NativeGoldilocksBytes
import IxCCAiur.GoldilocksLimbMulSourceProof

/-! # Soundness of the guarded single-limb Goldilocks multiplication wrapper -/

namespace IxCC.AiurBackend.GuardedGlMul

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.MultiStarkRefinement (leBytes8Nat)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open Lower (qualified qualifyExprF)
open GoldilocksLimbMul
open KernelPrimSpec (LRep RepLimbs RepLimbsC KernelPrimContracts)
open BigNatGlMul (byteWord)
open NativeGlBytesProof (byteNames)

private abbrev E := Aiur.Generic.Expr GLF
private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

private theorem readVar {world : World GLF} {env : Loc} {name : String} {v r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, same⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, same⟩

private theorem callNil {world : World GLF} {env : Loc} {fnName : String} {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.call fnName (some []) []) h r h') :
    EvalFn world fnName [] h r h' := by
  obtain ⟨_, _, hargs, hcal⟩ := Gadgets.evalExpr_call_inv ev
  cases hargs
  exact hcal

private theorem callVar {world : World GLF} {env : Loc} {name fnName : String} {v r : V}
    {h h' : Heap GLF} (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.call fnName (some []) [.var name]) h r h') :
    EvalFn world fnName [v] h r h' := by
  obtain ⟨_, _, get, call⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lookup get
  exact call

private theorem litPair {world : World GLF} {env : Loc} {a b : GLF} {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.tuple [.literal a, .literal b]) h r h') :
    r = .tuple [.field a, .field b] := by
  obtain ⟨_, _, _, ea, eb, eq⟩ := Gadgets.evalExpr_tuple2_inv ev
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ea
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eb
  exact eq

private abbrev zeroPair : V := .tuple [.field 0, .field 0]
private abbrev goodPair (n : Nat) : V := .tuple [.field 1, .field (n : GLF)]

private theorem selectArm_cons_inv {world : World GLF} {h : Heap GLF} {v : V}
    {p : Aiur.Generic.Pattern GLF} {body : E} {rest : List (Aiur.Generic.Pattern GLF × E)}
    {bs : List (String × V)} {chosen : E}
    (hsel : SourceSemantics.selectArm world [] h v ((p, body) :: rest) = .ok (some (bs, chosen))) :
    (world.matchPattern [] h p v = .ok (some bs) ∧ chosen = body) ∨
      (world.matchPattern [] h p v = .ok none ∧
        SourceSemantics.selectArm world [] h v rest = .ok (some (bs, chosen))) := by
  unfold SourceSemantics.selectArm at hsel
  cases hm : world.matchPattern [] h p v with
  | error e => simp [hm, bind, Except.bind] at hsel
  | ok opt =>
    cases opt with
    | none =>
      simp only [hm, bind, Except.bind] at hsel
      exact Or.inr ⟨rfl, hsel⟩
    | some bs' =>
      simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact Or.inl ⟨rfl, rfl⟩

private theorem matchListVar {world : World GLF} {env : Loc} {ls : List UInt64} {p r : V}
    {name hdv tlv : String} {bNil bCons : E} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, p)) (rep : LRep h ls p)
    (ev : EvalExpr world [] env
      (.matchValue (.load (.var name))
        [(.construct (.named "Lists::Node" [.array .field 8]) "Nil" [], bNil),
         (.construct (.named "Lists::Node" [.array .field 8]) "Cons" [.bind hdv, .bind tlv], bCons)])
      h r h') :
    (ls = [] ∧ EvalExpr world [] env bNil h r h') ∨
    (∃ w tl vw vtl, ls = w :: tl ∧ Aiur.Library.RepU64 h w vw ∧ LRep h tl vtl ∧
      EvalExpr world [] ((hdv, vw) :: (tlv, vtl) :: env) bCons h r h') := by
  have hctor : constructorName [] (.named "Lists::Node" [.array .field 8]) = KernelPrimSpec.limbListEnum := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, KernelPrimSpec.limbListEnum]
  obtain ⟨v, _, bs, body, evLoad, hsel, evBody⟩ := Blake3Spec.evalExpr_match_inv ev
  cases evLoad with
  | load evVar hload =>
    obtain ⟨rfl, rfl⟩ := readVar lookup evVar
    cases rep with
    | @nil addr hcell =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmatch
        subst hmatch
        exact Or.inl ⟨rfl, by simpa using evBody⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hnomatch
    | @cons w tl addr vw vtl hcell hw htl =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
      · rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨hnomatch2, _⟩
        · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
            pure, Except.pure] at hmatch2
          subst hmatch2
          exact Or.inr ⟨w, tl, vw, vtl, rfl, hw, htl, by simpa using evBody⟩
        · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
            pure, Except.pure] at hnomatch2

private theorem matchListNilWild {world : World GLF} {env : Loc} {ls : List UInt64} {p r : V}
    {name : String} {bNil bWild : E} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, p)) (rep : LRep h ls p)
    (ev : EvalExpr world [] env
      (.matchValue (.load (.var name))
        [(.construct (.named "Lists::Node" [.array .field 8]) "Nil" [], bNil),
         (.wildcard, bWild)])
      h r h') :
    (ls = [] ∧ EvalExpr world [] env bNil h r h') ∨
    (ls ≠ [] ∧ EvalExpr world [] env bWild h r h') := by
  have hctor : constructorName [] (.named "Lists::Node" [.array .field 8]) = KernelPrimSpec.limbListEnum := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, KernelPrimSpec.limbListEnum]
  obtain ⟨v, _, bs, body, evLoad, hsel, evBody⟩ := Blake3Spec.evalExpr_match_inv ev
  cases evLoad with
  | load evVar hload =>
    obtain ⟨rfl, rfl⟩ := readVar lookup evVar
    cases rep with
    | @nil addr hcell =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmatch
        subst hmatch
        exact Or.inl ⟨rfl, by simpa using evBody⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hnomatch
    | @cons w tl addr vw vtl hcell _ _ =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
      · rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨_, hsel3⟩
        · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
            Option.some.injEq] at hmatch2
          subst hmatch2
          exact Or.inr ⟨List.cons_ne_nil _ _, by simpa using evBody⟩
        · simp [SourceSemantics.selectArm] at hsel3

private theorem glVal_of_agreement {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (bs : Fin 8 → UInt8) {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_val" [byteWord bs] h out h') :
    out = .field ((leBytes8Nat bs : Nat) : GLF) ∧ h' = h := by
  obtain ⟨_, obs⟩ := (EvalFn.transfer agree ev (by decide +kernel)).observe
  exact Refine.SysDes.glVal_bytes (b0 := bs 0) (b1 := bs 1) (b2 := bs 2) (b3 := bs 3)
    (b4 := bs 4) (b5 := bs 5) (b6 := bs 6) (b7 := bs 7) obs

/-- Elaborated `GlLimbPrim::decode_canonical_limb` body expected in the prepared source. -/
abbrev expectedGlDecodePrimBody : Aiur.Generic.Expr GLF :=
  qualifyExprF GLF (glDecodePrimBody (.array .field 8))

/-- Decidable check that `GlLimbPrim::decode_canonical_limb` is present with its exact
elaborated direct-`.load` body. -/
def checkGlDecodePrim (s : Source GLF) : Bool :=
  match s.program.findFunction? glDecodePrimName with
  | some f =>
    f.typeParams.isEmpty && (f.params.map Prod.fst == ["p"]) &&
      (f.body == expectedGlDecodePrimBody)
  | none => false

theorem worldHasFn_of_checkGlDecodePrim {s : Source GLF} (prim : checkGlDecodePrim s = true) :
    Gadgets.WorldHasFn s.world glDecodePrimName ["p"] expectedGlDecodePrimBody := by
  unfold checkGlDecodePrim at prim
  cases hf : s.program.findFunction? glDecodePrimName with
  | none => rw [hf] at prim; cases prim
  | some f =>
    rw [hf] at prim
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at prim
    have hw := Gadgets.worldHasFn_of_findFunction? s (by decide) hf prim.1.1
    rw [prim.1.2, prim.2] at hw
    exact hw

/-- World-parameterized form of `decode_result`. -/
theorem decode_result_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (wfPrim : Gadgets.WorldHasFn world glDecodePrimName ["p"] expectedGlDecodePrimBody)
    (wf : Gadgets.WorldHasFn world (qualified decodeName) ["p"] (qualifyExprF GLF decodeFn.body))
    {p r : SourceValue GLF} {n : Nat} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn world (qualified decodeName) [p] h r h') :
    r = .tuple [.field 0, .field 0] ∨
      n < StarkWire.glPrime ∧ r = .tuple [.field 1, .field (n : GLF)] := by
  change r = zeroPair ∨ n < StarkWire.glPrime ∧ r = goodPair n
  obtain ⟨_, wrapBody⟩ := Gadgets.evalFn_plain_inv wf
    (by rw [Lower.isPlainExpr_qualifyExprF]; decide) ev
  simp only [decodeFn, Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
    Aiur.Generic.Expr.map, List.map_cons, List.map_nil, Option.map_some, glDecodePrimName,
    Lower.qualifyName] at wrapBody
  have primCall := callVar (v := p) (by rfl) wrapBody
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfPrim
    (by rw [Lower.isPlainExpr_qualifyExprF]; decide) primCall
  simp only [expectedGlDecodePrimBody, glDecodePrimBody, Lower.letE, Lower.callE, Lower.litE,
    Lower.vE, Lower.matchE, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
    Lower.qualifyTy, Lower.qualifyName, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map_cons, List.map_nil, Option.map_some, Nat.cast_one,
    Nat.cast_zero] at body
  obtain ⟨ls, lr, hval⟩ := rep
  rcases matchListVar (by rfl) lr body with ⟨rfl, nilBody⟩ | ⟨w, tl, vw, vtl, rfl, hw, htl, consBody⟩
  · simp [KernelPrimSpec.limbsVal_nil] at hval
    subst n
    exact Or.inr ⟨by decide, litPair nilBody⟩
  · rcases matchListNilWild (by rfl) htl consBody with ⟨rfl, one⟩ | ⟨_, multi⟩
    · simp [KernelPrimSpec.limbsVal_cons, KernelPrimSpec.limbsVal_nil] at hval
      subst n
      have wrep : Gadgets.isU64Val w.toNat vw := (KernelPrimSpec.repU64_iff_isU64Val h w vw).mp hw
      obtain ⟨bs, rfl, val⟩ := BigNatGlMul.bytes_of_fullWord wrep
      obtain ⟨vbytes, _, toBytes, tailTest⟩ := Gadgets.evalExpr_let_bind_inv one
      have conv := callVar (v := byteWord bs) (by rfl) toBytes
      obtain ⟨rfl, rfl⟩ := NativeGlBytesProof.wordToBytes agree conv
      obtain ⟨_, _, ltCall, pos | neg⟩ := TypedGadgets.evalExpr_match_lit_wild_inv tailTest
      · obtain ⟨rfl, pair⟩ := pos
        have guard := callVar (v := byteWord bs) (by rfl) ltCall
        obtain ⟨hlt, rfl⟩ := NativeGlBytesProof.canonical_of_guard agree bs guard
        obtain ⟨_, _, _, l, rr, eq⟩ := Gadgets.evalExpr_tuple2_inv pair
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv l
        have conv' := callVar (v := byteWord bs) (by rfl) rr
        obtain ⟨rfl, rfl⟩ := glVal_of_agreement agree bs conv'
        refine Or.inr ⟨val ▸ hlt, ?_⟩
        simpa [goodPair, val] using eq
      · exact Or.inl (litPair neg.2)
    · exact Or.inl (litPair multi)

/-- The actual decoding function either declines the fast path or returns the full field
representative of its represented natural, with that natural strictly below the prime. -/
theorem decode_result {s : Source GLF} (agree : Agree s.world W (· ∈ byteNames))
    (prim : checkGlDecodePrim s = true) (checked : World.checkFunction s decodeFn = true)
    {p r : SourceValue GLF} {n : Nat} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn s.world (qualified decodeName) [p] h r h') :
    r = .tuple [.field 0, .field 0] ∨
      n < StarkWire.glPrime ∧ r = .tuple [.field 1, .field (n : GLF)] :=
  decode_result_world agree (worldHasFn_of_checkGlDecodePrim prim)
    (World.worldHasFn_of_check s (by decide) checked) rep ev

/-- Direct zero/nonzero encoding of a native Goldilocks field value into canonical `Limbs`. -/
theorem fastEncode_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world) {env : Loc} {v : GLF} {r : V} {h h' : Heap GLF}
    (resVar : env.find? (·.1 == "res") = some ("res", .field v))
    (ev : EvalExpr world [] env
      (.matchValue (.var "res")
        [(.literal 0, .call "KernelPrim::klimbs_nil" (some []) []),
         (.wildcard, .call "KernelPrim::klimbs_cons" (some [])
           [.call "UInt64::from_bytes" (some [])
              [.call "Goldilocks::gl_to_bytes" (some []) [.var "res"]],
            .call "KernelPrim::klimbs_nil" (some []) []])])
      h r h') : RepLimbsC h' v.val r := by
  obtain ⟨_, _, getRes, zero | nonzero⟩ := TypedGadgets.evalExpr_match_lit_wild_inv ev
  · obtain ⟨rfl, rfl⟩ := readVar resVar getRes
    obtain ⟨hv0, evNil⟩ := zero
    have hv : v = 0 := Value.field.inj hv0
    obtain ⟨_, hrep⟩ := kernel.klimbs_nil _ r h' (callNil evNil)
    exact ⟨[], hrep, by simp [hv, KernelPrimSpec.limbsVal_nil], KernelPrimSpec.canonLimbs_nil⟩
  · obtain ⟨rfl, rfl⟩ := readVar resVar getRes
    obtain ⟨hvne, evCons⟩ := nonzero
    have hv : v ≠ 0 := fun h0 => hvne (congrArg Value.field h0)
    have hvalLt : v.val < 2 ^ 64 := lt_trans v.val_lt (by decide : StarkWire.glPrime < 2 ^ 64)
    obtain ⟨vw, vnil, h1, h2, evWord, evNil, calCons⟩ := Gadgets.evalExpr_call2_inv evCons
    obtain ⟨vbytes, _, evBytes, castWord⟩ := Gadgets.evalExpr_call1_inv evWord
    have decompose := callVar resVar evBytes
    obtain ⟨⟨bs, rfl, hle, _, _⟩, rfl⟩ := NativeGlBytesProof.toBytes_of_agreement agree decompose
    obtain ⟨rfl, rfl⟩ := NativeGlBytesProof.wordFromBytes agree castWord
    obtain ⟨_, hNilRep⟩ := kernel.klimbs_nil _ vnil h2 (callNil evNil)
    let w : UInt64 := UInt64.ofNat v.val
    have hwNat : w.toNat = v.val := by
      change (UInt64.ofNat v.val).toNat = v.val
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hvalLt]
    have hwRep : Aiur.Library.RepU64 h2 w (byteWord bs) :=
      (KernelPrimSpec.repU64_iff_isU64Val h2 w (byteWord bs)).mpr
        (by rw [hwNat, ← hle]; exact BigNatGlMul.fullWord bs)
    obtain ⟨_, hConsRep⟩ := kernel.klimbs_cons w [] (byteWord bs) vnil h2 r h' hwRep hNilRep calCons
    refine ⟨[w], hConsRep, ?_, ?_⟩
    · simp [KernelPrimSpec.limbsVal_cons, KernelPrimSpec.limbsVal_nil, hwNat]
    · exact KernelPrimSpec.canonLimbs_cons_of_pos KernelPrimSpec.canonLimbs_nil
        (by simp [KernelPrimSpec.limbsVal_cons, KernelPrimSpec.limbsVal_nil, hwNat]; exact hv)

/-- An evaluated native multiplication and its canonical limb materialization. -/
private theorem fastResult_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world) {env : Loc} {a b : Nat} {r : V} {h h' : Heap GLF}
    (left : env.find? (·.1 == "a") = some ("a", .field (a : GLF)))
    (right : env.find? (·.1 == "b") = some ("b", .field (b : GLF)))
    (ev : EvalExpr world [] env
      (.letValue (.bind "res") (.binary .mul (.var "a") (.var "b"))
        (.matchValue (.var "res")
          [(.literal 0, .call "KernelPrim::klimbs_nil" (some []) []),
           (.wildcard, .call "KernelPrim::klimbs_cons" (some [])
             [.call "UInt64::from_bytes" (some [])
                [.call "Goldilocks::gl_to_bytes" (some []) [.var "res"]],
              .call "KernelPrim::klimbs_nil" (some []) []])]))
      h r h') : RepLimbsC h' (StarkWire.glMul a b) r := by
  obtain ⟨product, _, getProduct, body⟩ := Gadgets.evalExpr_let_bind_inv ev
  obtain ⟨_, _, _, readA, readB, eq⟩ := Gadgets.evalExpr_binary_inv getProduct
  obtain ⟨rfl, rfl⟩ := readVar left readA
  obtain ⟨rfl, rfl⟩ := readVar right readB
  simp only [evalBinOp, Except.ok.injEq] at eq
  subst product
  have canonical := fastEncode_world agree kernel (by rfl) body
  have residue : ((a : GLF) * (b : GLF)).val = StarkWire.glMul a b := by
    rw [← Nat.cast_mul, ZMod.val_natCast]
    rfl
  exact residue ▸ canonical

private theorem callBoth {world : World GLF} {env : Loc} {name : String} {x y out : V}
    {h h' : Heap GLF}
    (lx : env.find? (·.1 == "x") = some ("x", x)) (ly : env.find? (·.1 == "y") = some ("y", y))
    (ev : EvalExpr world [] env (.call name (some []) [.var "x",.var "y"]) h out h') :
    EvalFn world name [x, y] h out h' := by
  obtain ⟨_, _, _, _,ex,ey, call⟩ := Gadgets.evalExpr_call2_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lx ex
  obtain ⟨rfl, rfl⟩ := readVar ly ey
  exact call

open private Lower.natDigits_no_colon from IxCCAiur.Lower

private theorem qualifySlow (id : Fir.FunId) :
    Lower.qualifyName (Lower.funName id ++ "_goldilocks_limb_fallback") =
    qualified (Lower.funName id ++ "_goldilocks_limb_fallback") := by
  unfold Lower.qualifyName
  have noColon : Lower.hasDoubleColon (Lower.funName id ++ "_goldilocks_limb_fallback").toList = false := by
    apply Lower.hasDoubleColon_false_of_no_colon
    intro c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with left | right
    · simp only [Lower.funName, String.toList_ofList, List.mem_cons] at left
      rcases left with rfl | digit
      · decide
      · exact Lower.natDigits_no_colon id c digit
    · intro eq
      subst c
      revert right
      decide
  rw [noColon]
  rfl

/-- Function record emitted for the selected multiplication, before subsequent inlining. -/
abbrev wrapperFn (raw : Lower.Fn) (id : Fir.FunId) : Lower.Fn :=
  {raw with
    name := Lower.funName id
    params := [("x", BigNatLower.limbsTy), ("y", BigNatLower.limbsTy)]
    isInline := false
    body := guardedBody (Lower.funName id ++ "_goldilocks_limb_fallback")}

/-- The original lowered multiplication with its generated fallback name. -/
abbrev fallbackFn (raw : Lower.Fn) (id : Fir.FunId) : Lower.Fn :=
  {raw with name := Lower.funName id ++ "_goldilocks_limb_fallback", isInline := false}

/-- World-parameterized form of `guarded_mul`. -/
theorem guarded_mul_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesMul f = true)
    {raw : Lower.Fn} {layout : BigNatGlMul.Layout}
    (matched : BigNatGlMul.layout? raw = some layout)
    (kw : KernelPrimSpec.KernelPrimWorld world)
    (wfPrim : Gadgets.WorldHasFn world glDecodePrimName ["p"] expectedGlDecodePrimBody)
    (wfDec : Gadgets.WorldHasFn world (qualified decodeName) ["p"] (qualifyExprF GLF decodeFn.body))
    (wfCopy : Gadgets.WorldHasFn world
      (qualified (Lower.funName id ++ "_goldilocks_limb_fallback"))
      (raw.params.map Prod.fst) (qualifyExprF GLF raw.body))
    (wfWrap : Gadgets.WorldHasFn world (qualified (Lower.funName id)) ["x", "y"]
      (qualifyExprF GLF (guardedBody (Lower.funName id ++ "_goldilocks_limb_fallback"))))
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF} (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glMul a b) out := by
  refine ⟨matchesMul_sound source accepted a b 0, ev.heap_extends, ?_⟩
  let slow := Lower.funName id ++ "_goldilocks_limb_fallback"
  have kernel := KernelPrimSpec.KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  have fallback {hm : Heap GLF} (prior : Heap.Extends h hm)
      (call : EvalFn world (Lower.qualifyName slow) [x, y] hm out h') :
      RepLimbsC h' (StarkWire.glMul a b) out := by
    rw [show Lower.qualifyName slow = qualified slow from qualifySlow id] at call
    exact (saved_mul_fallback_world Gadgets.goldilocks_fieldCompatible source accepted matched kw wfCopy
      (KernelPrimSpec.repLimbs_mono prior rx) (KernelPrimSpec.repLimbs_mono prior ry) call).2.canonical
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap (by rw [Lower.isPlainExpr_qualifyExprF]; rfl) ev
  simp only [guardedBody, guardedOpBody] at body
  simp only [Lower.letE, Lower.callE, Lower.vE, Lower.matchE, Lower.qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some, Nat.cast_one, Nat.cast_zero] at body
  obtain ⟨okA, va, _, decA, conA⟩ := Gadgets.evalExpr_let_tuple2_inv body
  have da := callVar (v := x) (by rfl) decA
  obtain ⟨_, _, getA, yesA | noA⟩ := TypedGadgets.evalExpr_match_lit_wild_inv conA
  · obtain ⟨rfl, rfl⟩ := readVar (v := okA) (by rfl) getA
    obtain ⟨rfl, next⟩ := yesA
    have ca := decode_result_world agree wfPrim wfDec rx da
    rcases ca with bad | ⟨_, aEq⟩
    · simp at bad
    simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at aEq
    subst va
    obtain ⟨okB, vb, _, decB, conB⟩ := Gadgets.evalExpr_let_tuple2_inv next
    have db := callVar (v := y) (by rfl) decB
    obtain ⟨_, _, getB, yesB | noB⟩ := TypedGadgets.evalExpr_match_lit_wild_inv conB
    · obtain ⟨rfl, rfl⟩ := readVar (v := okB) (by rfl) getB
      obtain ⟨rfl, fast⟩ := yesB
      have cb := decode_result_world agree wfPrim wfDec (KernelPrimSpec.repLimbs_mono da.heap_extends ry) db
      rcases cb with bad | ⟨_, bEq⟩
      · simp at bad
      simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at bEq
      subst vb
      exact fastResult_world agree kernel (by rfl) (by rfl) fast
    · obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv getB
      exact fallback (da.heap_extends.trans db.heap_extends) (callBoth (by rfl) (by rfl) noB.2)
  · obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv getA
    exact fallback da.heap_extends (callBoth (by rfl) (by rfl) noA.2)

/-- Running the guarded wrapper represents exactly the source multiplication for arbitrary
incoming limb magnitudes. The saved fallback is checked against its actual product/modulo
layout, and the concrete decoder and wrapper bodies are checked in the same source world. -/
theorem guarded_mul {s : Source GLF} (agree : Agree s.world W (· ∈ byteNames))
    {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesMul f = true)
    {raw : Lower.Fn} {layout : BigNatGlMul.Layout}
    (matched : BigNatGlMul.layout? raw = some layout)
    (kernelChecked : KernelPrimSpec.checkKernelPrimWorld s = true)
    (prim : checkGlDecodePrim s = true)
    (decoder : World.checkFunction s decodeFn = true)
    (copied : World.checkFunction s (fallbackFn raw id) = true)
    (wrapper : World.checkFunction s (wrapperFn raw id) = true)
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF} (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn s.world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glMul a b) out :=
  guarded_mul_world agree source accepted matched
    (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible kernelChecked)
    (worldHasFn_of_checkGlDecodePrim prim)
    (World.worldHasFn_of_check s (by decide) decoder)
    (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) copied)
    (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) wrapper)
    rx ry ev

/-- For a real retained lowering, the byte-library, kernel, decoder, wrapper and copied
function checks suffice. Every successful wrapper execution returns a canonical limb value
with exactly the magnitude computed by the FIR call. -/
theorem guarded_mul_of_checks {s : Source GLF} {P : Fir.Program}
    {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {id : Fir.FunId}
    (selected : RetainedMul P cert sched id) {fuel : Nat}
    (bytes : NativeGlBytesProof.checkAgreement s fuel = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (prim : checkGlDecodePrim s = true)
    (decoder : World.checkFunction s decodeFn = true)
    (copied : World.checkFunction s (fallbackFn selected.lowered id) = true)
    (wrapper : World.checkFunction s (wrapperFn selected.lowered id) = true)
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF}
    (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn s.world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glMul a b) out :=
  guarded_mul (NativeGlBytesProof.agreement_of_check bytes) selected.sourceAt selected.sourceChecked
    selected.loweredChecked kernel prim decoder copied wrapper rx ry ev

/-- info: 'IxCC.AiurBackend.GuardedGlMul.decode_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_result

/-- info: 'IxCC.AiurBackend.GuardedGlMul.guarded_mul_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guarded_mul_of_checks

end IxCC.AiurBackend.GuardedGlMul
