import IxCCAiur.Compression.Refine.SysDes.NativeGoldilocksBytes
import IxCCAiur.GoldilocksLimbMulSourceProof
import IxCCAiur.BytesPrimSpec

/-! # Soundness of the guarded single-limb Goldilocks multiplication wrapper -/

namespace IxCC.AiurBackend.GuardedGlMul

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.MultiStarkRefinement (leBytes8Nat glValModel glLtPModel glValModel_eq_natCast glLtPModel_eq_one_iff)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open Lower (qualified qualifyExprF)
open GoldilocksLimbMul
open KernelPrimSpec (RepLimbs RepLimbsC KernelPrimContracts)
open BigNatGlMul (byteWord)
open NativeGlBytesProof (byteNames)
open private BytesPrimSpec.evalExpr_let_tuple3_inv from IxCCAiur.BytesPrimSpec

private abbrev E := Aiur.Generic.Expr GLF
private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

private theorem readVar {world : World GLF} {env : Loc} {name : String} {v r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, same⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, same⟩

private theorem callVar {world : World GLF} {env : Loc} {name fnName : String} {v r : V}
    {h h' : Heap GLF} (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.call fnName (some []) [.var name]) h r h') :
    EvalFn world fnName [v] h r h' := by
  obtain ⟨_, _, get, call⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lookup get
  exact call

private theorem chooseVar {world : World GLF} {env : Loc} {name : String} {v r : V}
    {h h' : Heap GLF} {arms : List (Aiur.Generic.Pattern GLF × E)} {body : E}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (select : selectArm world [] h v arms = .ok (some ([], body)))
    (ev : EvalExpr world [] env (.matchValue (.var name) arms) h r h') :
    EvalExpr world [] env body h r h' := by
  obtain ⟨_, _, _, _, get, sel, branch⟩ := Blake3Spec.evalExpr_match_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lookup get
  rw [select] at sel
  cases sel
  exact branch

private theorem pick1 {world : World GLF} {env : Loc} {name : String} {a b c : E} {r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, .field 1))
    (ev : EvalExpr world [] env (.matchValue (.var name)
      [(.literal 0, a), (.literal 1, b), (.wildcard, c)]) h r h') :
    EvalExpr world [] env b h r h' := by
  apply chooseVar lookup _ ev
  simp [Aiur.Generic.SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]

private theorem pick0 {world : World GLF} {env : Loc} {name : String} {a b c : E} {r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, .field 0))
    (ev : EvalExpr world [] env (.matchValue (.var name)
      [(.literal 0, a), (.literal 1, b), (.wildcard, c)]) h r h') :
    EvalExpr world [] env a h r h' := by
  apply chooseVar lookup _ ev
  simp [Aiur.Generic.SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]

private theorem letTail {world : World GLF} {env : Loc} {name : String} {rhs body : E} {r : V}
    {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.letValue (.tuple [.bind name, .wildcard, .wildcard]) rhs body) h r h') :
    ∃ a b c hm, EvalExpr world [] env rhs h (.tuple [a, b, c]) hm ∧
      EvalExpr world [] ((name, a) :: env) body hm r h' := by
  cases ev with
  | letValue value hm result =>
    rename_i inp _ _
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨a, b, c, _, value,result⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem litPair {world : World GLF} {env : Loc} {a b : GLF} {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.tuple [.literal a, .literal b]) h r h') :
    r = .tuple [.field a, .field b] := by
  obtain ⟨_, _, _, ea, eb, eq⟩ := Gadgets.evalExpr_tuple2_inv ev
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ea
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eb
  exact eq

private abbrev zeroPair : V := .tuple [.field 0, .field 0]
private abbrev goodPair (n : Nat) : V := .tuple [.field 1, .field (n : GLF)]

open private GoldilocksLimbMul.checkPairs from IxCCAiur.GoldilocksLimbMul

/-- The range checks on the input coordinates all precede the canonicality test. Successful
execution reaches its continuation in the same local environment. -/
private theorem afterPairs {world : World GLF} {env : Loc} {bytes body : Lower.Expr}
    {r : V} {h h' : Heap GLF} (ev : EvalExpr world [] env
      (qualifyExprF GLF (GoldilocksLimbMul.checkPairs bytes body)) h r h') :
    ∃ mid, EvalExpr world [] env (qualifyExprF GLF body) mid r h' := by
  simp only [GoldilocksLimbMul.checkPairs, List.foldr_cons, List.foldr_nil] at ev
  simp only [Lower.callE, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map_cons, List.map_nil, Option.map_some] at ev
  obtain ⟨_, _, _, k⟩ := Gadgets.evalExpr_let_wildcard_inv ev
  obtain ⟨_, _, _, k⟩ := Gadgets.evalExpr_let_wildcard_inv k
  obtain ⟨_, _, _, k⟩ := Gadgets.evalExpr_let_wildcard_inv k
  obtain ⟨_, _, _, k⟩ := Gadgets.evalExpr_let_wildcard_inv k
  exact ⟨_,k⟩

private theorem firstTag {world : World GLF} (kernel : KernelPrimContracts world) {n : Nat}
    {p tag word rest : V} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (step : EvalFn world "KernelPrim::klimbs_step" [p] h (.tuple [tag, word, rest]) h') :
    tag = .field 0 ∨ tag = .field 1 := by
  obtain ⟨ls, lr, _⟩ := rep
  obtain ⟨_, nil | cons⟩ := kernel.klimbs_step ls p h _ h' lr step
  · obtain ⟨_, _, _, eq⟩ := nil
    exact Or.inl (List.cons.inj (Value.tuple.inj eq)).1
  · obtain ⟨_, _, _, _, _, _, _,eq⟩ := cons
    exact Or.inr (List.cons.inj (Value.tuple.inj eq)).1

/-- The actual decoding function either declines the fast path or returns the full field
representative of its represented natural, with that natural strictly below the prime. -/
theorem decode_result {s : Source GLF} (agree : Agree s.world W (· ∈ byteNames))
    (kernel : KernelPrimContracts s.world) (checked : World.checkFunction s decodeFn = true)
    {p r : SourceValue GLF} {n : Nat} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn s.world (qualified decodeName) [p] h r h') :
    r = .tuple [.field 0, .field 0] ∨
      n < StarkWire.glPrime ∧ r = .tuple [.field 1, .field (n : GLF)] := by
  change r = zeroPair ∨ n < StarkWire.glPrime ∧ r = goodPair n
  have wf : Gadgets.WorldHasFn s.world (qualified decodeName) ["p"] (qualifyExprF GLF decodeFn.body) :=
    World.worldHasFn_of_check s (by decide) checked
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wf
    (by rw [Lower.isPlainExpr_qualifyExprF]; decide) ev
  simp only [decodeFn] at body
  simp only [Lower.letE, Lower.callE, Lower.litE, Lower.vE, Lower.matchE, Lower.qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some, Nat.cast_one, Nat.cast_zero] at body
  obtain ⟨tag, word, tail, h1, get, k⟩ := BytesPrimSpec.evalExpr_let_tuple3_inv body
  have step := callVar (v := p) (by rfl) get
  rcases firstTag kernel rep step with z | nz
  · subst tag
    have pick := pick0 (by rfl) k
    obtain ⟨rfl, _⟩ := BigNatGlMul.zero_of_step kernel rep step
    exact Or.inr ⟨by decide, litPair pick⟩
  · subst tag
    have pick := pick1 (by rfl) k
    obtain ⟨endTag, zword, zrest, h2, next, tailBody⟩ := letTail pick
    have second := callVar (v := tail) (by rfl) next
    obtain ⟨_, _, et, yes | no⟩ := TypedGadgets.evalExpr_match_lit_wild_inv tailBody
    · obtain ⟨rfl, rfl⟩ := readVar (v := endTag) (by rfl) et
      obtain ⟨rfl, one⟩ := yes
      obtain ⟨_, _, wrep⟩ := BigNatGlMul.singleton_of_steps kernel rep step second
      obtain ⟨bs, rfl, val⟩ := BigNatGlMul.bytes_of_fullWord wrep
      obtain ⟨vbytes, _, toBytes, checks⟩ := Gadgets.evalExpr_let_bind_inv one
      have conv := callVar (v := byteWord bs) (by rfl) toBytes
      obtain ⟨rfl, _⟩ := NativeGlBytesProof.wordToBytes agree conv
      obtain ⟨_, tailTest⟩ := afterPairs checks
      simp only [Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map_cons, List.map_nil, Option.map_some, Nat.cast_one,
        Nat.cast_zero] at tailTest
      obtain ⟨_, _, _, pos | neg⟩ := TypedGadgets.evalExpr_match_lit_wild_inv tailTest
      · obtain ⟨_, pair⟩ := pos
        obtain ⟨_, _, _, l, rr, eq⟩ := Gadgets.evalExpr_tuple2_inv pair
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv l
        have conv' := callVar (v := byteWord bs) (by rfl) rr
        obtain ⟨canon, rfl, _⟩ := NativeGlBytesProof.fromBytes_of_agreement agree bs conv'
        refine Or.inr ⟨val ▸ (glLtPModel_eq_one_iff bs).mp canon, ?_⟩
        simpa [goodPair, glValModel_eq_natCast, val] using eq
      · exact Or.inl (litPair neg.2)
    · exact Or.inl (litPair no.2)


/-- An evaluated native multiplication and its canonical byte materialization. -/
private theorem fastResult {s : Source GLF} (agree : Agree s.world W (· ∈ byteNames))
    (kernel : KernelPrimContracts s.world) {env : Loc} {a b : Nat} {r : V} {h h' : Heap GLF}
    (left : env.find? (·.1 == "a") = some ("a", .field (a : GLF)))
    (right : env.find? (·.1 == "b") = some ("b", .field (b : GLF)))
    (ev : EvalExpr s.world [] env
      (.call "KernelPrim::klimbs_of_u64" (some [])
        [.call "UInt64::from_bytes" (some [])
          [.call "Goldilocks::gl_to_bytes" (some []) [.binary .mul (.var "a") (.var "b")]]])
      h r h') : RepLimbsC h' (StarkWire.glMul a b) r := by
  obtain ⟨_, _, getWord, pack⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨_, _, getBytes, castWord⟩ := Gadgets.evalExpr_call1_inv getWord
  obtain ⟨product, _, getProduct, decompose⟩ := Gadgets.evalExpr_call1_inv getBytes
  obtain ⟨_, _, _, readA, readB, eq⟩ := Gadgets.evalExpr_binary_inv getProduct
  obtain ⟨rfl, rfl⟩ := readVar left readA
  obtain ⟨rfl, rfl⟩ := readVar right readB
  simp only [evalBinOp, Except.ok.injEq] at eq
  subst product
  obtain ⟨⟨z, rfl, _, cz, value⟩, rfl⟩ := NativeGlBytesProof.toBytes_of_agreement agree decompose
  obtain ⟨rfl, rfl⟩ := NativeGlBytesProof.wordFromBytes agree castWord
  have canonical := (BigNatGlMul.canonicalLimb kernel value cz pack).2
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

/-- Running the guarded wrapper represents exactly the source multiplication for arbitrary
incoming limb magnitudes. The saved fallback is checked against its actual product/modulo
layout, and the concrete decoder and wrapper bodies are checked in the same source world. -/
theorem guarded_mul {s : Source GLF} (agree : Agree s.world W (· ∈ byteNames))
    {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesMul f = true)
    {raw : Lower.Fn} {layout : BigNatGlMul.Layout}
    (matched : BigNatGlMul.layout? raw = some layout)
    (kernelChecked : KernelPrimSpec.checkKernelPrimWorld s = true)
    (decoder : World.checkFunction s decodeFn = true)
    (copied : World.checkFunction s (fallbackFn raw id) = true)
    (wrapper : World.checkFunction s (wrapperFn raw id) = true)
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF} (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn s.world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glMul a b) out := by
  refine ⟨matchesMul_sound source accepted a b 0, ev.heap_extends, ?_⟩
  let slow := Lower.funName id ++ "_goldilocks_limb_fallback"
  have kernel := KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernelChecked
  have fallback {hm : Heap GLF} (prior : Heap.Extends h hm)
      (call : EvalFn s.world (Lower.qualifyName slow) [x, y] hm out h') :
      RepLimbsC h' (StarkWire.glMul a b) out := by
    rw [show Lower.qualifyName slow = qualified slow from qualifySlow id] at call
    exact (saved_mul_fallback Gadgets.goldilocks_fieldCompatible source accepted matched kernelChecked copied
      (KernelPrimSpec.repLimbs_mono prior rx) (KernelPrimSpec.repLimbs_mono prior ry) call).2.canonical
  have wf : Gadgets.WorldHasFn s.world (qualified (Lower.funName id)) ["x","y"]
      (qualifyExprF GLF (guardedBody slow)) :=
    World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) wrapper
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wf (by rw [Lower.isPlainExpr_qualifyExprF]; rfl) ev
  simp only [guardedBody, guardedOpBody] at body
  simp only [Lower.callE, Lower.vE, Lower.matchE, Lower.qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some, Nat.cast_one] at body
  obtain ⟨okA, va, _, decA, conA⟩ := Gadgets.evalExpr_let_tuple2_inv body
  have da := callVar (v := x) (by rfl) decA
  obtain ⟨_, _, getA, yesA | noA⟩ := TypedGadgets.evalExpr_match_lit_wild_inv conA
  · obtain ⟨rfl, rfl⟩ := readVar (v := okA) (by rfl) getA
    obtain ⟨rfl, next⟩ := yesA
    have ca := decode_result agree kernel decoder rx da
    rcases ca with bad | ⟨_, aEq⟩
    · simp at bad
    simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at aEq
    subst va
    obtain ⟨okB, vb, _, decB, conB⟩ := Gadgets.evalExpr_let_tuple2_inv next
    have db := callVar (v := y) (by rfl) decB
    obtain ⟨_, _, getB, yesB | noB⟩ := TypedGadgets.evalExpr_match_lit_wild_inv conB
    · obtain ⟨rfl, rfl⟩ := readVar (v := okB) (by rfl) getB
      obtain ⟨rfl, fast⟩ := yesB
      have cb := decode_result agree kernel decoder (KernelPrimSpec.repLimbs_mono da.heap_extends ry) db
      rcases cb with bad | ⟨_, bEq⟩
      · simp at bad
      simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at bEq
      subst vb
      exact fastResult agree kernel (by rfl) (by rfl) fast
    · obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv getB
      exact fallback (da.heap_extends.trans db.heap_extends) (callBoth (by rfl) (by rfl) noB.2)
  · obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv getA
    exact fallback da.heap_extends (callBoth (by rfl) (by rfl) noA.2)

/-- For a real retained lowering, the byte-library, kernel, decoder, wrapper and copied
function checks suffice. Every successful wrapper execution returns a canonical limb value
with exactly the magnitude computed by the FIR call. -/
theorem guarded_mul_of_checks {s : Source GLF} {P : Fir.Program}
    {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {id : Fir.FunId}
    (selected : RetainedMul P cert sched id) {fuel : Nat}
    (bytes : NativeGlBytesProof.checkAgreement s fuel = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (decoder : World.checkFunction s decodeFn = true)
    (copied : World.checkFunction s (fallbackFn selected.lowered id) = true)
    (wrapper : World.checkFunction s (wrapperFn selected.lowered id) = true)
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF}
    (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn s.world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glMul a b) out :=
  guarded_mul (NativeGlBytesProof.agreement_of_check bytes) selected.sourceAt selected.sourceChecked
    selected.loweredChecked kernel decoder copied wrapper rx ry ev

/-- info: 'IxCC.AiurBackend.GuardedGlMul.decode_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_result

/-- info: 'IxCC.AiurBackend.GuardedGlMul.guarded_mul_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guarded_mul_of_checks

end IxCC.AiurBackend.GuardedGlMul
