import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.Blake3KeyedSpec
import IxCCAiur.Compression.StarkWire

/-! # Certified Backward Soundness for `StarkWire` Nominal Struct Intrinsics

Establishes certified backward soundness for the `StarkWire`-facing compression intrinsic
lowerings in `IxCCAiur.CompressionIntrinsics`:

1. **Nominal `ExtGl` cubic-extension ops (`goldilocks.ext_{add,sub,mul,inv}`)**:
   - Proves exact backward soundness (`evalExpr_compressionOpBody_goldilocks_extStruct_bin_sound`
     and `evalExpr_compressionOpBody_goldilocks_extStruct_inv_sound`) for monomorphic
     1-constructor 3-field structs (`ExtGlStructSpec`, supporting both unboxed `Field` and
     boxed `Obj` coefficients) against `CompressionIntrinsicsProof.GoldilocksContracts` over
     any prime field `[Field F] [DecidableEq F]`, with concrete corollaries for **Goldilocks**,
     **BN254 `Fr`**, and **BLS12-381 `Fr`**.
2. **Custom-CV / arbitrary-flags 6-argument `blake3.compress`**:
   - Proves exact backward soundness (`evalExpr_compressionOpBody_blake3_compress_sound`)
     for `(cv : Digest32, m : Block16, ctrLo ctrHi blockLen flags : U32) → Digest32`
     calling `Blake3::iv()` and `Blake3::compress(0, state)`, directly connected to
     `Blake3KeyedSpec.eval_compress_custom_state` for arbitrary chaining values, 64-bit
     counters, block lengths, and flags (including all Protocol `v6` keyed / domain-separated
     modes), with concrete 3-field corollaries.
3. **Byte-stream / `DataByteList` to `Digest32` hashing (`blake3.hash`)**:
   - Proves exact backward soundness for `blake3.hash` returning a nominal 8-word `Digest32`
     struct, both directly on `Bytes::Stream`
     (`evalExpr_blake3HashDigest32_stream_sound`) and through the synthesized
     `WitnessIO.dataByteListToStreamFn` adapter on `Prog::D<id>`
     (`evalExpr_blake3HashDigest32_dataByteList_sound`).
4. **Canonical 8-byte Goldilocks decomposition (`goldilocks.to_u64_bytes`)**:
   - Proves exact backward soundness (`evalExpr_compressionOpBody_goldilocks_toU64Bytes_sound`
     and `evalExpr_compressionOpBody_goldilocks_toU64Bytes_u64_sound`) for `Goldilocks::gl_to_bytes`
     wrapped into a nominal 1-constructor 8-field `U64Bytes` struct (unboxed `Field` or boxed `Obj`),
     matching `StarkWire.u64BytesOfNat` bit-for-bit across all $0 \le v < p_{\mathrm{GL}}$
     (including $2^{56} \le v < p_{\mathrm{GL}}$), with concrete discharges over **Goldilocks**,
     **BN254 `Fr`**, and **BLS12-381 `Fr`**.
5. **`.field`-word `blake3.hash` and `blake3.compress` (`Goldilocks` `UInt32` → `Field` lowering)**:
   - Proves exact backward soundness for `blake3.hash` returning an 8-`.field`/`Obj` `Digest32`
     struct (`evalExpr_blake3HashFieldDigest32_stream_sound`,
     `evalExpr_blake3HashFieldDigest32_dataByteList_sound`) and 6-argument `blake3.compress`
     taking `.field`/`Obj`-word `Digest32`/`Block16`/scalars via `UInt32::from_field` and
     `Blake3::pack_digest` (`evalExpr_compressionOpBody_blake3_compress_field_sound`,
     `goldilocks_blake3_compress_field_sound`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon
   vE litE letE callE)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalExpr_literal_inv evalExpr_var_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_array3_inv evalExpr_let_bind_inv
   evalExpr_let_wildcard_inv evalExpr_let_tuple2_inv
   evalExpr_binary_inv evalExpr_assertEq_inv evalExpr_hint_inv
   isU64Val)
open IxCC.AiurBackend.Blake3Spec
  (evalExpr_var_eq wv vecV stateV stateL Stream Blake3Contracts checkBlake3World)
open IxCC.AiurBackend.Blake3KeyedSpec
  (eval_compress_custom_state)
open IxCC.AiurBackend.WitnessIO
  (DataByteListDesc DataByteListRel IxVMIOWorld
   dataByteListToStreamName dataByteListToStreamBody dataByteListToStream_sound)
open IxCC.AiurBackend.FieldLower (checkFieldsIsZero)
open IxCC.AiurBackend.FieldLowerProof (FieldsIsZeroSpec fieldsIsZeroSpec_of_check)
open IxCC.AiurBackend.CompressionIntrinsics
open private unwrapScalarParam from IxCCAiur.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF ExtGL glModulus glVal egVal packBytes8 gl_lt_p_eq_one_iff
   GoldilocksContracts GoldilocksU8Contracts goldilocksU8Contracts_of_u8
   GoldilocksEmulatedWorld EmulatedGLBounds
   emulatedGLBounds_bn254 emulatedGLBounds_bls12381
   emulPackBytesBody emulGlLtPBody
   WorldHasTypedFn checkTypedFn worldHasTypedFn_of_check
   evalFn_noControl_typed_inv
   eval_emulated_checked_bytes eval_emulated_pack_bytes eval_emulated_gl_lt_p
   checkGoldilocksNativeWorld checkGoldilocksEmulatedWorld
   goldilocksEmulatedWorld_of_check
   blake3Contracts_goldilocks
   blake3Contracts_bn254
   blake3Contracts_bls12381)

section Helpers

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map {A B : Type} (g : A → B)
    (f : B → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith f (xs.map g) vs = matchListWith (fun x v => f (g x) v) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, matchListWith, bind, Except.bind]
      cases f (g x) v with
      | error e => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some bs => simp [ih]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach {A : Type}
    (f : A → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith (fun p v => f p.val v) xs.attach vs = matchListWith f xs vs := by
  rw [← matchListWith_map Subtype.val f]
  have hmap : xs.attach.map Subtype.val = xs := by simp
  rw [hmap]

private theorem constructorName_named_nil (nm : String) :
    constructorName [] (.named nm []) = nm := by
  simp [constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]

private theorem evalExpr_idx_var_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {i : Nat} {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    (ev : EvalExpr world [] locals (qualifyExprF F (.index (vE nm) i)) h r h') :
    projectValue (.tuple vs) i = .ok r ∧ h' = h := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
  exact ⟨hpr, rfl⟩

private theorem evalExpr_construct_inv {world : World F} {locals : Environment F Nat}
    {ty : String} {ctor : String} {xs : List (Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct ty (some []) ctor xs) h r h') :
    ∃ vs, EvalArgs world [] locals xs h vs h' ∧ r = .construct ty ctor vs := by
  cases ev with
  | construct hargs => exact ⟨_, hargs, rfl⟩

private theorem evalExpr_call0_inv {world : World F} {locals : Environment F Nat}
    {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) []) h r h') :
    EvalFn world name [] h r h' := by
  obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
  cases eva
  exact hcal

private theorem evalArgs_append_inv {world : World F} {locals : Environment F Nat}
    {xs ys : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs ++ ys) h vs h') :
    ∃ v1 v2 hm, vs = v1 ++ v2 ∧
      EvalArgs world [] locals xs h v1 hm ∧
      EvalArgs world [] locals ys hm v2 h' := by
  induction xs generalizing h vs with
  | nil => exact ⟨[], vs, h, rfl, .nil, ev⟩
  | cons x xs ih =>
    cases ev with
    | cons evx evRest =>
      obtain ⟨v1, v2, hm, rfl, h1, h2⟩ := ih evRest
      exact ⟨_ :: v1, v2, hm, rfl, .cons evx h1, h2⟩

private theorem evalArgs_map_inv {world : World F} {locals : Environment F Nat}
    {α : Type} (xs : List α) (f : α → Aiur.Generic.Expr F) (g : α → SourceValue F)
    (hstep : ∀ a ∈ xs, ∀ ha v hb, EvalExpr world [] locals (f a) ha v hb → v = g a ∧ hb = ha)
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs.map f) h vs h') :
    vs = xs.map g ∧ h' = h := by
  induction xs generalizing h vs with
  | nil => cases ev; exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    cases ev with
    | cons ev1 evRest =>
      obtain ⟨rfl, rfl⟩ := hstep a List.mem_cons_self _ _ _ ev1
      obtain ⟨rfl, rfl⟩ := ih (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) evRest
      exact ⟨rfl, rfl⟩

private theorem find?_append_left {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  rw [List.find?_append, h]; rfl

private theorem find?_append_right {α : Type} {p : α → Bool} {xs ys : List α}
    (h : ∀ x ∈ xs, p x = false) : (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

omit [Field F] [DecidableEq F] in
private theorem find?_zip_nodup {ks : List String} {vs : List (SourceValue F)}
    (hnd : ks.Nodup) (hlen : ks.length = vs.length)
    {i : Nat} (hi : i < ks.length) :
    (ks.zip vs).find? (·.1 == ks[i]) = some (ks[i], vs[i]'(hlen ▸ hi)) := by
  induction ks generalizing vs i with
  | nil => simp at hi
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < ks.length := by simp at hi; omega
        have hne : k ≠ ks[j] := fun heq => hnd.1 (heq ▸ List.getElem_mem hj)
        simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, beq_false_of_ne hne]
        exact ih hnd.2 hlen hj

omit [DecidableEq F] in
private theorem proj_vecV {n : Nat} (v : Vector UInt32 n) (i : Nat) (hi : i < n) :
    projectValue (vecV (F := F) v) i = .ok (wv v[i]) := by
  simp [vecV, projectValue, hi]

omit [Field F] [DecidableEq F] in
private theorem proj_egVal [NatCast F] (a : ExtGL) :
    projectValue (egVal F a) 0 = .ok (glVal F a.c0) ∧
    projectValue (egVal F a) 1 = .ok (glVal F a.c1) ∧
    projectValue (egVal F a) 2 = .ok (glVal F a.c2) := by
  simp [projectValue]

private theorem evalExpr_vars3_array_inv {world : World F} {locals : Environment F Nat}
    {n0 n1 n2 : String} {v0 v1 v2 : SourceValue F} {a : ExtGL} {h h' : Heap F}
    (hl0 : locals.find? (·.1 == n0) = some (n0, v0))
    (hl1 : locals.find? (·.1 == n1) = some (n1, v1))
    (hl2 : locals.find? (·.1 == n2) = some (n2, v2))
    (ev : EvalExpr world [] locals
      (.array [.var n0, .var n1, .var n2]) h (egVal F a) h') :
    v0 = glVal F a.c0 ∧ v1 = glVal F a.c1 ∧ v2 = glVal F a.c2 ∧ h' = h := by
  obtain ⟨r0, r1, r2, _, _, e0, e1, e2, htup⟩ := evalExpr_array3_inv ev
  injection htup with hc0; injection hc0 with h0 hc1; injection hc1 with h1 hc2; injection hc2 with h2 _
  subst h0 h1 h2
  obtain ⟨he0, rfl⟩ := evalExpr_var_eq hl0 e0
  obtain ⟨he1, rfl⟩ := evalExpr_var_eq hl1 e1
  obtain ⟨he2, rfl⟩ := evalExpr_var_eq hl2 e2
  exact ⟨he0.symm, he1.symm, he2.symm, rfl⟩

end Helpers

/-! ## Section 1: Nominal `ExtGl` Struct Soundness (`goldilocks.ext_{add,sub,mul,inv}`) -/

section ExtGlStructSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Field or boxed `Prog::Obj::N` encoding of a canonical Goldilocks element. -/
def glFieldOrObj (F : Type) [NatCast F] (isObj : Bool) (x : GLF) : SourceValue F :=
  if isObj then .construct (qualified Lower.objName) "N" [glVal F x]
  else glVal F x

/-- Exact source-value encoding of a nominal 3-field `ExtGl` struct enum. -/
def ExtGlStructVal (F : Type) [NatCast F] (s : ExtGlStructSpec) (a : ExtGL)
    (v : SourceValue F) : Prop :=
  v = .construct (qualifyName s.enumName) s.mkCtor
        [glFieldOrObj F s.isObj0 a.c0,
         glFieldOrObj F s.isObj1 a.c1,
         glFieldOrObj F s.isObj2 a.c2]

/-- Pure evaluation of the three binary cubic extension operations. -/
def evalExtBinOp : GoldilocksOp → ExtGL → ExtGL → ExtGL
  | .extAdd, a, b => ExtGL.add a b
  | .extSub, a, b => ExtGL.sub a b
  | _, a, b => ExtGL.mul a b

private theorem matchPattern_fieldOrObj_inv {world : World F} {h : Heap F}
    {isObj : Bool} {nm : String} {v : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h
      (qualifyPatF F (if isObj then Lower.pN (.bind nm) else .bind nm)) v = .ok (some bs)) :
    ∃ x : SourceValue F,
      bs = [(nm, x)] ∧
      v = (if isObj then .construct (qualified Lower.objName) "N" [x] else x) := by
  cases isObj with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    exact ⟨v, hm.symm, rfl⟩
  | true =>
    have hObjNoCol : hasDoubleColon Lower.objName.toList = false := rfl
    simp only [↓reduceIte, Lower.pN, Lower.objTy, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      Lower.qualifyTy, List.map, qualifyName, hObjNoCol, Bool.false_eq_true] at hm
    cases v with
    | construct ty ctor args =>
      simp only [World.matchPattern, matchPatternWith, constructorName_named_nil,
        matchListWith_attach, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · next hcond =>
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hcond
        obtain ⟨⟨rfl, rfl⟩, hlen⟩ := hcond
        rcases args with _ | ⟨x, _ | _⟩ <;> simp at hlen
        simp only [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure,
          List.append_nil, Except.ok.injEq, Option.some.injEq] at hm
        exact ⟨x, hm.symm, rfl⟩
    | field _ | tuple _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm

private theorem matchPattern_extGlStructPat_inv {world : World F} {h : Heap F}
    {s : ExtGlStructSpec} {v0 v1 v2 : String} {v : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (qualifyPatF F (extGlStructPat s v0 v1 v2)) v = .ok (some bs)) :
    ∃ x0 x1 x2 : SourceValue F,
      bs = [(v0, x0), (v1, x1), (v2, x2)] ∧
      v = .construct (qualifyName s.enumName) s.mkCtor
            [ if s.isObj0 then .construct (qualified Lower.objName) "N" [x0] else x0
            , if s.isObj1 then .construct (qualified Lower.objName) "N" [x1] else x1
            , if s.isObj2 then .construct (qualified Lower.objName) "N" [x2] else x2 ] := by
  have hpat : qualifyPatF F (extGlStructPat s v0 v1 v2) =
      .construct (.named (qualifyName s.enumName) []) s.mkCtor
        [ qualifyPatF F (if s.isObj0 then Lower.pN (.bind v0) else .bind v0)
        , qualifyPatF F (if s.isObj1 then Lower.pN (.bind v1) else .bind v1)
        , qualifyPatF F (if s.isObj2 then Lower.pN (.bind v2) else .bind v2) ] := by
    simp [extGlStructPat, qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map]
  rw [hpat] at hm
  cases v with
  | construct ty ctor args =>
    simp only [World.matchPattern, matchPatternWith, constructorName_named_nil,
      matchListWith_attach, List.length_cons, List.length_nil, Nat.reduceAdd,
      bind, Except.bind, pure, Except.pure] at hm
    cases hcond : (ty != qualifyName s.enumName || ctor != s.mkCtor || 3 != args.length) with
    | true => simp only [hcond, ↓reduceIte] at hm; cases hm
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, hlen⟩ := hcond
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
      simp only [matchListWith, bind, Except.bind] at hm
      cases h0 : world.matchPattern [] h
          (qualifyPatF F (if s.isObj0 then Lower.pN (.bind v0) else .bind v0)) a0 with
      | error _ =>
        simp only [World.matchPattern] at h0; rw [h0] at hm; cases hm
      | ok o0 =>
        simp only [World.matchPattern] at h0; rw [h0] at hm
        cases o0 with
        | none => cases hm
        | some bs0 =>
          simp only at hm
          cases h1 : world.matchPattern [] h
              (qualifyPatF F (if s.isObj1 then Lower.pN (.bind v1) else .bind v1)) a1 with
          | error _ =>
            simp only [World.matchPattern] at h1; rw [h1] at hm; cases hm
          | ok o1 =>
            simp only [World.matchPattern] at h1; rw [h1] at hm
            cases o1 with
            | none => cases hm
            | some bs1 =>
              simp only at hm
              cases h2 : world.matchPattern [] h
                  (qualifyPatF F (if s.isObj2 then Lower.pN (.bind v2) else .bind v2)) a2 with
              | error _ =>
                simp only [World.matchPattern] at h2; rw [h2] at hm; cases hm
              | ok o2 =>
                simp only [World.matchPattern] at h2; rw [h2] at hm
                cases o2 with
                | none => cases hm
                | some bs2 =>
                  simp only [pure, Except.pure, List.append_nil, Except.ok.injEq,
                    Option.some.injEq] at hm
                  obtain ⟨x0, rfl, rfl⟩ := matchPattern_fieldOrObj_inv h0
                  obtain ⟨x1, rfl, rfl⟩ := matchPattern_fieldOrObj_inv h1
                  obtain ⟨x2, rfl, rfl⟩ := matchPattern_fieldOrObj_inv h2
                  exact ⟨x0, x1, x2, hm.symm, rfl⟩
  | field _ | tuple _ | ptr _ _ =>
    simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm

private theorem evalExpr_idxOrNatE_inv {world : World F} {locals : Environment F Nat}
    {isObj : Bool} {i : Nat} {a : ExtGL} {x : GLF} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == "_cg_ext") = some ("_cg_ext", egVal F a))
    (hproj : projectValue (egVal F a) i = .ok (glVal F x))
    (ev : EvalExpr world [] locals
      (qualifyExprF F (if isObj then Lower.natE (.index (vE "_cg_ext") i)
                       else .index (vE "_cg_ext") i)) h r h') :
    r = glFieldOrObj F isObj x ∧ h' = h := by
  cases isObj with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ev
    obtain ⟨hp, rfl⟩ := evalExpr_idx_var_inv hlook ev
    rw [hproj, Except.ok.injEq] at hp
    exact ⟨by simp [glFieldOrObj, hp], rfl⟩
  | true =>
    simp only [↓reduceIte, Lower.natE, Lower.mk, vE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map, List.map, Option.map_some] at ev
    obtain ⟨vs, eva, rfl⟩ := evalExpr_construct_inv ev
    cases eva with | cons e0 t0 =>
    cases t0
    obtain ⟨vt, evt, hp⟩ := evalExpr_index_inv e0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
    rw [hproj, Except.ok.injEq] at hp
    subst hp
    have hObjNoCol : hasDoubleColon Lower.objName.toList = false := rfl
    exact ⟨by simp [glFieldOrObj, qualifyName, hObjNoCol], rfl⟩

/-- Backward soundness of `wrapExtGlStructResult`: wrapping an `egVal F res` expression satisfying
`P res` into a nominal `ExtGlStructSpec` enum yields exact `ExtGlStructVal F s res` and `P res`. -/
theorem evalExpr_wrapExtGlStructResult_inv {world : World F} {locals : Environment F Nat}
    {s : ExtGlStructSpec} {raw : Expr} {P : ExtGL → Prop} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (wrapExtGlStructResult s raw)) h r h')
    (hraw : ∀ r0 h1, EvalExpr world [] locals (qualifyExprF F raw) h r0 h1 →
      ∃ res : ExtGL, r0 = egVal F res ∧ P res ∧ h1 = h) :
    ∃ res : ExtGL, P res ∧ ExtGlStructVal F s res r ∧ h' = h := by
  simp only [wrapExtGlStructResult, letE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map] at ev
  obtain ⟨vraw, hm, evRaw, evBody⟩ := evalExpr_let_bind_inv ev
  obtain ⟨res, rfl, hP, rfl⟩ := hraw vraw hm evRaw
  obtain ⟨vs, eva, rfl⟩ := evalExpr_construct_inv evBody
  cases eva with | cons e0 t0 =>
  cases t0 with | cons e1 t1 =>
  cases t1 with | cons e2 t2 =>
  cases t2
  have hlook : (("_cg_ext", egVal F res) :: locals).find? (·.1 == "_cg_ext") =
      some ("_cg_ext", egVal F res) := by simp
  obtain ⟨hp0, hp1, hp2⟩ := proj_egVal (F := F) res
  have e0' : EvalExpr world [] (("_cg_ext", egVal F res) :: locals)
      (qualifyExprF F (if s.isObj0 then Lower.natE (.index (vE "_cg_ext") 0)
                       else .index (vE "_cg_ext") 0)) _ _ _ := e0
  have e1' : EvalExpr world [] (("_cg_ext", egVal F res) :: locals)
      (qualifyExprF F (if s.isObj1 then Lower.natE (.index (vE "_cg_ext") 1)
                       else .index (vE "_cg_ext") 1)) _ _ _ := e1
  have e2' : EvalExpr world [] (("_cg_ext", egVal F res) :: locals)
      (qualifyExprF F (if s.isObj2 then Lower.natE (.index (vE "_cg_ext") 2)
                       else .index (vE "_cg_ext") 2)) _ _ _ := e2
  obtain ⟨rfl, rfl⟩ := evalExpr_idxOrNatE_inv hlook hp0 e0'
  obtain ⟨rfl, rfl⟩ := evalExpr_idxOrNatE_inv hlook hp1 e1'
  obtain ⟨rfl, rfl⟩ := evalExpr_idxOrNatE_inv hlook hp2 e2'
  exact ⟨res, hP, rfl, rfl⟩

private theorem findExtGlStructSpec_is_named {enums : List Aiur.Generic.EnumDecl}
    {t : Lower.Ty} {s : ExtGlStructSpec} (hf : findExtGlStructSpec enums t = some s) :
    ∃ nm, t = .named nm [] := by
  cases t with
  | named nm args =>
    cases args with
    | nil => exact ⟨nm, rfl⟩
    | cons _ _ => simp [findExtGlStructSpec] at hf
  | _ => simp [findExtGlStructSpec] at hf

/-- **Certified backward soundness for binary nominal `ExtGl` ops (`goldilocks.ext_{add,sub,mul}`)**:
any evaluation of the lowered body produced by `compressionOpBody (.goldilocks gop)` on two nominal
`ExtGlStructSpec` parameters and a nominal `ExtGlStructSpec` result decodes its arguments to exact
`ExtGL` elements `a, b` and produces the exact `ExtGlStructVal` of `evalExtBinOp gop a b`, preserving
the heap unchanged. -/
theorem evalExpr_compressionOpBody_goldilocks_extStruct_bin_sound
    {world : World F} (hgl : GoldilocksContracts world)
    {gop : GoldilocksOp} (hgop : gop = .extAdd ∨ gop = .extSub ∨ gop = .extMul)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {ta tb resultTy : Lower.Ty}
    {sa sb sRes : ExtGlStructSpec}
    (hnd : a ≠ b)
    (hsa : findExtGlStructSpec enums ta = some sa)
    (hsb : findExtGlStructSpec enums tb = some sb)
    (hsr : findExtGlStructSpec enums resultTy = some sRes)
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks gop) [(a, ta), (b, tb)] resultTy enums = some body)
    {va vb : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [(a, va), (b, vb)] (qualifyExprF F body) h r h') :
    ∃ (ga gb : ExtGL),
      ExtGlStructVal F sa ga va ∧
      ExtGlStructVal F sb gb vb ∧
      ExtGlStructVal F sRes (evalExtBinOp gop ga gb) r ∧
      h' = h := by
  obtain ⟨nmA, rfl⟩ := findExtGlStructSpec_is_named hsa
  obtain ⟨nmR, rfl⟩ := findExtGlStructSpec_is_named hsr
  have hnotU64 : (gop == .toU64Bytes) = false := by rcases hgop with rfl | rfl | rfl <;> rfl
  have hisExt : gop.isExt = true := by rcases hgop with rfl | rfl | rfl <;> rfl
  have har : gop.arity = 2 := by rcases hgop with rfl | rfl | rfl <;> rfl
  simp only [compressionOpBody, hnotU64, hisExt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, har] at hbody
  split at hbody
  · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1
  · split at hbody
    · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1
    · rw [hsa, hsb] at hbody
      dsimp only at hbody
      split at hbody
      · next hc => simp only [beq_iff_eq] at hc; cases hc
      · split at hbody
        · next hc => simp only [beq_iff_eq] at hc; cases hc
        · rw [hsr] at hbody
          simp only [Option.map_some, Option.some.injEq] at hbody
          subst hbody
          simp only [vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
            Aiur.Generic.Pattern.map, List.map] at ev
          cases ev with
          | letValue evPair hm evInner =>
            cases evPair with
            | tuple hargs =>
              cases hargs with | cons eva t0 =>
              cases t0 with | cons evb t1 =>
              cases t1
              obtain ⟨hva, hh1⟩ := evalExpr_var_eq (v := va) (by simp) eva
              obtain ⟨hvb, hh2⟩ := evalExpr_var_eq (v := vb) (by simp [beq_false_of_ne hnd]) evb
              rw [hh1] at hh2
              rw [hva, hvb, hh2] at hm
              rw [hh2] at evInner
              simp only [World.matchPattern, matchPatternWith, matchListWith_attach,
                bind, Except.bind, pure, Except.pure] at hm
              split at hm
              · cases hm
              · simp only [matchListWith, bind, Except.bind] at hm
                cases hmA : world.matchPattern [] h
                    (qualifyPatF F (extGlStructPat sa "_cg_a0" "_cg_a1" "_cg_a2")) va with
                | error _ =>
                  simp only [World.matchPattern, qualifyPatF] at hmA; rw [hmA] at hm; cases hm
                | ok oA =>
                  simp only [World.matchPattern, qualifyPatF] at hmA; rw [hmA] at hm
                  cases oA with
                  | none => cases hm
                  | some bsA =>
                    simp only at hm
                    cases hmB : world.matchPattern [] h
                        (qualifyPatF F (extGlStructPat sb "_cg_b0" "_cg_b1" "_cg_b2")) vb with
                    | error _ =>
                      simp only [World.matchPattern, qualifyPatF] at hmB; rw [hmB] at hm; cases hm
                    | ok oB =>
                      simp only [World.matchPattern, qualifyPatF] at hmB; rw [hmB] at hm
                      cases oB with
                      | none => cases hm
                      | some bsB =>
                        simp only [pure, Except.pure, List.append_nil, Except.ok.injEq,
                          Option.some.injEq] at hm
                        obtain ⟨xa0, xa1, xa2, rfl, rfl⟩ := matchPattern_extGlStructPat_inv hmA
                        obtain ⟨xb0, xb1, xb2, rfl, rfl⟩ := matchPattern_extGlStructPat_inv hmB
                        subst hm
                        set loc' : Environment F Nat :=
                          [("_cg_a0", xa0), ("_cg_a1", xa1), ("_cg_a2", xa2),
                           ("_cg_b0", xb0), ("_cg_b1", xb1), ("_cg_b2", xb2),
                           (a, _), (b, _)]
                        let P : ExtGL → Prop := fun res =>
                          ∃ ga gb : ExtGL,
                            xa0 = glVal F ga.c0 ∧ xa1 = glVal F ga.c1 ∧ xa2 = glVal F ga.c2 ∧
                            xb0 = glVal F gb.c0 ∧ xb1 = glVal F gb.c1 ∧ xb2 = glVal F gb.c2 ∧
                            res = evalExtBinOp gop ga gb
                        obtain ⟨res, hP, hResVal, rfl⟩ :=
                          evalExpr_wrapExtGlStructResult_inv (locals := loc') (P := P) evInner
                            fun r0 h1 evc => by
                              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                                List.map, CompressionIntrinsicsProof.qualifyName_goldilocksOp] at evc
                              obtain ⟨vA, vB, hmid, hm1, evA, evB, hcal⟩ := evalExpr_call2_inv evc
                              have hEg : ∃ ga gb : ExtGL, vA = egVal F ga ∧ vB = egVal F gb ∧
                                  r0 = egVal F (evalExtBinOp gop ga gb) ∧ h1 = hm1 := by
                                rcases hgop with rfl | rfl | rfl
                                · obtain ⟨ga, gb, rfl, rfl, rfl, rfl⟩ := hgl.eg_add hcal
                                  exact ⟨ga, gb, rfl, rfl, rfl, rfl⟩
                                · obtain ⟨ga, gb, rfl, rfl, rfl, rfl⟩ := hgl.eg_sub hcal
                                  exact ⟨ga, gb, rfl, rfl, rfl, rfl⟩
                                · obtain ⟨ga, gb, rfl, rfl, rfl, rfl⟩ := hgl.eg_mul hcal
                                  exact ⟨ga, gb, rfl, rfl, rfl, rfl⟩
                              obtain ⟨ga, gb, rfl, rfl, rfl, rfl⟩ := hEg
                              obtain ⟨ha0, ha1, ha2, rfl⟩ := evalExpr_vars3_array_inv
                                (n0 := "_cg_a0") (n1 := "_cg_a1") (n2 := "_cg_a2")
                                (v0 := xa0) (v1 := xa1) (v2 := xa2)
                                (by simp [loc']) (by simp [loc']) (by simp [loc']) evA
                              obtain ⟨hb0, hb1, hb2, rfl⟩ := evalExpr_vars3_array_inv
                                (n0 := "_cg_b0") (n1 := "_cg_b1") (n2 := "_cg_b2")
                                (v0 := xb0) (v1 := xb1) (v2 := xb2)
                                (by simp [loc']) (by simp [loc']) (by simp [loc']) evB
                              exact ⟨evalExtBinOp gop ga gb, rfl,
                                ⟨ga, gb, ha0, ha1, ha2, hb0, hb1, hb2, rfl⟩, rfl⟩
                        obtain ⟨ga, gb, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hP
                        exact ⟨ga, gb, rfl, rfl, hResVal, rfl⟩

/-- **Certified backward soundness for unary nominal `ExtGl` inversion (`goldilocks.ext_inv`)**:
any evaluation of `compressionOpBody (.goldilocks .extInv)` on a nominal `ExtGlStructSpec`
parameter and result decodes its input to an exact `ExtGL` element `ga` and returns the exact
`ExtGlStructVal` of `ExtGL.inv ga`, preserving the heap unchanged. -/
theorem evalExpr_compressionOpBody_goldilocks_extStruct_inv_sound
    {world : World F} (hgl : GoldilocksContracts world)
    {enums : List Aiur.Generic.EnumDecl}
    {a : String} {ta resultTy : Lower.Ty}
    {sa sRes : ExtGlStructSpec}
    (hsa : findExtGlStructSpec enums ta = some sa)
    (hsr : findExtGlStructSpec enums resultTy = some sRes)
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks .extInv) [(a, ta)] resultTy enums = some body)
    {va : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [(a, va)] (qualifyExprF F body) h r h') :
    ∃ ga : ExtGL,
      ExtGlStructVal F sa ga va ∧
      ExtGlStructVal F sRes (ExtGL.inv ga) r ∧
      h' = h := by
  obtain ⟨nmA, rfl⟩ := findExtGlStructSpec_is_named hsa
  obtain ⟨nmR, rfl⟩ := findExtGlStructSpec_is_named hsr
  have hnotU64 : (GoldilocksOp.extInv == .toU64Bytes) = false := rfl
  simp only [compressionOpBody, hnotU64, GoldilocksOp.isExt, GoldilocksOp.arity,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  split at hbody
  · next hc => simp only [beq_iff_eq] at hc; cases hc
  · split at hbody
    · next hc => simp only [beq_iff_eq] at hc; cases hc
    · rw [hsa] at hbody
      dsimp only at hbody
      split at hbody
      · next hc => simp only [beq_iff_eq] at hc; cases hc
      · split at hbody
        · next hc => simp only [beq_iff_eq] at hc; cases hc
        · rw [hsr] at hbody
          simp only [Option.map_some, Option.some.injEq] at hbody
          subst hbody
          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          cases ev with
          | letValue eva hm evInner =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := va) (by simp) eva
            obtain ⟨xa0, xa1, xa2, rfl, rfl⟩ := matchPattern_extGlStructPat_inv hm
            set loc' : Environment F Nat :=
              [("_cg_a0", xa0), ("_cg_a1", xa1), ("_cg_a2", xa2), (a, _)]
            let P : ExtGL → Prop := fun res =>
              ∃ ga : ExtGL,
                xa0 = glVal F ga.c0 ∧ xa1 = glVal F ga.c1 ∧ xa2 = glVal F ga.c2 ∧
                res = ExtGL.inv ga
            obtain ⟨res, hP, hResVal, rfl⟩ :=
              evalExpr_wrapExtGlStructResult_inv (locals := loc') (P := P) evInner
                fun r0 h1 evc => by
                  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
                    CompressionIntrinsicsProof.qualifyName_goldilocksOp] at evc
                  obtain ⟨vA, hm1, evA, hcal⟩ := evalExpr_call1_inv evc
                  obtain ⟨ga, rfl, rfl, rfl⟩ := hgl.eg_inverse hcal
                  obtain ⟨ha0, ha1, ha2, rfl⟩ := evalExpr_vars3_array_inv
                    (n0 := "_cg_a0") (n1 := "_cg_a1") (n2 := "_cg_a2")
                    (v0 := xa0) (v1 := xa1) (v2 := xa2)
                    (by simp [loc']) (by simp [loc']) (by simp [loc']) evA
                  exact ⟨ExtGL.inv ga, rfl, ⟨ga, ha0, ha1, ha2, rfl⟩, rfl⟩
            obtain ⟨ga, rfl, rfl, rfl, rfl⟩ := hP
            exact ⟨ga, rfl, hResVal, rfl⟩

end ExtGlStructSoundness

/-! ## Section 2: Certified 6-Argument `blake3.compress` (`Digest32`/`Block16` → `Blake3::compress`) -/

section Blake3CompressStructSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Assemble a 64-bit chunk counter from its little-endian 32-bit halves `(ctrLo, ctrHi)`. -/
def u64OfLoHi (ctrLo ctrHi : UInt32) : UInt64 :=
  UInt64.ofNat (ctrLo.toNat + ctrHi.toNat * 2 ^ 32)

private theorem u64OfLoHi_toNat (lo hi : UInt32) :
    (u64OfLoHi lo hi).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  have hlt : lo.toNat + hi.toNat * 2 ^ 32 < 2 ^ 64 := by omega
  unfold u64OfLoHi
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

theorem u64OfLoHi_toUInt32 (lo hi : UInt32) : (u64OfLoHi lo hi).toUInt32 = lo := by
  apply UInt32.ext
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  rw [UInt64.toNat_toUInt32, u64OfLoHi_toNat]
  omega

theorem u64OfLoHi_shiftRight32 (lo hi : UInt32) : ((u64OfLoHi lo hi) >>> 32).toUInt32 = hi := by
  apply UInt32.ext
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have hsh : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hsh, Nat.shiftRight_eq_div_pow, u64OfLoHi_toNat]
  omega

/-- Exact source-value encoding of a nominal 8-word `Digest32` struct enum. -/
def Digest32StructVal (F : Type) [Field F] (s : U32StructSpec) (cv : Blake3.Pure.CV)
    (v : SourceValue F) : Prop :=
  v = .construct (qualifyName s.enumName) s.mkCtor (List.ofFn fun k : Fin 8 => wv cv[k])

/-- Exact source-value encoding of a nominal 16-word `Block16` struct enum. -/
def Block16StructVal (F : Type) [Field F] (s : U32StructSpec) (m : Blake3.Pure.Block)
    (v : SourceValue F) : Prop :=
  v = .construct (qualifyName s.enumName) s.mkCtor (List.ofFn fun k : Fin 16 => wv m[k])

omit [Field F] in
private theorem matchListWith_binds {world : World F} {h : Heap F} :
    ∀ (ns : List String) (vs : List (SourceValue F)),
      ns.length = vs.length →
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        (ns.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F)) vs =
        .ok (some (ns.zip vs))
  | [], [], _ => rfl
  | _ :: _, [], hlen => by simp at hlen
  | [], _ :: _, hlen => by simp at hlen
  | n :: ns, v :: vs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure,
      matchListWith_binds ns vs hlen]

private theorem matchPattern_u32StructPat {world : World F} {h : Heap F}
    {s : U32StructSpec} {pfx : String} {n : Nat} {vs : List (SourceValue F)}
    (hlen : vs.length = n) :
    world.matchPattern [] h (qualifyPatF F (u32StructPat s pfx n))
      (.construct (qualifyName s.enumName) s.mkCtor vs) =
      .ok (some (((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).zip vs)) := by
  have hpat : qualifyPatF F (u32StructPat s pfx n) =
      .construct (.named (qualifyName s.enumName) []) s.mkCtor
        (((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).map
          (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F)) := by
    simp [u32StructPat, qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
      List.map_map, Function.comp_def]
  rw [hpat]
  simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, matchListWith_attach,
    List.length_map, List.length_range, hlen, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  exact matchListWith_binds _ vs (by simp [hlen])

/-- Backward soundness of `wrapDigest32Result` with arbitrary heap postcondition `H`:
wrapping a `vecV cv` expression into a nominal `Digest32` struct yields exact
`Digest32StructVal F s cv` and preserves `H h'`. -/
theorem evalExpr_wrapDigest32Result_inv {world : World F} {locals : Environment F Nat}
    {s : U32StructSpec} {raw : Expr} {cv : Blake3.Pure.CV} {H : Heap F → Prop}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (wrapDigest32Result s raw)) h r h')
    (hraw : ∀ r0 h1, EvalExpr world [] locals (qualifyExprF F raw) h r0 h1 →
      r0 = vecV cv ∧ H h1) :
    Digest32StructVal F s cv r ∧ H h' := by
  simp only [wrapDigest32Result, letE, vE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map_map] at ev
  obtain ⟨vraw, h1, evRaw, evBody⟩ := evalExpr_let_bind_inv ev
  obtain ⟨rfl, hH⟩ := hraw vraw h1 evRaw
  obtain ⟨vs, eva, rfl⟩ := evalExpr_construct_inv evBody
  have hlook : (("_b3_out", vecV (F := F) cv) :: locals).find? (·.1 == "_b3_out") =
      some ("_b3_out", vecV (F := F) cv) := by simp
  simp only [Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map] at eva
  obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8)
    (f := fun i => Aiur.Generic.Expr.index (.var "_b3_out") i)
    (g := fun i => if hi : i < 8 then wv cv[i] else .tuple [])
    (fun i hi ha v hb ei => by
      have hilt : i < 8 := List.mem_range.mp hi
      simp only [hilt, ↓reduceDIte]
      obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv ei
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
      rw [proj_vecV (F := F) cv i hilt, Except.ok.injEq] at hpr
      exact ⟨hpr.symm, rfl⟩) eva
  refine ⟨?_, hH⟩
  simp only [Digest32StructVal]
  congr 1

private theorem string_ne_of_get_prefix {a b : String} (h : a.toList.take 5 ≠ b.toList.take 5) :
    (a == b) = false :=
  beq_false_of_ne fun heq => h (heq ▸ rfl)

private theorem prefixed_natDigits_nodup (pfx : String) (n : Nat) :
    ((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).Nodup := by
  refine List.Nodup.map (fun a b hab => ?_) List.nodup_range
  have h1 : pfx.toList ++ Lower.natDigits a = pfx.toList ++ Lower.natDigits b := by
    have := congrArg String.toList hab
    simpa [String.toList_append] using this
  exact Lower.localName_inj (congrArg (fun d => String.ofList ('l' :: d)) (List.append_cancel_left h1))

private theorem b3cNames_nodup :
    ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)).Nodup :=
  prefixed_natDigits_nodup "_b3_c" 8

private theorem b3mNames_nodup :
    ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)).Nodup :=
  prefixed_natDigits_nodup "_b3_m" 16

private theorem b3c_ne_lob :
    ∀ k ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      ("_b3_lob" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3c_ne_hib :
    ∀ k ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      ("_b3_hib" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3m_ne_lob :
    ∀ k ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
      ("_b3_lob" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3m_ne_hib :
    ∀ k ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
      ("_b3_hib" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3m_ne_b3c :
    ∀ k ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
    ∀ c ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      (c == k) = false := by
  intro k hk c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3scalars_ne_b3c :
    ∀ k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"],
    ∀ c ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      (c == k) = false := by
  intro k hk c hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_cons.mp hk with rfl | hk
  · exact string_ne_of_get_prefix (by simp [String.toList_append])
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact string_ne_of_get_prefix (by simp [String.toList_append])
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact string_ne_of_get_prefix (by simp [String.toList_append])
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact string_ne_of_get_prefix (by simp [String.toList_append])
        · cases hk

private theorem b3scalars_ne_b3m :
    ∀ k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"],
    ∀ m ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
      (m == k) = false := by
  intro k hk m hm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_cons.mp hk with rfl | hk
  · exact string_ne_of_get_prefix (by simp [String.toList_append])
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact string_ne_of_get_prefix (by simp [String.toList_append])
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact string_ne_of_get_prefix (by simp [String.toList_append])
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact string_ne_of_get_prefix (by simp [String.toList_append])
        · cases hk

private theorem u64b_u64OfLoHi_lo (lo hi : UInt32) (i : Nat) (hi4 : i < 4) :
    Blake3Spec.u64b (u64OfLoHi lo hi) i = (Blake3.Pure.wordBytes lo)[i] := by
  have hloEq := congrArg UInt32.toNat (Blake3Spec.wv_bytes lo)
  rw [Aiur.Library.Blake3.wordOfBytes_toNat] at hloEq
  simp only [U32.pack] at hloEq
  have hb0 := (Blake3.Pure.wordBytes lo)[0].toNat_lt
  have hb1 := (Blake3.Pure.wordBytes lo)[1].toNat_lt
  have hb2 := (Blake3.Pure.wordBytes lo)[2].toNat_lt
  have hb3 := (Blake3.Pure.wordBytes lo)[3].toNat_lt
  apply UInt8.ext
  unfold Blake3Spec.u64b
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', u64OfLoHi_toNat, ← hloEq]
  match i, hi4 with
  | 0, _ => change (_ / 1) % 256 = _; omega
  | 1, _ => change (_ / 256) % 256 = _; omega
  | 2, _ => change (_ / 65536) % 256 = _; omega
  | 3, _ => change (_ / 16777216) % 256 = _; omega

private theorem u64b_u64OfLoHi_hi (lo hi : UInt32) (i : Nat) (hi4 : i < 4) :
    Blake3Spec.u64b (u64OfLoHi lo hi) (4 + i) = (Blake3.Pure.wordBytes hi)[i] := by
  have hhiEq := congrArg UInt32.toNat (Blake3Spec.wv_bytes hi)
  rw [Aiur.Library.Blake3.wordOfBytes_toNat] at hhiEq
  simp only [U32.pack] at hhiEq
  have hloLt := lo.toNat_lt
  have hb0 := (Blake3.Pure.wordBytes hi)[0].toNat_lt
  have hb1 := (Blake3.Pure.wordBytes hi)[1].toNat_lt
  have hb2 := (Blake3.Pure.wordBytes hi)[2].toNat_lt
  have hb3 := (Blake3.Pure.wordBytes hi)[3].toNat_lt
  apply UInt8.ext
  unfold Blake3Spec.u64b
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', u64OfLoHi_toNat, ← hhiEq]
  match i, hi4 with
  | 0, _ => change (_ / 4294967296) % 256 = _; omega
  | 1, _ => change (_ / 1099511627776) % 256 = _; omega
  | 2, _ => change (_ / 281474976710656) % 256 = _; omega
  | 3, _ => change (_ / 72057594037927936) % 256 = _; omega

omit [DecidableEq F] in
private theorem u64v_of_lo_hi (lo hi : UInt32) :
    Value.tuple
      ([0, 1, 2, 3].map (fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes lo)[i] else .tuple []) ++
       [0, 1, 2, 3].map (fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes hi)[i] else .tuple [])) =
    Blake3Spec.u64v (F := F) (u64OfLoHi lo hi) := by
  simp only [Blake3Spec.u64v, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte]
  rw [u64b_u64OfLoHi_lo lo hi 0 (by decide), u64b_u64OfLoHi_lo lo hi 1 (by decide),
      u64b_u64OfLoHi_lo lo hi 2 (by decide), u64b_u64OfLoHi_lo lo hi 3 (by decide),
      u64b_u64OfLoHi_hi lo hi 0 (by decide), u64b_u64OfLoHi_hi lo hi 1 (by decide),
      u64b_u64OfLoHi_hi lo hi 2 (by decide), u64b_u64OfLoHi_hi lo hi 3 (by decide)]

/-- `Blake3::compress` on arbitrary `UInt32` `len`/`fl` fields automatically enforces `< 256`
through its internal `UInt8::from_field` calls and therefore computes `Blake3.Pure.compress`
without requiring external `< 256` preconditions. -/
private theorem eval_compress_u32_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64} {len fl : UInt32}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress"
      [vecV cv, vecV m, Blake3Spec.u64v c, .field (len.toNat : F), .field (fl.toNat : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len fl) ∧ h' = h := by
  obtain ⟨_, body⟩ := Blake3Spec.evalFn_noControl_inv lib.blake3_compress rfl ev
  obtain ⟨viv, _, eviv, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := Blake3Spec.eval_iv lib (evalExpr_call0_inv eviv)
  obtain ⟨viv0, _, eviv0, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv eviv0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 0 (by decide)).symm.trans pr0)
  obtain ⟨viv1, _, eviv1, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv eviv1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 1 (by decide)).symm.trans pr1)
  obtain ⟨viv2, _, eviv2, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv eviv2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 2 (by decide)).symm.trans pr2)
  obtain ⟨viv3, _, eviv3, k5⟩ := evalExpr_let_bind_inv k4
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv eviv3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 3 (by decide)).symm.trans pr3)
  obtain ⟨vcl, _, evcl, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨vsl, _, evsl, calCL⟩ := evalExpr_call1_inv evcl
  obtain ⟨vc1, evc1, hsl1⟩ := Blake3Spec.evalExpr_slice_inv evsl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain rfl := Except.ok.inj ((show sliceValue (Blake3Spec.u64v c : SourceValue F) 0 (some 4) =
    .ok (Blake3Spec.w4 (Blake3Spec.u64b c 0) (Blake3Spec.u64b c 1) (Blake3Spec.u64b c 2) (Blake3Spec.u64b c 3)) from rfl).symm.trans hsl1)
  obtain ⟨rfl, rfl⟩ := Blake3Spec.eval_u32_from_bytes lib calCL
  obtain ⟨vch, _, evch, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vsh, _, evsh, calCH⟩ := evalExpr_call1_inv evch
  obtain ⟨vc2, evc2, hsl2⟩ := Blake3Spec.evalExpr_slice_inv evsh
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc2
  obtain rfl := Except.ok.inj ((show sliceValue (Blake3Spec.u64v c : SourceValue F) 4 (some 8) =
    .ok (Blake3Spec.w4 (Blake3Spec.u64b c 4) (Blake3Spec.u64b c 5) (Blake3Spec.u64b c 6) (Blake3Spec.u64b c 7)) from rfl).symm.trans hsl2)
  obtain ⟨rfl, rfl⟩ := Blake3Spec.eval_u32_from_bytes lib calCH
  obtain ⟨vlen, _, evlen, k8⟩ := evalExpr_let_bind_inv k7
  obtain ⟨vla, _, evla, calLen⟩ := evalExpr_call1_inv evlen
  obtain ⟨l0, l1, l2, l3, _, _, _, el0, el1, el2, el3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evla
  obtain ⟨vlf, _, evlf, calLFF⟩ := evalExpr_call1_inv el0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlf
  obtain ⟨bl, hblEq, rfl, rfl⟩ := Blake3Spec.eval_u8_from_field lib calLFF
  have hlenEq : len.toNat = bl.toNat :=
    Blake3Spec.u32Compat_natCast_inj hc
      (lt_trans len.toNat_lt (by decide))
      (lt_trans bl.toNat_lt (by decide))
      (Value.field.inj hblEq)
  have hlenLt : len.toNat < 256 := hlenEq ▸ bl.toNat_lt
  obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el1
  obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el2
  obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el3
  obtain ⟨rfl, rfl⟩ := Blake3Spec.eval_u32_from_bytes lib calLen
  obtain ⟨vfl, _, evfl, _⟩ := evalExpr_let_bind_inv k8
  obtain ⟨vfa, _, evfa, _⟩ := evalExpr_call1_inv evfl
  obtain ⟨f0, f1, f2, f3, _, _, _, ef0, _, _, _, rfl⟩ := TypedGadgets.evalExpr_array4_inv evfa
  obtain ⟨vff, _, evff, calFFF⟩ := evalExpr_call1_inv ef0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evff
  obtain ⟨bfl, hbflEq, _, _⟩ := Blake3Spec.eval_u8_from_field lib calFFF
  have hflEq : fl.toNat = bfl.toNat :=
    Blake3Spec.u32Compat_natCast_inj hc
      (lt_trans fl.toNat_lt (by decide))
      (lt_trans bfl.toNat_lt (by decide))
      (Value.field.inj hbflEq)
  have hflLt : fl.toNat < 256 := hflEq ▸ bfl.toNat_lt
  obtain ⟨rfl, rfl⟩ := Blake3Spec.eval_compress hc lib hlenLt hflLt ev
  rw [show len.toNat.toUInt32 = len from UInt32.ofNat_toNat,
      show fl.toNat.toUInt32 = fl from UInt32.ofNat_toNat]
  exact ⟨rfl, rfl⟩

/-- **Certified backward soundness for 6-argument `blake3.compress`**:
evaluating `blake3CompressStructBody` on any nominal `Digest32` chaining value `cvV`, nominal
`Block16` message block `mV`, and arbitrary `UInt32` `(lo, hi, len, fl)` under
`Blake3LibraryWorld` (connecting directly to 5-argument `Blake3::compress`) produces the exact
nominal `Digest32StructVal` of `Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl` with
unchanged heap. -/
theorem evalExpr_blake3CompressStructBody_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    {sCv sM sOut : U32StructSpec}
    {cv m ctrLo ctrHi blockLen flags : String}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue F}
    (hCv : Digest32StructVal F sCv cvV vCv)
    (hM : Block16StructVal F sM mV vM)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [(cv, vCv), (m, vM), (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
      (qualifyExprF F (blake3CompressStructBody sCv sM sOut cv m ctrLo ctrHi blockLen flags))
      h r h') :
    Digest32StructVal F sOut (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h := by
  subst hCv; subst hM
  set cvList : List (SourceValue F) := List.ofFn fun k : Fin 8 => wv cvV[k]
  set mList : List (SourceValue F) := List.ofFn fun k : Fin 16 => wv mV[k]
  set loc0 : Environment F Nat :=
    [(cv, .construct (qualifyName sCv.enumName) sCv.mkCtor cvList),
     (m, .construct (qualifyName sM.enumName) sM.mkCtor mList),
     (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
  have hloc0 : ∀ {i : Nat} (hidx : i < 6),
      loc0.find? (·.1 == [cv, m, ctrLo, ctrHi, blockLen, flags][i]) =
        some ([cv, m, ctrLo, ctrHi, blockLen, flags][i],
          [ .construct (qualifyName sCv.enumName) sCv.mkCtor cvList
          , .construct (qualifyName sM.enumName) sM.mkCtor mList
          , wv lo, wv hi, wv len, wv fl ][i]) :=
    fun hidx => find?_zip_nodup (vs :=
          [ .construct (qualifyName sCv.enumName) sCv.mkCtor cvList
          , .construct (qualifyName sM.enumName) sM.mkCtor mList
          , wv lo, wv hi, wv len, wv fl ]) hnd rfl hidx
  unfold blake3CompressStructBody at ev
  simp only [vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | letValue evTup hm evLob =>
    cases evTup with
    | tuple hargs =>
      cases hargs with | cons eCv t0 =>
      cases t0 with | cons eM t1 =>
      cases t1 with | cons eLo t2 =>
      cases t2 with | cons eHi t3 =>
      cases t3 with | cons eLen t4 =>
      cases t4 with | cons eFl t5 =>
      cases t5
      obtain ⟨hv0, hh0⟩ := evalExpr_var_eq (hloc0 (i := 0) (by decide)) eCv
      obtain ⟨hv1, hh1⟩ := evalExpr_var_eq (hloc0 (i := 1) (by decide)) eM
      obtain ⟨hv2, hh2⟩ := evalExpr_var_eq (hloc0 (i := 2) (by decide)) eLo
      obtain ⟨hv3, hh3⟩ := evalExpr_var_eq (hloc0 (i := 3) (by decide)) eHi
      obtain ⟨hv4, hh4⟩ := evalExpr_var_eq (hloc0 (i := 4) (by decide)) eLen
      obtain ⟨hv5, hh5⟩ := evalExpr_var_eq (hloc0 (i := 5) (by decide)) eFl
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hv0 hv1 hv2 hv3 hv4 hv5
      rw [hh0] at hh1; rw [hh1] at hh2; rw [hh2] at hh3; rw [hh3] at hh4; rw [hh4] at hh5
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hh5] at hm
      rw [hh5] at evLob
      have hmCv := matchPattern_u32StructPat (world := world) (h := h) (s := sCv) (pfx := "_b3_c")
        (n := 8) (vs := cvList) (by simp [cvList])
      have hmM := matchPattern_u32StructPat (world := world) (h := h) (s := sM) (pfx := "_b3_m")
        (n := 16) (vs := mList) (by simp [mList])
      simp only [World.matchPattern, matchPatternWith, matchListWith_attach,
        bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · simp only [matchListWith, bind, Except.bind] at hm
        simp only [World.matchPattern, qualifyPatF] at hmCv hmM
        rw [hmCv, hmM] at hm
        simp only [matchPatternWith, pure, Except.pure, List.append_nil,
          Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        set cvBinds := ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)).zip cvList
        set mBinds := ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)).zip mList
        set scBinds : Environment F Nat :=
          [("_b3_lo", wv lo), ("_b3_hi", wv hi), ("_b3_len", wv len), ("_b3_fl", wv fl)]
        set locBase : Environment F Nat := (cvBinds ++ (mBinds ++ scBinds)) ++ loc0
        have hLookScBase : ∀ (k : String) (v : SourceValue F),
            k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"] →
            scBinds.find? (·.1 == k) = some (k, v) →
            locBase.find? (·.1 == k) = some (k, v) := by
          intro k v hk hsc
          simp only [locBase, List.append_assoc]
          rw [find?_append_right (fun p hp => b3scalars_ne_b3c _ hk p.1 (List.of_mem_zip hp).1)]
          rw [find?_append_right (fun p hp => b3scalars_ne_b3m _ hk p.1 (List.of_mem_zip hp).1)]
          exact find?_append_left hsc
        simp only [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at evLob
        obtain ⟨vLob, h1, evLobCall, evHib⟩ := evalExpr_let_bind_inv evLob
        have hU32TB : qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" := rfl
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hU32TB] at evLobCall
        obtain ⟨vLoArg, h1a, evLoArg, calLob⟩ := evalExpr_call1_inv evLobCall
        obtain ⟨rfl, hh1a⟩ := evalExpr_var_eq
          (hLookScBase "_b3_lo" (wv lo) (by simp) (by simp [scBinds])) evLoArg
        rw [hh1a] at calLob
        obtain ⟨rfl, hh1⟩ := Blake3Spec.eval_u32_to_bytes lib calLob
        rw [hh1] at evHib
        obtain ⟨vHib, h2, evHibCall, evWrap⟩ := evalExpr_let_bind_inv evHib
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hU32TB] at evHibCall
        obtain ⟨vHiArg, h2a, evHiArg, calHib⟩ := evalExpr_call1_inv evHibCall
        obtain ⟨rfl, hh2a⟩ := evalExpr_var_eq (by
          simp only [List.find?_cons]
          exact hLookScBase "_b3_hi" (wv hi) (by simp) (by simp [scBinds])) evHiArg
        rw [hh2a] at calHib
        obtain ⟨rfl, hh2⟩ := Blake3Spec.eval_u32_to_bytes lib calHib
        rw [hh2] at evWrap
        refine evalExpr_wrapDigest32Result_inv (H := (· = h))
          (cv := Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) evWrap ?_
        intro r0 h3 evComp
        set loc1 : Environment F Nat := ("_b3_hib", wv hi) :: ("_b3_lob", wv lo) :: locBase
        have hLookCv : ∀ (i : Nat) (hi8 : i < 8),
            loc1.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), wv cvV[i]) := by
          intro i hi8
          have hmem : "_b3_c" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi8, rfl⟩
          have h1 : cvBinds.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), wv cvV[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j))
              (vs := cvList) b3cNames_nodup (by simp [cvList]) (i := i) (by simp [hi8])
            have hget : cvList[i]'(by simp [cvList, hi8]) = wv cvV[i] := by
              simp only [cvList, List.getElem_ofFn]; rfl
            simpa only [cvBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, locBase, List.find?_cons, b3c_ne_hib _ hmem, b3c_ne_lob _ hmem,
            List.append_assoc]
          exact find?_append_left h1
        have hLookM : ∀ (i : Nat) (hi16 : i < 16),
            loc1.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), wv mV[i]) := by
          intro i hi16
          have hmem : "_b3_m" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi16, rfl⟩
          have h1 : mBinds.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), wv mV[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j))
              (vs := mList) b3mNames_nodup (by simp [mList]) (i := i) (by simp [hi16])
            have hget : mList[i]'(by simp [mList, hi16]) = wv mV[i] := by
              simp only [mList, List.getElem_ofFn]; rfl
            simpa only [mBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, locBase, List.find?_cons, b3m_ne_hib _ hmem, b3m_ne_lob _ hmem,
            List.append_assoc]
          rw [find?_append_right (fun p hp => b3m_ne_b3c _ hmem p.1 (List.of_mem_zip hp).1)]
          exact find?_append_left h1
        have hB3Comp : qualifyName "Blake3::compress" = "Blake3::compress" := rfl
        have hB3PW : qualifyName "Blake3::pack_word" = "Blake3::pack_word" := rfl
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          hB3Comp, hB3PW] at evComp
        obtain ⟨vCvOut, vMOut, vCtrOut, vLenOut, vFlOut, hc1, hc2, hc3, hc4, hcm,
          evCvArr, evMArr, evCtrArr, evLenCall, evFlCall, hcal⟩ :=
          Blake3Spec.evalExpr_call5_inv evComp
        cases evCvArr with
        | array hCvOut =>
          simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map] at hCvOut
          obtain ⟨hvCvOut, hhc1⟩ := evalArgs_map_inv (List.range 8)
            (f := fun i => Aiur.Generic.Expr.var ("_b3_c" ++ String.ofList (Lower.natDigits i)))
            (g := fun i => if hi8 : i < 8 then wv cvV[i] else .tuple [])
            (fun i hi8 _ _ _ evi => by
              have hilt : i < 8 := List.mem_range.mp hi8
              simp only [hilt, ↓reduceDIte]
              exact evalExpr_var_eq (hLookCv i hilt) evi) hCvOut
          rw [hhc1] at evMArr
          cases evMArr with
          | array hMOut =>
            simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map] at hMOut
            obtain ⟨hvMOut, hhc2⟩ := evalArgs_map_inv (List.range 16)
              (f := fun i => Aiur.Generic.Expr.var ("_b3_m" ++ String.ofList (Lower.natDigits i)))
              (g := fun i => if hi16 : i < 16 then wv mV[i] else .tuple [])
              (fun i hi16 _ _ _ evi => by
                have hilt : i < 16 := List.mem_range.mp hi16
                simp only [hilt, ↓reduceDIte]
                exact evalExpr_var_eq (hLookM i hilt) evi) hMOut
            rw [hhc2] at evCtrArr
            cases evCtrArr with
            | array hCtrOut =>
              simp only [List.map_append] at hCtrOut
              obtain ⟨vLoB, vHiB, hmidC, hvCtrEq, hLoB, hHiB⟩ := evalArgs_append_inv hCtrOut
              have hLoB' : EvalArgs world [] loc1
                  ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
                  h vLoB hmidC := by
                simpa only [loc1, locBase, scBinds, List.cons_append, List.nil_append,
                  List.map_cons, List.map_nil, qualifyExpr, Aiur.Generic.Expr.map] using hLoB
              obtain ⟨hvLoB, hhmidC⟩ := evalArgs_map_inv [0, 1, 2, 3]
                (f := fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
                (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes lo)[i] else .tuple [])
                (fun i hmemI _ _ _ evi => by
                  obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
                  obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) lo) (by simp [loc1]) evt
                  rw [hvt] at hpr
                  rcases List.mem_cons.mp hmemI with rfl | hmemI
                  · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                  · rcases List.mem_cons.mp hmemI with rfl | hmemI
                    · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                    · rcases List.mem_cons.mp hmemI with rfl | hmemI
                      · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                      · rcases List.mem_cons.mp hmemI with rfl | hmemI
                        · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                        · cases hmemI) hLoB'
              rw [hhmidC] at hHiB
              have hHiB' : EvalArgs world [] loc1
                  ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_hib") i)
                  h vHiB hc3 := by
                simpa only [loc1, locBase, scBinds, List.cons_append, List.nil_append,
                  List.map_cons, List.map_nil, qualifyExpr, Aiur.Generic.Expr.map] using hHiB
              obtain ⟨hvHiB, hhc3⟩ := evalArgs_map_inv [0, 1, 2, 3]
                (f := fun i => Aiur.Generic.Expr.index (.var "_b3_hib") i)
                (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes hi)[i] else .tuple [])
                (fun i hmemI _ _ _ evi => by
                  obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
                  obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) hi) (by simp [loc1]) evt
                  rw [hvt] at hpr
                  rcases List.mem_cons.mp hmemI with rfl | hmemI
                  · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                  · rcases List.mem_cons.mp hmemI with rfl | hmemI
                    · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                    · rcases List.mem_cons.mp hmemI with rfl | hmemI
                      · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                      · rcases List.mem_cons.mp hmemI with rfl | hmemI
                        · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                        · cases hmemI) hHiB'
              rw [hhc3] at evLenCall
              obtain ⟨vLenArg, hL1, evLenArg, calLenPW⟩ := evalExpr_call1_inv evLenCall
              obtain ⟨rfl, hhL1⟩ := evalExpr_var_eq (by
                simp only [List.find?_cons]
                exact hLookScBase "_b3_len" (wv len) (by simp) (by simp [scBinds])) evLenArg
              rw [hhL1] at calLenPW
              obtain ⟨rfl, hhc4⟩ := Blake3Spec.eval_pack_word lib calLenPW
              rw [hhc4] at evFlCall
              obtain ⟨vFlArg, hF1, evFlArg, calFlPW⟩ := evalExpr_call1_inv evFlCall
              obtain ⟨rfl, hhF1⟩ := evalExpr_var_eq (by
                simp only [List.find?_cons]
                exact hLookScBase "_b3_fl" (wv fl) (by simp) (by simp [scBinds])) evFlArg
              rw [hhF1] at calFlPW
              obtain ⟨rfl, hhcm⟩ := Blake3Spec.eval_pack_word lib calFlPW
              rw [hhcm] at hcal
              rw [hvCvOut, hvMOut, hvCtrEq, hvLoB, hvHiB] at hcal
              have hCvEq : Value.tuple
                  ((List.range 8).map fun i => if hi8 : i < 8 then wv (F := F) cvV[i] else .tuple []) =
                  vecV cvV := by
                simp only [vecV]; rfl
              have hMEq : Value.tuple
                  ((List.range 16).map fun i => if hi16 : i < 16 then wv (F := F) mV[i] else .tuple []) =
                  vecV mV := by
                simp only [vecV]; rfl
              rw [hCvEq, hMEq, u64v_of_lo_hi] at hcal
              exact eval_compress_u32_sound hc lib hcal

/-- **Certified function-body backward soundness for `compressionOpBody (.blake3 .compress)`**:
connects `compressionOpBody (.blake3 .compress)` directly to `Blake3.Pure.compress` via
5-argument `Blake3::compress` for arbitrary custom chaining values, 64-bit counters,
block lengths, and domain/block flags. -/
private theorem findFieldWordsStructSpec_eq_none_of_findU32StructSpec
    {enums : List Aiur.Generic.EnumDecl} {ty : Lower.Ty} {s : U32StructSpec} {n : Nat}
    (h : findU32StructSpec enums (n + 1) ty = some s) :
    findFieldWordsStructSpec enums (n + 1) ty = none := by
  unfold findU32StructSpec at h
  unfold findFieldWordsStructSpec
  cases ty with
  | named nm targs =>
    cases targs with
    | nil =>
      cases hfind : enums.find? (·.name == nm) with
      | none => simp [hfind] at h
      | some ed =>
        simp only [hfind] at h ⊢
        cases htp : ed.typeParams.isEmpty with
        | false => simp [htp] at h
        | true =>
          simp only [htp, ↓reduceIte] at h ⊢
          cases hct : ed.constructors with
          | nil => simp [hct] at h
          | cons cMk rest =>
            cases rest with
            | cons _ _ => simp [hct] at h
            | nil =>
              simp only [hct] at h ⊢
              split at h
              · rename_i hEq
                rw [beq_iff_eq] at hEq
                rw [hEq]
                have hnotF : (TypedRep.u32Ty == .field) = false :=
                  beq_false_of_ne (by simp [TypedRep.u32Ty])
                have hnotO : (TypedRep.u32Ty == Lower.objTy) = false :=
                  beq_false_of_ne (by simp [TypedRep.u32Ty, Lower.objTy, Lower.objName])
                simp [List.replicate, hnotF, hnotO]
              · cases h
    | cons _ _ => cases h
  | _ => cases h

theorem evalExpr_compressionOpBody_blake3_compress_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    {enums : List Aiur.Generic.EnumDecl}
    {cv m ctrLo ctrHi blockLen flags : String}
    {cvTy mTy tLo tHi tLen tFl resultTy : Lower.Ty}
    {sCv sM sOut : U32StructSpec}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    (hCvSpec : findU32StructSpec enums 8 cvTy = some sCv)
    (hMSpec : findU32StructSpec enums 16 mTy = some sM)
    (hOutSpec : findU32StructSpec enums 8 resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .compress)
      [(cv, cvTy), (m, mTy), (ctrLo, tLo), (ctrHi, tHi), (blockLen, tLen), (flags, tFl)]
      resultTy enums = some body)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue F}
    (hCv : Digest32StructVal F sCv cvV vCv)
    (hM : Block16StructVal F sM mV vM)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [(cv, vCv), (m, vM), (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
      (qualifyExprF F body) h r h') :
    Digest32StructVal F sOut (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h := by
  simp only [compressionOpBody] at hbody
  split at hbody
  · simp only [hCvSpec, hMSpec, hOutSpec, Option.some.injEq] at hbody
    subst hbody
    exact evalExpr_blake3CompressStructBody_sound hc lib hnd hCv hM ev
  · split at hbody
    · rw [findFieldWordsStructSpec_eq_none_of_findU32StructSpec hCvSpec] at hbody
      simp [findFieldWordsStructSpec_eq_none_of_findU32StructSpec hMSpec] at hbody
    · cases hbody

end Blake3CompressStructSoundness

/-! ## Section 3: Certified `blake3.hash` (`ByteList` / `Bytes::Stream` → `Digest32`) -/

section Blake3HashDigest32Soundness

variable {F : Type} [Field F] [DecidableEq F]

/-- **Certified backward soundness for `blake3.hash` (`Bytes::Stream → Digest32`)**:
evaluating the lowered `wrapDigest32Result sOut (callE "Blake3::hash" [vE bs])` body on a
`Bytes::Stream` input produces exact `Digest32StructVal` of `Aiur.Library.Blake3.hashModel bytes`
(and matches `Blake3.Pure.digest bytes` for all `Blake3.Pure.NativeInput bytes`), extending the
heap monotonically. -/
theorem evalExpr_blake3HashDigest32_stream_sound
    {world : World F} (hb3 : Blake3Contracts world)
    {bs : String} {sOut : U32StructSpec}
    {bytes : List UInt8} {vBs : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (hStream : Stream h bytes vBs)
    (ev : EvalExpr world [] [(bs, vBs)]
      (qualifyExprF F (wrapDigest32Result sOut (callE "Blake3::hash" [vE bs]))) h r h') :
    Heap.Extends h h' ∧
    Digest32StructVal F sOut (Aiur.Library.Blake3.hashModel bytes) r ∧
    (Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) := by
  have hRes := evalExpr_wrapDigest32Result_inv
    (H := fun h1 => Heap.Extends h h1 ∧
      (Blake3.Pure.NativeInput bytes →
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes))
    (cv := Aiur.Library.Blake3.hashModel bytes) ev (fun r0 h2 evR => by
      have hB3Hash : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
        hB3Hash] at evR
      obtain ⟨vA, hmA, evA, hcalA⟩ := evalExpr_call1_inv evR
      have hlk : ([(bs, vBs)] : Environment F Nat).find? (·.1 == bs) = some (bs, vBs) := by simp
      obtain ⟨hvA, rfl⟩ := evalExpr_var_eq hlk evA
      subst hvA
      obtain ⟨ext, rfl⟩ := hb3.hash hStream hcalA
      exact ⟨rfl, ext, fun hnat => (hb3.hash_digest hStream hnat hcalA).2.2⟩)
  exact ⟨hRes.2.1, hRes.1, hRes.2.2⟩

/-- **Certified backward soundness for `blake3.hash` (`DataByteList → Digest32`)**:
composes `WitnessIO.dataByteListToStream_sound` with `Blake3Contracts.hash` and
`evalExpr_wrapDigest32Result_inv` for a pure unboxed `ByteList` enum (`Nil | Cons(Field, &D)`)
hashed into a nominal 8-word `Digest32` struct. -/
theorem evalExpr_blake3HashDigest32_dataByteList_sound
    {world : World F} (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {bs : String} {dIn : DataByteListDesc} {sOut : U32StructSpec}
    (hNoCol : hasDoubleColon dIn.enumName.toList = false)
    (hNoColFn : hasDoubleColon (dataByteListToStreamName dIn).toList = false)
    (hAdapFn : WorldHasFn world (qualified (dataByteListToStreamName dIn)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody dIn)))
    {bytes : List UInt8} {vBs : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (hBL : DataByteListRel (qualified dIn.enumName) dIn.nilCtor dIn.consCtor h bytes vBs)
    (ev : EvalExpr world [] [(bs, vBs)]
      (qualifyExprF F (wrapDigest32Result sOut
        (callE "Blake3::hash" [callE (dataByteListToStreamName dIn) [vE bs]]))) h r h') :
    Heap.Extends h h' ∧
    Digest32StructVal F sOut (Aiur.Library.Blake3.hashModel bytes) r ∧
    (Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) := by
  have hRes := evalExpr_wrapDigest32Result_inv
    (H := fun h1 => Heap.Extends h h1 ∧
      (Blake3.Pure.NativeInput bytes →
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes))
    (cv := Aiur.Library.Blake3.hashModel bytes) ev (fun r0 h2 evR => by
      have hB3Hash : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
      have hQAdap : qualifyName (dataByteListToStreamName dIn) =
          qualified (dataByteListToStreamName dIn) := by
        simp [qualifyName, hNoColFn]
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
        hB3Hash, hQAdap] at evR
      obtain ⟨vStream, hm1, evAdap, hcalHash⟩ := evalExpr_call1_inv evR
      obtain ⟨vArg, hm0, evArg, hcalAdap⟩ := evalExpr_call1_inv evAdap
      have hlk : ([(bs, vBs)] : Environment F Nat).find? (·.1 == bs) = some (bs, vBs) := by simp
      obtain ⟨hvArg, rfl⟩ := evalExpr_var_eq hlk evArg
      subst hvArg
      obtain ⟨ext1, hStream⟩ := dataByteListToStream_sound hix hInj hNoCol hNoColFn hAdapFn hBL hcalAdap
      have hStreamB3 : Stream hm1 bytes vStream := hStream
      obtain ⟨ext2, rfl⟩ := hb3.hash hStreamB3 hcalHash
      exact ⟨rfl, ext1.trans ext2, fun hnat => (hb3.hash_digest hStreamB3 hnat hcalHash).2.2⟩)
  exact ⟨hRes.2.1, hRes.1, hRes.2.2⟩

end Blake3HashDigest32Soundness

/-! ## Section 3b: Certified Canonical 8-Byte Goldilocks Decomposition (`goldilocks.to_u64_bytes`) -/

section GoldilocksToU64BytesSoundness

private theorem mod_256_add_mul {b q : Nat} (hb : b < 256) :
    (b + 256 * q) % 256 = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem div_256_add_mul {b q : Nat} (hb : b < 256) :
    (b + 256 * q) / 256 = q := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]

/-- Pure-arithmetic base-256 uniqueness: for any 8 bytes `b0..b7 < 256`,
`StarkWire.u64BytesOfNat (packBytes8 b0..b7)` recovers the exact 8 bytes `b0..b7`
across the entire 64-bit range (including all $2^{56} \le v < p_{\mathrm{GL}}$). -/
theorem u64BytesOfNat_packBytes8 {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    StarkWire.u64BytesOfNat (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7) =
      { b0 := b0, b1 := b1, b2 := b2, b3 := b3,
        b4 := b4, b5 := b5, b6 := b6, b7 := b7 } := by
  have hHorner : packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 =
      b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))))) := by
    unfold packBytes8; ring
  rw [hHorner]
  simp only [StarkWire.u64BytesOfNat, StarkWire.byteOf_eq,
    mod_256_add_mul h0, div_256_add_mul h0,
    mod_256_add_mul h1, div_256_add_mul h1,
    mod_256_add_mul h2, div_256_add_mul h2,
    mod_256_add_mul h3, div_256_add_mul h3,
    mod_256_add_mul h4, div_256_add_mul h4,
    mod_256_add_mul h5, div_256_add_mul h5,
    mod_256_add_mul h6, div_256_add_mul h6,
    Nat.mod_eq_of_lt h7]

/-- Equivalence between `Aiur.Library.U64.pack` and `CompressionIntrinsicsProof.packBytes8`. -/
theorem u64Pack_eq_packBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    U64.pack b0 b1 b2 b3 b4 b5 b6 b7 =
      packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  simp only [U64.pack, packBytes8]

/-- Exact source-value encoding of a nominal 1-constructor 8-field `U64Bytes` struct enum
(`{ b0..b7 : Nat }`, each byte either unboxed `Field` or boxed `Prog::Obj::N`). -/
def U64BytesStructVal (F : Type) [NatCast F]
    (d : WitnessIO.DigestWordsDesc) (isObjs : List Bool)
    (u : StarkWire.U64Bytes) (v : SourceValue F) : Prop :=
  let bs : List Nat := [u.b0, u.b1, u.b2, u.b3, u.b4, u.b5, u.b6, u.b7]
  v = .construct (qualifyName d.enumName) d.mkCtor
        ((List.range 8).map fun i =>
          let fVal : SourceValue F := .field ((bs.getD i 0 : Nat) : F)
          if isObjs.getD i false then .construct (qualified Lower.objName) "N" [fVal] else fVal)

/-- Operational `EvalFn` contracts for `UInt8::to_field` and `Goldilocks::gl_to_bytes`,
shared uniformly by native `Aiur.Library.Field.Goldilocks` (`GLF`) and emulated
`Aiur.Library.Field.Goldilocks.Emulated` (`BN254 Fr`, `BLS12-381 Fr`). -/
structure GoldilocksBytesContracts {F : Type} [Field F] [DecidableEq F]
    (world : World F) : Prop where
  u8_to_field : ∀ {v r h h'},
    EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  gl_to_bytes : ∀ {v r h h'},
    EvalFn world "Goldilocks::gl_to_bytes" [v] h r h' →
    ∃ (a : GLF) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat),
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
      packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 = a.val ∧
      v = glVal F a ∧
      r = .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                  .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)] ∧
      h' = h

section PolyToU64Bytes

variable {F : Type} [Field F] [DecidableEq F]

/-- Backward soundness of `wrapU64BytesResult`: wrapping any expression evaluating to an 8-byte
tuple `[.field u.b0, ..., .field u.b7]` with postcondition `P u h1` into a nominal `U64Bytes`
struct yields exact `U64BytesStructVal F d isObjs u r` and preserves `P u h'`. -/
theorem evalExpr_wrapU64BytesResult_inv {world : World F} {locals : Environment F Nat}
    (hu8 : ∀ {v r h h'}, EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h)
    {d : WitnessIO.DigestWordsDesc} {isObjs : List Bool} {raw : Expr}
    {P : StarkWire.U64Bytes → Heap F → Prop}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (wrapU64BytesResult d isObjs raw)) h r h')
    (hraw : ∀ r0 h1, EvalExpr world [] locals (qualifyExprF F raw) h r0 h1 →
      ∃ u : StarkWire.U64Bytes,
        r0 = .tuple [.field (u.b0 : F), .field (u.b1 : F), .field (u.b2 : F), .field (u.b3 : F),
                     .field (u.b4 : F), .field (u.b5 : F), .field (u.b6 : F), .field (u.b7 : F)] ∧
        P u h1) :
    ∃ u : StarkWire.U64Bytes, P u h' ∧ U64BytesStructVal F d isObjs u r := by
  have hQtf : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
  have hQobj : qualifyName Lower.objName = qualified Lower.objName := rfl
  simp only [wrapU64BytesResult, letE, vE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map_map] at ev
  obtain ⟨vraw, h1, evRaw, evBody⟩ := evalExpr_let_bind_inv ev
  obtain ⟨u, rfl, hP⟩ := hraw vraw h1 evRaw
  obtain ⟨vs, eva, rfl⟩ := evalExpr_construct_inv evBody
  set bs : List Nat := [u.b0, u.b1, u.b2, u.b3, u.b4, u.b5, u.b6, u.b7]
  set bVals : List (SourceValue F) :=
    [.field (u.b0 : F), .field (u.b1 : F), .field (u.b2 : F), .field (u.b3 : F),
     .field (u.b4 : F), .field (u.b5 : F), .field (u.b6 : F), .field (u.b7 : F)]
  have hlook : (("_cg_u64b", .tuple bVals) :: locals).find? (·.1 == "_cg_u64b") =
      some ("_cg_u64b", .tuple bVals) := by simp
  have hproj : ∀ (i : Nat), i < 8 →
      projectValue (.tuple bVals) i = .ok (.field ((bs.getD i 0 : Nat) : F)) := by
    intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | rfl | omega
  have hstep : ∀ i ∈ List.range 8, ∀ ha v hb,
      EvalExpr world [] (("_cg_u64b", .tuple bVals) :: locals)
        ((Aiur.Generic.Expr.map Nat.cast ∘ qualifyExpr ∘ fun i =>
            let b := callE "UInt8::to_field" [.index (.var "_cg_u64b") i]
            if isObjs.getD i false then Lower.natE b else b) i) ha v hb →
      v = (let fVal : SourceValue F := .field ((bs.getD i 0 : Nat) : F)
           if isObjs.getD i false then .construct (qualified Lower.objName) "N" [fVal] else fVal) ∧
      hb = ha := by
    intro i hi ha v hb ei
    have hilt : i < 8 := List.mem_range.mp hi
    simp only [Function.comp_def] at ei
    cases hobj : isObjs.getD i false with
    | false =>
      simp only [hobj, Bool.false_eq_true, ↓reduceIte, callE, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, hQtf] at ei ⊢
      obtain ⟨varg, hm, eIdx, hcal⟩ := evalExpr_call1_inv ei
      obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv eIdx
      obtain ⟨hvt, rfl⟩ := evalExpr_var_eq (v := .tuple bVals) hlook evt
      rw [hvt, hproj i hilt, Except.ok.injEq] at hpr
      subst hpr
      exact hu8 hcal
    | true =>
      simp only [hobj, ↓reduceIte, Lower.natE, Lower.mk, callE, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, hQtf, hQobj] at ei ⊢
      obtain ⟨vsN, eaN, rfl⟩ := evalExpr_construct_inv ei
      cases eaN with
      | cons eCall eaNil =>
        cases eaNil
        obtain ⟨varg, hm, eIdx, hcal⟩ := evalExpr_call1_inv eCall
        obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv eIdx
        obtain ⟨hvt, rfl⟩ := evalExpr_var_eq (v := .tuple bVals) hlook evt
        rw [hvt, hproj i hilt, Except.ok.injEq] at hpr
        subst hpr
        obtain ⟨rfl, rfl⟩ := hu8 hcal
        exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8) _ _ hstep eva
  exact ⟨u, hP, rfl⟩

/-- **Certified backward soundness for `goldilocks.to_u64_bytes` on scalar Goldilocks inputs**
(`vTy = .field` or `vTy = Lower.objTy`, returning a nominal `U64Bytes` struct):
any evaluation of `compressionOpBody (.goldilocks .toU64Bytes)` decodes the input to an exact
canonical Goldilocks field element `a : GLF` ($0 \le a.\mathrm{val} < p_{\mathrm{GL}}$, including
$2^{56} \le a.\mathrm{val} < p_{\mathrm{GL}}$) and returns `U64BytesStructVal` encoding
`StarkWire.u64BytesOfNat a.val`, leaving the heap unchanged. -/
theorem evalExpr_compressionOpBody_goldilocks_toU64Bytes_sound
    {world : World F} (hb : GoldilocksBytesContracts world)
    {enums : List Aiur.Generic.EnumDecl}
    {v : String} {vTy resultTy : Lower.Ty}
    {dOut : WitnessIO.DigestWordsDesc} {isObjs : List Bool}
    (hvTy : vTy = .field ∨ vTy = Lower.objTy)
    (hOut : findDigestWordsSpec enums resultTy = some (dOut, isObjs))
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks .toU64Bytes) [(v, vTy)] resultTy enums = some body)
    {vv : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [(v, vv)] (qualifyExprF F body) h r h') :
    ∃ a : GLF,
      vv = glFieldOrObj F (vTy == Lower.objTy) a ∧
      U64BytesStructVal F dOut isObjs (StarkWire.u64BytesOfNat a.val) r ∧
      h' = h := by
  have hbeq : (GoldilocksOp.toU64Bytes == .toU64Bytes) = true := rfl
  have hQgl : qualifyName "Goldilocks::gl_to_bytes" = "Goldilocks::gl_to_bytes" := rfl
  rcases hvTy with rfl | rfl
  · have hnotU64 : (Aiur.Generic.Ty.field == TypedRep.u64Ty) = false :=
      beq_false_of_ne (by simp [TypedRep.u64Ty])
    have hnotObj : (Aiur.Generic.Ty.field == Lower.objTy) = false :=
      beq_false_of_ne (by simp [Lower.objTy])
    simp only [compressionOpBody, hbeq, ↓reduceIte, hOut, hnotU64, Bool.false_eq_true,
      unwrapScalarParam, beq_self_eq_true, id_eq, Option.some.injEq] at hbody
    subst hbody
    let P : StarkWire.U64Bytes → Heap F → Prop := fun u h1 =>
      ∃ a : GLF, vv = glVal F a ∧ u = StarkWire.u64BytesOfNat a.val ∧ h1 = h
    obtain ⟨u, hP, hStruct⟩ := evalExpr_wrapU64BytesResult_inv (hu8 := hb.u8_to_field) (P := P) ev
      (fun r0 h1 evR => by
        simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hQgl] at evR
        obtain ⟨varg, hm, eVar, hcal⟩ := evalExpr_call1_inv evR
        obtain ⟨hvarg, rfl⟩ := evalExpr_var_eq (v := vv) (by simp) eVar
        rw [hvarg] at hcal
        obtain ⟨a, b0, b1, b2, b3, b4, b5, b6, b7, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b,
          hpack, hva, rfl, rfl⟩ := hb.gl_to_bytes hcal
        refine ⟨{ b0, b1, b2, b3, b4, b5, b6, b7 }, rfl, a, hva, ?_, rfl⟩
        rw [← hpack, u64BytesOfNat_packBytes8 h0 h1b h2b h3b h4b h5b h6b h7b])
    obtain ⟨a, hva, rfl, rfl⟩ := hP
    exact ⟨a, by simp [glFieldOrObj, hnotObj, hva], hStruct, rfl⟩
  · have hnotU64 : (Lower.objTy == TypedRep.u64Ty) = false :=
      beq_false_of_ne (by simp [Lower.objTy, Lower.objName, TypedRep.u64Ty])
    have hnotField : (Lower.objTy == Aiur.Generic.Ty.field) = false :=
      beq_false_of_ne (by simp [Lower.objTy])
    simp only [compressionOpBody, hbeq, ↓reduceIte, hOut, hnotU64, Bool.false_eq_true,
      unwrapScalarParam, hnotField, beq_self_eq_true, Option.some.injEq] at hbody
    subst hbody
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | letValue evV hm evInner =>
      obtain ⟨hvv, hh0⟩ := evalExpr_var_eq (v := vv) (by simp) evV
      rw [hvv, hh0] at hm
      rw [hh0] at evInner
      obtain ⟨xf, hbs, hvvEq⟩ := matchPattern_fieldOrObj_inv (isObj := true) hm
      simp only [↓reduceIte] at hvvEq
      rw [hbs] at evInner
      let P : StarkWire.U64Bytes → Heap F → Prop := fun u h1 =>
        ∃ a : GLF, xf = glVal F a ∧ u = StarkWire.u64BytesOfNat a.val ∧ h1 = h
      have evInner' : EvalExpr world [] (("_ixvm_f_" ++ v, xf) :: [(v, vv)])
          (qualifyExprF F (wrapU64BytesResult dOut isObjs
            (callE "Goldilocks::gl_to_bytes" [vE ("_ixvm_f_" ++ v)]))) h r h' := evInner
      obtain ⟨u, hP, hStruct⟩ := evalExpr_wrapU64BytesResult_inv (hu8 := hb.u8_to_field) (P := P) evInner'
        (fun r0 h1 evR => by
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hQgl] at evR
          obtain ⟨varg, hm1, eVar, hcal⟩ := evalExpr_call1_inv evR
          obtain ⟨hvarg, rfl⟩ := evalExpr_var_eq (v := xf) (by simp) eVar
          rw [hvarg] at hcal
          obtain ⟨a, b0, b1, b2, b3, b4, b5, b6, b7, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b,
            hpack, hxf, rfl, rfl⟩ := hb.gl_to_bytes hcal
          refine ⟨{ b0, b1, b2, b3, b4, b5, b6, b7 }, rfl, a, hxf, ?_, rfl⟩
          rw [← hpack, u64BytesOfNat_packBytes8 h0 h1b h2b h3b h4b h5b h6b h7b])
      obtain ⟨a, hxf, rfl, rfl⟩ := hP
      exact ⟨a, by simp [glFieldOrObj, hvvEq, hxf], hStruct, rfl⟩

/-- **Certified backward soundness for `goldilocks.to_u64_bytes` on checked `UInt64::U64` inputs**
(`vTy = TypedRep.u64Ty`): zero-constraint direct unpack of any checked 64-bit word `isU64Val n vv`
into `U64BytesStructVal` encoding `StarkWire.u64BytesOfNat n` for all $0 \le n < 2^{64}$. -/
theorem evalExpr_compressionOpBody_goldilocks_toU64Bytes_u64_sound
    {world : World F}
    (hu8 : ∀ {v r h h'}, EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h)
    {enums : List Aiur.Generic.EnumDecl}
    {v : String} {resultTy : Lower.Ty}
    {dOut : WitnessIO.DigestWordsDesc} {isObjs : List Bool}
    (hOut : findDigestWordsSpec enums resultTy = some (dOut, isObjs))
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks .toU64Bytes) [(v, TypedRep.u64Ty)] resultTy enums = some body)
    {n : Nat} {vv : SourceValue F}
    (hU64 : isU64Val n vv)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [(v, vv)] (qualifyExprF F body) h r h') :
    U64BytesStructVal F dOut isObjs (StarkWire.u64BytesOfNat n) r ∧ h' = h := by
  have hbeq : (GoldilocksOp.toU64Bytes == .toU64Bytes) = true := rfl
  simp only [compressionOpBody, hbeq, ↓reduceIte, hOut, beq_self_eq_true, Option.some.injEq] at hbody
  subst hbody
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b, rfl, rfl⟩ := hU64
  let P : StarkWire.U64Bytes → Heap F → Prop := fun u h1 =>
    u = { b0, b1, b2, b3, b4, b5, b6, b7 } ∧ h1 = h
  obtain ⟨u, ⟨rfl, rfl⟩, hStruct⟩ := evalExpr_wrapU64BytesResult_inv (hu8 := hu8) (P := P) ev
    (fun r0 h1 evR => by
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evR
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .tuple [.field (b0 : F), .field (b1 : F),
        .field (b2 : F), .field (b3 : F), .field (b4 : F), .field (b5 : F),
        .field (b6 : F), .field (b7 : F)]) (by simp) evR
      exact ⟨{ b0, b1, b2, b3, b4, b5, b6, b7 }, rfl, rfl, rfl⟩)
  rw [u64Pack_eq_packBytes8, u64BytesOfNat_packBytes8 h0 h1b h2b h3b h4b h5b h6b h7b]
  exact ⟨hStruct, rfl⟩

end PolyToU64Bytes

/-! ### Discharges of `GoldilocksBytesContracts` across Native Goldilocks, BN254, and BLS12-381 -/

section BytesDischarges

private abbrev arr8CoreTy : Aiur.Ty := .tuple (List.replicate 8 .field)

/-- Elaborated body of native `Goldilocks::gl_to_bytes` in `Aiur.Library.Field.Goldilocks`. -/
def nativeGlToBytesBody : Aiur.Generic.Expr GLF :=
  .letValue (.bind "b") (.hint (.array .field 8) (.var "v") "bytes_le") <|
  .letValue (.tuple [.bind "c0", .bind "c1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 0, .index (.var "b") 1]) <|
  .letValue (.tuple [.bind "c2", .bind "c3"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 2, .index (.var "b") 3]) <|
  .letValue (.tuple [.bind "c4", .bind "c5"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 4, .index (.var "b") 5]) <|
  .letValue (.tuple [.bind "c6", .bind "c7"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 6, .index (.var "b") 7]) <|
  .letValue (.bind "r")
    (.array [.var "c0", .var "c1", .var "c2", .var "c3",
             .var "c4", .var "c5", .var "c6", .var "c7"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := none, runtimeCheck := true })
      [.call "Goldilocks::gl_val" (some []) [.var "r"], .var "v"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := none, runtimeCheck := true })
      [.call "Goldilocks::gl_lt_p" (some []) [.var "r"], .literal (1 : GLF)]) <|
  .var "r"

/-- World hypothesis for native `Goldilocks::gl_to_bytes` over `GLF`. -/
structure GoldilocksNativeBytesWorld (world : World GLF) : Prop where
  u8 : GoldilocksU8Contracts world
  fieldsIsZero : FieldsIsZeroSpec world
  gl_val : WorldHasTypedFn world "Goldilocks::gl_val" [("x", arr8CoreTy)] emulPackBytesBody
  gl_lt_p : WorldHasTypedFn world "Goldilocks::gl_lt_p" [("x", arr8CoreTy)] emulGlLtPBody
  gl_to_bytes : WorldHasTypedFn world "Goldilocks::gl_to_bytes" [("v", .field)] nativeGlToBytesBody

/-- Executable checker verifying `UInt8` tables, `UInt8::{to_field,from_fields}`,
`Fields::is_zero`, and native `Goldilocks::{gl_val,gl_lt_p,gl_to_bytes}` on `Generic.Source GLF`. -/
def checkGoldilocksNativeBytesWorld (s : Generic.Source GLF) : Bool :=
  World.checkTables s &&
  checkTypedFn s "UInt8::to_field" [("byte", .field)] (.var "byte") &&
  checkTypedFn s "UInt8::from_fields" [("a", .field), ("b", .field)]
    (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
      (.tuple [.var "a", .var "b"])) &&
  checkFieldsIsZero s &&
  checkTypedFn s "Goldilocks::gl_val" [("x", .array .field 8)] emulPackBytesBody &&
  checkTypedFn s "Goldilocks::gl_lt_p" [("x", .array .field 8)] emulGlLtPBody &&
  checkTypedFn s "Goldilocks::gl_to_bytes" [("v", .field)] nativeGlToBytesBody

theorem goldilocksNativeBytesWorld_of_check {s : Generic.Source GLF}
    (h : checkGoldilocksNativeBytesWorld s = true) :
    GoldilocksNativeBytesWorld s.world := by
  simp only [checkGoldilocksNativeBytesWorld, Bool.and_eq_true, and_assoc] at h
  obtain ⟨htables, htf, hff, hiz, hval, hltp, htb⟩ := h
  have hmaps := Gadgets.u8MapSpec_of_source s (World.u8TablesMatch_of_check htables)
  have hToF : WorldHasFn s.world "UInt8::to_field" ["byte"] (.var "byte") :=
    (worldHasTypedFn_of_check s "UInt8::to_field" [("byte", .field)] (.var "byte")
      (coreParams := [("byte", .field)]) (by decide) htf).toWorldHasFn
  have hFromF : WorldHasFn s.world "UInt8::from_fields" ["a", "b"]
      (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
        (.tuple [.var "a", .var "b"])) :=
    (worldHasTypedFn_of_check s "UInt8::from_fields" [("a", .field), ("b", .field)]
      (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
        (.tuple [.var "a", .var "b"]))
      (coreParams := [("a", .field), ("b", .field)]) (by decide) hff).toWorldHasFn
  exact {
    u8 := goldilocksU8Contracts_of_u8 hmaps hToF hFromF
    fieldsIsZero := fieldsIsZeroSpec_of_check hiz
    gl_val := worldHasTypedFn_of_check s "Goldilocks::gl_val" [("x", .array .field 8)] emulPackBytesBody (by decide) hval
    gl_lt_p := worldHasTypedFn_of_check s "Goldilocks::gl_lt_p" [("x", .array .field 8)] emulGlLtPBody (by decide) hltp
    gl_to_bytes := worldHasTypedFn_of_check s "Goldilocks::gl_to_bytes" [("v", .field)] nativeGlToBytesBody (by decide) htb
  }

private theorem eval_u8_to_field_idx_poly {F : Type} [Field F] [DecidableEq F]
    {world : World F} (hu8 : GoldilocksU8Contracts world)
    {locals : Environment F Nat} {v : SourceValue F} {i : Nat}
    {val r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == "x") = some ("x", v))
    (hproj : projectValue v i = .ok val)
    (ev : EvalExpr world [] locals (.call "UInt8::to_field" (some []) [.index (.var "x") i]) h r h') :
    r = val ∧ h' = h := by
  obtain ⟨va, _, eidx, hcal⟩ := evalExpr_call1_inv ev
  obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv eidx
  obtain ⟨hvt, rfl⟩ := evalExpr_var_eq (v := v) hlook evt
  rw [hvt, hproj, Except.ok.injEq] at hpr; subst hpr
  exact hu8.u8_to_field _ _ _ _ hcal

private theorem eval_gl_val_poly {p : Nat} [Fact (Nat.Prime p)]
    {world : World (ZMod p)} (hu8 : GoldilocksU8Contracts world)
    (hval : WorldHasTypedFn world "Goldilocks::gl_val" [("x", arr8CoreTy)] emulPackBytesBody)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} {r : SourceValue (ZMod p)} {h h' : Heap (ZMod p)}
    (ev : EvalFn world "Goldilocks::gl_val"
      [.tuple [.field (b0 : ZMod p), .field (b1 : ZMod p), .field (b2 : ZMod p),
               .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
               .field (b6 : ZMod p), .field (b7 : ZMod p)]] h r h') :
    r = .field (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 : ZMod p) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_typed_inv hval rfl ev
  obtain ⟨_, _, _, e6, e7, ha7⟩ := evalExpr_binary_inv body
  obtain ⟨_, _, _, e5, e6m, ha6⟩ := evalExpr_binary_inv e6
  obtain ⟨_, _, _, e4, e5m, ha5⟩ := evalExpr_binary_inv e5
  obtain ⟨_, _, _, e3, e4m, ha4⟩ := evalExpr_binary_inv e4
  obtain ⟨_, _, _, e2, e3m, ha3⟩ := evalExpr_binary_inv e3
  obtain ⟨_, _, _, e1, e2m, ha2⟩ := evalExpr_binary_inv e2
  obtain ⟨_, _, _, e0, e1m, ha1⟩ := evalExpr_binary_inv e1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl e0
  obtain ⟨_, _, _, l1, t1, hm1⟩ := evalExpr_binary_inv e1m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl t1
  simp only [evalBinOp, Except.ok.injEq] at hm1; subst hm1; simp only [evalBinOp, Except.ok.injEq] at ha1; subst ha1
  obtain ⟨_, _, _, l2, t2, hm2⟩ := evalExpr_binary_inv e2m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l2
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl t2
  simp only [evalBinOp, Except.ok.injEq] at hm2; subst hm2; simp only [evalBinOp, Except.ok.injEq] at ha2; subst ha2
  obtain ⟨_, _, _, l3, t3, hm3⟩ := evalExpr_binary_inv e3m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l3
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl t3
  simp only [evalBinOp, Except.ok.injEq] at hm3; subst hm3; simp only [evalBinOp, Except.ok.injEq] at ha3; subst ha3
  obtain ⟨_, _, _, l4, t4, hm4⟩ := evalExpr_binary_inv e4m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l4
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl t4
  simp only [evalBinOp, Except.ok.injEq] at hm4; subst hm4; simp only [evalBinOp, Except.ok.injEq] at ha4; subst ha4
  obtain ⟨_, _, _, l5, t5, hm5⟩ := evalExpr_binary_inv e5m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl t5
  simp only [evalBinOp, Except.ok.injEq] at hm5; subst hm5; simp only [evalBinOp, Except.ok.injEq] at ha5; subst ha5
  obtain ⟨_, _, _, l6, t6, hm6⟩ := evalExpr_binary_inv e6m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l6
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl t6
  simp only [evalBinOp, Except.ok.injEq] at hm6; subst hm6; simp only [evalBinOp, Except.ok.injEq] at ha6; subst ha6
  obtain ⟨_, _, _, l7, t7, hm7⟩ := evalExpr_binary_inv e7
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l7
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl t7
  simp only [evalBinOp, Except.ok.injEq] at hm7; subst hm7; simp only [evalBinOp, Except.ok.injEq] at ha7; subst ha7
  refine ⟨?_, rfl⟩
  unfold packBytes8
  push_cast
  rfl

private theorem eval_gl_lt_p_poly {p : Nat} [Fact (Nat.Prime p)]
    {world : World (ZMod p)} (hu8 : GoldilocksU8Contracts world)
    (hiz : FieldsIsZeroSpec world)
    (hltp : WorldHasTypedFn world "Goldilocks::gl_lt_p" [("x", arr8CoreTy)] emulGlLtPBody)
    (hp : 1020 < p)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    {r : SourceValue (ZMod p)} {h h' : Heap (ZMod p)}
    (ev : EvalFn world "Goldilocks::gl_lt_p"
      [.tuple [.field (b0 : ZMod p), .field (b1 : ZMod p), .field (b2 : ZMod p),
               .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
               .field (b6 : ZMod p), .field (b7 : ZMod p)]] h r h') :
    h' = h ∧ (r = .field 1 → packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 < glModulus) := by
  obtain ⟨_, body⟩ := evalFn_noControl_typed_inv hltp rfl ev
  obtain ⟨vhi, _, ehi, body1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, ehisub, hchi⟩ := evalExpr_call1_inv ehi
  obtain ⟨_, _, _, ehisum, el1020, hsub⟩ := evalExpr_binary_inv ehisub
  obtain ⟨_, _, _, ehi6, et7, ha7⟩ := evalExpr_binary_inv ehisum
  obtain ⟨_, _, _, ehi5, et6, ha6⟩ := evalExpr_binary_inv ehi6
  obtain ⟨_, _, _, et4, et5, ha5⟩ := evalExpr_binary_inv ehi5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et4
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et5
  simp only [evalBinOp, Except.ok.injEq] at ha5; subst ha5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et6
  simp only [evalBinOp, Except.ok.injEq] at ha6; subst ha6
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et7
  simp only [evalBinOp, Except.ok.injEq] at ha7; subst ha7
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1020
  simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
  obtain ⟨xhi, hxhi, rfl, rfl⟩ := hiz.1 _ _ _ _ hchi
  have hxhi' : (b4 : ZMod p) + b5 + b6 + b7 - 1020 = xhi := Value.field.inj hxhi
  subst hxhi'
  obtain ⟨vlo, _, elo, body2⟩ := evalExpr_let_bind_inv body1
  obtain ⟨_, _, elosum, hclo⟩ := evalExpr_call1_inv elo
  obtain ⟨_, _, _, elo2, et3, hb3⟩ := evalExpr_binary_inv elosum
  obtain ⟨_, _, _, elo1, et2, hb2⟩ := evalExpr_binary_inv elo2
  obtain ⟨_, _, _, et0, et1, hb1⟩ := evalExpr_binary_inv elo1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et0
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et1
  simp only [evalBinOp, Except.ok.injEq] at hb1; subst hb1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et2
  simp only [evalBinOp, Except.ok.injEq] at hb2; subst hb2
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx_poly hu8 (by simp; rfl) rfl et3
  simp only [evalBinOp, Except.ok.injEq] at hb3; subst hb3
  obtain ⟨xlo, hxlo, rfl, rfl⟩ := hiz.1 _ _ _ _ hclo
  have hxlo' : (b0 : ZMod p) + b1 + b2 + b3 = xlo := Value.field.inj hxlo
  subst hxlo'
  obtain ⟨_, _, _, el1, emul, hfin⟩ := evalExpr_binary_inv body2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
  obtain ⟨_, _, _, ehiV, e1lo, hmul⟩ := evalExpr_binary_inv emul
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ehiV
  obtain ⟨_, _, _, el1', eloV, h1lo⟩ := evalExpr_binary_inv e1lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eloV
  simp only [evalBinOp, Except.ok.injEq] at h1lo; subst h1lo
  simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
  simp only [evalBinOp, Except.ok.injEq] at hfin; subst hfin
  refine ⟨rfl, fun hr1 => ?_⟩
  have hEq : (1 : ZMod p) -
      (if (b4 : ZMod p) + b5 + b6 + b7 - 1020 = 0 then 1 else 0) *
        (1 - (if (b0 : ZMod p) + b1 + b2 + b3 = 0 then 1 else 0)) = 1 :=
    Value.field.inj hr1
  exact (gl_lt_p_eq_one_iff hp h0 h1 h2 h3 h4 h5 h6 h7).mp hEq

private theorem eval_native_gl_val {world : World GLF} (w : GoldilocksNativeBytesWorld world)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} {r : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_val"
      [.tuple [.field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF),
               .field (b3 : GLF), .field (b4 : GLF), .field (b5 : GLF),
               .field (b6 : GLF), .field (b7 : GLF)]] h r h') :
    r = .field (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 : GLF) ∧ h' = h :=
  eval_gl_val_poly w.u8 w.gl_val ev

private theorem eval_native_gl_lt_p {world : World GLF} (w : GoldilocksNativeBytesWorld world)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    {r : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_lt_p"
      [.tuple [.field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF),
               .field (b3 : GLF), .field (b4 : GLF), .field (b5 : GLF),
               .field (b6 : GLF), .field (b7 : GLF)]] h r h') :
    h' = h ∧ (r = .field 1 → packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 < glModulus) :=
  eval_gl_lt_p_poly w.u8 w.fieldsIsZero w.gl_lt_p (by decide) h0 h1 h2 h3 h4 h5 h6 h7 ev

/-- Soundness of `GoldilocksBytesContracts` from `GoldilocksNativeBytesWorld` over native `GLF`. -/
theorem goldilocksBytesContracts_of_native {world : World GLF}
    (w : GoldilocksNativeBytesWorld world) : GoldilocksBytesContracts world where
  u8_to_field := fun ev => w.u8.u8_to_field _ _ _ _ ev
  gl_to_bytes := fun {v r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_to_bytes rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    have hvField : ∃ x : GLF, v = .field x := by
      cases v with
      | field x => exact ⟨x, rfl⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [Value.type] at hty
    obtain ⟨x, rfl⟩ := hvField
    obtain ⟨vb, _, ehint, body1⟩ := evalExpr_let_bind_inv body
    obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := .field x) (by simp) ek
    obtain ⟨c0, c1, _, ec01, body2⟩ := evalExpr_let_tuple2_inv body1
    obtain ⟨_, _, _, _, e0, e1, hff01⟩ := evalExpr_call2_inv ec01
    obtain ⟨_, e0v, _⟩ := evalExpr_index_inv e0
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e0v
    obtain ⟨_, e1v, _⟩ := evalExpr_index_inv e1
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e1v
    obtain ⟨h01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := w.u8.u8_from_fields _ _ _ _ _ hff01
    injection h01 with h01'; injection h01' with hc0 hc1; injection hc1 with hc1 _; subst hc0 hc1
    obtain ⟨c2, c3, _, ec23, body3⟩ := evalExpr_let_tuple2_inv body2
    obtain ⟨_, _, _, _, e2, e3, hff23⟩ := evalExpr_call2_inv ec23
    obtain ⟨_, e2v, _⟩ := evalExpr_index_inv e2
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e2v
    obtain ⟨_, e3v, _⟩ := evalExpr_index_inv e3
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e3v
    obtain ⟨h23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := w.u8.u8_from_fields _ _ _ _ _ hff23
    injection h23 with h23'; injection h23' with hc2 hc3; injection hc3 with hc3 _; subst hc2 hc3
    obtain ⟨c4, c5, _, ec45, body4⟩ := evalExpr_let_tuple2_inv body3
    obtain ⟨_, _, _, _, e4, e5, hff45⟩ := evalExpr_call2_inv ec45
    obtain ⟨_, e4v, _⟩ := evalExpr_index_inv e4
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e4v
    obtain ⟨_, e5v, _⟩ := evalExpr_index_inv e5
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e5v
    obtain ⟨h45, rfl, b4, b5, hb4, hb5, rfl, rfl⟩ := w.u8.u8_from_fields _ _ _ _ _ hff45
    injection h45 with h45'; injection h45' with hc4 hc5; injection hc5 with hc5 _; subst hc4 hc5
    obtain ⟨c6, c7, _, ec67, body5⟩ := evalExpr_let_tuple2_inv body4
    obtain ⟨_, _, _, _, e6, e7, hff67⟩ := evalExpr_call2_inv ec67
    obtain ⟨_, e6v, _⟩ := evalExpr_index_inv e6
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e6v
    obtain ⟨_, e7v, _⟩ := evalExpr_index_inv e7
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := vb) (by simp) e7v
    obtain ⟨h67, rfl, b6, b7, hb6, hb7, rfl, rfl⟩ := w.u8.u8_from_fields _ _ _ _ _ hff67
    injection h67 with h67'; injection h67' with hc6 hc7; injection hc7 with hc7 _; subst hc6 hc7
    obtain ⟨vr, _, earr, body6⟩ := evalExpr_let_bind_inv body5
    cases earr with
    | array hargs =>
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1 with | cons a2 t2 =>
      cases t2 with | cons a3 t3 =>
      cases t3 with | cons a4 t4 =>
      cases t4 with | cons a5 t5 =>
      cases t5 with | cons a6 t6 =>
      cases t6 with | cons a7 t7 =>
      cases t7
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b0 : GLF)) (by simp) a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b1 : GLF)) (by simp) a1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b2 : GLF)) (by simp) a2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b3 : GLF)) (by simp) a3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b4 : GLF)) (by simp) a4
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b5 : GLF)) (by simp) a5
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b6 : GLF)) (by simp) a6
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (b7 : GLF)) (by simp) a7
      obtain ⟨_, _, eass1, body7⟩ := evalExpr_let_wildcard_inv body6
      obtain ⟨_, _, _, evalCall, evalV, heq1, _⟩ := evalExpr_assertEq_inv eass1
      obtain ⟨_, _, erv1, hcval⟩ := evalExpr_call1_inv evalCall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .tuple [.field (b0 : GLF), .field (b1 : GLF),
        .field (b2 : GLF), .field (b3 : GLF), .field (b4 : GLF), .field (b5 : GLF),
        .field (b6 : GLF), .field (b7 : GLF)]) (by simp) erv1
      obtain ⟨rfl, rfl⟩ := eval_native_gl_val w hcval
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field x) (by simp) evalV
      obtain ⟨_, _, eass2, body8⟩ := evalExpr_let_wildcard_inv body7
      obtain ⟨_, _, _, eltpCall, el1, heq2, _⟩ := evalExpr_assertEq_inv eass2
      obtain ⟨_, _, erv2, hcltp⟩ := evalExpr_call1_inv eltpCall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .tuple [.field (b0 : GLF), .field (b1 : GLF),
        .field (b2 : GLF), .field (b3 : GLF), .field (b4 : GLF), .field (b5 : GLF),
        .field (b6 : GLF), .field (b7 : GLF)]) (by simp) erv2
      obtain ⟨rfl, hlt⟩ := eval_native_gl_lt_p w hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hcltp
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .tuple [.field (b0 : GLF), .field (b1 : GLF),
        .field (b2 : GLF), .field (b3 : GLF), .field (b4 : GLF), .field (b5 : GLF),
        .field (b6 : GLF), .field (b7 : GLF)]) (by simp) body8
      have hltP : packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 < glModulus := hlt heq2
      have hcastEq : (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 : GLF) = x := Value.field.inj heq1
      have hvalEq : packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 = x.val := by
        rw [← hcastEq, ZMod.val_natCast_of_lt hltP]
      refine ⟨x, b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
        hvalEq, ?_, rfl, rfl⟩
      simp [glVal]

/-- Native Goldilocks `GoldilocksBytesContracts` directly from `checkGoldilocksNativeBytesWorld`. -/
theorem goldilocksBytesContracts_goldilocks {s : Generic.Source GLF}
    (h : checkGoldilocksNativeBytesWorld s = true) : GoldilocksBytesContracts s.world :=
  goldilocksBytesContracts_of_native (goldilocksNativeBytesWorld_of_check h)

/-- Compile-time verification that the real `Aiur.Library.Field.Goldilocks` library satisfies
`checkGoldilocksNativeBytesWorld`. -/
def smokeCheckNativeGlToBytesWorld (_ : Unit) : String :=
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := "Prog", body := .definitions { program :=
        { functions := [{ name := "f0", params := [("x", .field)], result := .field,
                          isInline := false,
                          body := callE "UInt8::to_field"
                            [.index (callE "Goldilocks::gl_to_bytes" [vE "x"]) 0] }] } } }] }
  let modProg : Aiur.Modules.Program GLF :=
    ((Aiur.Library.U8.source.append
      (Aiur.Library.Field.declarations.append Aiur.Library.Field.Goldilocks.declarations)).append
      progMod).toField GLF
  match Aiur.Modules.prepare modProg ["Prog::f0"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !World.checkTables s then "fail: checkTables"
    else if !checkTypedFn s "UInt8::to_field" [("byte", .field)] (.var "byte") then "fail: u8_to_field"
    else if !checkTypedFn s "UInt8::from_fields" [("a", .field), ("b", .field)]
      (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
        (.tuple [.var "a", .var "b"])) then "fail: u8_from_fields"
    else if !checkFieldsIsZero s then "fail: fieldsIsZero"
    else if !checkTypedFn s "Goldilocks::gl_val" [("x", .array .field 8)] emulPackBytesBody then "fail: gl_val"
    else if !checkTypedFn s "Goldilocks::gl_lt_p" [("x", .array .field 8)] emulGlLtPBody then "fail: gl_lt_p"
    else if !checkTypedFn s "Goldilocks::gl_to_bytes" [("v", .field)] nativeGlToBytesBody then "fail: gl_to_bytes"
    else if !checkGoldilocksNativeBytesWorld s then "fail: overall"
    else "ok"

#guard smokeCheckNativeGlToBytesWorld () == "ok"

/-- Soundness of `GoldilocksBytesContracts` from `GoldilocksEmulatedWorld` over any `ZMod p`
satisfying `EmulatedGLBounds p` (`BN254 Fr`, `BLS12-381 Fr`). -/
theorem goldilocksBytesContracts_of_emulated {p : Nat} [Fact (Nat.Prime p)]
    {world : World (ZMod p)} (w : GoldilocksEmulatedWorld world) (hb : EmulatedGLBounds p) :
    GoldilocksBytesContracts world where
  u8_to_field := fun ev => w.u8.u8_to_field _ _ _ _ ev
  gl_to_bytes := fun {v r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_to_bytes rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    have hvField : ∃ x : ZMod p, v = .field x := by
      cases v with
      | field x => exact ⟨x, rfl⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [Value.type] at hty
    obtain ⟨x, rfl⟩ := hvField
    obtain ⟨vbytes, _, ecb, body1⟩ := evalExpr_let_bind_inv body
    obtain ⟨_, _, ehint, hccb⟩ := evalExpr_call1_inv ecb
    obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
    obtain ⟨_, rfl⟩ := evalExpr_var_eq (v := .field x) (by simp) ek
    obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :=
      eval_emulated_checked_bytes w hccb
    obtain ⟨_, _, eass1, body2⟩ := evalExpr_let_wildcard_inv body1
    obtain ⟨_, _, _, epb, evalV, heq1, _⟩ := evalExpr_assertEq_inv eass1
    obtain ⟨_, _, ebv1, hcpb⟩ := evalExpr_call1_inv epb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .tuple [.field (b0 : ZMod p), .field (b1 : ZMod p),
      .field (b2 : ZMod p), .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
      .field (b6 : ZMod p), .field (b7 : ZMod p)]) (by simp) ebv1
    obtain ⟨rfl, rfl⟩ := eval_emulated_pack_bytes w hcpb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field x) (by simp) evalV
    obtain ⟨_, _, eass2, body3⟩ := evalExpr_let_wildcard_inv body2
    obtain ⟨_, _, _, eltp, el1, heq2, _⟩ := evalExpr_assertEq_inv eass2
    obtain ⟨_, _, ebv2, hcltp⟩ := evalExpr_call1_inv eltp
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .tuple [.field (b0 : ZMod p), .field (b1 : ZMod p),
      .field (b2 : ZMod p), .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
      .field (b6 : ZMod p), .field (b7 : ZMod p)]) (by simp) ebv2
    obtain ⟨rfl, hlt⟩ := eval_emulated_gl_lt_p w hb.lit1020_lt h0 h1 h2 h3 h4 h5 h6 h7 hcltp
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .tuple [.field (b0 : ZMod p), .field (b1 : ZMod p),
      .field (b2 : ZMod p), .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
      .field (b6 : ZMod p), .field (b7 : ZMod p)]) (by simp) body3
    have hltP : packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 < glModulus := hlt heq2
    let a : GLF := (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 : GLF)
    have haVal : a.val = packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 := ZMod.val_natCast_of_lt hltP
    refine ⟨a, b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7,
      haVal.symm, ?_, rfl, rfl⟩
    simp only [glVal, haVal]
    exact heq1.symm

/-- BN254 `Fr` `GoldilocksBytesContracts` directly from `checkGoldilocksEmulatedWorld`. -/
theorem goldilocksBytesContracts_bn254 {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkGoldilocksEmulatedWorld s = true) : GoldilocksBytesContracts s.world :=
  goldilocksBytesContracts_of_emulated (goldilocksEmulatedWorld_of_check h) emulatedGLBounds_bn254

/-- BLS12-381 `Fr` `GoldilocksBytesContracts` directly from `checkGoldilocksEmulatedWorld`. -/
theorem goldilocksBytesContracts_bls12381 {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkGoldilocksEmulatedWorld s = true) : GoldilocksBytesContracts s.world :=
  goldilocksBytesContracts_of_emulated (goldilocksEmulatedWorld_of_check h) emulatedGLBounds_bls12381

end BytesDischarges

end GoldilocksToU64BytesSoundness

/-! ## Section 3c: Certified `.field`-Word `blake3.hash` & `blake3.compress` Soundness -/

section FieldWordBlake3Soundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Field or boxed `Prog::Obj::N` encoding of a 32-bit word `w : UInt32`. -/
def u32FieldOrObj (F : Type) [NatCast F] (isObj : Bool) (w : UInt32) : SourceValue F :=
  if isObj then .construct (qualified Lower.objName) "N" [.field (w.toNat : F)]
  else .field (w.toNat : F)

/-- Exact source-value encoding of a nominal 8-field `Digest32` struct enum whose words
lowered to `.field` (or boxed `Obj::N`). -/
def FieldDigest32StructVal (F : Type) [NatCast F]
    (d : WitnessIO.DigestWordsDesc) (isObjs : List Bool)
    (cv : Blake3.Pure.CV) (v : SourceValue F) : Prop :=
  v = .construct (qualifyName d.enumName) d.mkCtor
        ((List.range 8).map fun i =>
          if hi : i < 8 then u32FieldOrObj F (isObjs[i]?.getD false) cv[i] else .tuple [])

/-- Exact source-value encoding of a nominal 16-field `Block16` struct enum whose words
lowered to `.field` (or boxed `Obj::N`). -/
def FieldBlock16StructVal (F : Type) [NatCast F]
    (s : FieldWordsStructSpec) (m : Blake3.Pure.Block) (v : SourceValue F) : Prop :=
  v = .construct (qualifyName s.enumName) s.mkCtor
        ((List.range 16).map fun i =>
          if hi : i < 16 then u32FieldOrObj F (s.isObjs.getD i false) m[i] else .tuple [])

omit [DecidableEq F] in
/-- Any checked `TypedWorld.isU32Word w.toNat r` equals `Blake3Spec.wv w`. -/
theorem isU32Word_eq_wv {w : UInt32} {r : SourceValue F}
    (h : TypedWorld.isU32Word w.toNat r) : r = wv w := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, hpack, rfl⟩ := h
  have hHorner : w.toNat = b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) := by
    rw [hpack]; unfold U32.pack; ring
  have htu : ∀ n : Nat, n.toUInt8.toNat = n % 256 := fun n => UInt8.toNat_ofNat' (n := n)
  have hb0 : (Blake3.Pure.wordBytes w)[0].toNat = b0 := by
    simp only [Blake3.Pure.wordBytes, Vector.getElem_ofFn, Nat.pow_zero, Nat.div_one,
      htu, hHorner, mod_256_add_mul h0]
  have hb1 : (Blake3.Pure.wordBytes w)[1].toNat = b1 := by
    simp only [Blake3.Pure.wordBytes, Vector.getElem_ofFn, Nat.pow_one,
      htu, hHorner, div_256_add_mul h0, mod_256_add_mul h1]
  have hb2 : (Blake3.Pure.wordBytes w)[2].toNat = b2 := by
    simp only [Blake3.Pure.wordBytes, Vector.getElem_ofFn, htu]
    rw [show (256 ^ (2 : Nat) : Nat) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul,
      hHorner, div_256_add_mul h0, div_256_add_mul h1, mod_256_add_mul h2]
  have hb3 : (Blake3.Pure.wordBytes w)[3].toNat = b3 := by
    simp only [Blake3.Pure.wordBytes, Vector.getElem_ofFn, htu]
    rw [show (256 ^ (3 : Nat) : Nat) = 256 * (256 * 256) from rfl,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hHorner, div_256_add_mul h0, div_256_add_mul h1, div_256_add_mul h2,
      Nat.mod_eq_of_lt h3]
  simp only [wv, Blake3Spec.w4, Blake3Spec.bv, hb0, hb1, hb2, hb3]

/-- Backward soundness of `wrapFieldDigest32Result` via `Blake3::pack_digest`:
wrapping a `vecV cv` expression into a nominal 8-`.field`/`Obj` `Digest32` struct yields
exact `FieldDigest32StructVal F d isObjs cv r` and preserves heap postcondition `H`. -/
theorem evalExpr_wrapFieldDigest32Result_inv {world : World F} {locals : Environment F Nat}
    (hb3 : Blake3Contracts world)
    {d : WitnessIO.DigestWordsDesc} {isObjs : List Bool} {raw : Expr}
    {cv : Blake3.Pure.CV} {H : Heap F → Prop}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (wrapFieldDigest32Result d isObjs raw)) h r h')
    (hraw : ∀ r0 h1, EvalExpr world [] locals (qualifyExprF F raw) h r0 h1 →
      r0 = vecV cv ∧ H h1) :
    FieldDigest32StructVal F d isObjs cv r ∧ H h' := by
  have hQpd : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
  have hQobj : qualifyName Lower.objName = qualified Lower.objName := rfl
  simp only [wrapFieldDigest32Result, WitnessIO.fields8ToDigestWordsMixedExpr, letE, vE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    Option.map_some, List.map_map] at ev
  obtain ⟨vws, h1, evPd, evBody⟩ := evalExpr_let_bind_inv ev
  simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hQpd] at evPd
  obtain ⟨vraw, hmid, evRaw, hcalPd⟩ := evalExpr_call1_inv evPd
  obtain ⟨rfl, hH⟩ := hraw vraw hmid evRaw
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest hcalPd
  obtain ⟨vs, eva, rfl⟩ := evalExpr_construct_inv evBody
  set wVals : List (SourceValue F) := (Aiur.Library.Blake3.packDigest F cv).toList.map .field
  have hlook : (("_b3_ws", .tuple wVals) :: locals).find? (·.1 == "_b3_ws") =
      some ("_b3_ws", .tuple wVals) := by simp
  have hproj : ∀ (i : Nat) (hi : i < 8),
      projectValue (.tuple wVals) i = .ok (.field (cv[i].toNat : F)) := by
    intro i hi
    have hlen : i < wVals.length := by simp [wVals, hi]
    dsimp only [projectValue]
    rw [List.getElem?_eq_getElem hlen]
    simp [wVals, Aiur.Library.Blake3.packDigest, pure, Except.pure]
  have hstep : ∀ i ∈ List.range 8, ∀ ha v hb,
      EvalExpr world [] (("_b3_ws", .tuple wVals) :: locals)
        ((Aiur.Generic.Expr.map Nat.cast ∘ qualifyExpr ∘ fun i =>
            let raw := Aiur.Generic.Expr.index (.var "_b3_ws") i
            if isObjs[i]?.getD false then Lower.natE raw else raw) i) ha v hb →
      v = (if hi : i < 8 then u32FieldOrObj F (isObjs[i]?.getD false) cv[i] else .tuple []) ∧
      hb = ha := by
    intro i hi ha v hb ei
    have hilt : i < 8 := List.mem_range.mp hi
    simp only [hilt, ↓reduceDIte, Function.comp_def] at ei ⊢
    cases hobj : isObjs[i]?.getD false with
    | false =>
      simp only [hobj, Bool.false_eq_true, ↓reduceIte, qualifyExpr,
        Aiur.Generic.Expr.map, u32FieldOrObj] at ei ⊢
      obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv ei
      obtain ⟨hvt, rfl⟩ := evalExpr_var_eq (v := .tuple wVals) hlook evt
      rw [hvt, hproj i hilt, Except.ok.injEq] at hpr
      exact ⟨hpr.symm, rfl⟩
    | true =>
      simp only [hobj, ↓reduceIte, Lower.natE, Lower.mk, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, hQobj, u32FieldOrObj] at ei ⊢
      obtain ⟨vsN, eaN, rfl⟩ := evalExpr_construct_inv ei
      cases eaN with
      | cons eIdx eaNil =>
        cases eaNil
        obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv eIdx
        obtain ⟨hvt, rfl⟩ := evalExpr_var_eq (v := .tuple wVals) hlook evt
        rw [hvt, hproj i hilt, Except.ok.injEq] at hpr
        subst hpr
        exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8) _ _ hstep eva
  exact ⟨rfl, hH⟩

/-- **Certified backward soundness for `.field`-word `blake3.hash` on `Bytes::Stream` inputs**:
evaluating `wrapFieldDigest32Result dOut isObjs (callE "Blake3::hash" [vE bs])` on a valid
byte stream yields `FieldDigest32StructVal` encoding `Aiur.Library.Blake3.hashModel bytes`
(and `Blake3.Pure.digest bytes` for `NativeInput bytes`). -/
theorem evalExpr_blake3HashFieldDigest32_stream_sound
    {world : World F} (hb3 : Blake3Contracts world)
    {bs : String} {dOut : WitnessIO.DigestWordsDesc} {isObjs : List Bool}
    {bytes : List UInt8} {vBs : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (hStream : Stream h bytes vBs)
    (ev : EvalExpr world [] [(bs, vBs)]
      (qualifyExprF F (wrapFieldDigest32Result dOut isObjs (callE "Blake3::hash" [vE bs]))) h r h') :
    Heap.Extends h h' ∧
    FieldDigest32StructVal F dOut isObjs (Aiur.Library.Blake3.hashModel bytes) r ∧
    (Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) := by
  have hRes := evalExpr_wrapFieldDigest32Result_inv hb3
    (H := fun h1 => Heap.Extends h h1 ∧
      (Blake3.Pure.NativeInput bytes →
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes))
    (cv := Aiur.Library.Blake3.hashModel bytes) ev (fun r0 h2 evR => by
      have hB3Hash : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
        hB3Hash] at evR
      obtain ⟨vArg, hm, evArg, hcal⟩ := evalExpr_call1_inv evR
      obtain ⟨hvArg, rfl⟩ := evalExpr_var_eq (v := vBs) (by simp) evArg
      rw [hvArg] at hcal
      obtain ⟨ext, rfl⟩ := hb3.hash hStream hcal
      exact ⟨rfl, ext, fun hnat => (hb3.hash_digest hStream hnat hcal).2.2⟩)
  exact ⟨hRes.2.1, hRes.1, hRes.2.2⟩

/-- **Certified backward soundness for `.field`-word `blake3.hash` on `DataByteList` inputs**
(`Prog::D<id>`): composes `WitnessIO.dataByteListToStream_sound`, `Blake3Contracts.hash`,
and `evalExpr_wrapFieldDigest32Result_inv`. -/
theorem evalExpr_blake3HashFieldDigest32_dataByteList_sound
    {world : World F} (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {bs : String} {dIn : DataByteListDesc}
    {dOut : WitnessIO.DigestWordsDesc} {isObjs : List Bool}
    (hNoCol : hasDoubleColon dIn.enumName.toList = false)
    (hNoColFn : hasDoubleColon (dataByteListToStreamName dIn).toList = false)
    (hAdapFn : WorldHasFn world (qualified (dataByteListToStreamName dIn)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody dIn)))
    {bytes : List UInt8} {vBs : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (hBL : DataByteListRel (qualified dIn.enumName) dIn.nilCtor dIn.consCtor h bytes vBs)
    (ev : EvalExpr world [] [(bs, vBs)]
      (qualifyExprF F (wrapFieldDigest32Result dOut isObjs
        (callE "Blake3::hash" [callE (dataByteListToStreamName dIn) [vE bs]]))) h r h') :
    Heap.Extends h h' ∧
    FieldDigest32StructVal F dOut isObjs (Aiur.Library.Blake3.hashModel bytes) r ∧
    (Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) := by
  have hRes := evalExpr_wrapFieldDigest32Result_inv hb3
    (H := fun h1 => Heap.Extends h h1 ∧
      (Blake3.Pure.NativeInput bytes →
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes))
    (cv := Aiur.Library.Blake3.hashModel bytes) ev (fun r0 h2 evR => by
      have hB3Hash : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
      have hQAdap : qualifyName (dataByteListToStreamName dIn) =
          qualified (dataByteListToStreamName dIn) := by
        simp [qualifyName, hNoColFn]
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
        hB3Hash, hQAdap] at evR
      obtain ⟨vStream, hm1, evAdap, hcalHash⟩ := evalExpr_call1_inv evR
      obtain ⟨vArg, hm0, evArg, hcalAdap⟩ := evalExpr_call1_inv evAdap
      obtain ⟨hvArg, rfl⟩ := evalExpr_var_eq (v := vBs) (by simp) evArg
      rw [hvArg] at hcalAdap
      obtain ⟨ext1, hStream⟩ := dataByteListToStream_sound hix hInj hNoCol hNoColFn hAdapFn hBL hcalAdap
      have hStreamB3 : Stream hm1 bytes vStream := hStream
      obtain ⟨ext2, rfl⟩ := hb3.hash hStreamB3 hcalHash
      exact ⟨rfl, ext1.trans ext2, fun hnat => (hb3.hash_digest hStreamB3 hnat hcalHash).2.2⟩)
  exact ⟨hRes.2.1, hRes.1, hRes.2.2⟩

private theorem matchPattern_u32FieldOrObj {world : World F} {h : Heap F}
    (isObj : Bool) (nm : String) (w : UInt32) :
    world.matchPattern [] h
      (qualifyPatF F (if isObj then Lower.pN (.bind nm) else .bind nm))
      (u32FieldOrObj F isObj w) =
      .ok (some [(nm, .field (w.toNat : F))]) := by
  cases isObj with
  | false =>
    simp [u32FieldOrObj, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith, pure, Except.pure]
  | true =>
    have hObjNoCol : hasDoubleColon Lower.objName.toList = false := rfl
    have hq : qualifyPatF F (Lower.pN (.bind nm)) =
        .construct (.named (qualified Lower.objName) []) "N" [.bind nm] := by
      simp only [Lower.pN, Lower.objTy, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
        Lower.qualifyTy, List.map, qualifyName, hObjNoCol, Bool.false_eq_true, ↓reduceIte]
    simp only [↓reduceIte, hq, u32FieldOrObj, World.matchPattern, matchPatternWith,
      constructorName_named_nil, matchListWith_attach, List.length_cons, List.length_nil,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      matchListWith, bind, Except.bind, pure, Except.pure, List.append_nil]

private theorem matchListWith_fieldWords {world : World F} {h : Heap F}
    (isObjs : List Bool) (pfx : String) (n : Nat) (vec : Vector UInt32 n) :
    ∀ (is : List Nat), (∀ i ∈ is, i < n) →
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        (is.map fun i =>
          qualifyPatF F (if isObjs.getD i false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits i)))
          else .bind (pfx ++ String.ofList (Lower.natDigits i))))
        (is.map fun i =>
          if hi : i < n then u32FieldOrObj F (isObjs.getD i false) vec[i] else .tuple []) =
        .ok (some (is.map fun i =>
          (pfx ++ String.ofList (Lower.natDigits i),
            if hi : i < n then .field (vec[i].toNat : F) else .tuple [])))
  | [], _ => rfl
  | i :: rest, hlt => by
    have hi : i < n := hlt i List.mem_cons_self
    have hrest := matchListWith_fieldWords (world := world) (h := h) isObjs pfx n vec rest
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
    have hm1 := matchPattern_u32FieldOrObj (world := world) (h := h)
      (isObjs.getD i false) (pfx ++ String.ofList (Lower.natDigits i)) vec[i]
    simp only [World.matchPattern] at hm1
    simp only [List.map_cons, hi, ↓reduceDIte, matchListWith, hm1, hrest,
      bind, Except.bind, pure, Except.pure, List.cons_append, List.nil_append]

private theorem matchPattern_fieldWordsStructPat {world : World F} {h : Heap F}
    {s : FieldWordsStructSpec} {pfx : String} {n : Nat} {vec : Vector UInt32 n} :
    world.matchPattern [] h (qualifyPatF F (fieldWordsStructPat s pfx n))
      (.construct (qualifyName s.enumName) s.mkCtor
        ((List.range n).map fun i =>
          if hi : i < n then u32FieldOrObj F (s.isObjs.getD i false) vec[i] else .tuple [])) =
      .ok (some (((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).zip
        (List.ofFn fun k : Fin n => .field (vec[k].toNat : F)))) := by
  have hpat : qualifyPatF F (fieldWordsStructPat s pfx n) =
      .construct (.named (qualifyName s.enumName) []) s.mkCtor
        ((List.range n).map fun i =>
          qualifyPatF F (if s.isObjs.getD i false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits i)))
          else .bind (pfx ++ String.ofList (Lower.natDigits i)))) := by
    simp [fieldWordsStructPat, qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
      List.map_map, Function.comp_def]
  rw [hpat]
  simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, matchListWith_attach,
    List.length_map, List.length_range, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [matchListWith_fieldWords s.isObjs pfx n vec (List.range n) (fun _ hi => List.mem_range.mp hi)]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hilt : i < n := by simp at h1; exact h1
    simp [hilt]

private theorem evalExpr_u32FromField_var_inv {world : World F}
    (hU32Inj : U32.Compatible F)
    (hu32ff : ∀ v h r h', EvalFn world "UInt32::from_field" [v] h r h' →
      ∃ n, n < U32.base ∧ v = .field (n : F) ∧ TypedWorld.isU32Word n r ∧ h' = h)
    {locals : Environment F Nat} {nm : String} {w : UInt32}
    {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == nm) = some (nm, .field (w.toNat : F)))
    (ev : EvalExpr world [] locals (.call "UInt32::from_field" (some []) [.var nm]) h r h') :
    r = wv w ∧ h' = h := by
  obtain ⟨varg, hm, eVar, hcal⟩ := evalExpr_call1_inv ev
  obtain ⟨hvarg, rfl⟩ := evalExpr_var_eq (v := .field (w.toNat : F)) hlook eVar
  rw [hvarg] at hcal
  obtain ⟨n, hnLt, hEqF, hWord, rfl⟩ := hu32ff _ _ _ _ hcal
  have hwMem : w.toNat ∈ Set.Iio (3 * U32.base) := by
    change w.toNat < 3 * U32.base
    have hlt : w.toNat < U32.base := w.toNat_lt
    omega
  have hnMem : n ∈ Set.Iio (3 * U32.base) := by
    change n < 3 * U32.base
    omega
  have hnEq : w.toNat = n :=
    hU32Inj hwMem hnMem (Value.field.inj hEqF)
  subst hnEq
  exact ⟨isU32Word_eq_wv hWord, rfl⟩

/-- **Certified backward soundness of `blake3CompressFieldStructBody`**:
evaluates 6-argument `blake3.compress` on `.field`/boxed-`Obj` `Digest32`/`Block16`/scalars
via `UInt32::from_field`, `UInt32::to_bytes`, 5-argument `Blake3::compress`, and `Blake3::pack_digest`,
matching `Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl` identically. -/
theorem evalExpr_blake3CompressFieldStructBody_sound
    {world : World F} (hU32Inj : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    (hu32ff : ∀ v h r h', EvalFn world "UInt32::from_field" [v] h r h' →
      ∃ n, n < U32.base ∧ v = .field (n : F) ∧ TypedWorld.isU32Word n r ∧ h' = h)
    {sCv sM : FieldWordsStructSpec}
    {dOut : WitnessIO.DigestWordsDesc} {outIsObjs : List Bool}
    {cv m ctrLo ctrHi blockLen flags : String}
    {loIsObj hiIsObj lenIsObj flIsObj : Bool}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue F}
    (hCv : FieldDigest32StructVal F { enumName := sCv.enumName, mkCtor := sCv.mkCtor } sCv.isObjs cvV vCv)
    (hM : FieldBlock16StructVal F sM mV vM)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [(cv, vCv), (m, vM),
       (ctrLo, u32FieldOrObj F loIsObj lo), (ctrHi, u32FieldOrObj F hiIsObj hi),
       (blockLen, u32FieldOrObj F lenIsObj len), (flags, u32FieldOrObj F flIsObj fl)]
      (qualifyExprF F (blake3CompressFieldStructBody sCv sM dOut outIsObjs
        cv m ctrLo ctrHi blockLen flags loIsObj hiIsObj lenIsObj flIsObj))
      h r h') :
    FieldDigest32StructVal F dOut outIsObjs
      (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h := by
  have hb3 : Blake3Contracts world := Blake3Contracts.ofLibraryWorld hU32Inj lib
  have hCvEq : vCv = .construct (qualifyName sCv.enumName) sCv.mkCtor
      ((List.range 8).map fun i =>
        if hi : i < 8 then u32FieldOrObj F (sCv.isObjs.getD i false) cvV[i] else .tuple []) := by
    rw [hCv]; rfl
  subst hCvEq; subst hM
  set cvList : List (SourceValue F) := List.ofFn fun k : Fin 8 => .field (cvV[k].toNat : F)
  set mList : List (SourceValue F) := List.ofFn fun k : Fin 16 => .field (mV[k].toNat : F)
  set vCv0 : SourceValue F := .construct (qualifyName sCv.enumName) sCv.mkCtor
      ((List.range 8).map fun i =>
        if hi : i < 8 then u32FieldOrObj F (sCv.isObjs.getD i false) cvV[i] else .tuple [])
  set vM0 : SourceValue F := .construct (qualifyName sM.enumName) sM.mkCtor
      ((List.range 16).map fun i =>
        if hi : i < 16 then u32FieldOrObj F (sM.isObjs.getD i false) mV[i] else .tuple [])
  set loc0 : Environment F Nat :=
    [(cv, vCv0), (m, vM0),
     (ctrLo, u32FieldOrObj F loIsObj lo), (ctrHi, u32FieldOrObj F hiIsObj hi),
     (blockLen, u32FieldOrObj F lenIsObj len), (flags, u32FieldOrObj F flIsObj fl)]
  have hloc0 : ∀ {i : Nat} (hidx : i < 6),
      loc0.find? (·.1 == [cv, m, ctrLo, ctrHi, blockLen, flags][i]) =
        some ([cv, m, ctrLo, ctrHi, blockLen, flags][i],
          [vCv0, vM0, u32FieldOrObj F loIsObj lo, u32FieldOrObj F hiIsObj hi,
           u32FieldOrObj F lenIsObj len, u32FieldOrObj F flIsObj fl][i]) :=
    fun hidx => find?_zip_nodup (vs :=
          [vCv0, vM0, u32FieldOrObj F loIsObj lo, u32FieldOrObj F hiIsObj hi,
           u32FieldOrObj F lenIsObj len, u32FieldOrObj F flIsObj fl]) hnd rfl hidx
  unfold blake3CompressFieldStructBody at ev
  simp only [vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | letValue evTup hm evLob =>
    cases evTup with
    | tuple hargs =>
      cases hargs with | cons eCv t0 =>
      cases t0 with | cons eM t1 =>
      cases t1 with | cons eLo t2 =>
      cases t2 with | cons eHi t3 =>
      cases t3 with | cons eLen t4 =>
      cases t4 with | cons eFl t5 =>
      cases t5
      obtain ⟨hv0, hh0⟩ := evalExpr_var_eq (hloc0 (i := 0) (by decide)) eCv
      obtain ⟨hv1, hh1⟩ := evalExpr_var_eq (hloc0 (i := 1) (by decide)) eM
      obtain ⟨hv2, hh2⟩ := evalExpr_var_eq (hloc0 (i := 2) (by decide)) eLo
      obtain ⟨hv3, hh3⟩ := evalExpr_var_eq (hloc0 (i := 3) (by decide)) eHi
      obtain ⟨hv4, hh4⟩ := evalExpr_var_eq (hloc0 (i := 4) (by decide)) eLen
      obtain ⟨hv5, hh5⟩ := evalExpr_var_eq (hloc0 (i := 5) (by decide)) eFl
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hv0 hv1 hv2 hv3 hv4 hv5
      rw [hh0] at hh1; rw [hh1] at hh2; rw [hh2] at hh3; rw [hh3] at hh4; rw [hh4] at hh5
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hh5] at hm
      rw [hh5] at evLob
      have hmCv := matchPattern_fieldWordsStructPat (world := world) (h := h) (s := sCv) (pfx := "_b3_c")
        (n := 8) (vec := cvV)
      have hmM := matchPattern_fieldWordsStructPat (world := world) (h := h) (s := sM) (pfx := "_b3_m")
        (n := 16) (vec := mV)
      have hmLo := matchPattern_u32FieldOrObj (world := world) (h := h) loIsObj "_b3_lo" lo
      have hmHi := matchPattern_u32FieldOrObj (world := world) (h := h) hiIsObj "_b3_hi" hi
      have hmLen := matchPattern_u32FieldOrObj (world := world) (h := h) lenIsObj "_b3_len" len
      have hmFl := matchPattern_u32FieldOrObj (world := world) (h := h) flIsObj "_b3_fl" fl
      simp only [World.matchPattern, matchPatternWith, matchListWith_attach,
        List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        matchListWith, bind, Except.bind, pure, Except.pure] at hm
      simp only [World.matchPattern, qualifyPatF] at hmCv hmM hmLo hmHi hmLen hmFl
      rw [hmCv, hmM, hmLo, hmHi, hmLen, hmFl] at hm
      simp only [List.append_nil, Except.ok.injEq, Option.some.injEq] at hm
      subst hm
      set cvBinds := ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)).zip cvList
      set mBinds := ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)).zip mList
      set scBinds : Environment F Nat :=
        [("_b3_lo", .field (lo.toNat : F)), ("_b3_hi", .field (hi.toNat : F)),
         ("_b3_len", .field (len.toNat : F)), ("_b3_fl", .field (fl.toNat : F))]
      set locBase : Environment F Nat := (cvBinds ++ (mBinds ++ scBinds)) ++ loc0
      have hLookScBase : ∀ (k : String) (v : SourceValue F),
          k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"] →
          scBinds.find? (·.1 == k) = some (k, v) →
          locBase.find? (·.1 == k) = some (k, v) := by
        intro k v hk hsc
        simp only [locBase, List.append_assoc]
        rw [find?_append_right (fun p hp => b3scalars_ne_b3c _ hk p.1 (List.of_mem_zip hp).1)]
        rw [find?_append_right (fun p hp => b3scalars_ne_b3m _ hk p.1 (List.of_mem_zip hp).1)]
        exact find?_append_left hsc
      simp only [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map] at evLob
      have hU32TB : qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" := rfl
      have hU32FF : qualifyName "UInt32::from_field" = "UInt32::from_field" := rfl
      obtain ⟨vLob, h1, evLobCall, evHib⟩ := evalExpr_let_bind_inv evLob
      simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hU32TB, hU32FF] at evLobCall
      obtain ⟨vLoW, h1a, evLoW, calLob⟩ := evalExpr_call1_inv evLobCall
      obtain ⟨rfl, hh1a⟩ := evalExpr_u32FromField_var_inv hU32Inj hu32ff
        (hLookScBase "_b3_lo" (.field (lo.toNat : F)) (by simp) (by simp [scBinds])) evLoW
      rw [hh1a] at calLob
      obtain ⟨rfl, hh1⟩ := Blake3Spec.eval_u32_to_bytes lib calLob
      rw [hh1] at evHib
      obtain ⟨vHib, h2, evHibCall, evWrap⟩ := evalExpr_let_bind_inv evHib
      simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hU32TB, hU32FF] at evHibCall
      obtain ⟨vHiW, h2a, evHiW, calHib⟩ := evalExpr_call1_inv evHibCall
      obtain ⟨rfl, hh2a⟩ := evalExpr_u32FromField_var_inv hU32Inj hu32ff (by
        simp only [List.find?_cons]
        exact hLookScBase "_b3_hi" (.field (hi.toNat : F)) (by simp) (by simp [scBinds])) evHiW
      rw [hh2a] at calHib
      obtain ⟨rfl, hh2⟩ := Blake3Spec.eval_u32_to_bytes lib calHib
      rw [hh2] at evWrap
      refine evalExpr_wrapFieldDigest32Result_inv hb3 (H := (· = h))
        (cv := Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) evWrap ?_
      intro r0 h3 evComp
      set loc1 : Environment F Nat := ("_b3_hib", wv hi) :: ("_b3_lob", wv lo) :: locBase
      have hLookCv : ∀ (i : Nat) (hi8 : i < 8),
          loc1.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
            some ("_b3_c" ++ String.ofList (Lower.natDigits i), .field (cvV[i].toNat : F)) := by
        intro i hi8
        have hmem : "_b3_c" ++ String.ofList (Lower.natDigits i) ∈
            (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j) :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi8, rfl⟩
        have h1 : cvBinds.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
            some ("_b3_c" ++ String.ofList (Lower.natDigits i), .field (cvV[i].toNat : F)) := by
          have hz := find?_zip_nodup (ks := (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j))
            (vs := cvList) b3cNames_nodup (by simp [cvList]) (i := i) (by simp [hi8])
          have hget : cvList[i]'(by simp [cvList, hi8]) = .field (cvV[i].toNat : F) := by
            simp only [cvList, List.getElem_ofFn]; rfl
          simpa only [cvBinds, List.getElem_map, List.getElem_range, hget] using hz
        simp only [loc1, locBase, List.find?_cons, b3c_ne_hib _ hmem, b3c_ne_lob _ hmem,
          List.append_assoc]
        exact find?_append_left h1
      have hLookM : ∀ (i : Nat) (hi16 : i < 16),
          loc1.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
            some ("_b3_m" ++ String.ofList (Lower.natDigits i), .field (mV[i].toNat : F)) := by
        intro i hi16
        have hmem : "_b3_m" ++ String.ofList (Lower.natDigits i) ∈
            (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j) :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi16, rfl⟩
        have h1 : mBinds.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
            some ("_b3_m" ++ String.ofList (Lower.natDigits i), .field (mV[i].toNat : F)) := by
          have hz := find?_zip_nodup (ks := (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j))
            (vs := mList) b3mNames_nodup (by simp [mList]) (i := i) (by simp [hi16])
          have hget : mList[i]'(by simp [mList, hi16]) = .field (mV[i].toNat : F) := by
            simp only [mList, List.getElem_ofFn]; rfl
          simpa only [mBinds, List.getElem_map, List.getElem_range, hget] using hz
        simp only [loc1, locBase, List.find?_cons, b3m_ne_hib _ hmem, b3m_ne_lob _ hmem,
          List.append_assoc]
        rw [find?_append_right (fun p hp => b3m_ne_b3c _ hmem p.1 (List.of_mem_zip hp).1)]
        exact find?_append_left h1
      have hB3Comp : qualifyName "Blake3::compress" = "Blake3::compress" := rfl
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
        hB3Comp] at evComp
      obtain ⟨vCvOut, vMOut, vCtrOut, vLenOut, vFlOut, hc1, hc2, hc3, hc4, hcm,
        evCvArr, evMArr, evCtrArr, evLenVar, evFlVar, hcal⟩ :=
        Blake3Spec.evalExpr_call5_inv evComp
      cases evCvArr with
      | array hCvOut =>
        simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map,
          List.map, hU32FF] at hCvOut
        obtain ⟨hvCvOut, hhc1⟩ := evalArgs_map_inv (List.range 8)
          (f := fun i => .call "UInt32::from_field" (some []) [.var ("_b3_c" ++ String.ofList (Lower.natDigits i))])
          (g := fun i => if hi8 : i < 8 then wv cvV[i] else .tuple [])
          (fun i hi8 _ _ _ evi => by
            have hilt : i < 8 := List.mem_range.mp hi8
            simp only [hilt, ↓reduceDIte]
            exact evalExpr_u32FromField_var_inv hU32Inj hu32ff (hLookCv i hilt) evi) hCvOut
        rw [hhc1] at evMArr
        cases evMArr with
        | array hMOut =>
          simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map,
            List.map, hU32FF] at hMOut
          obtain ⟨hvMOut, hhc2⟩ := evalArgs_map_inv (List.range 16)
            (f := fun i => .call "UInt32::from_field" (some []) [.var ("_b3_m" ++ String.ofList (Lower.natDigits i))])
            (g := fun i => if hi16 : i < 16 then wv mV[i] else .tuple [])
            (fun i hi16 _ _ _ evi => by
              have hilt : i < 16 := List.mem_range.mp hi16
              simp only [hilt, ↓reduceDIte]
              exact evalExpr_u32FromField_var_inv hU32Inj hu32ff (hLookM i hilt) evi) hMOut
          rw [hhc2] at evCtrArr
          cases evCtrArr with
          | array hCtrOut =>
            simp only [List.map_append] at hCtrOut
            obtain ⟨vLoB, vHiB, hmidC, hvCtrEq, hLoB, hHiB⟩ := evalArgs_append_inv hCtrOut
            have hLoB' : EvalArgs world [] loc1
                ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
                h vLoB hmidC := by
              simpa only [loc1, locBase, scBinds, List.cons_append, List.nil_append,
                List.map_cons, List.map_nil, qualifyExpr, Aiur.Generic.Expr.map] using hLoB
            obtain ⟨hvLoB, hhmidC⟩ := evalArgs_map_inv [0, 1, 2, 3]
              (f := fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
              (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes lo)[i] else .tuple [])
              (fun i hmemI _ _ _ evi => by
                obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
                obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) lo) (by simp [loc1]) evt
                rw [hvt] at hpr
                rcases List.mem_cons.mp hmemI with rfl | hmemI
                · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                · rcases List.mem_cons.mp hmemI with rfl | hmemI
                  · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                  · rcases List.mem_cons.mp hmemI with rfl | hmemI
                    · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                    · rcases List.mem_cons.mp hmemI with rfl | hmemI
                      · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                      · cases hmemI) hLoB'
            rw [hhmidC] at hHiB
            have hHiB' : EvalArgs world [] loc1
                ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_hib") i)
                h vHiB hc3 := by
              simpa only [loc1, locBase, scBinds, List.cons_append, List.nil_append,
                List.map_cons, List.map_nil, qualifyExpr, Aiur.Generic.Expr.map] using hHiB
            obtain ⟨hvHiB, hhc3⟩ := evalArgs_map_inv [0, 1, 2, 3]
              (f := fun i => Aiur.Generic.Expr.index (.var "_b3_hib") i)
              (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes hi)[i] else .tuple [])
              (fun i hmemI _ _ _ evi => by
                obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
                obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) hi) (by simp [loc1]) evt
                rw [hvt] at hpr
                rcases List.mem_cons.mp hmemI with rfl | hmemI
                · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                · rcases List.mem_cons.mp hmemI with rfl | hmemI
                  · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                  · rcases List.mem_cons.mp hmemI with rfl | hmemI
                    · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                    · rcases List.mem_cons.mp hmemI with rfl | hmemI
                      · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                      · cases hmemI) hHiB'
            rw [hhc3] at evLenVar
            obtain ⟨rfl, hhc4⟩ := evalExpr_var_eq (by
              simp only [List.find?_cons]
              exact hLookScBase "_b3_len" (.field (len.toNat : F)) (by simp) (by simp [scBinds])) evLenVar
            rw [hhc4] at evFlVar
            obtain ⟨rfl, hhcm⟩ := evalExpr_var_eq (by
              simp only [List.find?_cons]
              exact hLookScBase "_b3_fl" (.field (fl.toNat : F)) (by simp) (by simp [scBinds])) evFlVar
            rw [hhcm] at hcal
            rw [hvCvOut, hvMOut, hvCtrEq, hvLoB, hvHiB] at hcal
            have hCvEq : Value.tuple
                ((List.range 8).map fun i => if hi8 : i < 8 then wv (F := F) cvV[i] else .tuple []) =
                vecV cvV := by
              simp only [vecV]; rfl
            have hMEq : Value.tuple
                ((List.range 16).map fun i => if hi16 : i < 16 then wv (F := F) mV[i] else .tuple []) =
                vecV mV := by
              simp only [vecV]; rfl
            rw [hCvEq, hMEq, u64v_of_lo_hi] at hcal
            exact eval_compress_u32_sound hU32Inj lib hcal

/-- **Certified function-body backward soundness for `.field`-word `compressionOpBody (.blake3 .compress)`**:
connects the Goldilocks `.field`/boxed-`Obj` lowering of 6-argument `blake3.compress` directly
to `Blake3.Pure.compress` via `UInt32::from_field`, `UInt32::to_bytes`, 5-argument
`Blake3::compress`, and `Blake3::pack_digest`. -/
theorem evalExpr_compressionOpBody_blake3_compress_field_sound
    {world : World F} (hU32Inj : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    (hu32ff : ∀ v h r h', EvalFn world "UInt32::from_field" [v] h r h' →
      ∃ n, n < U32.base ∧ v = .field (n : F) ∧ TypedWorld.isU32Word n r ∧ h' = h)
    {enums : List Aiur.Generic.EnumDecl}
    {cv m ctrLo ctrHi blockLen flags : String}
    {cvTy mTy tLo tHi tLen tFl resultTy : Lower.Ty}
    {sCv sM : FieldWordsStructSpec}
    {dOut : WitnessIO.DigestWordsDesc} {outIsObjs : List Bool}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    (htLo : tLo = .field ∨ tLo = Lower.objTy)
    (htHi : tHi = .field ∨ tHi = Lower.objTy)
    (htLen : tLen = .field ∨ tLen = Lower.objTy)
    (htFl : tFl = .field ∨ tFl = Lower.objTy)
    (hCvSpec : findFieldWordsStructSpec enums 8 cvTy = some sCv)
    (hMSpec : findFieldWordsStructSpec enums 16 mTy = some sM)
    (hOutSpec : findDigestWordsSpec enums resultTy = some (dOut, outIsObjs))
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .compress)
      [(cv, cvTy), (m, mTy), (ctrLo, tLo), (ctrHi, tHi), (blockLen, tLen), (flags, tFl)]
      resultTy enums = some body)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue F}
    (hCv : FieldDigest32StructVal F { enumName := sCv.enumName, mkCtor := sCv.mkCtor } sCv.isObjs cvV vCv)
    (hM : FieldBlock16StructVal F sM mV vM)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [(cv, vCv), (m, vM),
       (ctrLo, u32FieldOrObj F (tLo == Lower.objTy) lo),
       (ctrHi, u32FieldOrObj F (tHi == Lower.objTy) hi),
       (blockLen, u32FieldOrObj F (tLen == Lower.objTy) len),
       (flags, u32FieldOrObj F (tFl == Lower.objTy) fl)]
      (qualifyExprF F body) h r h') :
    FieldDigest32StructVal F dOut outIsObjs
      (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h := by
  have hNotU32 : ∀ {t : Lower.Ty}, t = .field ∨ t = Lower.objTy → (t == TypedRep.u32Ty) = false := by
    intro t ht
    rcases ht with rfl | rfl
    · exact beq_false_of_ne (by simp [TypedRep.u32Ty])
    · exact beq_false_of_ne (by simp [Lower.objTy, Lower.objName, TypedRep.u32Ty])
  have hIsScalar : ∀ {t : Lower.Ty}, t = .field ∨ t = Lower.objTy → (t == .field || t == Lower.objTy) = true := by
    intro t ht
    rcases ht with rfl | rfl <;> simp
  simp only [compressionOpBody, hNotU32 htLo, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hIsScalar htLo, hIsScalar htHi, hIsScalar htLen, hIsScalar htFl, Bool.and_self,
    hCvSpec, hMSpec, hOutSpec, Option.some.injEq] at hbody
  subst hbody
  exact evalExpr_blake3CompressFieldStructBody_sound hU32Inj lib hu32ff hnd hCv hM ev

end FieldWordBlake3Soundness

/-! ## Section 3d: Certified 2-Argument `blake3.mmcs_compress` Soundness -/

section MmcsCompressSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Pack a 32-byte `Blake3.Pure.Digest` into an 8-word `Blake3.Pure.CV` (little-endian). -/
def cvOfDigest (d : Blake3.Pure.Digest) : Blake3.Pure.CV :=
  Vector.ofFn fun i : Fin 8 =>
    Aiur.Library.Blake3.wordOfBytes
      d[4 * i.val] d[4 * i.val + 1] d[4 * i.val + 2] d[4 * i.val + 3]

/-- Unpacking `cvOfDigest d` via `Blake3.Pure.cvBytes` recovers `d` byte-for-byte. -/
theorem cvBytes_cvOfDigest (d : Blake3.Pure.Digest) :
    Blake3.Pure.cvBytes (cvOfDigest d) = d := by
  ext i hi
  simp only [Blake3.Pure.cvBytes, cvOfDigest, Vector.getElem_ofFn,
    Aiur.Library.Blake3.wordBytes_wordOfBytes]
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have heq : 4 * (i / 4) = i := by omega
    simp [hm, heq]
  · have heq : 4 * (i / 4) + 1 = i := by omega
    simp [hm, heq]
  · have heq : 4 * (i / 4) + 2 = i := by omega
    simp [hm, heq]
  · have heq : 4 * (i / 4) + 3 = i := by omega
    simp [hm, heq]

/-- Exact source-value encoding of a nominal 4×8-byte `DigestBytes` struct enum. -/
def DigestBytesStructVal (F : Type) [NatCast F]
    (s : DigestBytesStructSpec) (d : Blake3.Pure.Digest) (v : SourceValue F) : Prop :=
  v = .construct (qualifyName s.enumName) s.mkCtor
        ((List.range 4).map fun w =>
          .construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              let fVal : SourceValue F :=
                if h : 8 * w + j < 32 then .field ((d[8 * w + j].toNat : Nat) : F) else .tuple []
              if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal))

private theorem matchListWith_u64Bytes_inv {world : World F} {h : Heap F}
    {isObjs : List Bool} {pfx : String} {w : Nat} :
    ∀ (js : List Nat) (vs : List (SourceValue F)) (bs : Environment F Nat),
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        (js.map fun j =>
          qualifyPatF F (if isObjs.getD j false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
          else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j)))))
        vs = .ok (some bs) →
      ∃ xs : List (SourceValue F),
        xs.length = js.length ∧
        bs = (js.map fun j => pfx ++ String.ofList (Lower.natDigits (8 * w + j))).zip xs ∧
        vs = (js.zip xs).map fun p =>
          if isObjs.getD p.1 false then .construct (qualified Lower.objName) "N" [p.2] else p.2
  | [], vs, bs, hm => by
    cases vs with
    | nil =>
      simp only [List.map_nil, matchListWith, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq] at hm
      exact ⟨[], rfl, hm.symm, rfl⟩
    | cons _ _ => simp [matchListWith] at hm
  | j :: rest, vs, bs, hm => by
    cases vs with
    | nil => simp [matchListWith] at hm
    | cons v vrest =>
      simp only [List.map_cons, matchListWith, bind, Except.bind] at hm
      cases hm1 : matchPatternWith world.constant world.constDepth [] h
          (qualifyPatF F (if isObjs.getD j false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
          else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))) v with
      | error e => rw [hm1] at hm; cases hm
      | ok o1 =>
        rw [hm1] at hm
        cases o1 with
        | none => cases hm
        | some b1 =>
          obtain ⟨x, rfl, rfl⟩ := matchPattern_fieldOrObj_inv (world := world) (h := h) hm1
          cases hm2 : matchListWith
              (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
              (rest.map fun j =>
                qualifyPatF F (if isObjs.getD j false then
                  Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
                else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))) vrest with
          | error e => rw [hm2] at hm; cases hm
          | ok o2 =>
            rw [hm2] at hm
            cases o2 with
            | none => cases hm
            | some b2 =>
              simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
              obtain ⟨xs, hlen, rfl, rfl⟩ := matchListWith_u64Bytes_inv rest vrest b2 hm2
              refine ⟨x :: xs, by simp [hlen], ?_, rfl⟩
              rw [← hm]; rfl

private theorem matchPattern_u64BytesStruct_inv {world : World F} {h : Heap F}
    {s : DigestBytesStructSpec} {pfx : String} {w : Nat}
    {v : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h
      (qualifyPatF F (.construct (.named s.u64Desc.enumName []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let nm := pfx ++ String.ofList (Lower.natDigits (8 * w + j))
          if s.u64IsObjs.getD j false then Lower.pN (.bind nm) else .bind nm)))
      v = .ok (some bs)) :
    ∃ xs : List (SourceValue F),
      xs.length = 8 ∧
      bs = ((List.range 8).map fun j => pfx ++ String.ofList (Lower.natDigits (8 * w + j))).zip xs ∧
      v = .construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let fVal := xs.getD j (.tuple [])
          if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal) := by
  have hq : qualifyPatF F (.construct (.named s.u64Desc.enumName []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let nm := pfx ++ String.ofList (Lower.natDigits (8 * w + j))
          if s.u64IsObjs.getD j false then Lower.pN (.bind nm) else .bind nm)) =
      .construct (.named (qualifyName s.u64Desc.enumName) []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          qualifyPatF F (if s.u64IsObjs.getD j false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
          else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))) := by
    simp [qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
      List.map_map, Function.comp_def]
  rw [hq] at hm
  simp only [World.matchPattern] at hm
  cases v with
  | field _ | tuple _ | ptr _ _ => simp [matchPatternWith] at hm
  | construct nm' ctor' vs' =>
    simp only [matchPatternWith, constructorName_named_nil, matchListWith_attach, List.length_map,
      List.length_range] at hm
    split at hm
    · cases hm
    · next hne =>
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hne
      obtain ⟨⟨rfl, rfl⟩, _⟩ := hne
      obtain ⟨xs, hlen, rfl, rfl⟩ := matchListWith_u64Bytes_inv (List.range 8) vs' bs hm
      simp only [List.length_range] at hlen
      refine ⟨xs, hlen, rfl, congrArg (Value.construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor) ?_⟩
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 _
        have hi : i < 8 := by simp [hlen] at h1; exact h1
        simp [hi, List.getD_eq_getElem?_getD, hlen]

private theorem matchPattern_digestBytesStructPat_inv {world : World F} {h : Heap F}
    {s : DigestBytesStructSpec} {pfx : String} {v : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (qualifyPatF F (digestBytesStructPat s pfx)) v = .ok (some bs)) :
    ∃ vals : List (SourceValue F),
      vals.length = 32 ∧
      bs = ((List.range 32).map fun i => pfx ++ String.ofList (Lower.natDigits i)).zip vals ∧
      v = .construct (qualifyName s.enumName) s.mkCtor
        ((List.range 4).map fun w =>
          .construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              let fVal := vals.getD (8 * w + j) (.tuple [])
              if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal)) := by
  have hq : qualifyPatF F (digestBytesStructPat s pfx) =
      .construct (.named (qualifyName s.enumName) []) s.mkCtor
        ((List.range 4).map fun w =>
          qualifyPatF F (.construct (.named s.u64Desc.enumName []) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              let nm := pfx ++ String.ofList (Lower.natDigits (8 * w + j))
              if s.u64IsObjs.getD j false then Lower.pN (.bind nm) else .bind nm))) := by
    simp [digestBytesStructPat, qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
      List.map_map, Function.comp_def]
  rw [hq] at hm
  simp only [World.matchPattern] at hm
  cases v with
  | field _ | tuple _ | ptr _ _ => simp [matchPatternWith] at hm
  | construct nm' ctor' vs' =>
    simp only [matchPatternWith, constructorName_named_nil, matchListWith_attach, List.length_map,
      List.length_range] at hm
    split at hm
    · cases hm
    · next hne =>
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hne
      obtain ⟨⟨rfl, rfl⟩, hlen4⟩ := hne
      rcases vs' with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
      all_goals try (simp at hlen4; done)
      have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
      rw [hr4] at hm
      simp only [List.map_cons, List.map_nil, matchListWith, bind, Except.bind] at hm
      cases h0 : matchPatternWith world.constant world.constDepth [] h _ v0 with
      | error _ => rw [h0] at hm; cases hm
      | ok o0 =>
        rw [h0] at hm; cases o0 with | none => cases hm | some b0 =>
        obtain ⟨x0, hl0, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h0
        cases h1 : matchPatternWith world.constant world.constDepth [] h _ v1 with
        | error _ => rw [h1] at hm; cases hm
        | ok o1 =>
          rw [h1] at hm; cases o1 with | none => cases hm | some b1 =>
          obtain ⟨x1, hl1, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h1
          cases h2 : matchPatternWith world.constant world.constDepth [] h _ v2 with
          | error _ => rw [h2] at hm; cases hm
          | ok o2 =>
            rw [h2] at hm; cases o2 with | none => cases hm | some b2 =>
            obtain ⟨x2, hl2, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h2
            cases h3 : matchPatternWith world.constant world.constDepth [] h _ v3 with
            | error _ => rw [h3] at hm; cases hm
            | ok o3 =>
              rw [h3] at hm; cases o3 with | none => cases hm | some b3 =>
              obtain ⟨x3, hl3, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h3
              simp only [pure, Except.pure, List.append_nil, Except.ok.injEq,
                Option.some.injEq] at hm
              refine ⟨x0 ++ (x1 ++ (x2 ++ x3)), by simp [hl0, hl1, hl2, hl3], ?_, ?_⟩
              · rw [← hm]
                apply List.ext_getElem
                · simp [hl0, hl1, hl2, hl3]
                · intro i hi1 _
                  simp only [List.length_append, List.length_zip, List.length_map,
                    List.length_range, hl0, hl1, hl2, hl3] at hi1
                  have hlt : i < 32 := by omega
                  simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
                  by_cases c0 : i < 8
                  · rw [List.getElem_append_left (by simp [hl0]; omega),
                        List.getElem_append_left (by omega)]
                    simp
                  · by_cases c1 : i < 16
                    · rw [List.getElem_append_right (by simp [hl0]; omega),
                          List.getElem_append_left (by simp [hl0, hl1]; omega),
                          List.getElem_append_right (by omega),
                          List.getElem_append_left (by omega)]
                      simp [hl0, show 8 + (i - 8) = i by omega]
                    · by_cases c2 : i < 24
                      · rw [List.getElem_append_right (by simp [hl0]; omega),
                            List.getElem_append_right (by simp [hl0, hl1]; omega),
                            List.getElem_append_left (by simp [hl0, hl1, hl2]; omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_left (by omega)]
                        simp [hl0, hl1, show 16 + (i - 8 - 8) = i by omega]
                      · rw [List.getElem_append_right (by simp [hl0]; omega),
                            List.getElem_append_right (by simp [hl0, hl1]; omega),
                            List.getElem_append_right (by simp [hl0, hl1, hl2]; omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_right (by omega)]
                        simp [hl0, hl1, hl2, show 24 + (i - 8 - 8 - 8) = i by omega]
              · rw [hr4]
                simp only [List.map_cons, List.map_nil]
                congr 1
                have hget : ∀ (k : Nat) (hk : k < 8),
                    (x0 ++ (x1 ++ (x2 ++ x3)))[k]?.getD (.tuple []) = x0[k]?.getD (.tuple []) ∧
                    (x0 ++ (x1 ++ (x2 ++ x3)))[8 + k]?.getD (.tuple []) = x1[k]?.getD (.tuple []) ∧
                    (x0 ++ (x1 ++ (x2 ++ x3)))[16 + k]?.getD (.tuple []) = x2[k]?.getD (.tuple []) ∧
                    (x0 ++ (x1 ++ (x2 ++ x3)))[24 + k]?.getD (.tuple []) = x3[k]?.getD (.tuple []) := by
                  intro k hk
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [List.getElem?_append_left (by omega)]
                  · rw [List.getElem?_append_right (by omega),
                        List.getElem?_append_left (by omega)]
                    simp [hl0]
                  · rw [List.getElem?_append_right (by omega),
                        List.getElem?_append_right (by omega),
                        List.getElem?_append_left (by omega)]
                    simp [hl0, hl1, show 16 + k - 8 - 8 = k by omega]
                  · rw [List.getElem?_append_right (by omega),
                        List.getElem?_append_right (by omega),
                        List.getElem?_append_right (by omega)]
                    simp [hl0, hl1, hl2, show 24 + k - 8 - 8 - 8 = k by omega]
                refine List.ext_getElem rfl fun w hw _ => ?_
                have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by simp at hw; omega
                rcases hw4 with rfl | rfl | rfl | rfl
                · simp only [List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 0 + j = j from Nat.zero_add j]
                  rw [(hget j hj8).1]
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 1 + j = 8 + j from rfl]
                  rw [(hget j hj8).2.1]
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 2 + j = 16 + j from rfl]
                  rw [(hget j hj8).2.2.1]
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 3 + j = 24 + j from rfl]
                  rw [(hget j hj8).2.2.2]

private theorem evalArgs_u32WordsFromAddrVar_inv {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world)
    {locals : Environment F Nat} {arrVar : String} {d : Blake3.Pure.Digest}
    (hlook : locals.find? (·.1 == arrVar) = some (arrVar, Blake3Spec.digestV d))
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals ((u32WordsFromAddrVar arrVar).map (qualifyExprF F)) h vs h') :
    vs = List.ofFn (fun k : Fin 8 => wv (cvOfDigest d)[k]) ∧ h' = h := by
  have hEach : ∀ w ∈ List.range 8, ∀ h1 rv h2,
      EvalExpr world [] locals
        (qualifyExprF F (callE "UInt32::from_bytes"
          [.array ((List.range 4).map fun j => .index (vE arrVar) (4 * w + j))])) h1 rv h2 →
      rv = (if hw : w < 8 then wv (cvOfDigest d)[w] else .tuple []) ∧ h2 = h1 := by
    intro w hw h1 rv h2 ew
    have hw8 : w < 8 := List.mem_range.mp hw
    have hFB : qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" := rfl
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      hFB, List.range_succ, List.range_zero, List.nil_append, List.cons_append] at ew
    obtain ⟨vArr, hm, eArr, hcal⟩ := evalExpr_call1_inv ew
    obtain ⟨rfl, rfl⟩ := Blake3Spec.eval_u32_from_bytes lib hcal
    cases eArr with
    | array hargs =>
      cases hargs with | cons e0 t0 =>
      cases t0 with | cons e1 t1 =>
      cases t1 with | cons e2 t2 =>
      cases t2 with | cons e3 t3 =>
      cases t3
      obtain ⟨vd0, ev0, p0⟩ := evalExpr_index_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev0
      have h0 : _ = Blake3Spec.bv d[4 * w + 0] :=
        Except.ok.inj (p0.symm.trans (Blake3Spec.proj_digestV d (4 * w + 0) (by omega)))
      obtain ⟨vd1, ev1, p1⟩ := evalExpr_index_inv e1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev1
      have h1' : _ = Blake3Spec.bv d[4 * w + 1] :=
        Except.ok.inj (p1.symm.trans (Blake3Spec.proj_digestV d (4 * w + 1) (by omega)))
      obtain ⟨vd2, ev2, p2⟩ := evalExpr_index_inv e2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev2
      have h2' : _ = Blake3Spec.bv d[4 * w + 2] :=
        Except.ok.inj (p2.symm.trans (Blake3Spec.proj_digestV d (4 * w + 2) (by omega)))
      obtain ⟨vd3, ev3, p3⟩ := evalExpr_index_inv e3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev3
      have h3' : _ = Blake3Spec.bv d[4 * w + 3] :=
        Except.ok.inj (p3.symm.trans (Blake3Spec.proj_digestV d (4 * w + 3) (by omega)))
      rw [h0, h1', h2', h3']
      refine ⟨?_, rfl⟩
      simp only [hw8, ↓reduceDIte, cvOfDigest, Vector.getElem_ofFn, Blake3Spec.wv_wordOfBytes]
      rfl
  have hMap : (u32WordsFromAddrVar arrVar).map (qualifyExprF F) =
      (List.range 8).map (fun w => qualifyExprF F (callE "UInt32::from_bytes"
        [.array ((List.range 4).map fun j => .index (vE arrVar) (4 * w + j))])) := by
    simp [u32WordsFromAddrVar, List.map_map, Function.comp_def]
  rw [hMap] at ev
  obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8) _ _ hEach ev
  refine ⟨?_, rfl⟩
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < 8 := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hi, ↓reduceDIte]
    rfl

private theorem evalExpr_wrapDigestBytesResult_inv {world : World F}
    {locals : Environment F Nat} {s : DigestBytesStructSpec} {fsVar : String}
    {d : Blake3.Pure.Digest}
    (hlook : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F d).toList.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (wrapDigestBytesResult s fsVar)) h r h') :
    DigestBytesStructVal F s d r ∧ h' = h := by
  have hProj : ∀ (i : Nat) (hi : i < 32),
      projectValue (.tuple ((Aiur.Library.Blake3.addressToFields F d).toList.map .field) : SourceValue F) i =
        .ok (.field ((d[i].toNat : Nat) : F)) := by
    intro i hi
    have hl : i < ((Aiur.Library.Blake3.addressToFields F d).toList.map (Value.field : F → SourceValue F)).length := by
      simpa using hi
    rw [Blake3Spec.proj_getElem _ _ hl]
    simp [Aiur.Library.Blake3.addressToFields]
  have hQ : qualifyExprF F (wrapDigestBytesResult s fsVar) =
      .construct (qualifyName s.enumName) (some []) s.mkCtor
        ((List.range 4).map fun w =>
          .construct (qualifyName s.u64Desc.enumName) (some []) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              qualifyExprF F (let e : Lower.Expr := .index (vE fsVar) (8 * w + j)
                if s.u64IsObjs.getD j false then Lower.natE e else e))) := by
    simp [wrapDigestBytesResult, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map_map, Function.comp_def]
  rw [hQ] at ev
  cases ev with
  | construct hargs =>
    have hOuter : ∀ w ∈ List.range 4, ∀ h1 rv h2,
        EvalExpr world [] locals
          (.construct (qualifyName s.u64Desc.enumName) (some []) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              qualifyExprF F (let e : Lower.Expr := .index (vE fsVar) (8 * w + j)
                if s.u64IsObjs.getD j false then Lower.natE e else e))) h1 rv h2 →
        rv = .construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor
          ((List.range 8).map fun j =>
            let fVal : SourceValue F :=
              if hlt : 8 * w + j < 32 then .field ((d[8 * w + j].toNat : Nat) : F) else .tuple []
            if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal) ∧
        h2 = h1 := by
      intro w hw h1 rv h2 ew
      have hw4 : w < 4 := List.mem_range.mp hw
      cases ew with
      | construct hinner =>
        have hEachJ : ∀ j ∈ List.range 8, ∀ h3 rj h4,
            EvalExpr world [] locals
              (qualifyExprF F (let e : Lower.Expr := .index (vE fsVar) (8 * w + j)
                if s.u64IsObjs.getD j false then Lower.natE e else e)) h3 rj h4 →
            rj = (let fVal : SourceValue F :=
                    if hlt : 8 * w + j < 32 then .field ((d[8 * w + j].toNat : Nat) : F) else .tuple []
                  if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal) ∧
            h4 = h3 := by
          intro j hj h3 rj h4 ej
          have hj8 : j < 8 := List.mem_range.mp hj
          have hlt : 8 * w + j < 32 := by omega
          cases hobj : s.u64IsObjs.getD j false with
          | false =>
            simp only [hobj, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, vE,
              qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ej ⊢
            obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv ej
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
            exact ⟨Except.ok.inj (pr.symm.trans (hProj (8 * w + j) hlt)), rfl⟩
          | true =>
            have hObjNoCol : hasDoubleColon Lower.objName.toList = false := rfl
            simp only [hobj, ↓reduceIte, hlt, ↓reduceDIte, Lower.natE, Lower.mk, vE, qualifyExprF,
              qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName, hObjNoCol,
              Bool.false_eq_true] at ej ⊢
            cases ej with
            | construct h1a =>
              cases h1a with | cons eidx hnil =>
              cases hnil
              obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv eidx
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
              have hrEq := Except.ok.inj (pr.symm.trans (hProj (8 * w + j) hlt))
              rw [hrEq]; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8) _ _ hEachJ hinner
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 4) _ _ hOuter hargs
    exact ⟨rfl, rfl⟩

private theorem v6MerkleCompressCvDigest_eq :
    cvOfDigest (Vector.ofFn fun i : Fin 32 => UInt8.ofNat (v6MerkleCompressCvBytes.getD i.val 0)) =
      Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.pinnedCV := by
  decide

omit [DecidableEq F] in
private theorem u64v_zero_eq :
    (Blake3Spec.u64v 0 : SourceValue F) = .tuple (List.replicate 8 (Blake3Spec.bv 0)) := by
  simp [Blake3Spec.u64v, Blake3Spec.u64b, List.ofFn, List.replicate]; rfl

omit [DecidableEq F] in
private theorem vecV_toList_eq {n : Nat} (v : Vector UInt32 n) :
    (List.ofFn (fun k : Fin n => wv v[k]) : List (SourceValue F)) = v.toList.map wv := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]; rfl

omit [DecidableEq F] in
private theorem vecV_append_8 (a b : Vector UInt32 8) :
    (Value.tuple (List.ofFn (fun k : Fin 8 => wv a[k]) ++
      List.ofFn (fun k : Fin 8 => wv b[k])) : SourceValue F) =
      vecV (a ++ b) := by
  rw [vecV_toList_eq a, vecV_toList_eq b, vecV, vecV_toList_eq (a ++ b),
    Vector.toList_append, List.map_append]

/-- **Certified backward soundness of `blake3MmcsCompressBody`**:
evaluating `blake3MmcsCompressBody` on arbitrary nominal `DigestBytes` inputs `vA`, `vB` under
`U32.Compatible F` and `Blake3LibraryWorld` validates all 64 input bytes (`dA`, `dB`), runs
`Blake3::compress_init(v6MerkleCompressCv, dA ‖ dB, 0, 64, 75)`, and yields `DigestBytesStructVal`
of the exact Protocol `v6` Merkle compression
`Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress" (dA.toList ++ dB.toList)`
with unchanged heap. -/
theorem evalExpr_blake3MmcsCompressBody_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    {sA sB sOut : DigestBytesStructSpec} {a b : String} (hne : a ≠ b)
    {vA vB : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [(a, vA), (b, vB)]
      (qualifyExprF F (blake3MmcsCompressBody sA sB sOut a b)) h r h') :
    ∃ (dA dB : Blake3.Pure.Digest),
      DigestBytesStructVal F sA dA vA ∧
      DigestBytesStructVal F sB dB vB ∧
      DigestBytesStructVal F sOut
        (Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
          (dA.toList ++ dB.toList)) r ∧
      h' = h := by
  have hb3 : Blake3Contracts world := Blake3Contracts.ofLibraryWorld hc lib
  have hkc : Blake3KeyedSpec.Blake3KeyedContracts world :=
    Blake3KeyedSpec.Blake3KeyedContracts.ofLibraryWorld hc lib
  have hfindA : ([(a, vA), (b, vB)] : Environment F Nat).find? (·.1 == a) = some (a, vA) := by
    simp
  have hfindB : ([(a, vA), (b, vB)] : Environment F Nat).find? (·.1 == b) = some (b, vB) := by
    simp [beq_false_of_ne hne]
  unfold blake3MmcsCompressBody at ev
  simp only [letE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | letValue evTup hmPat evRest =>
    cases evTup with | tuple hta =>
    cases hta with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    obtain ⟨hv0, hh0⟩ := evalExpr_var_eq hfindA ev0
    rw [hh0] at ev1
    obtain ⟨hv1, hh1⟩ := evalExpr_var_eq hfindB ev1
    rw [hv0, hv1, hh1] at hmPat
    rw [hh1] at evRest
    simp only [World.matchPattern, matchPatternWith, matchListWith_attach, List.length_cons,
      List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      matchListWith, bind, Except.bind, pure, Except.pure] at hmPat
    cases hmA : matchPatternWith world.constant world.constDepth [] h
        (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) (qualifyPat (digestBytesStructPat sA "_b3_a"))) vA with
    | error _ => rw [hmA] at hmPat; cases hmPat
    | ok oA =>
      rw [hmA] at hmPat; cases oA with | none => cases hmPat | some bsA =>
      obtain ⟨valsA, hlA, rfl, hvA⟩ :=
        matchPattern_digestBytesStructPat_inv (world := world) (h := h) hmA
      cases hmB : matchPatternWith world.constant world.constDepth [] h
          (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) (qualifyPat (digestBytesStructPat sB "_b3_b"))) vB with
      | error _ => rw [hmB] at hmPat; cases hmPat
      | ok oB =>
        rw [hmB] at hmPat; cases oB with | none => cases hmPat | some bsB =>
        obtain ⟨valsB, hlB, rfl, hvB⟩ :=
          matchPattern_digestBytesStructPat_inv (world := world) (h := h) hmB
        simp only [List.append_nil, Except.ok.injEq, Option.some.injEq] at hmPat
        subst hmPat
        set env1 : Environment F Nat :=
          (((List.range 32).map fun i => "_b3_a" ++ String.ofList (Lower.natDigits i)).zip valsA ++
           ((List.range 32).map fun i => "_b3_b" ++ String.ofList (Lower.natDigits i)).zip valsB) ++
          [(a, vA), (b, vB)]
        -- 1. Invert `_b3_cv = Blake3::address_from_fields(cvArr)`.
        obtain ⟨vCv, hm1, evCvCall, evAfterCv⟩ := evalExpr_let_bind_inv evRest
        have hAF : qualifyName "Blake3::address_from_fields" = "Blake3::address_from_fields" := rfl
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAF] at evCvCall
        obtain ⟨vCvRaw, hm1', evCvArr, hcalCv⟩ := evalExpr_call1_inv evCvCall
        have hCvArrEq : vCvRaw = .tuple (v6MerkleCompressCvBytes.map fun (n : Nat) => .field (n : F)) ∧
            hm1' = h := by
          have hMapL :
              List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
                (List.map qualifyExpr (v6MerkleCompressCvBytes.map litE)) =
              v6MerkleCompressCvBytes.map (fun (n : Nat) => Aiur.Generic.Expr.literal (n : F)) := by
            simp [litE, qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]
          cases evCvArr with
          | array hargs =>
            have hEachL : ∀ n ∈ v6MerkleCompressCvBytes, ∀ h1 rv h2,
                EvalExpr world [] env1 (.literal (n : F)) h1 rv h2 →
                rv = .field (n : F) ∧ h2 = h1 := fun _ _ _ _ _ el => evalExpr_literal_inv el
            rw [hMapL] at hargs
            obtain ⟨rfl, rfl⟩ := evalArgs_map_inv v6MerkleCompressCvBytes _ _ hEachL hargs
            exact ⟨rfl, rfl⟩
        obtain ⟨hvCvRaw, hh1'⟩ := hCvArrEq
        rw [hvCvRaw, hh1'] at hcalCv
        obtain ⟨dCv, hvCv, hCvProj, hh1⟩ := hb3.address_from_fields hcalCv
        rw [hvCv, hh1] at evAfterCv
        let dCv0 : Blake3.Pure.Digest :=
          Vector.ofFn fun i : Fin 32 => UInt8.ofNat (v6MerkleCompressCvBytes.getD i.val 0)
        have hdCvEq : dCv = dCv0 := by
          ext i hi
          have hpi := hCvProj i hi
          have hlenCv : i < (v6MerkleCompressCvBytes.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)).length := by
            simpa [v6MerkleCompressCvBytes] using hi
          rw [Blake3Spec.proj_getElem _ _ hlenCv] at hpi
          have hfEq : ((v6MerkleCompressCvBytes.getD i 0 : Nat) : F) = (dCv[i].toNat : F) := by
            have hget : (v6MerkleCompressCvBytes.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))[i] =
                .field ((v6MerkleCompressCvBytes.getD i 0 : Nat) : F) := by
              simp [List.getD_eq_getElem?_getD, show i < v6MerkleCompressCvBytes.length by
                simpa [v6MerkleCompressCvBytes] using hi]
            rw [hget] at hpi
            exact Value.field.inj (Except.ok.inj hpi)
          have hltCv : v6MerkleCompressCvBytes.getD i 0 < 256 := by
            have : ∀ k < 32, v6MerkleCompressCvBytes.getD k 0 < 256 := by decide
            exact this i hi
          have hNatEq : v6MerkleCompressCvBytes.getD i 0 = dCv[i].toNat :=
            Blake3Spec.u32Compat_byte_inj hc hltCv (Blake3Spec.byte_lt dCv[i]) hfEq
          simp only [dCv0, Vector.getElem_ofFn, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hltCv]
          exact hNatEq.symm
        subst hdCvEq
        -- 2. Invert `_b3_ab = Blake3::address_from_fields(aArr)`.
        obtain ⟨vAb, hm2, evAbCall, evAfterAb⟩ := evalExpr_let_bind_inv evAfterCv
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAF] at evAbCall
        obtain ⟨vAbRaw, hm2', evAbArr, hcalAb⟩ := evalExpr_call1_inv evAbCall
        have hndA : ((List.range 32).map fun i => "_b3_a" ++ String.ofList (Lower.natDigits i)).Nodup :=
          prefixed_natDigits_nodup "_b3_a" 32
        have hndB : ((List.range 32).map fun i => "_b3_b" ++ String.ofList (Lower.natDigits i)).Nodup :=
          prefixed_natDigits_nodup "_b3_b" 32
        have haNeCv : ∀ i < 32, ("_b3_cv" == "_b3_a" ++ String.ofList (Lower.natDigits i)) = false := by
          intro i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hAbArrEq : vAbRaw = .tuple valsA ∧ hm2' = h := by
          cases evAbArr with
          | array hargs =>
            have hMapA :
                List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
                  (List.map qualifyExpr ((List.range 32).map fun i => .var ("_b3_a" ++ String.ofList (Lower.natDigits i)))) =
                (List.range 32).map (fun i => .var ("_b3_a" ++ String.ofList (Lower.natDigits i))) := by
              simp [qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]
            rw [hMapA] at hargs
            have hEachA : ∀ i ∈ List.range 32, ∀ h1 rv h2,
                EvalExpr world [] (("_b3_cv", Blake3Spec.digestV dCv0) :: env1)
                  (.var ("_b3_a" ++ String.ofList (Lower.natDigits i))) h1 rv h2 →
                rv = valsA.getD i (.tuple []) ∧ h2 = h1 := by
              intro i hi h1 rv h2 ei
              have hi32 : i < 32 := List.mem_range.mp hi
              have hlookI : (("_b3_cv", Blake3Spec.digestV dCv0) :: env1).find?
                  (·.1 == "_b3_a" ++ String.ofList (Lower.natDigits i)) =
                  some ("_b3_a" ++ String.ofList (Lower.natDigits i), valsA[i]'(hlA ▸ hi32)) := by
                simp only [List.find?_cons, haNeCv i hi32, env1, List.find?_append]
                have hfA := find?_zip_nodup (vs := valsA) hndA (by simp [hlA]) (i := i) (by simp [hi32])
                simp only [List.getElem_map, List.getElem_range] at hfA
                rw [hfA]; rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlookI ei
              exact ⟨by simp [List.getD_eq_getElem?_getD, hlA, hi32], rfl⟩
            obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 32) _ _ hEachA hargs
            refine ⟨congrArg Value.tuple ?_, rfl⟩
            apply List.ext_getElem
            · simp [hlA]
            · intro i h1 _
              have hi32 : i < 32 := by simp at h1; exact h1
              simp [List.getD_eq_getElem?_getD, hlA, hi32]
        obtain ⟨hvAbRaw, hh2'⟩ := hAbArrEq
        rw [hvAbRaw, hh2'] at hcalAb
        obtain ⟨dA, hvAb, hAProj, hh2⟩ := hb3.address_from_fields hcalAb
        rw [hvAb, hh2] at evAfterAb
        -- 3. Invert `_b3_bb = Blake3::address_from_fields(bArr)`.
        obtain ⟨vBb, hm3, evBbCall, evAfterBb⟩ := evalExpr_let_bind_inv evAfterAb
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAF] at evBbCall
        obtain ⟨vBbRaw, hm3', evBbArr, hcalBb⟩ := evalExpr_call1_inv evBbCall
        have hbNeCv : ∀ i < 32, ("_b3_cv" == "_b3_b" ++ String.ofList (Lower.natDigits i)) = false := by
          intro i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hbNeAb : ∀ i < 32, ("_b3_ab" == "_b3_b" ++ String.ofList (Lower.natDigits i)) = false := by
          intro i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hbNeA : ∀ j < 32, ∀ i < 32,
            ("_b3_a" ++ String.ofList (Lower.natDigits j) ==
             "_b3_b" ++ String.ofList (Lower.natDigits i)) = false := by
          intro j _ i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hBbArrEq : vBbRaw = .tuple valsB ∧ hm3' = h := by
          cases evBbArr with
          | array hargs =>
            have hMapB :
                List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
                  (List.map qualifyExpr ((List.range 32).map fun i => .var ("_b3_b" ++ String.ofList (Lower.natDigits i)))) =
                (List.range 32).map (fun i => .var ("_b3_b" ++ String.ofList (Lower.natDigits i))) := by
              simp [qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]
            rw [hMapB] at hargs
            have hEachB : ∀ i ∈ List.range 32, ∀ h1 rv h2,
                EvalExpr world [] (("_b3_ab", Blake3Spec.digestV dA) :: ("_b3_cv", Blake3Spec.digestV dCv0) :: env1)
                  (.var ("_b3_b" ++ String.ofList (Lower.natDigits i))) h1 rv h2 →
                rv = valsB.getD i (.tuple []) ∧ h2 = h1 := by
              intro i hi h1 rv h2 ei
              have hi32 : i < 32 := List.mem_range.mp hi
              have hNoneA : (((List.range 32).map fun j => "_b3_a" ++ String.ofList (Lower.natDigits j)).zip valsA).find?
                  (·.1 == "_b3_b" ++ String.ofList (Lower.natDigits i)) = none := by
                rw [List.find?_eq_none]
                intro p hp
                have hmem := List.of_mem_zip hp
                obtain ⟨j, hj, hjEq⟩ := List.mem_map.mp hmem.1
                rw [← hjEq]
                simp [hbNeA j (List.mem_range.mp hj) i hi32]
              have hlookI : (("_b3_ab", Blake3Spec.digestV dA) :: ("_b3_cv", Blake3Spec.digestV dCv0) :: env1).find?
                  (·.1 == "_b3_b" ++ String.ofList (Lower.natDigits i)) =
                  some ("_b3_b" ++ String.ofList (Lower.natDigits i), valsB[i]'(hlB ▸ hi32)) := by
                simp only [List.find?_cons, hbNeAb i hi32, hbNeCv i hi32, env1, List.find?_append,
                  hNoneA, Option.none_or]
                have hfB := find?_zip_nodup (vs := valsB) hndB (by simp [hlB]) (i := i) (by simp [hi32])
                simp only [List.getElem_map, List.getElem_range] at hfB
                rw [hfB]; rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlookI ei
              exact ⟨by simp [List.getD_eq_getElem?_getD, hlB, hi32], rfl⟩
            obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 32) _ _ hEachB hargs
            refine ⟨congrArg Value.tuple ?_, rfl⟩
            apply List.ext_getElem
            · simp [hlB]
            · intro i h1 _
              have hi32 : i < 32 := by simp at h1; exact h1
              simp [List.getD_eq_getElem?_getD, hlB, hi32]
        obtain ⟨hvBbRaw, hh3'⟩ := hBbArrEq
        rw [hvBbRaw, hh3'] at hcalBb
        obtain ⟨dB, hvBb, hBProj, hh3⟩ := hb3.address_from_fields hcalBb
        rw [hvBb, hh3] at evAfterBb
        -- 4. Invert `_b3_z = UInt8::from_field(0)`.
        obtain ⟨vZ, hm4, evZCall, evAfterZ⟩ := evalExpr_let_bind_inv evAfterBb
        have hFF : qualifyName "UInt8::from_field" = "UInt8::from_field" := rfl
        simp only [callE, litE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hFF] at evZCall
        obtain ⟨vZArg, hm4', evZLit, hcalZ⟩ := evalExpr_call1_inv evZCall
        obtain ⟨hvZArg, hh4'⟩ := evalExpr_literal_inv evZLit
        rw [hvZArg, hh4'] at hcalZ
        obtain ⟨hvZ, hh4⟩ := Blake3Spec.eval_u8_from_field_lit lib (x := 0) hcalZ
        rw [hvZ, hh4] at evAfterZ
        simp only [Nat.cast_zero] at evAfterZ
        -- 5. Invert `_b3_fs = Blake3::address_to_fields(Blake3::digest_bytes(Blake3::compress_init(...)))`.
        obtain ⟨vFs, hm5, evFsCall, evWrap⟩ := evalExpr_let_bind_inv evAfterZ
        have hAT : qualifyName "Blake3::address_to_fields" = "Blake3::address_to_fields" := rfl
        have hDB : qualifyName "Blake3::digest_bytes" = "Blake3::digest_bytes" := rfl
        have hCI : qualifyName "Blake3::compress_init" = "Blake3::compress_init" := rfl
        simp only [callE, litE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAT, hDB, hCI] at evFsCall
        obtain ⟨vDig, hm5a, evDigCall, hcalAT⟩ := evalExpr_call1_inv evFsCall
        obtain ⟨vOutCv, hm5b, evCompCall, hcalDB⟩ := evalExpr_call1_inv evDigCall
        obtain ⟨compArgs, hm5c, evCompArgs, hcalCI⟩ := evalExpr_call_inv evCompCall
        cases evCompArgs with | cons eCvW t1 =>
        cases t1 with | cons eMW t2 =>
        cases t2 with | cons eCtr t3 =>
        cases t3 with | cons eLen t4 =>
        cases t4 with | cons eFl t5 =>
        cases t5
        set envZ : Environment F Nat :=
          ("_b3_z", .field (0 : F)) :: ("_b3_bb", Blake3Spec.digestV dB) ::
          ("_b3_ab", Blake3Spec.digestV dA) :: ("_b3_cv", Blake3Spec.digestV dCv0) :: env1
        have hlookCv : envZ.find? (·.1 == "_b3_cv") = some ("_b3_cv", Blake3Spec.digestV dCv0) := by
          simp [envZ]
        have hlookAb : envZ.find? (·.1 == "_b3_ab") = some ("_b3_ab", Blake3Spec.digestV dA) := by
          simp [envZ]
        have hlookBb : envZ.find? (·.1 == "_b3_bb") = some ("_b3_bb", Blake3Spec.digestV dB) := by
          simp [envZ]
        have hlookZ : envZ.find? (·.1 == "_b3_z") = some ("_b3_z", .field (0 : F)) := by
          simp [envZ]
        -- 5a. `cvWords` evaluates to `vecV ProtocolDomain.v6MerkleCompress.pinnedCV`.
        have hCompQ : (Aiur.Generic.Expr.map (Nat.cast : Nat → F) ∘ qualifyExpr) = qualifyExprF F := rfl
        cases eCvW with | array hargsCv =>
        rw [List.map_map, hCompQ] at hargsCv
        obtain ⟨hvCvW, hhCvW⟩ := evalArgs_u32WordsFromAddrVar_inv lib hlookCv hargsCv
        rw [hhCvW] at eMW
        rw [hvCvW] at hcalCI
        have hCvWEq : (Value.tuple (List.ofFn (fun k : Fin 8 => wv (cvOfDigest dCv0)[k])) : SourceValue F) =
            vecV Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.pinnedCV := by
          rw [show cvOfDigest dCv0 = Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.pinnedCV from
            v6MerkleCompressCvDigest_eq]; rfl
        rw [hCvWEq] at hcalCI
        -- 5b. `mWords` evaluates to `vecV (cvOfDigest dA ++ cvOfDigest dB)`.
        cases eMW with | array hargsM =>
        rw [List.map_map, hCompQ, List.map_append] at hargsM
        obtain ⟨vs1, vs2, hmid, hvsM, eva1, eva2⟩ := evalArgs_append_inv hargsM
        obtain ⟨hvs1, hhmid1⟩ := evalArgs_u32WordsFromAddrVar_inv lib hlookAb eva1
        rw [hhmid1] at eva2
        obtain ⟨hvs2, hhMW⟩ := evalArgs_u32WordsFromAddrVar_inv lib hlookBb eva2
        rw [hhMW] at eCtr
        rw [hvsM, hvs1, hvs2] at hcalCI
        rw [vecV_append_8] at hcalCI
        -- 5c. `ctrArr` evaluates to `u64v 0`.
        cases eCtr with | array hargsCtr =>
        have hEachZ : ∀ _ ∈ List.replicate 8 (), ∀ h1 rv h2,
            EvalExpr world [] envZ (.var "_b3_z") h1 rv h2 →
            rv = Blake3Spec.bv 0 ∧ h2 = h1 := fun _ _ _ _ _ ez => by
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlookZ ez
          exact ⟨by simp [Blake3Spec.bv], rfl⟩
        rw [show List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
              (List.map qualifyExpr (List.replicate 8 (.var "_b3_z"))) =
            (List.replicate 8 ()).map (fun _ => .var "_b3_z") by
            simp [qualifyExpr, Aiur.Generic.Expr.map]] at hargsCtr
        obtain ⟨hvCtr, hhCtr⟩ := evalArgs_map_inv (List.replicate 8 ()) _ _ hEachZ hargsCtr
        rw [hhCtr] at eLen
        rw [hvCtr] at hcalCI
        have hCtrEq : (Value.tuple ((List.replicate 8 ()).map fun _ => Blake3Spec.bv 0) : SourceValue F) =
            Blake3Spec.u64v 0 := by
          simp [u64v_zero_eq]
        rw [hCtrEq] at hcalCI
        obtain ⟨hvLen, hhLen⟩ := evalExpr_literal_inv eLen
        rw [hhLen] at eFl
        rw [hvLen] at hcalCI
        obtain ⟨hvFl, hhFl⟩ := evalExpr_literal_inv eFl
        rw [hvFl, hhFl] at hcalCI
        -- 5d. Apply `hkc.domain_pair .v6MerkleCompress`, `hb3.digest_bytes`, `hb3.address_to_fields_digestV`.
        have h64 : ((64 : Nat) : F) = (64 : F) := by simp
        have h75 : ((75 : Nat) : F) =
            ((Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.domainFlags ||| 11).toNat : F) := rfl
        rw [h64, h75] at hcalCI
        obtain ⟨hvOutCv, hh5b⟩ := hkc.domain_pair .v6MerkleCompress (cvOfDigest dA) (cvOfDigest dB) hcalCI
        rw [hvOutCv, hh5b] at hcalDB
        obtain ⟨hvDig, hh5a⟩ := hb3.digest_bytes hcalDB
        rw [hvDig, hh5a] at hcalAT
        obtain ⟨hvFs, hh5⟩ := hb3.address_to_fields_digestV hcalAT
        rw [hvFs, hh5] at evWrap
        -- 6. Invert `wrapDigestBytesResult`.
        have hOutEq : Blake3.Pure.cvBytes
            (Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.digestCVPure
              ((Blake3.Pure.cvBytes (cvOfDigest dA)).toList ++
               (Blake3.Pure.cvBytes (cvOfDigest dB)).toList)) =
            Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
              (dA.toList ++ dB.toList) := by
          rw [cvBytes_cvOfDigest, cvBytes_cvOfDigest]; rfl
        rw [hOutEq] at evWrap
        have hWrapRes := evalExpr_wrapDigestBytesResult_inv (s := sOut) (fsVar := "_b3_fs")
          (d := Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress" (dA.toList ++ dB.toList))
          (by simp) evWrap
        refine ⟨dA, dB, ?_, ?_, hWrapRes.1, hWrapRes.2⟩
        · rw [hvA]
          unfold DigestBytesStructVal
          congr 1; apply List.ext_getElem (by simp)
          intro w hw _; have hw4 : w < 4 := by simpa using hw
          simp only [List.getElem_map, List.getElem_range]
          congr 1; apply List.ext_getElem (by simp)
          intro j hj _; have hj8 : j < 8 := by simpa using hj
          have hlt : 8 * w + j < 32 := by omega
          have hpi := hAProj (8 * w + j) hlt
          rw [Blake3Spec.proj_getElem _ _ (hlA ▸ hlt)] at hpi
          have hvalEq : valsA.getD (8 * w + j) (.tuple []) = .field ((dA[8 * w + j].toNat : Nat) : F) := by
            have := Except.ok.inj hpi
            simpa [List.getD_eq_getElem?_getD, hlA, hlt, Blake3Spec.bv] using this
          simp only [List.getElem_map, List.getElem_range, hlt, ↓reduceDIte, hvalEq]
        · rw [hvB]
          unfold DigestBytesStructVal
          congr 1; apply List.ext_getElem (by simp)
          intro w hw _; have hw4 : w < 4 := by simpa using hw
          simp only [List.getElem_map, List.getElem_range]
          congr 1; apply List.ext_getElem (by simp)
          intro j hj _; have hj8 : j < 8 := by simpa using hj
          have hlt : 8 * w + j < 32 := by omega
          have hpi := hBProj (8 * w + j) hlt
          rw [Blake3Spec.proj_getElem _ _ (hlB ▸ hlt)] at hpi
          have hvalEq : valsB.getD (8 * w + j) (.tuple []) = .field ((dB[8 * w + j].toNat : Nat) : F) := by
            have := Except.ok.inj hpi
            simpa [List.getD_eq_getElem?_getD, hlB, hlt, Blake3Spec.bv] using this
          simp only [List.getElem_map, List.getElem_range, hlt, ↓reduceDIte, hvalEq]

/-- **Certified backward soundness for 2-argument `blake3.mmcs_compress` via `compressionOpBody`**:
any evaluation of `compressionOpBody (.blake3 .mmcsCompress) [(a, aTy), (b, bTy)] resultTy enums`
under `U32.Compatible F` and `Blake3LibraryWorld` extracts canonical 32-byte digests `dA`, `dB`
and returns the exact Protocol `v6` Merkle compression `digestDeriveKey "multi-stark/v6/merkle/compress"`. -/
theorem evalExpr_compressionOpBody_blake3_mmcsCompress_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {aTy bTy resultTy : Lower.Ty} {sA sB sOut : DigestBytesStructSpec}
    (hne : a ≠ b)
    (hASpec : findDigestBytesStructSpec enums aTy = some sA)
    (hBSpec : findDigestBytesStructSpec enums bTy = some sB)
    (hOutSpec : findDigestBytesStructSpec enums resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .mmcsCompress) [(a, aTy), (b, bTy)] resultTy enums = some body)
    {vA vB : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [(a, vA), (b, vB)] (qualifyExprF F body) h r h') :
    ∃ (dA dB : Blake3.Pure.Digest),
      DigestBytesStructVal F sA dA vA ∧
      DigestBytesStructVal F sB dB vB ∧
      DigestBytesStructVal F sOut
        (Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
          (dA.toList ++ dB.toList)) r ∧
      h' = h := by
  simp only [compressionOpBody, hASpec, hBSpec, hOutSpec, Option.some.injEq] at hbody
  subst hbody
  exact evalExpr_blake3MmcsCompressBody_sound hc lib hne ev

end MmcsCompressSoundness

/-! ## Section 4: Concrete 3-Field Corollaries (`Goldilocks`, `BN254 Fr`, `BLS12-381 Fr`) -/

section ConcreteFields

/-- Goldilocks instantiation of nominal `ExtGl` binary op soundness (`ext_add`/`ext_sub`/`ext_mul`). -/
theorem goldilocks_extStruct_bin_sound
    {s : Generic.Source GLF}
    (hgl : checkGoldilocksNativeWorld s = true)
    {gop : GoldilocksOp} (hgop : gop = .extAdd ∨ gop = .extSub ∨ gop = .extMul)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {ta tb resultTy : Lower.Ty} {sa sb sRes : ExtGlStructSpec}
    (hnd : a ≠ b)
    (hsa : findExtGlStructSpec enums ta = some sa)
    (hsb : findExtGlStructSpec enums tb = some sb)
    (hsr : findExtGlStructSpec enums resultTy = some sRes)
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks gop) [(a, ta), (b, tb)] resultTy enums = some body)
    {va vb : SourceValue GLF} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalExpr s.world [] [(a, va), (b, vb)] (qualifyExprF GLF body) h r h') :
    ∃ (ga gb : ExtGL),
      ExtGlStructVal GLF sa ga va ∧
      ExtGlStructVal GLF sb gb vb ∧
      ExtGlStructVal GLF sRes (evalExtBinOp gop ga gb) r ∧
      h' = h :=
  evalExpr_compressionOpBody_goldilocks_extStruct_bin_sound
    (GoldilocksContracts.ofCheckNative hgl) hgop hnd hsa hsb hsr hbody ev

/-- Goldilocks instantiation of nominal `ExtGl` unary inversion soundness (`ext_inv`). -/
theorem goldilocks_extStruct_inv_sound
    {s : Generic.Source GLF}
    (hgl : checkGoldilocksNativeWorld s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {a : String} {ta resultTy : Lower.Ty} {sa sRes : ExtGlStructSpec}
    (hsa : findExtGlStructSpec enums ta = some sa)
    (hsr : findExtGlStructSpec enums resultTy = some sRes)
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks .extInv) [(a, ta)] resultTy enums = some body)
    {va : SourceValue GLF} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalExpr s.world [] [(a, va)] (qualifyExprF GLF body) h r h') :
    ∃ ga : ExtGL,
      ExtGlStructVal GLF sa ga va ∧
      ExtGlStructVal GLF sRes (ExtGL.inv ga) r ∧
      h' = h :=
  evalExpr_compressionOpBody_goldilocks_extStruct_inv_sound
    (GoldilocksContracts.ofCheckNative hgl) hsa hsr hbody ev

/-- BN254 `Fr` emulated-Goldilocks instantiation of nominal `ExtGl` binary op soundness. -/
theorem bn254_extStruct_bin_sound
    {s : Generic.Source Aiur.Library.Field.BN254.F}
    (hgl : checkGoldilocksEmulatedWorld s = true)
    {gop : GoldilocksOp} (hgop : gop = .extAdd ∨ gop = .extSub ∨ gop = .extMul)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {ta tb resultTy : Lower.Ty} {sa sb sRes : ExtGlStructSpec}
    (hnd : a ≠ b)
    (hsa : findExtGlStructSpec enums ta = some sa)
    (hsb : findExtGlStructSpec enums tb = some sb)
    (hsr : findExtGlStructSpec enums resultTy = some sRes)
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks gop) [(a, ta), (b, tb)] resultTy enums = some body)
    {va vb : SourceValue Aiur.Library.Field.BN254.F}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalExpr s.world [] [(a, va), (b, vb)]
      (qualifyExprF Aiur.Library.Field.BN254.F body) h r h') :
    ∃ (ga gb : ExtGL),
      ExtGlStructVal Aiur.Library.Field.BN254.F sa ga va ∧
      ExtGlStructVal Aiur.Library.Field.BN254.F sb gb vb ∧
      ExtGlStructVal Aiur.Library.Field.BN254.F sRes (evalExtBinOp gop ga gb) r ∧
      h' = h :=
  evalExpr_compressionOpBody_goldilocks_extStruct_bin_sound
    (GoldilocksContracts.ofCheckBN254 hgl) hgop hnd hsa hsb hsr hbody ev

/-- BLS12-381 `Fr` emulated-Goldilocks instantiation of nominal `ExtGl` binary op soundness. -/
theorem bls12381_extStruct_bin_sound
    {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (hgl : checkGoldilocksEmulatedWorld s = true)
    {gop : GoldilocksOp} (hgop : gop = .extAdd ∨ gop = .extSub ∨ gop = .extMul)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {ta tb resultTy : Lower.Ty} {sa sb sRes : ExtGlStructSpec}
    (hnd : a ≠ b)
    (hsa : findExtGlStructSpec enums ta = some sa)
    (hsb : findExtGlStructSpec enums tb = some sb)
    (hsr : findExtGlStructSpec enums resultTy = some sRes)
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks gop) [(a, ta), (b, tb)] resultTy enums = some body)
    {va vb : SourceValue Aiur.Library.Field.BLS12381.F}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalExpr s.world [] [(a, va), (b, vb)]
      (qualifyExprF Aiur.Library.Field.BLS12381.F body) h r h') :
    ∃ (ga gb : ExtGL),
      ExtGlStructVal Aiur.Library.Field.BLS12381.F sa ga va ∧
      ExtGlStructVal Aiur.Library.Field.BLS12381.F sb gb vb ∧
      ExtGlStructVal Aiur.Library.Field.BLS12381.F sRes (evalExtBinOp gop ga gb) r ∧
      h' = h :=
  evalExpr_compressionOpBody_goldilocks_extStruct_bin_sound
    (GoldilocksContracts.ofCheckBLS12381 hgl) hgop hnd hsa hsb hsr hbody ev

/-- Goldilocks instantiation of 6-argument `blake3.compress` soundness via `Blake3KeyedSpec`. -/
theorem goldilocks_blake3_compress_sound
    {s : Generic.Source GLF}
    (hb3 : checkBlake3World s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {cv m ctrLo ctrHi blockLen flags : String}
    {cvTy mTy tLo tHi tLen tFl resultTy : Lower.Ty}
    {sCv sM sOut : U32StructSpec}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    (hCvSpec : findU32StructSpec enums 8 cvTy = some sCv)
    (hMSpec : findU32StructSpec enums 16 mTy = some sM)
    (hOutSpec : findU32StructSpec enums 8 resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .compress)
      [(cv, cvTy), (m, mTy), (ctrLo, tLo), (ctrHi, tHi), (blockLen, tLen), (flags, tFl)]
      resultTy enums = some body)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue GLF}
    (hCv : Digest32StructVal GLF sCv cvV vCv)
    (hM : Block16StructVal GLF sM mV vM)
    {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalExpr s.world []
      [(cv, vCv), (m, vM), (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
      (qualifyExprF GLF body) h r h') :
    Digest32StructVal GLF sOut (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h :=
  evalExpr_compressionOpBody_blake3_compress_sound
    Aiur.Library.U32.Goldilocks.compatible (Blake3Spec.blake3LibraryWorld_of_check hb3)
    hnd hCvSpec hMSpec hOutSpec hbody hCv hM ev

/-- BN254 `Fr` instantiation of 6-argument `blake3.compress` soundness. -/
theorem bn254_blake3_compress_sound
    {s : Generic.Source Aiur.Library.Field.BN254.F}
    (hb3 : checkBlake3World s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {cv m ctrLo ctrHi blockLen flags : String}
    {cvTy mTy tLo tHi tLen tFl resultTy : Lower.Ty}
    {sCv sM sOut : U32StructSpec}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    (hCvSpec : findU32StructSpec enums 8 cvTy = some sCv)
    (hMSpec : findU32StructSpec enums 16 mTy = some sM)
    (hOutSpec : findU32StructSpec enums 8 resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .compress)
      [(cv, cvTy), (m, mTy), (ctrLo, tLo), (ctrHi, tHi), (blockLen, tLen), (flags, tFl)]
      resultTy enums = some body)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue Aiur.Library.Field.BN254.F}
    (hCv : Digest32StructVal Aiur.Library.Field.BN254.F sCv cvV vCv)
    (hM : Block16StructVal Aiur.Library.Field.BN254.F sM mV vM)
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalExpr s.world []
      [(cv, vCv), (m, vM), (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
      (qualifyExprF Aiur.Library.Field.BN254.F body) h r h') :
    Digest32StructVal Aiur.Library.Field.BN254.F sOut
      (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h :=
  evalExpr_compressionOpBody_blake3_compress_sound
    FieldLowerProof.fieldCompatible64_bn254.toU32Compatible (Blake3Spec.blake3LibraryWorld_of_check hb3)
    hnd hCvSpec hMSpec hOutSpec hbody hCv hM ev

/-- BLS12-381 `Fr` instantiation of 6-argument `blake3.compress` soundness. -/
theorem bls12381_blake3_compress_sound
    {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (hb3 : checkBlake3World s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {cv m ctrLo ctrHi blockLen flags : String}
    {cvTy mTy tLo tHi tLen tFl resultTy : Lower.Ty}
    {sCv sM sOut : U32StructSpec}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    (hCvSpec : findU32StructSpec enums 8 cvTy = some sCv)
    (hMSpec : findU32StructSpec enums 16 mTy = some sM)
    (hOutSpec : findU32StructSpec enums 8 resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .compress)
      [(cv, cvTy), (m, mTy), (ctrLo, tLo), (ctrHi, tHi), (blockLen, tLen), (flags, tFl)]
      resultTy enums = some body)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue Aiur.Library.Field.BLS12381.F}
    (hCv : Digest32StructVal Aiur.Library.Field.BLS12381.F sCv cvV vCv)
    (hM : Block16StructVal Aiur.Library.Field.BLS12381.F sM mV vM)
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalExpr s.world []
      [(cv, vCv), (m, vM), (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
      (qualifyExprF Aiur.Library.Field.BLS12381.F body) h r h') :
    Digest32StructVal Aiur.Library.Field.BLS12381.F sOut
      (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h :=
  evalExpr_compressionOpBody_blake3_compress_sound
    FieldLowerProof.fieldCompatible64_bls12381.toU32Compatible (Blake3Spec.blake3LibraryWorld_of_check hb3)
    hnd hCvSpec hMSpec hOutSpec hbody hCv hM ev

/-- Native Goldilocks instantiation of canonical `goldilocks.to_u64_bytes` soundness
(all $0 \le a.\mathrm{val} < p_{\mathrm{GL}}$, matching `StarkWire.u64BytesOfNat` bit-for-bit). -/
theorem goldilocks_toU64Bytes_sound
    {s : Generic.Source GLF}
    (hb : checkGoldilocksNativeBytesWorld s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {v : String} {vTy resultTy : Lower.Ty}
    {dOut : WitnessIO.DigestWordsDesc} {isObjs : List Bool}
    (hvTy : vTy = .field ∨ vTy = Lower.objTy)
    (hOut : findDigestWordsSpec enums resultTy = some (dOut, isObjs))
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks .toU64Bytes) [(v, vTy)] resultTy enums = some body)
    {vv : SourceValue GLF} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalExpr s.world [] [(v, vv)] (qualifyExprF GLF body) h r h') :
    ∃ a : GLF,
      vv = glFieldOrObj GLF (vTy == Lower.objTy) a ∧
      U64BytesStructVal GLF dOut isObjs (StarkWire.u64BytesOfNat a.val) r ∧
      h' = h :=
  evalExpr_compressionOpBody_goldilocks_toU64Bytes_sound
    (goldilocksBytesContracts_goldilocks hb) hvTy hOut hbody ev

/-- BN254 `Fr` instantiation of canonical `goldilocks.to_u64_bytes` soundness. -/
theorem bn254_toU64Bytes_sound
    {s : Generic.Source Aiur.Library.Field.BN254.F}
    (hb : checkGoldilocksEmulatedWorld s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {v : String} {vTy resultTy : Lower.Ty}
    {dOut : WitnessIO.DigestWordsDesc} {isObjs : List Bool}
    (hvTy : vTy = .field ∨ vTy = Lower.objTy)
    (hOut : findDigestWordsSpec enums resultTy = some (dOut, isObjs))
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks .toU64Bytes) [(v, vTy)] resultTy enums = some body)
    {vv : SourceValue Aiur.Library.Field.BN254.F}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalExpr s.world [] [(v, vv)] (qualifyExprF Aiur.Library.Field.BN254.F body) h r h') :
    ∃ a : GLF,
      vv = glFieldOrObj Aiur.Library.Field.BN254.F (vTy == Lower.objTy) a ∧
      U64BytesStructVal Aiur.Library.Field.BN254.F dOut isObjs (StarkWire.u64BytesOfNat a.val) r ∧
      h' = h :=
  evalExpr_compressionOpBody_goldilocks_toU64Bytes_sound
    (goldilocksBytesContracts_bn254 hb) hvTy hOut hbody ev

/-- BLS12-381 `Fr` instantiation of canonical `goldilocks.to_u64_bytes` soundness. -/
theorem bls12381_toU64Bytes_sound
    {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (hb : checkGoldilocksEmulatedWorld s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {v : String} {vTy resultTy : Lower.Ty}
    {dOut : WitnessIO.DigestWordsDesc} {isObjs : List Bool}
    (hvTy : vTy = .field ∨ vTy = Lower.objTy)
    (hOut : findDigestWordsSpec enums resultTy = some (dOut, isObjs))
    {body : Expr}
    (hbody : compressionOpBody (.goldilocks .toU64Bytes) [(v, vTy)] resultTy enums = some body)
    {vv : SourceValue Aiur.Library.Field.BLS12381.F}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalExpr s.world [] [(v, vv)] (qualifyExprF Aiur.Library.Field.BLS12381.F body) h r h') :
    ∃ a : GLF,
      vv = glFieldOrObj Aiur.Library.Field.BLS12381.F (vTy == Lower.objTy) a ∧
      U64BytesStructVal Aiur.Library.Field.BLS12381.F dOut isObjs (StarkWire.u64BytesOfNat a.val) r ∧
      h' = h :=
  evalExpr_compressionOpBody_goldilocks_toU64Bytes_sound
    (goldilocksBytesContracts_bls12381 hb) hvTy hOut hbody ev

/-- Native Goldilocks instantiation of `.field`-word 6-argument `blake3.compress` soundness
(discharging `UInt32::from_field` directly from `World.checkTables` + `TypedWorld.checkU32Functions`). -/
theorem goldilocks_blake3_compress_field_sound
    {s : Generic.Source GLF}
    (hb3 : checkBlake3World s = true)
    (htab : World.checkTables s = true)
    (hu32 : TypedWorld.checkU32Functions s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {cv m ctrLo ctrHi blockLen flags : String}
    {cvTy mTy tLo tHi tLen tFl resultTy : Lower.Ty}
    {sCv sM : FieldWordsStructSpec}
    {dOut : WitnessIO.DigestWordsDesc} {outIsObjs : List Bool}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    (htLo : tLo = .field ∨ tLo = Lower.objTy)
    (htHi : tHi = .field ∨ tHi = Lower.objTy)
    (htLen : tLen = .field ∨ tLen = Lower.objTy)
    (htFl : tFl = .field ∨ tFl = Lower.objTy)
    (hCvSpec : findFieldWordsStructSpec enums 8 cvTy = some sCv)
    (hMSpec : findFieldWordsStructSpec enums 16 mTy = some sM)
    (hOutSpec : findDigestWordsSpec enums resultTy = some (dOut, outIsObjs))
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .compress)
      [(cv, cvTy), (m, mTy), (ctrLo, tLo), (ctrHi, tHi), (blockLen, tLen), (flags, tFl)]
      resultTy enums = some body)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue GLF}
    (hCv : FieldDigest32StructVal GLF { enumName := sCv.enumName, mkCtor := sCv.mkCtor } sCv.isObjs cvV vCv)
    (hM : FieldBlock16StructVal GLF sM mV vM)
    {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalExpr s.world []
      [(cv, vCv), (m, vM),
       (ctrLo, u32FieldOrObj GLF (tLo == Lower.objTy) lo),
       (ctrHi, u32FieldOrObj GLF (tHi == Lower.objTy) hi),
       (blockLen, u32FieldOrObj GLF (tLen == Lower.objTy) len),
       (flags, u32FieldOrObj GLF (tFl == Lower.objTy) fl)]
      (qualifyExprF GLF body) h r h') :
    FieldDigest32StructVal GLF dOut outIsObjs
      (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h :=
  evalExpr_compressionOpBody_blake3_compress_field_sound
    TypedGadgets.fieldCompatible64_goldilocks.toU32Compatible
    (Blake3Spec.blake3LibraryWorld_of_check hb3)
    (TypedWorld.u32Contracts_of_check TypedGadgets.fieldCompatible64_goldilocks.toU32Compatible htab hu32).from_field
    hnd htLo htHi htLen htFl hCvSpec hMSpec hOutSpec hbody hCv hM ev

/-- Native Goldilocks instantiation of 2-argument `blake3.mmcs_compress` soundness
(directly from `checkBlake3World s = true`). -/
theorem goldilocks_blake3_mmcs_compress_sound
    {s : Generic.Source GLF}
    (hb3 : checkBlake3World s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {aTy bTy resultTy : Lower.Ty} {sA sB sOut : DigestBytesStructSpec}
    (hne : a ≠ b)
    (hASpec : findDigestBytesStructSpec enums aTy = some sA)
    (hBSpec : findDigestBytesStructSpec enums bTy = some sB)
    (hOutSpec : findDigestBytesStructSpec enums resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .mmcsCompress) [(a, aTy), (b, bTy)] resultTy enums = some body)
    {vA vB : SourceValue GLF} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalExpr s.world [] [(a, vA), (b, vB)] (qualifyExprF GLF body) h r h') :
    ∃ (dA dB : Blake3.Pure.Digest),
      DigestBytesStructVal GLF sA dA vA ∧
      DigestBytesStructVal GLF sB dB vB ∧
      DigestBytesStructVal GLF sOut
        (Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
          (dA.toList ++ dB.toList)) r ∧
      h' = h :=
  evalExpr_compressionOpBody_blake3_mmcsCompress_sound
    Aiur.Library.U32.Goldilocks.compatible
    (Blake3Spec.blake3LibraryWorld_of_check hb3)
    hne hASpec hBSpec hOutSpec hbody ev

/-- BN254 `Fr` instantiation of 2-argument `blake3.mmcs_compress` soundness. -/
theorem bn254_blake3_mmcs_compress_sound
    {s : Generic.Source Aiur.Library.Field.BN254.F}
    (hb3 : checkBlake3World s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {aTy bTy resultTy : Lower.Ty} {sA sB sOut : DigestBytesStructSpec}
    (hne : a ≠ b)
    (hASpec : findDigestBytesStructSpec enums aTy = some sA)
    (hBSpec : findDigestBytesStructSpec enums bTy = some sB)
    (hOutSpec : findDigestBytesStructSpec enums resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .mmcsCompress) [(a, aTy), (b, bTy)] resultTy enums = some body)
    {vA vB : SourceValue Aiur.Library.Field.BN254.F}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalExpr s.world [] [(a, vA), (b, vB)] (qualifyExprF Aiur.Library.Field.BN254.F body) h r h') :
    ∃ (dA dB : Blake3.Pure.Digest),
      DigestBytesStructVal Aiur.Library.Field.BN254.F sA dA vA ∧
      DigestBytesStructVal Aiur.Library.Field.BN254.F sB dB vB ∧
      DigestBytesStructVal Aiur.Library.Field.BN254.F sOut
        (Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
          (dA.toList ++ dB.toList)) r ∧
      h' = h :=
  evalExpr_compressionOpBody_blake3_mmcsCompress_sound
    FieldLowerProof.fieldCompatible64_bn254.toU32Compatible
    (Blake3Spec.blake3LibraryWorld_of_check hb3)
    hne hASpec hBSpec hOutSpec hbody ev

/-- BLS12-381 `Fr` instantiation of 2-argument `blake3.mmcs_compress` soundness. -/
theorem bls12381_blake3_mmcs_compress_sound
    {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (hb3 : checkBlake3World s = true)
    {enums : List Aiur.Generic.EnumDecl}
    {a b : String} {aTy bTy resultTy : Lower.Ty} {sA sB sOut : DigestBytesStructSpec}
    (hne : a ≠ b)
    (hASpec : findDigestBytesStructSpec enums aTy = some sA)
    (hBSpec : findDigestBytesStructSpec enums bTy = some sB)
    (hOutSpec : findDigestBytesStructSpec enums resultTy = some sOut)
    {body : Expr}
    (hbody : compressionOpBody (.blake3 .mmcsCompress) [(a, aTy), (b, bTy)] resultTy enums = some body)
    {vA vB : SourceValue Aiur.Library.Field.BLS12381.F}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalExpr s.world [] [(a, vA), (b, vB)] (qualifyExprF Aiur.Library.Field.BLS12381.F body) h r h') :
    ∃ (dA dB : Blake3.Pure.Digest),
      DigestBytesStructVal Aiur.Library.Field.BLS12381.F sA dA vA ∧
      DigestBytesStructVal Aiur.Library.Field.BLS12381.F sB dB vB ∧
      DigestBytesStructVal Aiur.Library.Field.BLS12381.F sOut
        (Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
          (dA.toList ++ dB.toList)) r ∧
      h' = h :=
  evalExpr_compressionOpBody_blake3_mmcsCompress_sound
    FieldLowerProof.fieldCompatible64_bls12381.toU32Compatible
    (Blake3Spec.blake3LibraryWorld_of_check hb3)
    hne hASpec hBSpec hOutSpec hbody ev

end ConcreteFields

/-! ## Section 5: Axiom Audit Fences -/

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_compressionOpBody_goldilocks_extStruct_bin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_goldilocks_extStruct_bin_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_compressionOpBody_goldilocks_extStruct_inv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_goldilocks_extStruct_inv_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_compressionOpBody_blake3_compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_blake3_compress_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_blake3HashDigest32_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3HashDigest32_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_blake3HashDigest32_dataByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3HashDigest32_dataByteList_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_compressionOpBody_goldilocks_toU64Bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_goldilocks_toU64Bytes_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_compressionOpBody_goldilocks_toU64Bytes_u64_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_goldilocks_toU64Bytes_u64_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.goldilocks_extStruct_bin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_extStruct_bin_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.goldilocks_extStruct_inv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_extStruct_inv_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bn254_extStruct_bin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bn254_extStruct_bin_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bls12381_extStruct_bin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bls12381_extStruct_bin_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.goldilocks_blake3_compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_blake3_compress_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bn254_blake3_compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bn254_blake3_compress_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bls12381_blake3_compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bls12381_blake3_compress_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.goldilocks_toU64Bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_toU64Bytes_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bn254_toU64Bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bn254_toU64Bytes_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bls12381_toU64Bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bls12381_toU64Bytes_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_blake3HashFieldDigest32_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3HashFieldDigest32_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_blake3HashFieldDigest32_dataByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3HashFieldDigest32_dataByteList_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_compressionOpBody_blake3_compress_field_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_blake3_compress_field_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.goldilocks_blake3_compress_field_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_blake3_compress_field_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.evalExpr_compressionOpBody_blake3_mmcsCompress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_blake3_mmcsCompress_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.goldilocks_blake3_mmcs_compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocks_blake3_mmcs_compress_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bn254_blake3_mmcs_compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bn254_blake3_mmcs_compress_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.bls12381_blake3_mmcs_compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bls12381_blake3_mmcs_compress_sound

end IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof
