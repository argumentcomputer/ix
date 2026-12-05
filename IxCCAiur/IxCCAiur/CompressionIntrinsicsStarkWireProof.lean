import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.Blake3KeyedSpec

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
     (`evalExpr_blake3HashDigest32_dataByteList_sound`). -/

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
   evalExpr_array3_inv evalExpr_let_bind_inv)
open IxCC.AiurBackend.Blake3Spec
  (evalExpr_var_eq wv vecV stateV stateL Stream Blake3Contracts checkBlake3World)
open IxCC.AiurBackend.Blake3KeyedSpec
  (eval_compress_custom_state)
open IxCC.AiurBackend.WitnessIO
  (DataByteListDesc DataByteListRel IxVMIOWorld
   dataByteListToStreamName dataByteListToStreamBody dataByteListToStream_sound)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF ExtGL glVal egVal GoldilocksContracts
   checkGoldilocksNativeWorld checkGoldilocksEmulatedWorld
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
  have hisExt : gop.isExt = true := by rcases hgop with rfl | rfl | rfl <;> rfl
  have har : gop.arity = 2 := by rcases hgop with rfl | rfl | rfl <;> rfl
  simp only [compressionOpBody, hisExt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, har] at hbody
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
  simp only [compressionOpBody, GoldilocksOp.isExt, GoldilocksOp.arity,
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

private theorem b3c_ne_iv :
    ∀ k ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      ("_b3_iv" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3m_ne_iv :
    ∀ k ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
      ("_b3_iv" == k) = false := by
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

/-- **Certified backward soundness for 6-argument `blake3.compress`**:
evaluating `blake3CompressStructBody` on any nominal `Digest32` chaining value `cvV`, nominal
`Block16` message block `mV`, and arbitrary `UInt32` `(lo, hi, len, fl)` under `Blake3Contracts`
(connecting directly to `Blake3KeyedSpec.eval_compress_custom_state`) produces the exact nominal
`Digest32StructVal` of `Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl` with unchanged heap. -/
theorem evalExpr_blake3CompressStructBody_sound
    {world : World F} (hb3 : Blake3Contracts world)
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
  | letValue evTup hm evIv =>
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
      rw [hh5] at evIv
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
        simp only [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at evIv
        obtain ⟨vIv, h1, evIvCall, evWrap⟩ := evalExpr_let_bind_inv evIv
        have hIvCal : EvalFn world "Blake3::iv" [] h vIv h1 := by
          have hB3Iv : qualifyName "Blake3::iv" = "Blake3::iv" := rfl
          simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hB3Iv] at evIvCall
          exact evalExpr_call0_inv evIvCall
        obtain ⟨hvIv, hh1⟩ := hb3.iv hIvCal
        rw [hvIv, hh1] at evWrap
        refine evalExpr_wrapDigest32Result_inv (H := (· = h))
          (cv := Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) evWrap ?_
        intro r0 h2 evComp
        set cvBinds := ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)).zip cvList
        set mBinds := ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)).zip mList
        set scBinds : Environment F Nat :=
          [("_b3_lo", wv lo), ("_b3_hi", wv hi), ("_b3_len", wv len), ("_b3_fl", wv fl)]
        set loc1 : Environment F Nat :=
          ("_b3_iv", vecV (F := F) Blake3.Pure.iv) :: ((cvBinds ++ (mBinds ++ scBinds)) ++ loc0)
        have hLookCv : ∀ (i : Nat) (hi : i < 8),
            loc1.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), wv cvV[i]) := by
          intro i hi
          have hmem : "_b3_c" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
          have h1 : cvBinds.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), wv cvV[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j))
              (vs := cvList) b3cNames_nodup (by simp [cvList]) (i := i) (by simp [hi])
            have hget : cvList[i]'(by simp [cvList, hi]) = wv cvV[i] := by
              simp only [cvList, List.getElem_ofFn]; rfl
            simpa only [cvBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, List.find?_cons, b3c_ne_iv _ hmem, List.append_assoc]
          exact find?_append_left h1
        have hLookM : ∀ (i : Nat) (hi : i < 16),
            loc1.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), wv mV[i]) := by
          intro i hi
          have hmem : "_b3_m" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
          have h1 : mBinds.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), wv mV[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j))
              (vs := mList) b3mNames_nodup (by simp [mList]) (i := i) (by simp [hi])
            have hget : mList[i]'(by simp [mList, hi]) = wv mV[i] := by
              simp only [mList, List.getElem_ofFn]; rfl
            simpa only [mBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, List.find?_cons, b3m_ne_iv _ hmem, List.append_assoc]
          rw [find?_append_right (fun p hp => b3m_ne_b3c _ hmem p.1 (List.of_mem_zip hp).1)]
          exact find?_append_left h1
        have hLookSc : ∀ (k : String) (v : SourceValue F),
            k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"] →
            scBinds.find? (·.1 == k) = some (k, v) →
            loc1.find? (·.1 == k) = some (k, v) := by
          intro k v hk hsc
          have hneIv : ("_b3_iv" == k) = false := by
            rcases List.mem_cons.mp hk with rfl | hk
            · rfl
            · rcases List.mem_cons.mp hk with rfl | hk
              · rfl
              · rcases List.mem_cons.mp hk with rfl | hk
                · rfl
                · rcases List.mem_cons.mp hk with rfl | hk
                  · rfl
                  · cases hk
          simp only [loc1, List.find?_cons, hneIv, List.append_assoc]
          rw [find?_append_right (fun p hp => b3scalars_ne_b3c _ hk p.1 (List.of_mem_zip hp).1)]
          rw [find?_append_right (fun p hp => b3scalars_ne_b3m _ hk p.1 (List.of_mem_zip hp).1)]
          exact find?_append_left hsc
        have hB3Comp : qualifyName "Blake3::compress" = "Blake3::compress" := rfl
        simp only [callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          hB3Comp] at evComp
        obtain ⟨v0, vst, hmid, hm2, ev0, evSt, hcal⟩ := evalExpr_call2_inv evComp
        obtain ⟨hv0, hhmid⟩ := evalExpr_literal_inv ev0
        rw [hv0] at hcal
        rw [hhmid] at evSt
        cases evSt with
        | array hst =>
          simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
            Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map] at hst
          obtain ⟨v123, vMOut, h3, hv123, h123, hMOut⟩ := evalArgs_append_inv hst
          obtain ⟨v12, vScOut, h2s, hv12, h12, hScOut⟩ := evalArgs_append_inv h123
          obtain ⟨vCvOut, vIvOut, h1s, hvCvIv, hCvOut, hIvOut⟩ := evalArgs_append_inv h12
          obtain ⟨hvCvOut, hh1s⟩ := evalArgs_map_inv (List.range 8)
            (f := fun i => Aiur.Generic.Expr.var ("_b3_c" ++ String.ofList (Lower.natDigits i)))
            (g := fun i => if hi : i < 8 then wv cvV[i] else .tuple [])
            (fun i hi ha v hb evi => by
              have hilt : i < 8 := List.mem_range.mp hi
              simp only [hilt, ↓reduceDIte]
              exact evalExpr_var_eq (hLookCv i hilt) evi) hCvOut
          rw [hh1s] at hIvOut
          have hIvOut' : EvalArgs world [] loc1
              ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_iv") i)
              h vIvOut h2s := hIvOut
          obtain ⟨hvIvOut, hh2s⟩ := evalArgs_map_inv [0, 1, 2, 3]
            (f := fun i => Aiur.Generic.Expr.index (.var "_b3_iv") i)
            (g := fun i => if hi : i < 8 then wv Blake3.Pure.iv[i] else .tuple [])
            (fun i hi ha v hb evi => by
              have hilt : i < 8 := by
                rcases List.mem_cons.mp hi with rfl | hi
                · decide
                · rcases List.mem_cons.mp hi with rfl | hi
                  · decide
                  · rcases List.mem_cons.mp hi with rfl | hi
                    · decide
                    · rcases List.mem_cons.mp hi with rfl | hi
                      · decide
                      · cases hi
              simp only [hilt, ↓reduceDIte]
              obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
              obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := vecV (F := F) Blake3.Pure.iv) (by simp [loc1]) evt
              rw [hvt] at hpr
              rw [proj_vecV Blake3.Pure.iv i hilt, Except.ok.injEq] at hpr
              exact ⟨hpr.symm, hha⟩) hIvOut'
          rw [hh2s] at hScOut
          cases hScOut with | cons elo t0 =>
          cases t0 with | cons ehi t1 =>
          cases t1 with | cons elen t2 =>
          cases t2 with | cons efl t3 =>
          cases t3
          obtain ⟨hlo, hhlo⟩ := evalExpr_var_eq (hLookSc "_b3_lo" (wv lo) (by simp) (by simp [scBinds])) elo
          obtain ⟨hhi, hhhi⟩ := evalExpr_var_eq (hLookSc "_b3_hi" (wv hi) (by simp) (by simp [scBinds])) ehi
          obtain ⟨hlen, hhlen⟩ := evalExpr_var_eq (hLookSc "_b3_len" (wv len) (by simp) (by simp [scBinds])) elen
          obtain ⟨hfl, hhfl⟩ := evalExpr_var_eq (hLookSc "_b3_fl" (wv fl) (by simp) (by simp [scBinds])) efl
          rw [hhlo] at hhhi; rw [hhhi] at hhlen; rw [hhlen] at hhfl
          rw [hhfl] at hMOut
          obtain ⟨hvMOut, hhm2⟩ := evalArgs_map_inv (List.range 16)
            (f := fun i => Aiur.Generic.Expr.var ("_b3_m" ++ String.ofList (Lower.natDigits i)))
            (g := fun i => if hi : i < 16 then wv mV[i] else .tuple [])
            (fun i hi ha v hb evi => by
              have hilt : i < 16 := List.mem_range.mp hi
              simp only [hilt, ↓reduceDIte]
              exact evalExpr_var_eq (hLookM i hilt) evi) hMOut
          rw [hv123, hv12, hvCvIv, hvCvOut, hvIvOut, hlo, hhi, hlen, hfl, hvMOut, hhm2] at hcal
          have hstEq :
              Value.tuple
                (((List.range 8).map fun i => if hi : i < 8 then wv (F := F) cvV[i] else .tuple []) ++
                 ([0, 1, 2, 3].map fun i => if hi : i < 8 then wv (F := F) Blake3.Pure.iv[i] else .tuple []) ++
                 [wv lo, wv hi, wv len, wv fl] ++
                 ((List.range 16).map fun i => if hi : i < 16 then wv (F := F) mV[i] else .tuple [])) =
              stateV (Blake3.Pure.initialWords cvV (u64OfLoHi lo hi) len fl) mV := by
            simp only [stateV, stateL]
            congr 1
            have hM16 :
                ((List.range 16).map fun i => if hi : i < 16 then wv (F := F) mV[i] else .tuple []) =
                List.ofFn (fun k : Fin 16 => (wv mV[k] : SourceValue F)) := rfl
            have hS16 :
                (((List.range 8).map fun i => if hi : i < 8 then wv (F := F) cvV[i] else .tuple []) ++
                 ([0, 1, 2, 3].map fun i => if hi : i < 8 then wv (F := F) Blake3.Pure.iv[i] else .tuple []) ++
                 [wv lo, wv hi, wv len, wv fl]) =
                List.ofFn (fun k : Fin 16 =>
                  (wv (Blake3.Pure.initialWords cvV (u64OfLoHi lo hi) len fl)[k] : SourceValue F)) := by
              simp only [Blake3.Pure.initialWords, u64OfLoHi_toUInt32, u64OfLoHi_shiftRight32]
              rfl
            rw [hM16, hS16]
          rw [hstEq] at hcal
          simp only [Nat.cast_zero] at hcal
          exact eval_compress_custom_state hb3 hcal

/-- **Certified function-body backward soundness for `compressionOpBody (.blake3 .compress)`**:
connects `compressionOpBody (.blake3 .compress)` directly to `Blake3.Pure.compress` via
`Blake3KeyedSpec.eval_compress_custom_state` for arbitrary custom chaining values, 64-bit counters,
block lengths, and domain/block flags. -/
theorem evalExpr_compressionOpBody_blake3_compress_sound
    {world : World F} (hb3 : Blake3Contracts world)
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
    exact evalExpr_blake3CompressStructBody_sound hb3 hnd hCv hM ev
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
    (blake3Contracts_goldilocks hb3) hnd hCvSpec hMSpec hOutSpec hbody hCv hM ev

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
    (blake3Contracts_bn254 hb3) hnd hCvSpec hMSpec hOutSpec hbody hCv hM ev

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
    (blake3Contracts_bls12381 hb3) hnd hCvSpec hMSpec hOutSpec hbody hCv hM ev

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

end IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof
