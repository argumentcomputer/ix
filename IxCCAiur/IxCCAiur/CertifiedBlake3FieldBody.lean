import IxCCAiur.CompressionIntrinsicsStarkWireProof

/-! # `.field`-word `blake3.compress` body on arbitrary field inputs -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBlake3FieldBody

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon
   vE litE letE callE)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalExpr_var_inv evalExpr_index_inv evalExpr_call1_inv evalExpr_let_bind_inv)
open IxCC.AiurBackend.Blake3Spec (evalExpr_var_eq wv vecV Blake3Contracts)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof
  (u32FieldOrObj FieldDigest32StructVal u64OfLoHi isU32Word_eq_wv)
open private find?_zip_nodup find?_append_left find?_append_right matchPattern_u32FieldOrObj
  b3scalars_ne_b3c b3scalars_ne_b3m b3c_ne_hib b3c_ne_lob b3m_ne_hib b3m_ne_lob b3m_ne_b3c
  b3cNames_nodup b3mNames_nodup evalArgs_map_inv evalArgs_append_inv u64v_of_lo_hi
  eval_compress_u32_sound constructorName_named_nil matchListWith_attach evalExpr_construct_inv
  from IxCCAiur.CompressionIntrinsicsStarkWireProof

variable {F : Type} [Field F] [DecidableEq F]

/-- The library contracts `blake3CompressFieldStructBody` relies on: the 5-argument
`Blake3::compress`, `UInt32::to_bytes` and `Blake3::pack_digest`. Both the full BLAKE3 library
world and the compression sub-world (with `Blake3::pack_digest`) provide them. -/
structure FieldCompressContracts (world : World F) : Prop where
  compress : ∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64} {len fl : UInt32}
    {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::compress"
      [vecV cv, vecV m, Blake3Spec.u64v c, .field (len.toNat : F), .field (fl.toNat : F)] h r h' →
    r = vecV (Blake3.Pure.compress cv m c len fl) ∧ h' = h
  u32_to_bytes : ∀ {x r : SourceValue F} {h h' : Heap F},
    EvalFn world "UInt32::to_bytes" [x] h r h' → r = x ∧ h' = h
  pack_digest : ∀ {cv : Blake3.Pure.CV} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::pack_digest" [vecV cv] h r h' →
    r = .tuple ((Aiur.Library.Blake3.packDigest F cv).toList.map .field) ∧ h' = h

/-- The contracts from the full BLAKE3 library world. -/
theorem FieldCompressContracts.ofLibraryWorld {world : World F} (hc : U32.Compatible F)
    (lib : Blake3Spec.Blake3LibraryWorld world) : FieldCompressContracts world where
  compress := eval_compress_u32_sound hc lib
  u32_to_bytes := Blake3Spec.eval_u32_to_bytes lib
  pack_digest := (Blake3Contracts.ofLibraryWorld hc lib).pack_digest

/-! ### `.field`-word `blake3.compress` on arbitrary field inputs

`evalExpr_blake3CompressFieldStructBody_sound` assumes its inputs already encode `UInt32` words.
Under `--field-lower` a caller may pass any field element (for instance a natural below `2^56`).
The lowered body rebuilds every chaining-value word, message word and counter half with
`UInt32::from_field`, so a successful evaluation shows each of them encodes a word;
`evalExpr_blake3CompressFieldStructBody_soundF` states the result for arbitrary inputs. -/

/-- Field or boxed `Prog::Obj::N` encoding of an arbitrary field element. -/
def fieldOrObjF (isObj : Bool) (x : F) : SourceValue F :=
  if isObj then .construct (qualified Lower.objName) "N" [.field x] else .field x

omit [DecidableEq F] in
theorem fieldOrObjF_word (isObj : Bool) (w : UInt32) :
    fieldOrObjF isObj (w.toNat : F) = u32FieldOrObj F isObj w := rfl

private theorem matchPattern_fieldOrObjF {world : World F} {h : Heap F}
    (isObj : Bool) (nm : String) (x : F) :
    world.matchPattern [] h
      (qualifyPatF F (if isObj then Lower.pN (.bind nm) else .bind nm))
      (fieldOrObjF isObj x) =
      .ok (some [(nm, .field x)]) := by
  cases isObj with
  | false =>
    simp [fieldOrObjF, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith, pure, Except.pure]
  | true =>
    have hObjNoCol : hasDoubleColon Lower.objName.toList = false := rfl
    have hq : qualifyPatF F (Lower.pN (.bind nm)) =
        .construct (.named (qualified Lower.objName) []) "N" [.bind nm] := by
      simp only [Lower.pN, Lower.objTy, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
        Lower.qualifyTy, List.map, qualifyName, hObjNoCol, Bool.false_eq_true, ↓reduceIte]
    simp only [↓reduceIte, hq, fieldOrObjF, World.matchPattern, matchPatternWith,
      constructorName_named_nil, matchListWith_attach, List.length_cons, List.length_nil,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      matchListWith, bind, Except.bind, pure, Except.pure, List.append_nil]

private theorem matchListWith_fieldWordsF {world : World F} {h : Heap F}
    (isObjs : List Bool) (pfx : String) (n : Nat) (vec : Vector F n) :
    ∀ (is : List Nat), (∀ i ∈ is, i < n) →
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        (is.map fun i =>
          qualifyPatF F (if isObjs.getD i false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits i)))
          else .bind (pfx ++ String.ofList (Lower.natDigits i))))
        (is.map fun i =>
          if hi : i < n then fieldOrObjF (isObjs.getD i false) vec[i] else .tuple []) =
        .ok (some (is.map fun i =>
          (pfx ++ String.ofList (Lower.natDigits i),
            if hi : i < n then .field vec[i] else .tuple [])))
  | [], _ => rfl
  | i :: rest, hlt => by
    have hi : i < n := hlt i List.mem_cons_self
    have hrest := matchListWith_fieldWordsF (world := world) (h := h) isObjs pfx n vec rest
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
    have hm1 := matchPattern_fieldOrObjF (world := world) (h := h)
      (isObjs.getD i false) (pfx ++ String.ofList (Lower.natDigits i)) vec[i]
    simp only [World.matchPattern] at hm1
    simp only [List.map_cons, hi, ↓reduceDIte, matchListWith, hm1, hrest,
      bind, Except.bind, pure, Except.pure, List.cons_append, List.nil_append]

private theorem matchPattern_fieldWordsStructPatF {world : World F} {h : Heap F}
    {s : FieldWordsStructSpec} {pfx : String} {n : Nat} {vec : Vector F n} :
    world.matchPattern [] h (qualifyPatF F (fieldWordsStructPat s pfx n))
      (.construct (qualifyName s.enumName) s.mkCtor
        ((List.range n).map fun i =>
          if hi : i < n then fieldOrObjF (s.isObjs.getD i false) vec[i] else .tuple [])) =
      .ok (some (((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).zip
        (List.ofFn fun k : Fin n => .field vec[k]))) := by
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
  rw [matchListWith_fieldWordsF s.isObjs pfx n vec (List.range n) (fun _ hi => List.mem_range.mp hi)]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hilt : i < n := by simp at h1; exact h1
    simp [hilt]

/-- The `UInt32` word a field element encodes, when it encodes one (`0` otherwise). -/
@[irreducible] noncomputable def wordOfF (x : F) : UInt32 := by
  classical
  exact if h : ∃ w : UInt32, x = (w.toNat : F) then Classical.choose h else 0

omit [DecidableEq F] in
theorem wordOfF_eq (hU32Inj : U32.Compatible F) {x : F} {w : UInt32}
    (hx : x = (w.toNat : F)) : wordOfF x = w := by
  have hex : ∃ w : UInt32, x = (w.toNat : F) := ⟨w, hx⟩
  unfold wordOfF
  split
  case isFalse hn => exact absurd hex hn
  rename_i hex
  have hs := Classical.choose_spec hex
  have hlt1 : (Classical.choose hex).toNat < U32.base := (Classical.choose hex).toNat_lt
  have hlt2 : w.toNat < U32.base := w.toNat_lt
  have m1 : (Classical.choose hex).toNat ∈ Set.Iio (3 * U32.base) := by
    change _ < 3 * U32.base; omega
  have m2 : w.toNat ∈ Set.Iio (3 * U32.base) := by
    change _ < 3 * U32.base; omega
  exact UInt32.toNat_inj.mp (hU32Inj m1 m2 (hs.symm.trans hx))

private theorem evalExpr_u32FromField_var_invF {world : World F}
    (hU32Inj : U32.Compatible F)
    (hu32ff : ∀ v h r h', EvalFn world "UInt32::from_field" [v] h r h' →
      ∃ n, n < U32.base ∧ v = .field (n : F) ∧ TypedWorld.isU32Word n r ∧ h' = h)
    {locals : Environment F Nat} {nm : String} {x : F}
    {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == nm) = some (nm, .field x))
    (ev : EvalExpr world [] locals (.call "UInt32::from_field" (some []) [.var nm]) h r h') :
    x = ((wordOfF x).toNat : F) ∧ r = wv (wordOfF x) ∧ h' = h := by
  obtain ⟨varg, hm, eVar, hcal⟩ := evalExpr_call1_inv ev
  obtain ⟨hvarg, rfl⟩ := evalExpr_var_eq (v := .field x) hlook eVar
  rw [hvarg] at hcal
  obtain ⟨n, hnLt, hEqF, hWord, rfl⟩ := hu32ff _ _ _ _ hcal
  have hn32 : n < 2 ^ 32 := by simpa [U32.base] using hnLt
  have hnw : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hn32
  have hx : x = ((UInt32.ofNat n).toNat : F) := by rw [hnw]; exact Value.field.inj hEqF
  have hw := wordOfF_eq hU32Inj hx
  refine ⟨hw ▸ hx, ?_, rfl⟩
  rw [hw]
  apply isU32Word_eq_wv
  rw [hnw]; exact hWord

private theorem evalArgs_map_inv_prop {world : World F} {locals : Environment F Nat}
    {α : Type} (xs : List α) (f : α → Aiur.Generic.Expr F) (g : α → SourceValue F)
    (P : α → Prop)
    (hstep : ∀ a ∈ xs, ∀ ha v hb, EvalExpr world [] locals (f a) ha v hb →
      v = g a ∧ hb = ha ∧ P a)
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs.map f) h vs h') :
    vs = xs.map g ∧ h' = h ∧ ∀ a ∈ xs, P a := by
  induction xs generalizing h vs with
  | nil => cases ev; exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | cons a xs ih =>
    cases ev with
    | cons ev1 evRest =>
      obtain ⟨rfl, rfl, hpa⟩ := hstep a List.mem_cons_self _ _ _ ev1
      obtain ⟨rfl, rfl, hrest⟩ := ih (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) evRest
      refine ⟨rfl, rfl, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hpa
      · exact hrest b hb

/-- `evalExpr_wrapFieldDigest32Result_inv` from the `Blake3::pack_digest` contract alone. -/
private theorem evalExpr_wrapFieldDigest32Result_invK {world : World F}
    {locals : Environment F Nat} (K : FieldCompressContracts world)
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
  obtain ⟨rfl, rfl⟩ := K.pack_digest hcalPd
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

/-- The raw `Blake3::compress` call of `blake3CompressFieldStructBody`, evaluated in any
environment binding the word names to field elements and the counter bytes to words. -/
private theorem evalExpr_rawCompressF
    {world : World F} (hU32Inj : U32.Compatible F) (K : FieldCompressContracts world)
    (hu32ff : ∀ v h r h', EvalFn world "UInt32::from_field" [v] h r h' →
      ∃ n, n < U32.base ∧ v = .field (n : F) ∧ TypedWorld.isU32Word n r ∧ h' = h)
    (cvX : Vector F 8) (mX : Vector F 16) {lo hi len fl : UInt32}
    {loc1 : Environment F Nat}
    (hLookCv : ∀ (i : Nat) (hi8 : i < 8),
      loc1.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
        some ("_b3_c" ++ String.ofList (Lower.natDigits i), .field cvX[i]))
    (hLookM : ∀ (i : Nat) (hi16 : i < 16),
      loc1.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
        some ("_b3_m" ++ String.ofList (Lower.natDigits i), .field mX[i]))
    (hLob : loc1.find? (·.1 == "_b3_lob") = some ("_b3_lob", wv lo))
    (hHib : loc1.find? (·.1 == "_b3_hib") = some ("_b3_hib", wv hi))
    (hLen : loc1.find? (·.1 == "_b3_len") = some ("_b3_len", .field (len.toNat : F)))
    (hFl : loc1.find? (·.1 == "_b3_fl") = some ("_b3_fl", .field (fl.toNat : F)))
    {h h3 : Heap F} {r0 : SourceValue F}
    (evComp : EvalExpr world [] loc1 (qualifyExprF F
      (callE "Blake3::compress"
        [.array ((List.range 8).map fun i =>
          callE "UInt32::from_field" [vE ("_b3_c" ++ String.ofList (Lower.natDigits i))]),
         .array ((List.range 16).map fun i =>
          callE "UInt32::from_field" [vE ("_b3_m" ++ String.ofList (Lower.natDigits i))]),
         .array (([0, 1, 2, 3].map fun i => .index (vE "_b3_lob") i) ++
            ([0, 1, 2, 3].map fun i => .index (vE "_b3_hib") i)),
         vE "_b3_len", vE "_b3_fl"])) h r0 h3) :
    r0 = vecV (Blake3.Pure.compress (Vector.ofFn fun k : Fin 8 => wordOfF cvX[k])
        (Vector.ofFn fun k : Fin 16 => wordOfF mX[k]) (u64OfLoHi lo hi) len fl) ∧ h3 = h ∧
      (∀ i (hi : i < 8), cvX[i] = ((wordOfF cvX[i]).toNat : F)) ∧
      (∀ i (hi : i < 16), mX[i] = ((wordOfF mX[i]).toNat : F)) := by
  set cvV : Blake3.Pure.CV := Vector.ofFn fun k : Fin 8 => wordOfF cvX[k]
  set mV : Blake3.Pure.Block := Vector.ofFn fun k : Fin 16 => wordOfF mX[k]
  have hU32FF : qualifyName "UInt32::from_field" = "UInt32::from_field" := rfl
  have hB3Comp : qualifyName "Blake3::compress" = "Blake3::compress" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
    Option.map_some, hB3Comp] at evComp
  obtain ⟨vCvOut, vMOut, vCtrOut, vLenOut, vFlOut, hc1, hc2, hc3, hc4, hcm,
    evCvArr, evMArr, evCtrArr, evLenVar, evFlVar, hcal⟩ :=
    Blake3Spec.evalExpr_call5_inv evComp
  cases evCvArr with
  | array hCvOut =>
    simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map,
      List.map, Option.map_some, hU32FF] at hCvOut
    obtain ⟨hvCvOut, hhc1, hCvW⟩ := evalArgs_map_inv_prop (List.range 8)
      (f := fun i => .call "UInt32::from_field" (some []) [.var ("_b3_c" ++ String.ofList (Lower.natDigits i))])
      (g := fun i => if hi8 : i < 8 then wv (wordOfF cvX[i]) else .tuple [])
      (P := fun i => ∀ hi8 : i < 8, cvX[i] = ((wordOfF cvX[i]).toNat : F))
      (fun i hi8 _ _ _ evi => by
        have hilt : i < 8 := List.mem_range.mp hi8
        obtain ⟨hx, hv, hh⟩ := evalExpr_u32FromField_var_invF hU32Inj hu32ff (hLookCv i hilt) evi
        simp only [hilt, ↓reduceDIte]
        exact ⟨hv, hh, fun _ => hx⟩) hCvOut
    rw [hhc1] at evMArr
    cases evMArr with
    | array hMOut =>
      simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, Option.map_some, hU32FF] at hMOut
      obtain ⟨hvMOut, hhc2, hMW⟩ := evalArgs_map_inv_prop (List.range 16)
        (f := fun i => .call "UInt32::from_field" (some []) [.var ("_b3_m" ++ String.ofList (Lower.natDigits i))])
        (g := fun i => if hi16 : i < 16 then wv (wordOfF mX[i]) else .tuple [])
        (P := fun i => ∀ hi16 : i < 16, mX[i] = ((wordOfF mX[i]).toNat : F))
        (fun i hi16 _ _ _ evi => by
          have hilt : i < 16 := List.mem_range.mp hi16
          obtain ⟨hx, hv, hh⟩ := evalExpr_u32FromField_var_invF hU32Inj hu32ff (hLookM i hilt) evi
          simp only [hilt, ↓reduceDIte]
          exact ⟨hv, hh, fun _ => hx⟩) hMOut
      rw [hhc2] at evCtrArr
      cases evCtrArr with
      | array hCtrOut =>
        simp only [List.map_append] at hCtrOut
        obtain ⟨vLoB, vHiB, hmidC, hvCtrEq, hLoB, hHiB⟩ := evalArgs_append_inv hCtrOut
        have hLoB' : EvalArgs world [] loc1
            ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
            h vLoB hmidC := by
          simpa only [List.map_cons, List.map_nil, vE, qualifyExpr, Aiur.Generic.Expr.map] using hLoB
        obtain ⟨hvLoB, hhmidC⟩ := evalArgs_map_inv [0, 1, 2, 3]
          (f := fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
          (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes lo)[i] else .tuple [])
          (fun i hmemI _ _ _ evi => by
            obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
            obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) lo) hLob evt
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
          simpa only [List.map_cons, List.map_nil, vE, qualifyExpr, Aiur.Generic.Expr.map] using hHiB
        obtain ⟨hvHiB, hhc3⟩ := evalArgs_map_inv [0, 1, 2, 3]
          (f := fun i => Aiur.Generic.Expr.index (.var "_b3_hib") i)
          (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes hi)[i] else .tuple [])
          (fun i hmemI _ _ _ evi => by
            obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
            obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) hi) hHib evt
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
        obtain ⟨rfl, hhc4⟩ := evalExpr_var_eq hLen evLenVar
        rw [hhc4] at evFlVar
        obtain ⟨rfl, hhcm⟩ := evalExpr_var_eq hFl evFlVar
        rw [hhcm] at hcal
        rw [hvCvOut, hvMOut, hvCtrEq, hvLoB, hvHiB] at hcal
        have hCvEq : Value.tuple
            ((List.range 8).map fun i => if hi8 : i < 8 then wv (F := F) (wordOfF cvX[i]) else .tuple []) =
            vecV cvV := by
          unfold vecV
          refine congrArg Value.tuple (List.ext_getElem (by simp) fun i h1 _ => ?_)
          have hilt : i < 8 := by simpa using h1
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hilt, ↓reduceDIte, cvV,
            Fin.getElem_fin, Vector.getElem_ofFn]
        have hMEq : Value.tuple
            ((List.range 16).map fun i => if hi16 : i < 16 then wv (F := F) (wordOfF mX[i]) else .tuple []) =
            vecV mV := by
          unfold vecV
          refine congrArg Value.tuple (List.ext_getElem (by simp) fun i h1 _ => ?_)
          have hilt : i < 16 := by simpa using h1
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hilt, ↓reduceDIte, mV,
            Fin.getElem_fin, Vector.getElem_ofFn]
        rw [hCvEq, hMEq, u64v_of_lo_hi] at hcal
        obtain ⟨hr0, hh0'⟩ := K.compress hcal
        exact ⟨hr0, hh0', fun i hi8 => hCvW i (List.mem_range.mpr hi8) hi8,
          fun i hi16 => hMW i (List.mem_range.mpr hi16) hi16⟩

/-- **Backward soundness of `blake3CompressFieldStructBody` on arbitrary field inputs**: a
successful evaluation shows that every chaining-value word, message word and counter half
encodes a `UInt32` word (`wordOfF`), and the result is `Blake3.Pure.compress` of those words. -/
theorem evalExpr_blake3CompressFieldStructBody_soundF
    {world : World F} (hU32Inj : U32.Compatible F) (K : FieldCompressContracts world)
    (hu32ff : ∀ v h r h', EvalFn world "UInt32::from_field" [v] h r h' →
      ∃ n, n < U32.base ∧ v = .field (n : F) ∧ TypedWorld.isU32Word n r ∧ h' = h)
    {sCv sM : FieldWordsStructSpec}
    {dOut : WitnessIO.DigestWordsDesc} {outIsObjs : List Bool}
    {cv m ctrLo ctrHi blockLen flags : String}
    {loIsObj hiIsObj lenIsObj flIsObj : Bool}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    (cvX : Vector F 8) (mX : Vector F 16) (loX hiX : F) {len fl : UInt32}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [(cv, .construct (qualifyName sCv.enumName) sCv.mkCtor ((List.range 8).map fun i =>
          if hi : i < 8 then fieldOrObjF (sCv.isObjs.getD i false) cvX[i] else .tuple [])),
       (m, .construct (qualifyName sM.enumName) sM.mkCtor ((List.range 16).map fun i =>
          if hi : i < 16 then fieldOrObjF (sM.isObjs.getD i false) mX[i] else .tuple [])),
       (ctrLo, fieldOrObjF loIsObj loX), (ctrHi, fieldOrObjF hiIsObj hiX),
       (blockLen, u32FieldOrObj F lenIsObj len), (flags, u32FieldOrObj F flIsObj fl)]
      (qualifyExprF F (blake3CompressFieldStructBody sCv sM dOut outIsObjs
        cv m ctrLo ctrHi blockLen flags loIsObj hiIsObj lenIsObj flIsObj))
      h r h') :
    (∀ i (hi : i < 8), cvX[i] = ((wordOfF cvX[i]).toNat : F)) ∧
    (∀ i (hi : i < 16), mX[i] = ((wordOfF mX[i]).toNat : F)) ∧
    loX = ((wordOfF loX).toNat : F) ∧ hiX = ((wordOfF hiX).toNat : F) ∧
    FieldDigest32StructVal F dOut outIsObjs
      (Blake3.Pure.compress (Vector.ofFn fun k : Fin 8 => wordOfF cvX[k])
        (Vector.ofFn fun k : Fin 16 => wordOfF mX[k])
        (u64OfLoHi (wordOfF loX) (wordOfF hiX)) len fl) r ∧ h' = h := by
  set cvList : List (SourceValue F) := List.ofFn fun k : Fin 8 => .field cvX[k]
  set mList : List (SourceValue F) := List.ofFn fun k : Fin 16 => .field mX[k]
  set vCv0 : SourceValue F := .construct (qualifyName sCv.enumName) sCv.mkCtor
      ((List.range 8).map fun i =>
        if hi : i < 8 then fieldOrObjF (sCv.isObjs.getD i false) cvX[i] else .tuple [])
  set vM0 : SourceValue F := .construct (qualifyName sM.enumName) sM.mkCtor
      ((List.range 16).map fun i =>
        if hi : i < 16 then fieldOrObjF (sM.isObjs.getD i false) mX[i] else .tuple [])
  set loc0 : Environment F Nat :=
    [(cv, vCv0), (m, vM0),
     (ctrLo, fieldOrObjF loIsObj loX), (ctrHi, fieldOrObjF hiIsObj hiX),
     (blockLen, u32FieldOrObj F lenIsObj len), (flags, u32FieldOrObj F flIsObj fl)]
  have hloc0 : ∀ {i : Nat} (hidx : i < 6),
      loc0.find? (·.1 == [cv, m, ctrLo, ctrHi, blockLen, flags][i]) =
        some ([cv, m, ctrLo, ctrHi, blockLen, flags][i],
          [vCv0, vM0, fieldOrObjF loIsObj loX, fieldOrObjF hiIsObj hiX,
           u32FieldOrObj F lenIsObj len, u32FieldOrObj F flIsObj fl][i]) :=
    fun hidx => find?_zip_nodup (vs :=
          [vCv0, vM0, fieldOrObjF loIsObj loX, fieldOrObjF hiIsObj hiX,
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
      have hmCv := matchPattern_fieldWordsStructPatF (world := world) (h := h) (s := sCv)
        (pfx := "_b3_c") (n := 8) (vec := cvX)
      have hmM := matchPattern_fieldWordsStructPatF (world := world) (h := h) (s := sM)
        (pfx := "_b3_m") (n := 16) (vec := mX)
      have hmLo := matchPattern_fieldOrObjF (world := world) (h := h) loIsObj "_b3_lo" loX
      have hmHi := matchPattern_fieldOrObjF (world := world) (h := h) hiIsObj "_b3_hi" hiX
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
        [("_b3_lo", .field loX), ("_b3_hi", .field hiX),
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
      obtain ⟨hLoX, rfl, hh1a⟩ := evalExpr_u32FromField_var_invF hU32Inj hu32ff
        (hLookScBase "_b3_lo" (.field loX) (by simp) (by simp [scBinds])) evLoW
      rw [hh1a] at calLob
      obtain ⟨rfl, hh1⟩ := K.u32_to_bytes calLob
      rw [hh1] at evHib
      obtain ⟨vHib, h2, evHibCall, evWrap⟩ := evalExpr_let_bind_inv evHib
      simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hU32TB, hU32FF] at evHibCall
      obtain ⟨vHiW, h2a, evHiW, calHib⟩ := evalExpr_call1_inv evHibCall
      obtain ⟨hHiX, rfl, hh2a⟩ := evalExpr_u32FromField_var_invF hU32Inj hu32ff (by
        simp only [List.find?_cons]
        exact hLookScBase "_b3_hi" (.field hiX) (by simp) (by simp [scBinds])) evHiW
      rw [hh2a] at calHib
      obtain ⟨rfl, hh2⟩ := K.u32_to_bytes calHib
      rw [hh2] at evWrap
      set lo := wordOfF loX
      set hi := wordOfF hiX
      set cvV : Blake3.Pure.CV := Vector.ofFn fun k : Fin 8 => wordOfF cvX[k]
      set mV : Blake3.Pure.Block := Vector.ofFn fun k : Fin 16 => wordOfF mX[k]
      have hFin : FieldDigest32StructVal F dOut outIsObjs
            (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧
          (h' = h ∧ (∀ i (hi : i < 8), cvX[i] = ((wordOfF cvX[i]).toNat : F)) ∧
            (∀ i (hi : i < 16), mX[i] = ((wordOfF mX[i]).toNat : F))) := by
        refine evalExpr_wrapFieldDigest32Result_invK K
          (H := fun h1 => h1 = h ∧ (∀ i (hi : i < 8), cvX[i] = ((wordOfF cvX[i]).toNat : F)) ∧
            (∀ i (hi : i < 16), mX[i] = ((wordOfF mX[i]).toNat : F)))
          (cv := Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) evWrap ?_
        intro r0 h3 evComp
        set loc1 : Environment F Nat := ("_b3_hib", wv hi) :: ("_b3_lob", wv lo) :: locBase
        have hLookCv : ∀ (i : Nat) (hi8 : i < 8),
            loc1.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), .field cvX[i]) := by
          intro i hi8
          have hmem : "_b3_c" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi8, rfl⟩
          have h1 : cvBinds.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), .field cvX[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j))
              (vs := cvList) b3cNames_nodup (by simp [cvList]) (i := i) (by simp [hi8])
            have hget : cvList[i]'(by simp [cvList, hi8]) = .field cvX[i] := by
              simp only [cvList, List.getElem_ofFn]; rfl
            simpa only [cvBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, locBase, List.find?_cons, b3c_ne_hib _ hmem, b3c_ne_lob _ hmem,
            List.append_assoc]
          exact find?_append_left h1
        have hLookM : ∀ (i : Nat) (hi16 : i < 16),
            loc1.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), .field mX[i]) := by
          intro i hi16
          have hmem : "_b3_m" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi16, rfl⟩
          have h1 : mBinds.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), .field mX[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j))
              (vs := mList) b3mNames_nodup (by simp [mList]) (i := i) (by simp [hi16])
            have hget : mList[i]'(by simp [mList, hi16]) = .field mX[i] := by
              simp only [mList, List.getElem_ofFn]; rfl
            simpa only [mBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, locBase, List.find?_cons, b3m_ne_hib _ hmem, b3m_ne_lob _ hmem,
            List.append_assoc]
          rw [find?_append_right (fun p hp => b3m_ne_b3c _ hmem p.1 (List.of_mem_zip hp).1)]
          exact find?_append_left h1
        have hLob : loc1.find? (·.1 == "_b3_lob") = some ("_b3_lob", wv lo) := by simp [loc1]
        have hHib : loc1.find? (·.1 == "_b3_hib") = some ("_b3_hib", wv hi) := by simp [loc1]
        have hLen : loc1.find? (·.1 == "_b3_len") = some ("_b3_len", .field (len.toNat : F)) := by
          simp only [loc1, List.find?_cons]
          exact hLookScBase "_b3_len" (.field (len.toNat : F)) (by simp) (by simp [scBinds])
        have hFl : loc1.find? (·.1 == "_b3_fl") = some ("_b3_fl", .field (fl.toNat : F)) := by
          simp only [loc1, List.find?_cons]
          exact hLookScBase "_b3_fl" (.field (fl.toNat : F)) (by simp) (by simp [scBinds])
        obtain ⟨hr0, hh0', hCvW, hMW⟩ :=
          evalExpr_rawCompressF hU32Inj K hu32ff cvX mX hLookCv hLookM hLob hHib hLen hFl evComp
        exact ⟨hr0, hh0', hCvW, hMW⟩
      obtain ⟨hOut, rfl, hCvW, hMW⟩ := hFin
      exact ⟨hCvW, hMW, hLoX, hHiX, hOut, rfl⟩

end IxCC.AiurBackend.CertifiedBlake3FieldBody
