import IxCCAiur.StreamElimTransport
import IxCCAiur.CompressionIntrinsicsPlain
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

open private qualified_ne_byteStreamEnum_se matchListWith_map_se matchListWith_attach_se constructorName_named_nil_se qualifyPatF_construct_named_se from IxCCAiur.StreamElimCore
open private lookup_mem_se from IxCCAiur.StreamElimTransport

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 5.1 Field-Only Hint Checker & Small Ported Helpers -/

mutual

/-- Decidable check that every `.hint t k _` inside `e` has a field-only core result type
(`coreTyFieldOnly (Lower.qualifyTy t).toCore = true`, covering `.field`, tuples, and arrays of
fields as emitted by `TypedLower`) AND every external (non-`Prog`, `::`-qualified) call target
belongs to `extSet`. -/
def exprHintsFieldOnly (extSet : List String) : Expr → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .builtin _ xs | .construct _ _ _ xs =>
      exprListHintsFieldOnly extSet xs
  | .call nm _ xs =>
      ((!hasDoubleColon nm.toList || isProgQualified nm) || extSet.contains nm) &&
      exprListHintsFieldOnly extSet xs
  | .index x _ | .project x _ | .store x | .load x | .neg x | .member x _ | .control _ x =>
      exprHintsFieldOnly extSet x
  | .repeat x _ => exprHintsFieldOnly extSet x
  | .slice x _ _ => exprHintsFieldOnly extSet x
  | .update _ xs => exprListHintsFieldOnly extSet xs
  | .record _ xs => exprListHintsFieldOnly extSet xs
  | .constructAs _ _ _ xs => exprListHintsFieldOnly extSet xs
  | .hint t k _ => coreTyFieldOnly (Lower.qualifyTy t).toCore && exprHintsFieldOnly extSet k
  | .binary _ l r => exprHintsFieldOnly extSet l && exprHintsFieldOnly extSet r
  | .letValue _ val body => exprHintsFieldOnly extSet val && exprHintsFieldOnly extSet body
  | .matchValue scrut arms => exprHintsFieldOnly extSet scrut && armsHintsFieldOnly extSet arms

def exprListHintsFieldOnly (extSet : List String) : List Expr → Bool
  | [] => true
  | x :: xs => exprHintsFieldOnly extSet x && exprListHintsFieldOnly extSet xs

def armsHintsFieldOnly (extSet : List String) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => exprHintsFieldOnly extSet b && armsHintsFieldOnly extSet rest

end

private theorem exprHintsFieldOnly_firstNilArm {d : DataByteListDesc} {extSet : List String} :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      armsHintsFieldOnly extSet arms = true →
      firstNilArm d arms = some eNil →
      exprHintsFieldOnly extSet eNil = true
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hA, hNil => by
    simp only [armsHintsFieldOnly, Bool.and_eq_true] at hA
    unfold firstNilArm at hNil
    split at hNil
    · injection hNil with hEq; subst hEq; exact hA.1
    · exact exprHintsFieldOnly_firstNilArm hA.2 hNil

private theorem exprHintsFieldOnly_firstConsArm {d : DataByteListDesc} {extSet : List String} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      armsHintsFieldOnly extSet arms = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      exprHintsFieldOnly extSet eCons = true
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hA, hCons => by
    simp only [armsHintsFieldOnly, Bool.and_eq_true] at hA
    unfold firstConsArm at hCons
    cases hm : matchConsArmPat d p with
    | none => rw [hm] at hCons; exact exprHintsFieldOnly_firstConsArm hA.2 hCons
    | some pp =>
      rw [hm] at hCons
      simp only [Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨_, _, rfl⟩
      exact hA.1

theorem absTyNoDClosed_of_coreTyFieldOnly {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} :
    ∀ {t : Lower.Ty}, coreTyFieldOnly (Lower.qualifyTy t).toCore = true →
      absTyNoDClosed d closed (absTyOfLower enums t) = true
  | .field, _ => by simp [absTyOfLower, absTyNoDClosed]
  | .array t 0, _ => by
    simp only [absTyOfLower]
    split <;> simp [absTyNoDClosed, absTyNoDClosedList]
  | .array t (k + 1), h => by
    have ht : coreTyFieldOnly (Lower.qualifyTy t).toCore = true := by
      simp only [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly,
        List.replicate_succ, coreTyFieldOnlyList_iff] at h
      exact h _ List.mem_cons_self
    have hRec := absTyNoDClosed_of_coreTyFieldOnly (d := d) (enums := enums) (closed := closed) ht
    simp only [absTyOfLower]
    cases hAbs : absTyOfLower enums t with
    | pf => simp [absTyNoDClosed]
    | ptr _ | tuple _ | «enum» _ =>
      rw [hAbs] at hRec
      simpa [absTyNoDClosed, absTyNoDClosedList_iff] using hRec
  | .tuple ts, h => by
    simp only [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly,
      coreTyFieldOnlyList_iff] at h
    have hAll : ∀ x ∈ ts, absTyNoDClosed d closed (absTyOfLower enums x) = true := by
      have hGo : ∀ {xs : List Lower.Ty},
          (∀ u ∈ (xs.map Lower.qualifyTy).map Aiur.Generic.Ty.toCore, coreTyFieldOnly u = true) →
          (∀ x ∈ xs, coreTyFieldOnly (Lower.qualifyTy x).toCore = true →
            absTyNoDClosed d closed (absTyOfLower enums x) = true) →
          ∀ x ∈ xs, absTyNoDClosed d closed (absTyOfLower enums x) = true := by
        intro xs hcf hstep y hy
        exact hstep y hy (hcf _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩))
      exact hGo h (fun x _ hx => absTyNoDClosed_of_coreTyFieldOnly hx)
    simp only [absTyOfLower]
    split
    · simp [absTyNoDClosed]
    · simp only [absTyNoDClosed, absTyNoDClosedList_iff]
      intro u hu
      have hMem : ∀ {xs : List Lower.Ty},
          (∀ x ∈ xs, absTyNoDClosed d closed (absTyOfLower enums x) = true) →
          ∀ y ∈ absTyOfLowerList enums xs, absTyNoDClosed d closed y = true := by
        intro xs
        induction xs with
        | nil => intro _ _ hy; simp [absTyOfLowerList] at hy
        | cons x rest ih =>
          intro hall y hy
          simp only [absTyOfLowerList, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hall x List.mem_cons_self
          · exact ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) y hy'
      exact hMem hAll u hu
  | .ptr _, h => by simp [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly] at h
  | .param _, h => by simp [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly] at h
  | .named _ _, h => by
    simp [Lower.qualifyTy, Aiur.Generic.Ty.toCore, coreTyFieldOnly] at h
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

omit [Field F] [DecidableEq F] in
theorem constantSafeForByteList_of_coreTyFieldOnly {d : DataByteListDesc} :
    ∀ {c : Constant F}, coreTyFieldOnly c.type = true → ConstantSafeForByteList d c
  | .field _, _ => by simp [ConstantSafeForByteList]
  | .tuple xs, h => by
    simp only [Value.type, coreTyFieldOnly, coreTyFieldOnlyList_iff] at h
    simp only [ConstantSafeForByteList]
    have hGo : ∀ {ys : List (Constant F)},
        (∀ t ∈ ys.map Value.type, coreTyFieldOnly t = true) →
        (∀ y ∈ ys, coreTyFieldOnly y.type = true → ConstantSafeForByteList d y) →
        ∀ y ∈ ys, ConstantSafeForByteList d y := by
      intro ys hcf hstep z hz
      exact hstep z hz (hcf _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
    exact hGo h (fun y _ hy => constantSafeForByteList_of_coreTyFieldOnly hy)
  | .construct _ _ _, h => by simp [Value.type, coreTyFieldOnly] at h
  | .ptr _ a, _ => Empty.elim a
termination_by c _ => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [DecidableEq F] in
private theorem constantSafeForByteList_streamValRel_se {d : DataByteListDesc}
    {hOpt hOrig : Heap F} :
    ∀ {c : Constant F}, ConstantSafeForByteList d c →
      StreamValRel d hOpt hOrig (c.toValue : SourceValue F) (c.toValue : SourceValue F)
  | .field x, _ => by
    simp only [Constant.toValue, Value.mapAddress]
    exact .field x
  | .tuple xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hc (fun y _ hcy => constantSafeForByteList_streamValRel_se hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .tuple hres
  | .construct nm ctor xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    rcases hc with ⟨hne1, hne2, hxs⟩
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hxs (fun y _ hcy => constantSafeForByteList_streamValRel_se hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .construct hne1 hne2 hres
  | .ptr _ a, _ => Empty.elim a
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

private theorem qualifyName_ne_of_safe_se {d : DataByteListDesc} {nm : String}
    (hne1 : nm ≠ d.enumName) (hne2 : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum := by
  refine ⟨?_, ?_⟩
  · unfold qualifyName
    split
    · exact hne2
    · intro h
      have h1 := congrArg (fun s => s.toList.drop 6) h
      simp [qualified, moduleName, String.toList_append] at h1
      exact hne1 (String.ext h1)
  · intro h
    have hdol := congrArg (fun s => s.toList.contains '$') h
    have hBS : Blake3Spec.byteStreamEnum.toList.contains '$' = true := by
      unfold Blake3Spec.byteStreamEnum Aiur.Generic.Instance.symbol
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, String.toList_ofList]
      rfl
    have hQ : (qualifyName nm).toList.contains '$' = nm.toList.contains '$' := by
      unfold qualifyName
      split
      · rfl
      · unfold qualified moduleName
        have hPre : ("Prog" ++ "::").toList.contains '$' = false := by decide
        rw [String.toList_append, List.contains_append, hPre, Bool.false_or]
    rw [hQ, hBS] at hdol
    rw [hdol] at hNoDol
    cases hNoDol

private theorem qualifyName_eq_qualified_of_noColon_se {nm : String}
    (h : hasDoubleColon nm.toList = false) : qualifyName nm = qualified nm := by
  simp [qualifyName, h]

private theorem qualifyName_eq_self_of_colon_se {nm : String}
    (h : hasDoubleColon nm.toList = true) : qualifyName nm = nm := by
  simp [qualifyName, h]

private theorem isZbsName_zbsHasVar_se (n : Nat) : isZbsName (zbsHasVar n) = true := by
  unfold isZbsName zbsHasVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsByteVar_se (n : Nat) : isZbsName (zbsByteVar n) = true := by
  unfold isZbsName zbsByteVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsRestVar_se (n : Nat) : isZbsName (zbsRestVar n) = true := by
  unfold isZbsName zbsRestVar; rw [String.toList_append]; rfl

private theorem ne_zbsHasVar_of_not_zbs_se {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsHasVar n := by
  intro h; rw [h, isZbsName_zbsHasVar_se] at hx; cases hx

private theorem ne_zbsByteVar_of_not_zbs_se {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsByteVar n := by
  intro h; rw [h, isZbsName_zbsByteVar_se] at hx; cases hx

private theorem ne_zbsRestVar_of_not_zbs_se {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsRestVar n := by
  intro h; rw [h, isZbsName_zbsRestVar_se] at hx; cases hx

private theorem zbsHasVar_ne_zbsByteVar_se (i j : Nat) : zbsHasVar i ≠ zbsByteVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsByteVar, String.toList_append] at hc

private theorem zbsHasVar_ne_zbsRestVar_se (i j : Nat) : zbsHasVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_ne_zbsRestVar_se (i j : Nat) : zbsByteVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsByteVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_inj_se {i j : Nat} (h : zbsByteVar i = zbsByteVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsByteVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem zbsRestVar_inj_se {i j : Nat} (h : zbsRestVar i = zbsRestVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsRestVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem namesNodup_iff_nodup_se {xs : List String} :
    namesNodup xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [namesNodup]
  | cons x rest ih =>
    simp [namesNodup, Bool.and_eq_true, List.nodup_cons, ih]

private theorem find?_eq_some_of_mem_nodup_se {α : Type} {key : α → String}
    {xs : List α} (hnd : (xs.map key).Nodup) {x : α} (hmem : x ∈ xs) :
    xs.find? (fun a => key a == key x) = some x := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [List.find?]
    · have hne : key a ≠ key x := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨x, hrest, rfl⟩)
      simp [List.find?, beq_eq_false_iff_ne.mpr hne, ih hnd.2 hrest]

private theorem findDataByteListDesc_ctors_se {enums : List Aiur.Generic.EnumDecl}
    {d : DataByteListDesc}
    (hDesc : findDataByteListDesc enums (.named d.enumName []) = some d)
    (hCtorNd : ∀ ed ∈ enums, (ed.constructors.map (·.name)).Nodup) :
    (enums.any (·.name == d.enumName) = true) ∧
    findEnumCtorFields enums d.enumName d.nilCtor = some [] ∧
    findEnumCtorFields enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])] := by
  unfold findDataByteListDesc at hDesc
  dsimp only at hDesc
  cases hEn : enums.find? (·.name == d.enumName) with
  | none => rw [hEn] at hDesc; simp at hDesc
  | some ed =>
    rw [hEn] at hDesc
    dsimp only at hDesc
    split at hDesc
    · cases hNil : ed.constructors.find? (·.fields.isEmpty) with
      | none => rw [hNil] at hDesc; simp at hDesc
      | some cNil =>
        rw [hNil] at hDesc
        cases hCons : ed.constructors.find? (fun c => c.fields == [.field, .ptr (.named d.enumName [])]) with
        | none => rw [hCons] at hDesc; simp at hDesc
        | some cCons =>
          rw [hCons] at hDesc
          simp only [Option.some.injEq] at hDesc
          have hNilEq : cNil.name = d.nilCtor := congrArg DataByteListDesc.nilCtor hDesc
          have hConsEq : cCons.name = d.consCtor := congrArg DataByteListDesc.consCtor hDesc
          have hNilEmpty : cNil.fields = [] := List.isEmpty_iff.mp (by simpa using List.find?_some hNil)
          have hConsFields : cCons.fields = [.field, .ptr (.named d.enumName [])] :=
            beq_iff_eq.mp (by simpa using List.find?_some hCons)
          have hedMem : ed ∈ enums := List.mem_of_find?_eq_some hEn
          have hnd := hCtorNd ed hedMem
          have hFindNil : ed.constructors.find? (·.name == d.nilCtor) = some cNil := by
            rw [← hNilEq]
            exact find?_eq_some_of_mem_nodup_se hnd (List.mem_of_find?_eq_some hNil)
          have hFindCons : ed.constructors.find? (·.name == d.consCtor) = some cCons := by
            rw [← hConsEq]
            exact find?_eq_some_of_mem_nodup_se hnd (List.mem_of_find?_eq_some hCons)
          refine ⟨?_, ?_, ?_⟩
          · exact List.any_eq_true.mpr ⟨ed, hedMem, by simpa using List.find?_some hEn⟩
          · simp [findEnumCtorFields, hEn, hFindNil, hNilEmpty]
          · simp [findEnumCtorFields, hEn, hFindCons, hConsFields]
    · simp at hDesc

omit [DecidableEq F] in
private theorem byteStreamRel_type_se {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hs : ByteStreamRel h bs v) : v.type = .ptr (.enum Blake3Spec.byteStreamEnum) := by
  cases hs <;> simp [Value.type]

omit [DecidableEq F] in
private theorem dataByteListRel_type_se {en nilC consC : String} {h : Heap F} {bs : List UInt8}
    {v : SourceValue F} (hd : DataByteListRel en nilC consC h bs v) :
    v.type = .enum en := by
  cases hd <;> simp

private theorem ty_subst_nil_se (t : Lower.Ty) : t.subst [] = t :=
  Aiur.Generic.Ty.subst_nil t

mutual

private theorem exprSafeForByteListElim_plain_se {d : DataByteListDesc} :
    ∀ {e : Expr}, exprSafeForByteListElim d e = true → isPlainExpr e = true
  | .literal _, _ => by simp [isPlainExpr]
  | .var _, _ => by simp [isPlainExpr]
  | .tuple xs, h | .array xs, h | .builtin _ xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain_se h
  | .construct _ _ _ xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    split at h
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain_se h.2
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain_se h.2
  | .call _ _ xs, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain_se h.2
  | .index x _, h | .project x _, h | .store x, h | .load x, h | .neg x, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain_se h
  | .hint _ k _, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain_se h.2
  | .binary _ l r, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain_se h.1, exprSafeForByteListElim_plain_se h.2]
  | .letValue _ val body, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain_se h.1.2, exprSafeForByteListElim_plain_se h.2]
  | .matchValue scrut arms, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain_se h.1.1, armsSafeForByteListElim_plain_se h.2]
  | .global _ _, h | .control _ _, h | .constructAs _ _ _ _, h | .record _ _, h
  | .member _ _, h | .update _ _, h | .repeat _ _, h | .slice _ _ _, h => by
    simp [exprSafeForByteListElim] at h
termination_by e _ => sizeOf e

private theorem exprListSafeForByteListElim_plain_se {d : DataByteListDesc} :
    ∀ {xs : List Expr}, exprListSafeForByteListElim d xs = true → isPlainList xs = true
  | [], _ => by simp [isPlainList]
  | x :: xs, h => by
    simp only [exprListSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainList, exprSafeForByteListElim_plain_se h.1, exprListSafeForByteListElim_plain_se h.2]
termination_by xs _ => sizeOf xs

private theorem armsSafeForByteListElim_plain_se {d : DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)}, armsSafeForByteListElim d arms = true → isPlainArms arms = true
  | [], _ => by simp [isPlainArms]
  | (_, b) :: rest, h => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainArms, exprSafeForByteListElim_plain_se h.1, armsSafeForByteListElim_plain_se h.2]
termination_by arms _ => sizeOf arms

end

private theorem lookup_filter_fst_se {α : Type} (p : String → Bool)
    (xs : List (String × α)) (k : String) :
    (xs.filter fun a => p a.1).lookup k = if p k then xs.lookup k else none := by
  induction xs with
  | nil => simp [List.lookup]
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.filter_cons]
    cases hp : p k0 with
    | true =>
      simp only [↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; simp [hp]
      | false => exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; rw [ih]; simp [hp]
      | false => exact ih

private theorem lookup_dropBoundStepped_se (bound : List String)
    (stepped : List (String × String × String)) (k : String) :
    (dropBoundStepped bound stepped).lookup k = if !bound.contains k then stepped.lookup k else none :=
  lookup_filter_fst_se (fun s => !bound.contains s) stepped k

private theorem lookup_dropBoundLoadMap_se (bound : List String)
    (loadMap : List (String × String)) (k : String) :
    (dropBoundLoadMap bound loadMap).lookup k = if !bound.contains k then loadMap.lookup k else none :=
  lookup_filter_fst_se (fun s => !bound.contains s) loadMap k

private theorem find?_append_left_of_not_mem_se {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).find? (·.1 == k) = ys.find? (·.1 == k) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.find?]
    have hne : a.1 ≠ k := hnot a List.mem_cons_self
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

private theorem lookup_append_left_of_not_mem_se {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.cons_append, List.lookup]
    have hne : k ≠ k0 := Ne.symm (hnot (k0, v0) List.mem_cons_self)
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

private def simpleByteListPatsNe_se : Pat → Pat → Prop
  | .bind x, .bind y => x ≠ y
  | _, _ => True

private def consAbsEnvPrefix_se (d : DataByteListDesc) (p0 p1 : Pat) :
    List (String × ByteListAbsTy) :=
  (match p0 with | .bind q0 => [(q0, ByteListAbsTy.pf)] | _ => []) ++
  (match p1 with | .bind q1 => [(q1, ByteListAbsTy.ptr (.enum d.enumName))] | _ => [])

private def consOptLocals_se (p0 p1 : Pat) (useLM : Bool)
    (vB vR : SourceValue F) (hOptLen : Nat) (localsOpt : Environment F Nat) : Environment F Nat :=
  let localsMid : Environment F Nat := match p0 with
    | .bind q0 => (q0, vB) :: localsOpt
    | _ => localsOpt
  match p1, useLM with
  | .bind q1, false => (q1, Value.ptr vR.type hOptLen) :: localsMid
  | _, _ => localsMid

private def consOptHeap_se (p1 : Pat) (useLM : Bool) (hOpt : Heap F) (vR : SourceValue F) : Heap F :=
  match p1, useLM with
  | .bind _, false => hOpt ++ [vR]
  | _, _ => hOpt

omit [Field F] [DecidableEq F] in
private theorem consArmBinds_names_se (p0 p1 : Pat) (v0 v1 : SourceValue F)
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true) :
    (consArmBinds p0 p1 v0 v1).map Prod.fst = p0.bindingNames ++ p1.bindingNames := by
  cases p0 <;> simp [isSimpleByteListPat] at h0 <;>
    (cases p1 <;> simp [isSimpleByteListPat] at h1 <;>
      simp [consArmBinds, Aiur.Generic.Pattern.bindingNames])

/-! ### 5.2 `StreamEnvRel2` Extension Lemmas -/

omit [DecidableEq F] in
private theorem StreamEnvRel2.bind_zbs3 {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {vH vB vR : SourceValue F}
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed (c + 1) stepped loadMap env hOpt hOrig
      ((zbsHasVar c, vH) :: (zbsByteVar c, vB) :: (zbsRestVar c, vR) :: localsOpt) localsOrig where
  stepped_fresh sVar bNm rNm hmem := by
    obtain ⟨hz, k, hk, hb, hr⟩ := h.stepped_fresh sVar bNm rNm hmem
    exact ⟨hz, k, by omega, hb, hr⟩
  loadMap_fresh q rNm hmem := by
    obtain ⟨hz, k, hk, hr⟩ := h.loadMap_fresh q rNm hmem
    exact ⟨hz, k, by omega, hr⟩
  regular x t vOpt hz hlm henv hopt := by
    have h1 : zbsHasVar c ≠ x := (ne_zbsHasVar_of_not_zbs_se hz c).symm
    have h2 : zbsByteVar c ≠ x := (ne_zbsByteVar_of_not_zbs_se hz c).symm
    have h3 : zbsRestVar c ≠ x := (ne_zbsRestVar_of_not_zbs_se hz c).symm
    simp only [List.find?, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
      beq_eq_false_iff_ne.mpr h3] at hopt
    exact h.regular x t vOpt hz hlm henv hopt
  stepped_ok sVar bNm rNm hst := by
    obtain ⟨_, k, hk, rfl, rfl⟩ := h.stepped_fresh sVar bNm rNm (lookup_mem_se hst)
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar (zbsByteVar k) (zbsRestVar k) hst
    have hB1 : zbsHasVar c ≠ zbsByteVar k := zbsHasVar_ne_zbsByteVar_se c k
    have hB2 : zbsByteVar c ≠ zbsByteVar k := fun he => absurd (zbsByteVar_inj_se he) (by omega)
    have hB3 : zbsRestVar c ≠ zbsByteVar k := (zbsByteVar_ne_zbsRestVar_se k c).symm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar_se c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar_se c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj_se he) (by omega)
    refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, hs, hget, hdl⟩
    · simp [List.find?, beq_eq_false_iff_ne.mpr hB1, beq_eq_false_iff_ne.mpr hB2,
        beq_eq_false_iff_ne.mpr hB3, hb]
    · simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
        beq_eq_false_iff_ne.mpr hR3, hr]
  loadMap_ok q rNm hlm := by
    obtain ⟨_, k, hk, rfl⟩ := h.loadMap_fresh q rNm (lookup_mem_se hlm)
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q (zbsRestVar k) hlm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar_se c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar_se c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj_se he) (by omega)
    refine ⟨henv, rest, rVal, tailAddr, vTailOrig, ?_, hbs, hq, hget, hdl⟩
    simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
      beq_eq_false_iff_ne.mpr hR3, hr]

omit [DecidableEq F] in
private theorem StreamEnvRel2.add_stepped {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {sVar : String} {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (hsZbs : !isZbsName sVar = true)
    (hb : localsOpt.find? (·.1 == zbsByteVar k) = some (zbsByteVar k, .field (b.toNat : F)))
    (hr : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hs : localsOrig.find? (·.1 == sVar) = some (sVar,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]))
    (hget : hOrig[tailAddr]? = some vTailOrig)
    (hdl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c ((sVar, zbsByteVar k, zbsRestVar k) :: stepped) loadMap env
      hOpt hOrig localsOpt localsOrig where
  stepped_fresh sv bn rn hmem := by
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      exact ⟨hsZbs, k, hk, rfl, rfl⟩
    · exact h.stepped_fresh sv bn rn hrest
  loadMap_fresh := h.loadMap_fresh
  regular := h.regular
  stepped_ok sv bn rn hst := by
    simp only [List.lookup] at hst
    cases hEq : (sv == sVar) with
    | true =>
      rw [hEq] at hst; injection hst with hp; injection hp with hbn hrn; subst hbn hrn
      have hsv : sv = sVar := beq_iff_eq.mp hEq
      subst hsv
      exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩
    | false =>
      rw [hEq] at hst
      exact h.stepped_ok sv bn rn hst
  loadMap_ok := h.loadMap_ok

omit [DecidableEq F] in
private theorem StreamEnvRel2.extend_pat {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {bindsOpt bindsOrig : Environment F Nat} {bindsAbs : List (String × ByteListAbsTy)}
    {bound : List String}
    (hRelO : List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bindsOpt bindsOrig)
    (hRelA : List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bindsOpt bindsAbs)
    (hZbs : ∀ b ∈ bindsOpt, !isZbsName b.1 = true)
    (hNames : bindsOpt.map Prod.fst = bound)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel2 d enums closed c (dropBoundStepped bound stepped) (dropBoundLoadMap bound loadMap)
      (bindsAbs ++ env) hOpt hOrig (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig) := by
  have hOrigNames : bindsOrig.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelA hZbs hNames h
    induction hRelO with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hAbsNames : bindsAbs.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelO hZbs hNames h
    induction hRelA with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hNotZbsOpt : ∀ z, isZbsName z = true → ∀ b ∈ bindsOpt, b.1 ≠ z := by
    intro z hz b hb heq
    have hnb := hZbs b hb
    rw [heq, hz] at hnb; cases hnb
  have hSkipOrig : ∀ x, bound.contains x = false → ∀ b ∈ bindsOrig, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hOrigNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  have hSkipAbs : ∀ x, bound.contains x = false → ∀ b ∈ bindsAbs, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hAbsNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => h.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := fun q rn hm => h.loadMap_fresh q rn (List.mem_of_mem_filter hm)
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro x t vOpt hxZbs hlm henv hopt
    have hgo : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = false →
        (bo ++ localsOpt).find? (·.1 == x) = localsOpt.find? (·.1 == x) ∧
        (bi ++ localsOrig).find? (·.1 == x) = localsOrig.find? (·.1 == x) ∧
        (ba ++ env).lookup x = env.lookup x := by
      intro bo bi ba h1 h2 hnc
      induction h1 generalizing ba with
      | nil => cases h2; exact ⟨rfl, rfl, rfl⟩
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
        have hne1 : a1.1 ≠ x := Ne.symm hnc.1
        have hne2 : a2.1 ≠ x := by rw [← hd.1]; exact hne1
        have hne3 : x ≠ a3.1 := by rw [← hd2.1]; exact hnc.1
        obtain ⟨r1, r2, r3⟩ := ih tl2 hnc.2
        refine ⟨by simp [beq_eq_false_iff_ne.mpr hne1, r1],
                by simp [beq_eq_false_iff_ne.mpr hne2, r2],
                by simp [List.lookup, beq_eq_false_iff_ne.mpr hne3, r3]⟩
    have hhit : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d enums closed hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = true →
        (ba ++ env).lookup x = some t →
        (bo ++ localsOpt).find? (·.1 == x) = some (x, vOpt) →
        ∃ vOrig, (bi ++ localsOrig).find? (·.1 == x) = some (x, vOrig) ∧
          StreamValRel d hOpt hOrig vOpt vOrig ∧ ValHasAbsTy2 d enums closed hOpt t vOpt := by
      intro bo bi ba h1 h2 hc ha ho
      induction h1 generalizing ba with
      | nil => simp at hc
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        rcases a1 with ⟨k1, v1⟩; rcases a2 with ⟨k2, v2⟩; rcases a3 with ⟨k3, t3⟩
        dsimp only at hd hd2
        rcases hd with ⟨rfl, hrv⟩; rcases hd2 with ⟨rfl, htv⟩
        by_cases hkx : k1 = x
        · subst hkx
          simp only [List.cons_append, List.find?, beq_self_eq_true, Option.some.injEq,
            Prod.mk.injEq, true_and] at ho
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at ha
          subst ho ha
          exact ⟨v2, by simp, hrv, htv⟩
        · have hne' : x ≠ k1 := Ne.symm hkx
          simp only [List.map_cons, List.contains_cons, beq_eq_false_iff_ne.mpr hne',
            Bool.false_or] at hc
          simp only [List.cons_append, List.find?, beq_eq_false_iff_ne.mpr hkx] at ho ⊢
          simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr hne'] at ha
          exact ih tl2 hc ha ho
    cases hbx : bound.contains x with
    | true =>
      rw [← hNames] at hbx
      exact hhit hRelO hRelA hbx henv hopt
    | false =>
      have hbx' : (bindsOpt.map Prod.fst).contains x = false := by rw [hNames]; exact hbx
      obtain ⟨r1, r2, r3⟩ := hgo hRelO hRelA hbx'
      rw [r1] at hopt; rw [r3] at henv; rw [r2]
      rw [lookup_dropBoundLoadMap_se] at hlm
      simp only [hbx, Bool.not_false, ↓reduceIte] at hlm
      exact h.regular x t vOpt hxZbs hlm henv hopt
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped_se] at hst
    cases hbc : bound.contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k, _, rfl, rfl⟩ := h.stepped_fresh sv bn rn (lookup_mem_se hst)
      obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
        h.stepped_ok sv (zbsByteVar k) (zbsRestVar k) hst
      refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, ?_, hget, hdl⟩
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsByteVar_se k))]; exact hb
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsRestVar_se k))]; exact hr
      · rw [find?_append_left_of_not_mem_se (hSkipOrig sv hbc)]; exact hs
  · intro q rn hlm
    rw [lookup_dropBoundLoadMap_se] at hlm
    cases hbc : bound.contains q with
    | true => rw [hbc] at hlm; simp at hlm
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hlm
      obtain ⟨_, k, _, rfl⟩ := h.loadMap_fresh q rn (lookup_mem_se hlm)
      obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
        h.loadMap_ok q (zbsRestVar k) hlm
      refine ⟨?_, rest, rVal, tailAddr, vTailOrig, ?_, hbs, ?_, hget, hdl⟩
      · rw [lookup_append_left_of_not_mem_se (hSkipAbs q hbc)]; exact henv
      · rw [find?_append_left_of_not_mem_se (hNotZbsOpt _ (isZbsName_zbsRestVar_se k))]; exact hr
      · rw [find?_append_left_of_not_mem_se (hSkipOrig q hbc)]; exact hq

omit [DecidableEq F] in
private theorem StreamEnvRel2.extend_cons {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {p0 p1 : Pat} {useLM : Bool}
    {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hNe01 : simpleByteListPatsNe_se p0 p1)
    (hrOpt : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hgetOrig : hOrig[tailAddr]? = some vTailOrig)
    (hdl : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel2 d enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    let bound := p0.bindingNames ++ p1.bindingNames
    let stepped1 := dropBoundStepped bound stepped
    let loadMap0 := dropBoundLoadMap bound loadMap
    let loadMap1 := match p1 with
      | .bind q1 => if useLM then (q1, zbsRestVar k) :: loadMap0 else loadMap0
      | _ => loadMap0
    StreamEnvRel2 d enums closed c stepped1 loadMap1
      (consAbsEnvPrefix_se d p0 p1 ++ env)
      (consOptHeap_se p1 useLM hOpt rVal) hOrig
      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
        localsOrig) := by
  dsimp only
  have hExtOpt : Heap.Extends hOpt (consOptHeap_se p1 useLM hOpt rVal) := by
    cases p1 <;> cases useLM <;> first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
  have hM := h.mono hExtOpt (Heap.Extends.refl _)
  have hbs1 : ByteStreamRel (consOptHeap_se p1 useLM hOpt rVal) rest rVal := hbs.mono hExtOpt
  have hNotZbsP1 : ∀ q1, p1 = .bind q1 → !isZbsName q1 = true := by
    intro q1 heq; subst heq; simpa [isSimpleByteListPat] using h1
  have hFindZbs : ∀ z, isZbsName z = true →
      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == z) =
      localsOpt.find? (·.1 == z) := by
    intro z hz
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard => cases useLM <;> rfl
      | bind q1 =>
        cases useLM with
        | true => rfl
        | false =>
          have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
          simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne1]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      have hne0 : q0 ≠ z := fun he => by simp only [isSimpleByteListPat] at h0; rw [he, hz] at h0; cases h0
      cases p1 with
      | wildcard =>
        cases useLM <;> simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne0]
      | bind q1 =>
        have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
        cases useLM with
        | true => simp [consOptLocals_se, beq_eq_false_iff_ne.mpr hne0]
        | false => simp [consOptLocals_se, List.find?, beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne0]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  have hSkipOrig : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == x) =
      localsOrig.find? (·.1 == x) := by
    intro x hnc
    apply find?_append_left_of_not_mem_se
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      rw [← consArmBinds_names_se p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) h0 h1]
      exact List.mem_map.mpr ⟨pair, hmem, heq⟩
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  have hSkipEnv : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consAbsEnvPrefix_se d p0 p1 ++ env).lookup x = env.lookup x := by
    intro x hnc
    apply lookup_append_left_of_not_mem_se
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      cases p0 with
      | wildcard =>
        cases p1 with
        | wildcard => simp [consAbsEnvPrefix_se] at hmem
        | bind q1 =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | bind q0 =>
        cases p1 with
        | wildcard =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | bind q1 =>
          simp [consAbsEnvPrefix_se, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          rcases hmem with rfl | rfl
          · exact Or.inl heq.symm
          · exact Or.inr heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => hM.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := ?_
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro q rn hm
    cases p1 with
    | bind q1 =>
      cases useLM with
      | true =>
        simp only [↓reduceIte, List.mem_cons] at hm
        rcases hm with heq | hrest
        · injection heq with hq hr; subst hq hr
          exact ⟨hNotZbsP1 q rfl, k, hk, rfl⟩
        · exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hrest)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | wildcard => exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
  · intro x t vOpt hxZbs hlm henv hopt
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals_se] at hopt
        dsimp only [consAbsEnvPrefix_se] at henv
        dsimp only [consOptHeap_se] at hM ⊢
        simp only [Aiur.Generic.Pattern.bindingNames, List.append_nil] at hlm
        rw [lookup_dropBoundLoadMap_se] at hlm
        simp only [List.contains_nil, Bool.not_false, ↓reduceIte] at hlm
        simp only [List.nil_append] at henv
        simpa [consArmBinds] using hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        cases useLM with
        | true =>
          dsimp only [consOptLocals_se] at hopt
          dsimp only [consOptHeap_se] at hM ⊢
          simp only [↓reduceIte, List.lookup] at hlm
          cases hxq1 : (x == q1) with
          | true => rw [hxq1] at hlm; simp at hlm
          | false =>
            rw [hxq1] at hlm; dsimp only at hlm
            have hne1 : x ≠ q1 := beq_eq_false_iff_ne.mp hxq1
            rw [lookup_dropBoundLoadMap_se] at hlm
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hne1]
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            exact hM.regular x t vOpt hxZbs hlm henv hopt
        | false =>
          dsimp only [consOptLocals_se] at hopt
          dsimp only [consOptHeap_se] at hM hbs1 ⊢
          by_cases hxq1 : x = q1
          · subst hxq1
            dsimp only [consAbsEnvPrefix_se] at henv
            simp only [List.nil_append, List.cons_append, List.lookup, beq_self_eq_true,
              Option.some.injEq] at henv
            subst henv
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
            · simp [consArmBinds]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
              have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hdl
              refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum_se]) ?_
                hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
              simp [rewriteCoreTy, hTyR]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
              exact ValHasAbsTy2.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq1]
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne1'] at hopt
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            simp only [Bool.false_eq_true, ↓reduceIte] at hlm
            rw [lookup_dropBoundLoadMap_se] at hlm
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals_se] at hopt
        dsimp only [consOptHeap_se] at hM ⊢
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix_se] at henv
          simp only [List.append_nil, List.cons_append, List.lookup, beq_self_eq_true,
            Option.some.injEq] at henv
          subst henv
          simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
            true_and] at hopt
          subst hopt
          exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
        · have hne0' : q0 ≠ x := Ne.symm hxq0
          have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.wildcard Nat).bindingNames).contains x = false := by
            simp [Aiur.Generic.Pattern.bindingNames, hxq0]
          simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
          rw [hSkipEnv x hnc] at henv
          rw [hSkipOrig x hnc]
          rw [lookup_dropBoundLoadMap_se] at hlm
          simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
          exact hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        dsimp only [simpleByteListPatsNe_se] at hNe01
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix_se] at henv
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at henv
          subst henv
          have hne10 : q1 ≠ x := Ne.symm hNe01
          cases useLM with
          | true =>
            dsimp only [consOptLocals_se] at hopt
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
          | false =>
            dsimp only [consOptLocals_se] at hopt
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne10, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq, true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .noD rfl (.field _)⟩
        · by_cases hxq1 : x = q1
          · subst hxq1
            cases useLM with
            | true =>
              simp only [↓reduceIte, List.lookup, beq_self_eq_true] at hlm
              cases hlm
            | false =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consAbsEnvPrefix_se] at henv
              dsimp only [consOptHeap_se] at hbs1 ⊢
              have hne01' : q0 ≠ x := hNe01
              simp only [List.cons_append, List.nil_append, List.lookup,
                beq_eq_false_iff_ne.mpr hxq0, beq_self_eq_true, Option.some.injEq] at henv
              subst henv
              simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                true_and] at hopt
              subst hopt
              refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
              · simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hne01']
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
                have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hdl
                refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum_se]) ?_
                  hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
                simp [rewriteCoreTy, hTyR]
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type_se hbs
                exact ValHasAbsTy2.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne0' : q0 ≠ x := Ne.symm hxq0
            have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq0, hxq1]
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            cases useLM with
            | true =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consOptHeap_se] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [↓reduceIte, List.lookup, beq_eq_false_iff_ne.mpr hxq1] at hlm
              rw [lookup_dropBoundLoadMap_se] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
            | false =>
              dsimp only [consOptLocals_se] at hopt
              dsimp only [consOptHeap_se] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne1',
                beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [Bool.false_eq_true, ↓reduceIte] at hlm
              rw [lookup_dropBoundLoadMap_se] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped_se] at hst
    cases hbc : (p0.bindingNames ++ p1.bindingNames).contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k', _, rfl, rfl⟩ := hM.stepped_fresh sv bn rn (lookup_mem_se hst)
      obtain ⟨b', rest', rVal', tailAddr', vTailOrig', hb', hr', hbs', hs', hget', hdl'⟩ :=
        hM.stepped_ok sv (zbsByteVar k') (zbsRestVar k') hst
      refine ⟨b', rest', rVal', tailAddr', vTailOrig', ?_, ?_, hbs', ?_, hget', hdl'⟩
      · rw [hFindZbs _ (isZbsName_zbsByteVar_se k')]; exact hb'
      · rw [hFindZbs _ (isZbsName_zbsRestVar_se k')]; exact hr'
      · rw [hSkipOrig sv hbc]; exact hs'
  · intro q rn hlm
    have hOld : ∀ hlm0 : (dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup q = some rn,
        (consAbsEnvPrefix_se d p0 p1 ++ env).lookup q = some (.ptr (.enum d.enumName)) ∧
        ∃ rest' rVal' tailAddr' vTailOrig',
          (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == rn) =
            some (rn, rVal') ∧
          ByteStreamRel (consOptHeap_se p1 useLM hOpt rVal) rest' rVal' ∧
          (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == q) =
            some (q, .ptr (.enum (qualified d.enumName)) tailAddr') ∧
          hOrig[tailAddr']? = some vTailOrig' ∧
          DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest' vTailOrig' := by
      intro hlm0
      rw [lookup_dropBoundLoadMap_se] at hlm0
      cases hbc : (p0.bindingNames ++ p1.bindingNames).contains q with
      | true => rw [hbc] at hlm0; simp at hlm0
      | false =>
        simp only [hbc, Bool.not_false, ↓reduceIte] at hlm0
        obtain ⟨_, k', _, rfl⟩ := hM.loadMap_fresh q rn (lookup_mem_se hlm0)
        obtain ⟨henv', rest', rVal', tailAddr', vTailOrig', hr', hbs', hq', hget', hdl'⟩ :=
          hM.loadMap_ok q (zbsRestVar k') hlm0
        refine ⟨by rw [hSkipEnv q hbc]; exact henv', rest', rVal', tailAddr', vTailOrig',
          by rw [hFindZbs _ (isZbsName_zbsRestVar_se k')]; exact hr', hbs',
          by rw [hSkipOrig q hbc]; exact hq', hget', hdl'⟩
    cases p1 with
    | wildcard => exact hOld hlm
    | bind q1 =>
      cases useLM with
      | false => exact hOld hlm
      | true =>
        simp only [↓reduceIte, List.lookup] at hlm
        cases hqq1 : (q == q1) with
        | true =>
          rw [hqq1] at hlm; injection hlm with hrEq; subst hrEq
          have hqEq : q = q1 := beq_iff_eq.mp hqq1
          subst hqEq
          refine ⟨?_, rest, rVal, tailAddr, vTailOrig,
            by rw [hFindZbs _ (isZbsName_zbsRestVar_se k)]; exact hrOpt, hbs1, ?_, hgetOrig, hdl⟩
          · cases p0 with
            | wildcard => simp [consAbsEnvPrefix_se]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe_se] at hNe01
              simp [consAbsEnvPrefix_se, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hNe01)]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
          · cases p0 with
            | wildcard => simp [consArmBinds]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe_se] at hNe01
              simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hNe01]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
        | false =>
          rw [hqq1] at hlm; exact hOld hlm
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1

omit [DecidableEq F] in
private theorem streamEnvRel2_init_params {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {hOpt hOrig : Heap F} :
    ∀ {params : List (String × Lower.Ty)} {argsOpt argsOrig : List (SourceValue F)},
      (params.map Prod.fst).Nodup →
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy2 d enums closed hOpt) (absTyOfLowerList enums (params.map Prod.snd)) argsOpt →
      StreamEnvRel2 d enums closed 0 [] []
        (params.map fun (nm, ty) => (nm, absTyOfLower enums ty))
        hOpt hOrig
        ((params.map Prod.fst).zip argsOpt)
        ((params.map Prod.fst).zip argsOrig) := by
  intro params argsOpt argsOrig hnd hRel hTy
  clear hnd
  refine
    { stepped_fresh := fun _ _ _ h => by cases h
      loadMap_fresh := fun _ _ h => by cases h
      regular := ?_
      stepped_ok := fun _ _ _ h => by simp [List.lookup] at h
      loadMap_ok := fun _ _ h => by simp [List.lookup] at h }
  intro x t vOpt _ _ henv hopt
  induction params generalizing argsOpt argsOrig with
  | nil => simp at henv
  | cons p rest ih =>
    rcases p with ⟨nm, pty⟩
    cases hTy with | cons ht1 htRest =>
    cases hRel with | cons hr1 hrRest =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?] at hopt ⊢
    simp only [List.map_cons, List.lookup] at henv
    by_cases hEq : nm = x
    · subst hEq
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hopt henv
      subst hopt henv
      exact ⟨_, by simp, hr1, ht1⟩
    · have hne1 : (nm == x) = false := beq_eq_false_iff_ne.mpr hEq
      have hne2 : (x == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
      rw [hne1] at hopt ⊢
      rw [hne2] at henv
      exact ih hrRest htRest henv hopt

/-! ### 5.3 ByteList Arm Selection & `wrapConsPat` Backward Inversion -/

private theorem firstNilArm_selectArm_se {d : DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstNilArm d arms = some eNil →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.nilCtor [])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some ([], qualifyExprF F eNil))
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hAll, hNil => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstNilArm at hNil
    cases p with
    | wildcard =>
      simp only [isNilArmPat, ↓reduceIte, Option.some.injEq] at hNil
      subst hNil
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [isNilArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hNil
            subst hNil
            rw [qualifyPatF_construct_named_se]
            simp only [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern,
              matchPatternWith, constructorName_named_nil_se, List.length_map, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false,
              matchListWith_attach_se, matchListWith_map_se, matchListWith,
              bind, Except.bind, pure, Except.pure]
          | cons p0 ps1 =>
            cases ps1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons p1 ps2 =>
              cases ps2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩
                simp only [isNilArmPat, Bool.false_eq_true, ↓reduceIte] at hNil
                rw [qualifyPatF_construct_named_se]
                simp [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern, matchPatternWith,
                  constructorName_named_nil_se, pure, Except.pure]
                exact firstNilArm_selectArm_se hNoCol hNeCtor hAllRest hNil
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstConsArm_selectArm_se {d : DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    {v0 v1 : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.consCtor [v0, v1])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (consArmBinds p0 p1 v0 v1, qualifyExprF F eCons))
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hAll, hCons => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstConsArm at hCons
    cases p with
    | wildcard =>
      simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [matchConsArmPat] at hCons
            rw [qualifyPatF_construct_named_se]
            simp [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern, matchPatternWith,
              constructorName_named_nil_se, pure, Except.pure]
            exact firstConsArm_selectArm_se hNoCol hNeCtor hAllRest hCons
          | cons q0 qs1 =>
            cases qs1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons q1 qs2 =>
              cases qs2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, hq0⟩, hq1⟩, _⟩
                simp only [matchConsArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hCons
                rcases hCons with ⟨rfl, rfl, rfl⟩
                rw [qualifyPatF_construct_named_se]
                simp only [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern,
                  matchPatternWith, constructorName_named_nil_se, List.length_map, List.length_cons,
                  List.length_nil, bne_self_eq_false, Bool.or_self,
                  matchListWith_attach_se, matchListWith_map_se]
                cases q0 <;> simp [isSimpleByteListPat] at hq0 <;>
                  (cases q1 <;> simp [isSimpleByteListPat] at hq1 <;>
                    simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
                      matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure])
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstNilArm_safe_ty_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hNilF : findEnumCtorFields prog.enums d.enumName d.nilCtor = some []) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstNilArm d arms = some eNil →
      exprSafeForByteListElim d eNil = true ∧ inferAbsTy? prog d env eNil = some tOut
  | [], _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, eNil, hSafe, hVal, hTy, hNil => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstNilArm at hNil
        split at hNil
        · next hIsNil =>
          injection hNil with heq; subst heq
          have hEnvEq : env' = env := by
            cases p with
            | wildcard => simp [bindPatAbsTy?] at hb; exact hb.symm
            | construct t ctor ps =>
              cases t with
              | named nm args =>
                cases args with
                | nil =>
                  cases ps with
                  | nil =>
                    simp only [isNilArmPat, Bool.and_eq_true, beq_iff_eq] at hIsNil
                    rcases hIsNil with ⟨rfl, rfl⟩
                    simp [bindPatAbsTy?, hNilF, absTyOfLowerList, bindPatListAbsTy?] at hb
                    exact hb.symm
                  | cons _ _ => simp [isNilArmPat] at hIsNil
                | cons _ _ => simp [isNilArmPat] at hIsNil
              | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIsNil
            | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
            | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIsNil
          subst hEnvEq
          exact ⟨hSafe.1, by rw [ht1, ht1Eq.1]⟩
        · cases rest with
          | nil => simp [firstNilArm] at hNil
          | cons a as =>
            exact firstNilArm_safe_ty_se hNilF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hNil

private theorem firstConsArm_safe_ty_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hEnAny : prog.enums.any (·.name == d.enumName) = true)
    (hConsF : findEnumCtorFields prog.enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])]) :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstConsArm d arms = some (p0, p1, eCons) →
      isSimpleByteListPat p0 = true ∧ isSimpleByteListPat p1 = true ∧
      simpleByteListPatsNe_se p0 p1 ∧
      exprSafeForByteListElim d eCons = true ∧
      inferAbsTy? prog d (consAbsEnvPrefix_se d p0 p1 ++ env) eCons = some tOut
  | [], _, _, _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, p0, p1, eCons, hSafe, hVal, hTy, hCons => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstConsArm at hCons
        cases hm : matchConsArmPat d p with
        | none =>
          rw [hm] at hCons
          cases rest with
          | nil => simp [firstConsArm] at hCons
          | cons a as =>
            exact firstConsArm_safe_ty_se hEnAny hConsF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hCons
        | some pp =>
          rw [hm] at hCons
          rcases pp with ⟨q0, q1⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCons
          rcases hCons with ⟨rfl, rfl, rfl⟩
          cases p with
          | wildcard =>
            simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [bindPatAbsTy?, Option.some.injEq] at hb; subst hb
            exact ⟨rfl, rfl, trivial, hSafe.1, by simpa [consAbsEnvPrefix_se, ht1Eq.1] using ht1⟩
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                cases ps with
                | nil => simp [matchConsArmPat] at hm
                | cons a0 as1 =>
                  cases as1 with
                  | nil => simp [matchConsArmPat] at hm
                  | cons a1 as2 =>
                    cases as2 with
                    | nil =>
                      simp only [matchConsArmPat] at hm
                      split at hm
                      · next hEq =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                        rcases hEq with ⟨rfl, rfl⟩
                        simp only [Option.some.injEq, Prod.mk.injEq] at hm
                        rcases hm with ⟨rfl, rfl⟩
                        have hValP := hVal.1
                        simp only [isValidByteListArmPat, beq_self_eq_true, Bool.and_self,
                          Bool.true_and, Bool.and_eq_true] at hValP
                        rcases hValP with ⟨⟨hs0, hs1⟩, hne01⟩
                        have hAbsF : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                            [.pf, .ptr (.enum d.enumName)] := by
                          simp [absTyOfLowerList, absTyOfLower, hEnAny]
                        simp only [bindPatAbsTy?, beq_self_eq_true, ↓reduceIte, hConsF, hAbsF,
                          List.length_cons, List.length_nil, bindPatListAbsTy?] at hb
                        have hEnv' : env' = consAbsEnvPrefix_se d a0 a1 ++ env := by
                          unfold consAbsEnvPrefix_se
                          cases a0 <;> simp [isSimpleByteListPat] at hs0 <;>
                            (cases a1 <;> simp [isSimpleByteListPat] at hs1 <;>
                              simp [bindPatAbsTy?] at hb <;> exact hb.symm)
                        have hNeProp : simpleByteListPatsNe_se a0 a1 := by
                          cases a0 with
                          | bind x =>
                            cases a1 with
                            | bind y => simpa [simpleByteListPatsNe_se] using hne01
                            | _ => trivial
                          | _ => trivial
                        rw [hEnv'] at ht1
                        exact ⟨hs0, hs1, hNeProp, hSafe.1, by rw [ht1, ht1Eq.1]⟩
                      · cases hm
                    | cons _ _ => simp [matchConsArmPat] at hm
              | cons _ _ => simp [matchConsArmPat] at hm
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm

private theorem armsMatchByteList_scrutTy_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {scrutTy tOut : ByteListAbsTy}
    (hEnSome : (prog.enums.find? (·.name == d.enumName)).isSome = true) :
    ∀ {arms : List (Pat × Expr)},
      armsMatchByteList d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env scrutTy arms = some tOut →
      scrutTy = .enum d.enumName
  | [], hMatch, _, _ => by simp [armsMatchByteList] at hMatch
  | (p, b) :: rest, hMatch, hVal, hTy => by
    simp only [armsMatchByteList, List.any_cons, Bool.or_eq_true] at hMatch
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p scrutTy env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        rcases hMatch with hMent | hRest
        · cases p with
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                have hNmEq : nm = d.enumName := by
                  have hv := hVal.1
                  cases ps with
                  | nil =>
                    simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                    exact hv.1
                  | cons q0 qs1 =>
                    cases qs1 with
                    | nil => simp [isValidByteListArmPat] at hv
                    | cons q1 qs2 =>
                      cases qs2 with
                      | nil =>
                        simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                        exact hv.1.1.1.1
                      | cons _ _ => simp [isValidByteListArmPat] at hv
                subst hNmEq
                cases scrutTy with
                | «enum» en' =>
                  simp only [bindPatAbsTy?] at hb
                  split at hb
                  · next heq => exact congrArg ByteListAbsTy.enum (beq_iff_eq.mp heq).symm
                  · cases hb
                | pf =>
                  simp only [bindPatAbsTy?] at hb
                  cases hfd : prog.enums.find? (·.name == d.enumName) with
                  | none => rw [hfd] at hEnSome; simp at hEnSome
                  | some _ => rw [hfd] at hb; simp at hb
                | tuple _ | ptr _ => simp [bindPatAbsTy?] at hb
              | cons _ _ => simp [isValidByteListArmPat] at hVal
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hVal
          | wildcard => simp [patMentionsEnum] at hMent
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isValidByteListArmPat] at hVal
        · cases rest with
          | nil => simp at hRest
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env scrutTy (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              exact armsMatchByteList_scrutTy_se hEnSome hRest hVal.2 ht2

private theorem varOnlyLoadedIn_firstNilArm_se {d : DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      varOnlyLoadedInArms v arms = true →
      firstNilArm d arms = some eNil →
      varOnlyLoadedIn v eNil = true
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hV, hNil => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstNilArm at hNil
    split at hNil
    · next hIs =>
      injection hNil with hEq; subst hEq
      have hEmpty : p.bindingNames = [] := by
        cases p with
        | wildcard => simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [Aiur.Generic.Pattern.bindingNames]
              | cons _ _ => simp [isNilArmPat] at hIs
            | cons _ _ => simp [isNilArmPat] at hIs
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIs
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIs
      rcases hV.1 with hmem | hok
      · rw [hEmpty] at hmem; simp at hmem
      · exact hok
    · exact varOnlyLoadedIn_firstNilArm_se hV.2 hNil

private theorem varOnlyLoadedIn_firstConsArm_se {d : DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      varOnlyLoadedInArms v arms = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      (p0.bindingNames ++ p1.bindingNames).contains v = true ∨ varOnlyLoadedIn v eCons = true
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hV, hCons => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstConsArm at hCons
    cases hm : matchConsArmPat d p with
    | none =>
      rw [hm] at hCons
      exact varOnlyLoadedIn_firstConsArm_se hV.2 hCons
    | some pp =>
      rw [hm] at hCons
      rcases pp with ⟨q0, q1⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      have hNames : p.bindingNames = q0.bindingNames ++ q1.bindingNames := by
        cases p with
        | wildcard =>
          simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩; simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [matchConsArmPat] at hm
              | cons a0 as1 =>
                cases as1 with
                | nil => simp [matchConsArmPat] at hm
                | cons a1 as2 =>
                  cases as2 with
                  | nil =>
                    simp only [matchConsArmPat] at hm
                    split at hm
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      rcases hm with ⟨rfl, rfl⟩
                      simp [Aiur.Generic.Pattern.bindingNames]
                    · cases hm
                  | cons _ _ => simp [matchConsArmPat] at hm
            | cons _ _ => simp [matchConsArmPat] at hm
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm
      rw [← hNames]
      exact hV.1

omit [DecidableEq F] in
private theorem qualifyExprF_letE_se (q : String) (v b : Expr) :
    qualifyExprF F (letE q v b) =
      .letValue (.bind q) (qualifyExprF F v) (qualifyExprF F b) := by
  simp [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map]

private theorem wrapConsPat_bind_plain_se {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {q0 bNm rNm : String} {body' : Expr}
    {vB res : SourceValue F} {hOpt hOpt' : Heap F}
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat (.bind q0) .wildcard true bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth [] ((q0, vB) :: localsOpt)
      (qualifyExprF F body') hOpt res hOpt' := by
  unfold wrapConsPat at ev
  cases body' with
  | var x =>
    dsimp only at ev
    cases hxq : (x == q0) with
    | true =>
      rw [hxq] at ev
      simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      have hxEq : x = q0 := beq_iff_eq.mp hxq
      subst hxEq
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact EvalExprN.var (by simp [List.find?])
    | false =>
      rw [hxq] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev
      rw [qualifyExprF_letE_se] at ev
      obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact evB
  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
    dsimp only at ev
    rw [qualifyExprF_letE_se] at ev
    obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
    obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
    rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
    exact evB

private theorem wrapConsPat_backward_se {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {p0 p1 : Pat} {useLM : Bool}
    {bNm rNm : String} {body' : Expr} {vB vR res : SourceValue F} {hOpt hOpt' : Heap F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hrZbs : isZbsName rNm = true)
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (hr : localsOpt.find? (·.1 == rNm) = some (rNm, vR))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat p0 p1 useLM bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth []
      (consOptLocals_se p0 p1 useLM vB vR hOpt.length localsOpt)
      (qualifyExprF F body')
      (consOptHeap_se p1 useLM hOpt vR)
      res hOpt' := by
  cases p0 with
  | wildcard =>
    cases p1 with
    | wildcard => exact ev
    | bind q1 =>
      cases useLM with
      | true => exact ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q1 (.store (vE rNm)) body')) hOpt res hOpt' at ev
        dsimp only [consOptLocals_se, consOptHeap_se]
        rw [qualifyExprF_letE_se] at ev
        obtain ⟨vPtr, h1m, evStore, evB⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv evV
        rw [hr] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | bind q0 =>
    cases p1 with
    | wildcard => exact wrapConsPat_bind_plain_se (rNm := rNm) hb ev
    | bind q1 =>
      cases useLM with
      | true => exact wrapConsPat_bind_plain_se (rNm := rNm) hb ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q0 (vE bNm) (letE q1 (.store (vE rNm)) body'))) hOpt res hOpt' at ev
        dsimp only [consOptLocals_se, consOptHeap_se]
        rw [qualifyExprF_letE_se, qualifyExprF_letE_se] at ev
        obtain ⟨v0, h1m, ev0, evRest⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨hfind0, rfl⟩ := evalExprN_var_inv ev0
        rw [hb] at hfind0; injection hfind0 with hp0; injection hp0 with _ hv0Eq; subst hv0Eq
        obtain ⟨vPtr, h2m, evStore, evB⟩ := evalExprN_let_bind_inv evRest
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind1, rfl⟩ := evalExprN_var_inv evV
        have hne0r : q0 ≠ rNm := by
          intro heq; simp only [isSimpleByteListPat] at h0; rw [heq, hrZbs] at h0; cases h0
        simp only [List.find?, beq_eq_false_iff_ne.mpr hne0r] at hfind1
        rw [hr] at hfind1; injection hfind1 with hp1; injection hp1 with _ hv1Eq; subst hv1Eq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
  | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
    simp [isSimpleByteListPat] at h0

private theorem evalExprN_let_tuple3_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExprN world depth [] locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExprN world depth [] ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨vz, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, vz, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_call0_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < depth ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

private theorem evalExprN_call1_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0]) h r h') :
    ∃ d' v0 h1, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalFnN world d' name [v0] h1 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0
  exact ⟨d', _, _, hlt, h0, hcal⟩

private theorem evalExprN_call2_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 h2, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalExprN world depth [] locals e1 h1 v1 h2 ∧
      EvalFnN world d' name [v0, v1] h2 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1
  exact ⟨d', _, _, _, _, hlt, h0, h1, hcal⟩

private theorem evalExprN_assertEq_inv_se {world : World F} {depth : Nat}
    {locals : Environment F Nat} {a : Aiur.Assertion} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.builtin (.assertEq a) [e0, e1]) h r h') :
    ∃ v h1, EvalExprN world depth [] locals e0 h v h1 ∧
      EvalExprN world depth [] locals e1 h1 v h' ∧ r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst heq
    exact ⟨_, _, ev0, ev1, rfl⟩

/-! ### 5.4 `StreamWorldBridgeN` & Exact-Depth Backward Simulation (`+0` Slack) -/

/-- Depth-indexed world bridge linking a Stage-A (`rewriteByteListProgram d prog` + certified
linkers) execution world `worldOpt` back to the virtual original `prog` execution world
`worldOrig` at **exact call depth (`dOrig = dOpt`, `+0` slack)** while preserving `StreamValRel`,
`ValHasAbsTy2`, and `ShadowHeap`. -/
structure StreamWorldBridgeN (prog : Aiur.Generic.Program Nat)
    (d : DataByteListDesc) (closed boundNames extSet : List String)
    (worldOpt worldOrig : World F) : Prop where
  elig : canElimByteList d prog = true
  enumClosed : enumClosureNoD d prog.enums closed = true
  hintsFieldOnly : ∀ f ∈ prog.functions, f.name ∉ boundNames → exprHintsFieldOnly extSet f.body = true
  ixvm : IxVMIOWorld worldOpt
  progOpt : ∀ f ∈ prog.functions, f.name ∉ boundNames →
    WorldHasFn worldOpt (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F (rewriteByteListFn d f).body)
  progOrig : ∀ f ∈ prog.functions, f.name ∉ boundNames →
    ∀ {hOpt hOrig : Heap F} {argsOpt argsOrig : List (SourceValue F)},
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt)
        (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt →
      worldOrig.prepare (qualified f.name) argsOrig =
        .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF F f.body)
  bound_call : ∀ f ∈ prog.functions, f.name ∈ boundNames →
    ∀ {d' : Nat} {argsOpt argsOrig : List (SourceValue F)} {hOpt hOpt' hOrig : Heap F}
      {rOpt : SourceValue F},
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt)
        (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt →
      ShadowHeap d hOpt hOrig →
      EvalFnN worldOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFnN worldOrig d' (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧
        Heap.Extends hOrig hOrig' ∧
        StreamValRel d hOpt' hOrig' rOpt rOrig ∧
        ValHasAbsTy2 d prog.enums closed hOpt' (absTyOfLower prog.enums f.result) rOpt ∧
        ShadowHeap d hOpt' hOrig'
  hint_typed : ∀ t c, isHintSafeTy d t = true →
    coreTyFieldOnly (Lower.qualifyTy t).toCore = true →
    worldOpt.typed (Lower.qualifyTy t).toCore c = true →
    worldOrig.typed (Lower.qualifyTy t).toCore c = true ∧
    ConstantSafeForByteList d c ∧
    ValHasAbsTy2 d prog.enums closed ([] : Heap F) (absTyOfLower prog.enums t)
      (c.toValue : SourceValue F)
  ext_call : ∀ {d' : Nat} {fnName : String} {argsOpt argsOrig : List (SourceValue F)}
      {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F},
    (prog.functions.find? (·.name == fnName)).isNone →
    hasDoubleColon fnName.toList = true →
    !isProgQualified fnName = true →
    fnName ∈ extSet →
    (∀ a ∈ argsOpt, ValNoStreamOrD d hOpt a) →
    List.Forall₂ (HeapValRel hOpt hOrig) argsOpt argsOrig →
    ShadowHeap d hOpt hOrig →
    EvalFnN worldOpt d' fnName argsOpt hOpt rOpt hOpt' →
    ∃ rOrig hOrig',
      EvalFnN worldOrig d' fnName argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      ValNoStreamOrD d hOpt' rOpt ∧
      HeapValRel hOpt' hOrig' rOpt rOrig ∧
      ShadowHeap d hOpt' hOrig'

set_option maxHeartbeats 1600000 in
/-- **Exact-depth backward simulation for `rewriteByteListExpr` (`dOrig = dOpt`, `+0` slack):**
every `EvalExprN worldOpt depth` derivation of a zero-copy rewritten expression simulates back to
an `EvalExprN worldOrig depth` derivation of the original expression at the **same depth**,
preserving `StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`. -/
theorem evalExprN_rewriteByteList_backward_N {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig) :
    ∀ (depth : Nat) (e : Expr)
      (stepped : List (String × String × String))
      (loadMap : List (String × String)) (c : Nat)
      (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
      (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
      (vOpt : SourceValue F) (hOpt' : Heap F),
      exprSafeForByteListElim d e = true →
      exprHintsFieldOnly extSet e = true →
      inferAbsTy? prog d env e = some tOut →
      (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
      StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
      ShadowHeap d hOpt hOrig →
      EvalExprN worldOpt depth [] localsOpt
        (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
      ∃ vOrig hOrig',
        EvalExprN worldOrig depth [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧
        Heap.Extends hOrig hOrig' ∧
        StreamValRel d hOpt' hOrig' vOpt vOrig ∧
        ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
        ShadowHeap d hOpt' hOrig' := by
  have hElig := hBridge.elig
  simp only [canElimByteList, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hElig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDescB, hNoColD⟩, hNeCtor⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hEnumsAll⟩, _⟩, hFnsAll⟩ := hElig
  have hDesc : findDataByteListDesc prog.enums (Ty.named d.enumName []) = some d := by
    cases hf : findDataByteListDesc prog.enums (Ty.named d.enumName []) with
    | none => simp [hf] at hDescB
    | some d' =>
      rw [hf] at hDescB
      cases d with | mk e1 n1 c1 =>
      cases d' with | mk e2 n2 c2 =>
      change ((e2 == e1) && ((n2 == n1) && (c2 == c1))) = true at hDescB
      simp only [Bool.and_eq_true, beq_iff_eq] at hDescB
      rcases hDescB with ⟨rfl, rfl, rfl⟩; rfl
  have hEnumsAll' : ∀ ed ∈ prog.enums,
      hasDoubleColon ed.name.toList = false ∧ ed.name.toList.contains '$' = false ∧
      (ed.constructors.map (·.name)).Nodup := by
    intro ed hed
    have h := List.all_eq_true.mp hEnumsAll ed hed
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, h.1.2, namesNodup_iff_nodup_se.mp h.2⟩
  have hFnsAll' : ∀ f ∈ prog.functions,
      hasDoubleColon f.name.toList = false ∧
      f.typeParams.isEmpty = true ∧
      (f.params.map Prod.fst).Nodup ∧
      exprSafeForByteListElim d f.body = true ∧
      inferAbsTy? prog d (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
        some (absTyOfLower prog.enums f.result) := by
    intro f hf
    have h := List.all_eq_true.mp hFnsAll f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, namesNodup_iff_nodup_se.mp h.1.1.1.1.2, h.1.2, h.2⟩
  obtain ⟨hEnAnyD, hNilF, hConsF⟩ :=
    findDataByteListDesc_ctors_se hDesc (fun ed hed => (hEnumsAll' ed hed).2.2)
  have hEnSomeD : (prog.enums.find? (·.name == d.enumName)).isSome = true := by
    obtain ⟨ed, hed, hnm⟩ := List.any_eq_true.mp hEnAnyD
    exact List.find?_isSome.mpr ⟨ed, hed, hnm⟩
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ihDepth =>
    suffices hMain : ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
        ∀ (stepped : List (String × String × String))
          (loadMap : List (String × String)) (c : Nat)
          (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
          (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
          (vOpt : SourceValue F) (hOpt' : Heap F),
        exprSafeForByteListElim d e = true →
        exprHintsFieldOnly extSet e = true →
        inferAbsTy? prog d env e = some tOut →
        (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
        StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
        ShadowHeap d hOpt hOrig →
        EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
        ∃ vOrig hOrig',
          EvalExprN worldOrig depth [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧
          Heap.Extends hOrig hOrig' ∧
          StreamValRel d hOpt' hOrig' vOpt vOrig ∧
          ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
          ShadowHeap d hOpt' hOrig' by
      intro e stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt' hS hH hT hL hE hsh ev
      exact hMain (sizeOf e) e (Nat.le_refl _) stepped loadMap c env tOut localsOpt localsOrig
        hOpt hOrig vOpt hOpt' hS hH hT hL hE hsh ev
    intro sz
    induction sz using Nat.strongRecOn with
    | _ sz ihSz =>
      have evalList : ∀ {xs : List Expr} {ts : List ByteListAbsTy}
          {stepped : List (String × String × String)} {loadMap : List (String × String)}
          {c : Nat} {env : List (String × ByteListAbsTy)}
          {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {vsOpt : List (SourceValue F)} {hOpt' : Heap F},
          sizeOf xs < sz →
          exprListSafeForByteListElim d xs = true →
          exprListHintsFieldOnly extSet xs = true →
          inferAbsTyList? prog d env xs = some ts →
          (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true) →
          StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
          ShadowHeap d hOpt hOrig →
          EvalArgsN worldOpt depth [] localsOpt
            ((rewriteByteListExprList d stepped loadMap c xs).1.map (qualifyExprF F))
            hOpt vsOpt hOpt' →
          ∃ vsOrig hOrig',
            EvalArgsN worldOrig depth [] localsOrig (xs.map (qualifyExprF F)) hOrig vsOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧
            Heap.Extends hOrig hOrig' ∧
            List.Forall₂ (StreamValRel d hOpt' hOrig') vsOpt vsOrig ∧
            List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt') ts vsOpt ∧
            ShadowHeap d hOpt' hOrig' := by
        intro xs
        induction xs with
        | nil =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt' _ _ _ hT _ _ hsh evA
          simp only [inferAbsTyList?, Option.some.injEq] at hT; subst hT
          simp only [rewriteByteListExprList, List.map_nil] at evA
          cases evA
          exact ⟨[], hOrig, .nil, Heap.Extends.refl _, Heap.Extends.refl _, .nil, .nil, hsh⟩
        | cons x xs ihL =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt'
            hszL hS hH hT hL hE hsh evA
          simp only [exprListSafeForByteListElim, Bool.and_eq_true] at hS
          simp only [exprListHintsFieldOnly, Bool.and_eq_true] at hH
          simp only [inferAbsTyList?] at hT
          cases ht1 : inferAbsTy? prog d env x with
          | none => rw [ht1] at hT; simp at hT
          | some t1 =>
            rw [ht1] at hT
            cases hts : inferAbsTyList? prog d env xs with
            | none => rw [hts] at hT; simp at hT
            | some ts1 =>
              rw [hts] at hT; dsimp only at hT; simp only [Option.some.injEq] at hT; subst hT
              simp only [rewriteByteListExprList, List.map_cons] at evA
              cases evA with | cons evX evXs =>
              have hSzX : sizeOf x < sz := by simp at hszL; omega
              have hSzXs : sizeOf xs < sz := by simp at hszL; omega
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.1
              have hLMxs : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.2
              obtain ⟨vOrig1, hOrig1, evOrig1, extOpt1, extOrig1, hRel1, hTy1, hsh1⟩ :=
                ihSz (sizeOf x) hSzX x (Nat.le_refl _) stepped loadMap c env t1
                  localsOpt localsOrig hOpt hOrig _ _ hS.1 hH.1 ht1 hLMx hE hsh evX
              have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c x).2 :=
                (rewriteByteListExpr_plain d stepped loadMap c x (exprSafeForByteListElim_plain_se hS.1)).2
              obtain ⟨vsOrig1, hOrig2, evOrigRest, extOpt2, extOrig2, hRelRest, hTyRest, hsh2⟩ :=
                ihL hSzXs hS.2 hH.2 hts hLMxs ((hE.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evXs
              exact ⟨vOrig1 :: vsOrig1, hOrig2, .cons evOrig1 evOrigRest,
                extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                .cons (hRel1.mono extOpt2 extOrig2) hRelRest,
                .cons (hTy1.mono extOpt2) hTyRest, hsh2⟩
      intro e hsz stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt'
        hSafe hHints hTy hLM hEnv hsh ev
      cases e with
      | literal n =>
        simp only [inferAbsTy?, Option.some.injEq] at hTy; subst hTy
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.field (n : F), hOrig, .literal, Heap.Extends.refl _, Heap.Extends.refl _,
          .field _, .noD rfl (.field _), hsh⟩
      | var x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        have hLMNone : loadMap.lookup x = none := by
          cases hlk : loadMap.lookup x with
          | none => rfl
          | some _ =>
            have hv := hLM x (by simp [hlk])
            simp [varOnlyLoadedIn] at hv
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
        obtain ⟨vOrig, horig, hr, ht⟩ := hEnv.regular x tOut vOpt (by simpa using hSafe) hLMNone hTy hfind
        exact ⟨vOrig, hOrig, .var horig, Heap.Extends.refl _, Heap.Extends.refl _, hr, ht, hsh⟩
      | tuple xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | tuple evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          refine ⟨.tuple vsOrig, hOrig', .tuple evArgsO, extOpt, extOrig, .tuple hRelA, ?_, hsh'⟩
          split
          · next hall =>
            exact .noD rfl (.tuple (valHasAbsTy2_all_pf hall hTyA))
          · exact .tuple hTyA
      | array xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | array evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          refine ⟨.tuple vsOrig, hOrig', .array evArgsO, extOpt, extOrig, .tuple hRelA, ?_, hsh'⟩
          split
          · next hall =>
            exact .noD rfl (.tuple (valHasAbsTy2_all_pf hall hTyA))
          · exact .tuple hTyA
      | index x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | index evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX, hsh'⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .index evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_, hsh'⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                exact .noD rfl (hTyX.pf_inv.tuple_inv wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                exact hTyX.index_inv hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | project x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | project evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX, hsh'⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .project evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_, hsh'⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                exact .noD rfl (hTyX.pf_inv.tuple_inv wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                exact hTyX.index_inv hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | store x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          obtain ⟨uOpt, hOpt1, evX, rfl, rfl⟩ := evalExprN_store_inv ev
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨uOrig, hOrig1, evXO, extOpt1, extOrig1, hRelU, hTyU, hsh1⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig uOpt hOpt1 hSafe hHints htx hLM hEnv hsh evX
          have hno : coreTyNoByteStream uOrig.type :=
            hRelU.orig_noByteStream (qualified_ne_byteStreamEnum_se d.enumName)
          have htyEq : uOpt.type = rewriteCoreTy d uOrig.type := hRelU.type_eq
          have hNeBS : uOpt.type ≠ .enum Blake3Spec.byteStreamEnum := by
            rw [htyEq]; exact rewriteCoreTy_ne_byteStreamEnum' d hno
          have extOpt : Heap.Extends hOpt (hOpt1 ++ [uOpt]) := extOpt1.trans (Heap.Extends.snoc _ _)
          have extOrig : Heap.Extends hOrig (hOrig1 ++ [uOrig]) := extOrig1.trans (Heap.Extends.snoc _ _)
          refine ⟨.ptr uOrig.type hOrig1.length, hOrig1 ++ [uOrig], .store evXO, extOpt, extOrig,
            .ptr hno htyEq (by simp) (by simp) rfl rfl
              (hRelU.mono (Heap.Extends.snoc _ _) (Heap.Extends.snoc _ _)),
            .ptr hNeBS (by simp) rfl (hTyU.mono (Heap.Extends.snoc _ _)),
            hsh1.snoc_both (.ofStreamValRel hRelU)⟩
      | load x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | ptr tInner =>
            simp only [Option.some.injEq] at hTy; subst hTy
            by_cases hVarX : ∃ vName, x = .var vName
            · obtain ⟨vName, rfl⟩ := hVarX
              simp only [rewriteByteListExpr] at ev
              cases hlk : loadMap.lookup vName with
              | some rNm =>
                rw [hlk] at ev
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨hfindR, rfl⟩ := evalExprN_var_inv ev
                obtain ⟨henvV, rest, rVal, tailAddr, vTailOrig, hrOpt, hbs, hfindOrig, hgetOrig, hdl⟩ :=
                  hEnv.loadMap_ok vName rNm hlk
                simp only [inferAbsTy?] at htx
                rw [henvV] at htx; injection htx with hp; injection hp with htEq; subst htEq
                rw [hrOpt] at hfindR; injection hfindR with hp2; injection hp2 with _ hrEq; subst hrEq
                refine ⟨vTailOrig, hOrig, .load (.var hfindOrig)
                    (by simp [loadValue, hgetOrig, dataByteListRel_type_se hdl, bind, Except.bind, pure, Except.pure]),
                  Heap.Extends.refl _, Heap.Extends.refl _, .byteList hbs hdl, .byteList hbs, hsh⟩
              | none =>
                rw [hlk] at ev
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨vPtrOpt, evV, hload⟩ := evalExprN_load_inv ev
                obtain ⟨hfindOpt, rfl⟩ := evalExprN_var_inv evV
                simp only [exprSafeForByteListElim] at hSafe
                simp only [inferAbsTy?] at htx
                obtain ⟨vPtrOrig, hfindOrig, hRelP, hTyP⟩ :=
                  hEnv.regular vName (.ptr tInner) vPtrOpt (by simpa using hSafe) hlk htx hfindOpt
                cases vPtrOpt with
                | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
                | ptr tyOpt aOpt =>
                  obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv_of_ptr
                  simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
                  subst hload
                  cases hRelP with
                  | byteList hs _ =>
                    cases hs <;> exact absurd rfl hNeBS
                  | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                    rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                    exact ⟨_, hOrig, .load (.var hfindOrig)
                      (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                      Heap.Extends.refl _, Heap.Extends.refl _, hRelU, hTyU, hsh⟩
            · rw [rewriteByteListExpr_load_nonVar d stepped loadMap c (fun vName hv => hVarX ⟨vName, hv⟩)] at ev
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hLM v hv
                cases x with
                | var vName => exact absurd ⟨vName, rfl⟩ hVarX
                | _ => exact this
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
              obtain ⟨vPtrOpt, evX, hload⟩ := evalExprN_load_inv ev
              have hszX : sizeOf x < sz := by simp at hsz; omega
              obtain ⟨vPtrOrig, hOrig', evXO, extOpt, extOrig, hRelP, hTyP, hsh'⟩ :=
                ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env (.ptr tInner)
                  localsOpt localsOrig hOpt hOrig vPtrOpt hOpt' hSafe hHints htx hLMx hEnv hsh evX
              cases vPtrOpt with
              | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
              | ptr tyOpt aOpt =>
                obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv_of_ptr
                simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
                subst hload
                cases hRelP with
                | byteList hs _ =>
                  cases hs <;> exact absurd rfl hNeBS
                | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                  rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                  exact ⟨_, hOrig', .load evXO
                    (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                    extOpt, extOrig, hRelU, hTyU, hsh'⟩
          | pf | tuple _ | «enum» _ => simp at hTy
      | hint t k ch =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        simp only [inferAbsTy?] at hTy
        cases htk : inferAbsTy? prog d env k with
        | none => rw [htk] at hTy; simp at hTy
        | some tk =>
          rw [htk] at hTy
          simp only [hSafe.1, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq] at hTy
          subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | hint evK htyped =>
          have hszK : sizeOf k < sz := by simp at hsz; omega
          obtain ⟨vKOrig, hOrig', evKO, extOpt, extOrig, _, _, hsh'⟩ :=
            ihSz (sizeOf k) hszK k (Nat.le_refl _) stepped loadMap c env tk
              localsOpt localsOrig hOpt hOrig _ _ hSafe.2 hHints.2 htk hLM hEnv hsh evK
          rw [ty_subst_nil_se] at htyped
          obtain ⟨htypedO, hSafeC, hAbsC⟩ := hBridge.hint_typed t _ hSafe.1 hHints.1 htyped
          have hExtNil : Heap.Extends ([] : Heap F) hOpt' := ⟨hOpt', rfl⟩
          refine ⟨_, hOrig', .hint evKO ?_, extOpt, extOrig,
            constantSafeForByteList_streamValRel_se hSafeC, hAbsC.mono hExtNil, hsh'⟩
          rwa [ty_subst_nil_se]
      | neg x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | pf =>
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hTy; subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | neg evX hneg =>
            have hszX : sizeOf x < sz := by simp at hsz; omega
            obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, _, hsh'⟩ :=
              ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
            cases hRelX with
            | field a =>
              simp only [evalNeg, Except.ok.injEq] at hneg; subst hneg
              exact ⟨.field (-a), hOrig', .neg evXO rfl, extOpt, extOrig, .field _,
                .noD rfl (.field _), hsh'⟩
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalNeg] at hneg
            | byteList hs _ => cases hs <;> simp [evalNeg] at hneg
          | tuple _ | ptr _ | «enum» _ => simp at hTy
      | binary op l r =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        simp only [inferAbsTy?] at hTy
        cases htl : inferAbsTy? prog d env l with
        | none => rw [htl] at hTy; simp at hTy
        | some tl =>
          cases htr : inferAbsTy? prog d env r with
          | none => rw [htl, htr] at hTy; simp at hTy
          | some tr =>
            rw [htl, htr] at hTy
            cases tl <;> cases tr <;> simp at hTy
            subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            obtain ⟨vLOpt, vROpt, hOpt1, evL, evR, hop⟩ := evalExprN_binary_inv ev
            have hszL : sizeOf l < sz := by simp at hsz; omega
            have hszR : sizeOf r < sz := by simp at hsz; omega
            have hLMl : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v l = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            have hLMr : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v r = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
            obtain ⟨vLOrig, hOrig1, evLO, extOpt1, extOrig1, hRelL, _, hsh1⟩ :=
              ihSz (sizeOf l) hszL l (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig vLOpt hOpt1 hSafe.1 hHints.1 htl hLMl hEnv hsh evL
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c l).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c l (exprSafeForByteListElim_plain_se hSafe.1)).2
            obtain ⟨vROrig, hOrig2, evRO, extOpt2, extOrig2, hRelR, _, hsh2⟩ :=
              ihSz (sizeOf r) hszR r (Nat.le_refl _) stepped loadMap _ env .pf
                localsOpt localsOrig hOpt1 hOrig1 vROpt hOpt' hSafe.2 hHints.2 htr hLMr
                ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evR
            cases hRelL with
            | field a =>
              cases hRelR with
              | field b =>
                have hvField : ∃ y : F, vOpt = .field y := by
                  cases op with
                  | add | sub | mul => simp [evalBinOp] at hop; exact ⟨_, hop.symm⟩
                  | div =>
                    simp only [evalBinOp] at hop
                    split at hop
                    · cases hop
                    · injection hop with h; exact ⟨_, h.symm⟩
                obtain ⟨y, rfl⟩ := hvField
                exact ⟨.field y, hOrig2, .binary evLO evRO hop,
                  extOpt1.trans extOpt2, extOrig1.trans extOrig2, .field y,
                  .noD rfl (.field _), hsh2⟩
              | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
              | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
            | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
      | builtin op xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | builtin evArgs happ =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          cases op with
          | ascribe tyA =>
            cases ts with
            | nil => simp at hTy
            | cons t1 ts1 =>
              cases ts1 with
              | cons _ _ => simp at hTy
              | nil =>
                simp only [Option.some.injEq] at hTy; subst hTy
                cases hTyA with | cons ht1 hnil =>
                cases hnil
                cases hRelA with | cons hr1 hnil2 =>
                cases hnil2
                simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
                exact ⟨_, hOrig', .builtin evArgsO rfl, extOpt, extOrig, hr1, ht1, hsh'⟩
          | debug msg =>
            simp only [Option.some.injEq] at hTy; subst hTy
            simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
            exact ⟨.tuple [], hOrig', .builtin evArgsO rfl, extOpt, extOrig, .tuple .nil,
              .noD rfl (.tuple fun _ h => nomatch h), hsh'⟩
          | assertEq msg =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩ <;> simp at hTy
            subst hTy
            cases hTyA with | cons _ tT1 =>
            cases tT1 with | cons _ tT2 =>
            cases tT2
            cases hRelA with | cons hr1 tR1 =>
            cases tR1 with | cons hr2 tR2 =>
            cases tR2
            simp only [Builtin.apply] at happ
            obtain ⟨hpf, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
            subst heq
            obtain ⟨rfl, hpfO⟩ := hr1.pointerFree_eq hpf
            obtain ⟨rfl, _⟩ := hr2.pointerFree_eq hpf
            exact ⟨.tuple [], hOrig',
              .builtin evArgsO (by simp [Builtin.apply, Aiur.evalAssertEq_ok, hpfO]),
              extOpt, extOrig, .tuple .nil, .noD rfl (.tuple fun _ h => nomatch h), hsh'⟩
          | ptrEq =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩
            · simp at hTy
            · simp at hTy
            · cases t1 <;> cases t2 <;> simp at hTy
              subst hTy
              cases hTyA with | cons ht1 tT1 =>
              cases tT1 with | cons ht2 tT2 =>
              cases tT2
              cases hRelA with | cons hr1 tR1 =>
              cases tR1 with | cons hr2 tR2 =>
              cases tR2
              simp only [Builtin.ptrEqEval] at happ
              cases hr1 with
              | field _ | tuple _ | construct _ _ _ => simp at happ
              | byteList hs _ =>
                cases hs <;> (
                  obtain ⟨hNeBS1, _⟩ := ht1.ptr_inv_of_ptr
                  exact absurd rfl hNeBS1)
              | ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1 =>
                cases hr2 with
                | field _ | tuple _ | construct _ _ _ => simp at happ
                | byteList hs _ =>
                  cases hs <;> (
                    obtain ⟨hNeBS2, _⟩ := ht2.ptr_inv_of_ptr
                    exact absurd rfl hNeBS2)
                | ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2 =>
                  obtain ⟨htyEq, _, _, eqB, rfl, heqImp⟩ := happ
                  subst htyEq
                  have htyOrigEq := rewriteCoreTy_inj d hno1 hno2 (hty1.symm.trans hty2)
                  subst htyOrigEq
                  have ha1Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR1).1
                  have ha2Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR2).1
                  refine ⟨.field (if eqB then 1 else 0), hOrig',
                    .builtin evArgsO ⟨rfl, ha1Lt, ha2Lt, eqB, rfl, fun heqT => ?_⟩,
                    extOpt, extOrig, .field _, .noD rfl (.field _), hsh'⟩
                  exact StreamValRel.heapValueEq
                    (.ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1)
                    (.ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2)
                    (heqImp heqT)
            · simp at hTy
      | construct nm targs ctor xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hta : (targs != some []) with
        | true => rw [hta] at hTy; simp at hTy
        | false =>
          rw [hta] at hTy; simp only [Bool.false_eq_true, ite_false] at hTy
          have htargsEq : targs = some [] := by simpa using hta
          subst htargsEq
          cases hts : inferAbsTyList? prog d env xs with
          | none => rw [hts] at hTy; simp at hTy
          | some ts =>
            rw [hts] at hTy; dsimp only at hTy
            by_cases hnmD : nm = d.enumName
            · subst hnmD
              simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
                Bool.or_eq_true, beq_iff_eq] at hSafe
              rcases hSafe with ⟨hNilOrCons, hXsSafe⟩
              rcases hNilOrCons with ⟨rfl, hEmpty⟩ | ⟨rfl, hLen2⟩
              · have hXsNil : xs = [] := List.isEmpty_iff.mp hEmpty
                subst hXsNil
                simp only [inferAbsTyList?, Option.some.injEq] at hts; subst hts
                simp only [hNilF, absTyOfLowerList, beq_self_eq_true, ↓reduceIte,
                  Option.some.injEq] at hTy; subst hTy
                rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
                simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self,
                  ↓reduceIte, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev ⊢
                have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
                rw [hqNil] at ev
                obtain ⟨_, _, hcal⟩ := evalExprN_call0_inv_se ev
                obtain ⟨extOpt, hBS⟩ := WitnessIO.ixvmIo_stream_nil_sound hBridge.ixvm hcal.toEvalFn
                refine ⟨.construct (qualified d.enumName) d.nilCtor [], hOrig, ?_,
                  extOpt, Heap.Extends.refl _, .byteList hBS .nil, .byteList hBS,
                  hsh.mono_opt extOpt⟩
                have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                  simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon_se hNoColD]
                rw [← hinst]
                exact .construct .nil
              · rcases xs with _ | ⟨eB, _ | ⟨eTail, _ | _⟩⟩ <;> simp at hLen2
                simp only [hConsF] at hTy
                have hAbsC : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                    [.pf, .ptr (.enum d.enumName)] := by
                  simp [absTyOfLowerList, absTyOfLower, hEnAnyD]
                rw [hAbsC] at hTy
                split at hTy
                · next htsEq =>
                  simp only [Option.some.injEq] at hTy; subst hTy
                  have htsEq' : ts = [.pf, .ptr (.enum d.enumName)] := beq_iff_eq.mp htsEq
                  subst htsEq'
                  simp only [inferAbsTyList?] at hts
                  cases htB : inferAbsTy? prog d env eB with
                  | none => rw [htB] at hts; simp at hts
                  | some tB =>
                    cases htT : inferAbsTy? prog d env eTail with
                    | none => rw [htB, htT] at hts; simp at hts
                    | some tT =>
                      rw [htB, htT] at hts
                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hts
                      rcases hts with ⟨rfl, rfl⟩
                      simp only [exprListSafeForByteListElim, Bool.and_true, Bool.and_eq_true] at hXsSafe
                      simp only [exprListHintsFieldOnly, Bool.and_true, Bool.and_eq_true] at hHints
                      have hLMb : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eB = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.1
                      have hLMt : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eTail = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.2
                      have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
                      have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                        simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon_se hNoColD]
                      by_cases hStTail : ∃ eT, eTail = .store eT
                      · obtain ⟨eT, rfl⟩ := hStTail
                        have hRWConsSt : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, .store eT])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eT).1] := by
                          rw [rewriteByteListExpr.eq_def]; dsimp only
                          simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWConsSt] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, vTOpt, hOpt1, hOpt2, _, evB, evT, hcal⟩ := evalExprN_call2_inv_se ev
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eT < sz := by simp at hsz; omega
                        simp only [exprSafeForByteListElim] at hXsSafe
                        simp only [exprHintsFieldOnly] at hHints
                        simp only [inferAbsTy?] at htT
                        cases htT0 : inferAbsTy? prog d env eT with
                        | none => rw [htT0] at htT; simp at htT
                        | some tT0 =>
                          rw [htT0] at htT; simp only [Option.some.injEq, ByteListAbsTy.ptr.injEq] at htT
                          subst htT
                          obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _, hsh1⟩ :=
                            ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                              localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 hHints.1 htB hLMb hEnv hsh evB
                          have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                            (rewriteByteListExpr_plain d stepped loadMap c eB
                              (exprSafeForByteListElim_plain_se hXsSafe.1)).2
                          obtain ⟨vTOrig, hOrig2, evTO, extOpt2, extOrig2, hRelT, hTyT, hsh2⟩ :=
                            ihSz (sizeOf eT) hszT eT (Nat.le_refl _) stepped loadMap _ env (.enum d.enumName)
                              localsOpt localsOrig hOpt1 hOrig1 vTOpt hOpt2 hXsSafe.2 hHints.2 htT0 hLMt
                              ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evT
                          obtain ⟨bs0, hBS0⟩ := hTyT.byteList_inv
                          have hPtrBS : ∃ addr, vTOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                            cases hBS0 <;> exact ⟨_, rfl⟩
                          obtain ⟨addr, rfl⟩ := hPtrBS
                          obtain ⟨bs, hBS, hDL⟩ := hRelT.byteStream_inv
                          obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                            WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                          have hVBOrig : vBOrig = .field (b.toNat : F) := by
                            cases hRelB with
                            | field _ => rfl
                            | byteList hs _ => cases hs
                          subst hVBOrig
                          have hDL' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                              (hOrig2 ++ [vTOrig]) (b :: bs)
                              (.construct (qualified d.enumName) d.consCtor
                                [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hOrig2.length]) :=
                            .cons (by simp) (hDL.mono (Heap.Extends.snoc _ _))
                          have hsh3 : ShadowHeap d hOpt' (hOrig2 ++ [vTOrig]) :=
                            (hsh2.snoc_orig_byteList hBS hDL).mono_opt extOpt3
                          refine ⟨_, hOrig2 ++ [vTOrig], ?_,
                            (extOpt1.trans extOpt2).trans extOpt3,
                            (extOrig1.trans extOrig2).trans (Heap.Extends.snoc _ _),
                            .byteList hBS' hDL', .byteList hBS', hsh3⟩
                          dsimp only [Option.map, List.map]
                          have hTyO : vTOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hDL
                          have hEv := EvalExprN.construct (name := qualifyName d.enumName) (typeArgs := some [])
                            (ctor := d.consCtor) (.cons evBO (.cons (.store evTO) .nil))
                          simpa only [hinst, hTyO, qualifyExprF] using hEv
                      · have hRWCons : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, eTail])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               .load (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eTail).1] := by
                          cases eTail with
                          | store eT => exact absurd ⟨eT, rfl⟩ hStTail
                          | _ =>
                            rw [rewriteByteListExpr.eq_def]; dsimp only
                            simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWCons] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, uTailOpt, hOpt1, hOpt2, _, evB, evLoadT, hcal⟩ :=
                          evalExprN_call2_inv_se ev
                        obtain ⟨vPtrOpt, evTail, hloadT⟩ := evalExprN_load_inv evLoadT
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eTail < sz := by simp at hsz; omega
                        obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _, hsh1⟩ :=
                          ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                            localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 hHints.1 htB hLMb hEnv hsh evB
                        have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                          (rewriteByteListExpr_plain d stepped loadMap c eB
                            (exprSafeForByteListElim_plain_se hXsSafe.1)).2
                        obtain ⟨vPtrOrig, hOrig2, evTO, extOpt2, extOrig2, hRelPtr, hTyPtr, hsh2⟩ :=
                          ihSz (sizeOf eTail) hszT eTail (Nat.le_refl _) stepped loadMap _ env (.ptr (.enum d.enumName))
                            localsOpt localsOrig hOpt1 hOrig1 vPtrOpt hOpt2 hXsSafe.2 hHints.2 htT hLMt
                            ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evTail
                        cases vPtrOpt with
                        | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hloadT
                        | ptr tyOpt aOpt =>
                          obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyPtr.ptr_inv_of_ptr
                          simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hloadT
                          subst hloadT
                          cases hRelPtr with
                          | byteList hs _ => cases hs <;> exact absurd rfl hNeBS
                          | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                            rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                            obtain ⟨bs0, hBS0⟩ := hTyU.byteList_inv
                            have hPtrBS : ∃ addr, uOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                              cases hBS0 <;> exact ⟨_, rfl⟩
                            obtain ⟨addr, rfl⟩ := hPtrBS
                            obtain ⟨bs, hBS, hDL⟩ := hRelU.byteStream_inv
                            obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                              WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                            have hVBOrig : vBOrig = .field (b.toNat : F) := by
                              cases hRelB with
                              | field _ => rfl
                              | byteList hs _ => cases hs
                            subst hVBOrig
                            have hTyOrigEq : _ = Aiur.Ty.enum (qualified d.enumName) :=
                              htyOrig.symm.trans (dataByteListRel_type_se hDL)
                            rw [hTyOrigEq] at evTO
                            have hDL' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                                hOrig2 (b :: bs)
                                (.construct (qualified d.enumName) d.consCtor
                                  [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) _]) :=
                              .cons hgetOrig hDL
                            refine ⟨_, hOrig2, ?_,
                              (extOpt1.trans extOpt2).trans extOpt3, extOrig1.trans extOrig2,
                              .byteList hBS' hDL', .byteList hBS', hsh2.mono_opt extOpt3⟩
                            dsimp only [Option.map, List.map]
                            have hEv := EvalExprN.construct (name := qualifyName d.enumName) (typeArgs := some [])
                              (ctor := d.consCtor) (.cons evBO (.cons evTO .nil))
                            simpa only [hinst, qualifyExprF] using hEv
                · cases hTy
            · simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_eq_true, ite_false,
                Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSafe
              obtain ⟨⟨⟨_, hneQ⟩, hNoDol⟩, hXsSafe⟩ := hSafe
              rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
              simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_and,
                Bool.false_eq_true, ite_false, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                List.map_map, Function.comp_def] at ev ⊢
              obtain ⟨vsOpt, evArgs, rfl⟩ := evalExprN_construct_inv ev
              have hszXs : sizeOf xs < sz := by simp at hsz; omega
              obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
                evalList hszXs hXsSafe hHints hts hLM hEnv hsh evArgs
              have hQNe := qualifyName_ne_of_safe_se hnmD hneQ hNoDol
              have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              dsimp only [Option.map, List.map]
              refine ⟨.construct (qualifyName nm) ctor vsOrig, hOrig', ?_, extOpt, extOrig,
                .construct hQNe.1 hQNe.2 hRelA, ?_, hsh'⟩
              · have hEv := EvalExprN.construct (name := qualifyName nm) (typeArgs := some [])
                  (ctor := ctor) evArgsO
                have hmap : List.map (qualifyExprF F) xs =
                    List.map (fun x => Aiur.Generic.Expr.map Nat.cast (qualifyExpr x)) xs := rfl
                simpa only [hinst, hmap] using hEv
              · cases hF : findEnumCtorFields prog.enums nm ctor with
                | some fields =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next htsEq =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    have htsEq' : ts = absTyOfLowerList prog.enums fields := beq_iff_eq.mp htsEq
                    subst htsEq'
                    unfold findEnumCtorFields at hF
                    cases hed : prog.enums.find? (·.name == nm) with
                    | none => rw [hed] at hF; simp at hF
                    | some ed =>
                      rw [hed] at hF; dsimp only at hF
                      cases hc : ed.constructors.find? (·.name == ctor) with
                      | none => rw [hc] at hF; simp at hF
                      | some ctorDecl =>
                        rw [hc] at hF; simp only [Option.some.injEq] at hF; subst hF
                        have hEdNm : ed.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hed)
                        have hNoColNm : hasDoubleColon nm.toList = false := by
                          rw [← hEdNm]; exact (hEnumsAll' ed (List.mem_of_find?_eq_some hed)).1
                        rw [qualifyName_eq_qualified_of_noColon_se hNoColNm]
                        exact .enum hnmD hed hc hTyA
                  · cases hTy
                | none =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next hcond =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    simp only [Bool.and_eq_true] at hcond
                    exact .noD rfl (.construct hQNe.1 hQNe.2 (valHasAbsTy2_all_pf hcond.2 hTyA))
                  · cases hTy
      | call nm targs xs =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true, beq_iff_eq] at hSafe
        obtain ⟨rfl, hXsSafe⟩ := hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        obtain ⟨hCallExt, hXsHints⟩ := hHints
        simp only [inferAbsTy?, bne_self_eq_false, Bool.false_eq_true, ite_false] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          obtain ⟨d', vsOpt, hOpt1, hlt, evArgs, hcal⟩ := evalExprN_call_inv ev
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig1, evArgsO, extOpt1, extOrig1, hRelA, hTyA, hsh1⟩ :=
            evalList hszXs hXsSafe hXsHints hts hLM hEnv hsh evArgs
          cases hfn : prog.functions.find? (·.name == nm) with
          | some fnDecl =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next htsEq =>
              simp only [Option.some.injEq] at hTy; subst hTy
              have htsEq' : ts = absTyOfLowerList prog.enums (fnDecl.params.map Prod.snd) := beq_iff_eq.mp htsEq
              subst htsEq'
              have hFnMem : fnDecl ∈ prog.functions := List.mem_of_find?_eq_some hfn
              have hFnNm : fnDecl.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hfn)
              subst hFnNm
              obtain ⟨hNoColF, _, hParamNd, hBodySafe, hBodyTy⟩ := hFnsAll' fnDecl hFnMem
              rw [qualifyName_eq_qualified_of_noColon_se hNoColF] at hcal ⊢
              have hinstQ : instanceName [] (qualified fnDecl.name) (some []) = qualified fnDecl.name := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              by_cases hBound : fnDecl.name ∈ boundNames
              · obtain ⟨vOrig, hOrig2, hEvalFnO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                  hBridge.bound_call fnDecl hFnMem hBound hRelA hTyA hsh1 hcal
                refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                  hRelRes, hTyRes, hsh2⟩
                exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
              · have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d fnDecl).body) = true := by
                  rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
                  exact (rewriteByteListExpr_plain d [] [] 0 fnDecl.body
                    (exprSafeForByteListElim_plain_se hBodySafe)).1
                obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt fnDecl hFnMem hBound) hPlainBody hcal
                have hEnvInit := streamEnvRel2_init_params hParamNd hRelA hTyA
                obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                  ihDepth d' hlt fnDecl.body [] [] 0
                    (fnDecl.params.map fun (pnm, pty) => (pnm, absTyOfLower prog.enums pty))
                    (absTyOfLower prog.enums fnDecl.result)
                    ((fnDecl.params.map Prod.fst).zip vsOpt)
                    ((fnDecl.params.map Prod.fst).zip vsOrig)
                    hOpt1 hOrig1 vOpt hOpt' hBodySafe
                    (hBridge.hintsFieldOnly fnDecl hFnMem hBound) hBodyTy
                    (fun _ hv => by simp [List.lookup] at hv) hEnvInit hsh1 evBody
                have hEvalFnO : EvalFnN worldOrig d' (qualified fnDecl.name) vsOrig hOrig1 vOrig hOrig2 :=
                  .intro (hBridge.progOrig fnDecl hFnMem hBound hRelA hTyA) evBodyO
                refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                  hRelRes, hTyRes, hsh2⟩
                exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
            · cases hTy
          | none =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next hcond =>
              simp only [Option.some.injEq] at hTy; subst hTy
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨hCol, hNotProg⟩, hAllPf⟩ := hcond
              rw [qualifyName_eq_self_of_colon_se hCol] at hcal ⊢
              have hNoDArgs : ∀ a ∈ vsOpt, ValNoStreamOrD d hOpt1 a := valHasAbsTy2_all_pf hAllPf hTyA
              have hHVRArgs : List.Forall₂ (HeapValRel hOpt1 hOrig1) vsOpt vsOrig := by
                clear hcal hBridge evArgs evArgsO hTyA hAllPf
                induction hRelA with
                | nil => exact .nil
                | cons hd _ ih =>
                  exact .cons (StreamValRel.toHeapValRel_of_noStreamOrD hd (hNoDArgs _ List.mem_cons_self))
                    (ih fun a ha => hNoDArgs a (List.mem_cons_of_mem _ ha))
              have hNmExt : nm ∈ extSet := by
                have hNpF : isProgQualified nm = false := by cases h : isProgQualified nm <;> simp_all
                simp only [hCol, hNpF, Bool.not_true, Bool.false_or] at hCallExt
                exact List.contains_iff_mem.mp hCallExt
              obtain ⟨vOrig, hOrig2, hEvalFnO, extOpt2, extOrig2, hNoDRes, hHVRRes, hsh2⟩ :=
                hBridge.ext_call (by simp [hfn]) hCol (by simpa using hNotProg) hNmExt
                  hNoDArgs hHVRArgs hsh1 hcal
              refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                HeapValRel.toStreamValRel_of_noStreamOrD hHVRRes hNoDRes, .noD rfl hNoDRes, hsh2⟩
              have hinstN : instanceName [] nm (some []) = nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstN])
            · cases hTy
      | letValue pat val body =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hPatSafe, hValSafe⟩, hBodySafe⟩ := hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        simp only [inferAbsTy?] at hTy
        cases htVal : inferAbsTy? prog d env val with
        | none => rw [htVal] at hTy; simp at hTy
        | some tVal =>
          rw [htVal] at hTy; dsimp only at hTy
          cases hBind : bindPatAbsTy? prog.enums pat tVal env with
          | none => rw [hBind] at hTy; simp at hTy
          | some env1 =>
            rw [hBind] at hTy; dsimp only at hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | letValue evVal hMatch evBody =>
            rename_i vValOpt hOpt1 bindsOpt
            have hszVal : sizeOf val < sz := by simp at hsz; omega
            have hszBody : sizeOf body < sz := by simp at hsz; omega
            have hLMval : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v val = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            obtain ⟨vValOrig, hOrig1, evValO, extOpt1, extOrig1, hRelVal, hTyVal, hsh1⟩ :=
              ihSz (sizeOf val) hszVal val (Nat.le_refl _) stepped loadMap c env tVal
                localsOpt localsOrig hOpt hOrig vValOpt hOpt1 hValSafe hHints.1 htVal hLMval hEnv hsh evVal
            obtain ⟨bindsOrig, hMatchO, hRelBinds, hZbsBinds, hNamesBinds⟩ :=
              (StreamValRel.matchPattern_sim hPatSafe hRelVal).1 bindsOpt hMatch
            obtain ⟨bindsAbs, rfl, hTyBinds⟩ :=
              ValHasAbsTy2.matchPattern_bind hBridge.enumClosed hPatSafe hTyVal hBind hMatch
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c val).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c val
                (exprSafeForByteListElim_plain_se hValSafe)).2
            have hEnv1 := ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe).extend_pat
              hRelBinds hTyBinds hZbsBinds hNamesBinds
            have hLMbody : ∀ v, ((dropBoundLoadMap pat.bindingNames loadMap).lookup v).isSome →
                varOnlyLoadedIn v body = true := by
              intro v hv
              rw [lookup_dropBoundLoadMap_se] at hv
              cases hct : pat.bindingNames.contains v with
              | true => rw [hct] at hv; simp at hv
              | false =>
                simp only [hct, Bool.not_false, ↓reduceIte] at hv
                have hlv := hLM v hv
                simp only [varOnlyLoadedIn, hct, Bool.false_or, Bool.and_eq_true] at hlv
                exact hlv.2
            obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
              ihSz (sizeOf body) hszBody body (Nat.le_refl _)
                (dropBoundStepped pat.bindingNames stepped)
                (dropBoundLoadMap pat.bindingNames loadMap)
                _ (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBodySafe hHints.2 hTy hLMbody hEnv1 hsh1 evBody
            exact ⟨vOrig, hOrig2, .letValue evValO hMatchO evBodyO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes, hsh2⟩
      | matchValue scrut arms =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hScrutSafe, hArmsCond⟩, hArmsSafe⟩ := hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        obtain ⟨hScrutHints, hArmsHints⟩ := hHints
        simp only [inferAbsTy?] at hTy
        cases htScrut : inferAbsTy? prog d env scrut with
        | none => rw [htScrut] at hTy; simp at hTy
        | some tScrut =>
          rw [htScrut] at hTy; dsimp only at hTy
          have hszScrut : sizeOf scrut < sz := by simp at hsz; omega
          have hLMscrut : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v scrut = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
          have hLMarms : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v arms = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
          by_cases hBLArms : armsMatchByteList d arms = true
          · simp only [hBLArms, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hArmsCond
            obtain ⟨hValidArms, hHasArm⟩ := hArmsCond
            have htScrutEq : tScrut = .enum d.enumName :=
              armsMatchByteList_scrutTy_se hEnSomeD hBLArms hValidArms hTy
            subst htScrutEq
            have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
            cases hNil : firstNilArm d arms with
            | some eNil =>
              cases hCons : firstConsArm d arms with
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_some_some d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.matchE, vE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evMatch⟩ := evalExprN_let_tuple3_inv_se ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_se evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS, hsh1a⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain_se hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evMatch
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                cases bs with
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty_se hNilF hArmsSafe hValidArms hTy hNil
                  have hNilHints := exprHintsFieldOnly_firstNilArm hArmsHints hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm_se (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilHints hNilTy hLMnil hEnvNil hsh1a evArmM
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes, hsh2⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm_se hNoColD hNeCtor hValidArms hNil) evNilO
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, zero_ne_one, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                    firstConsArm_safe_ty_se hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                  have hConsHints := exprHintsFieldOnly_firstConsArm hArmsHints hCons
                  obtain ⟨hNilSafe, _⟩ := firstNilArm_safe_ty_se hNilF hArmsSafe hValidArms hTy hNil
                  have hc3Le : c1 + 1 ≤ (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap (c1 + 1) eNil
                      (exprSafeForByteListElim_plain_se hNilSafe)).2
                  have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                      some (zbsByteVar c1, .field (b.toNat : F)) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar_se c1 c1)]
                  have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                      some (zbsRestVar c1, vR) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar_se c1 c1),
                      beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar_se c1 c1)]
                  have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se c1)
                    hBFind hRFind evArmM
                  have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                  let stepped0 : List (String × String × String) := (match scrut with
                    | .var sVar => if (loadMap.lookup sVar).isNone then
                        (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                    | _ => stepped)
                  let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                  let loadMap1 : List (String × String) := (match p1 with
                    | .bind q1 =>
                      if useLM
                      then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                    | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                  have hEnvStepped : StreamEnvRel2 d prog.enums closed (c1 + 1)
                      stepped0 loadMap env hOpt1a hOrig1a
                      ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                    dsimp only [stepped0]
                    cases scrut with
                    | var sVar =>
                      dsimp only
                      split
                      · simp only [exprSafeForByteListElim] at hScrutSafe
                        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                        obtain ⟨hfindOrigS, _⟩ := evalExprN_var_inv evScrutO
                        exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                          hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                      · exact hEnvBase
                    | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                    | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                    | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                    | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                      exact hEnvBase
                  have hEnvCons := (hEnvStepped.weaken_c hc3Le).extend_cons
                    (k := c1) (b := b) (useLM := useLM)
                    (Nat.lt_of_lt_of_le (Nat.lt_succ_self c1) hc3Le) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                  have hEnvCons' : StreamEnvRel2 d prog.enums closed
                      (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2
                      (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                      loadMap1
                      (consAbsEnvPrefix_se d p0 p1 ++ env)
                      (consOptHeap_se p1 useLM hOpt1a vR) hOrig1a
                      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                        localsOrig) := by
                    cases p1 with
                    | wildcard => exact hEnvCons
                    | bind q1 => exact hEnvCons
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hszCons : sizeOf eCons < sz := by
                    have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                  have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                      varOnlyLoadedIn v eCons = true := by
                    intro v hv
                    have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                        varOnlyLoadedIn v eCons = true := by
                      intro hv0
                      rw [lookup_dropBoundLoadMap_se] at hv0
                      cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                      | true => rw [hct] at hv0; simp at hv0
                      | false =>
                        simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                        rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                        · rw [hmem] at hct; cases hct
                        · exact hok
                    cases p1 with
                    | wildcard => exact hOldLM hv
                    | bind q1 =>
                      dsimp only [loadMap1, useLM] at hv
                      cases hvol : varOnlyLoadedIn q1 eCons with
                      | false =>
                        simp only [hvol] at hv
                        simp only [Bool.false_eq_true, ↓reduceIte] at hv
                        exact hOldLM hv
                      | true =>
                        simp only [hvol] at hv
                        simp only [↓reduceIte, List.lookup] at hv
                        cases hvq : (v == q1) with
                        | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                        | false => rw [hvq] at hv; exact hOldLM hv
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap_se p1 u hOpt1a vR) := by
                    intro u; cases p1 <;> cases u <;>
                      first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                  have evBody' : EvalExprN worldOpt depth []
                      (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (qualifyExprF F (rewriteByteListExpr d
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 eCons).1)
                      (consOptHeap_se p1 useLM hOpt1a vR)
                      vOpt hOpt' := by
                    cases p1 with
                    | wildcard => cases scrut <;> exact evBody
                    | bind q1 => cases scrut <;> exact evBody
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                    ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                      hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh1a.mono_opt (hExtStep useLM)) evBody'
                  refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                    extOrig1a.trans extOrig2, hRelRes, hTyRes, hsh2⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO
              | none =>
                rw [rewriteByteListExpr_matchValue_some_none d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_se ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_se evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS, hsh1a⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain_se hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evSeq
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                obtain ⟨_, hOpt1b, evAssert, evNilBody⟩ := evalExprN_let_wildcard_inv evSeq
                obtain ⟨vEq, hOpt1c, evHVar, evZero, _⟩ := evalExprN_assertEq_inv_se evAssert
                obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                rw [hEqH] at evZero
                simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                  true_and] at hfindH; subst hfindH
                obtain ⟨hEq0, hEqZ⟩ := evalExprN_literal_inv evZero
                rw [hEqZ] at evNilBody
                cases bs with
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, _⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  exact absurd (Value.field.inj hEq0) one_ne_zero
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty_se hNilF hArmsSafe hValidArms hTy hNil
                  have hNilHints := exprHintsFieldOnly_firstNilArm hArmsHints hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm_se (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilHints hNilTy hLMnil hEnvNil hsh1a evNilBody
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes, hsh2⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm_se hNoColD hNeCtor hValidArms hNil) evNilO
            | none =>
              cases hCons : firstConsArm d arms with
              | none =>
                simp [hNil, hCons] at hHasArm
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_none_some d stepped loadMap c hBLArms hNil hCons] at ev
                obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                  firstConsArm_safe_ty_se hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                have hConsHints := exprHintsFieldOnly_firstConsArm hArmsHints hCons
                have hszCons : sizeOf eCons < sz := by
                  have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                cases hHit : lookupSteppedScrut stepped scrut with
                | some pair =>
                  rcases pair with ⟨bNm, rNm⟩
                  rw [hHit] at ev
                  cases scrut with
                  | var sVar =>
                    simp only [lookupSteppedScrut] at hHit
                    obtain ⟨_, k, hk, rfl, rfl⟩ := hEnv.stepped_fresh sVar bNm rNm (lookup_mem_se hHit)
                    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hBFind, hRFind, hBSRest,
                      hfindOrigS, hgetTail, hDLRest⟩ := hEnv.stepped_ok sVar _ _ hHit
                    have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se k)
                      hBFind hRFind ev
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar k) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvCons := hEnv.extend_cons (k := k) (b := b) (useLM := useLM)
                      hk hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel2 d prog.enums closed c
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                        loadMap1
                        (consAbsEnvPrefix_se d p0 p1 ++ env)
                        (consOptHeap_se p1 useLM hOpt rVal) hOrig
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap_se] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt (consOptHeap_se p1 u hOpt rVal) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                          loadMap1 c eCons).1)
                        (consOptHeap_se p1 useLM hOpt rVal)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => exact evBody
                      | bind q1 => exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ c _ tOut _ _ _ hOrig vOpt hOpt'
                        hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh.mono_opt (hExtStep useLM)) evBody'
                    refine ⟨vOrig, hOrig2, ?_, (hExtStep useLM).trans extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue (.var hfindOrigS)
                      (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO
                  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                    simp [lookupSteppedScrut] at hHit
                | none =>
                  rw [hHit] at ev
                  dsimp only at ev
                  simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_one] at ev
                  obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_se ev
                  obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_se evStep
                  obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS, hsh1a⟩ :=
                    ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                      localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
                  have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap c scrut
                      (exprSafeForByteListElim_plain_se hScrutSafe)).2
                  obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                  have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                    cases hBS0 <;> exact ⟨_, rfl⟩
                  obtain ⟨addr, rfl⟩ := hPtrS
                  obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                  obtain ⟨hEqStep, hStepRes⟩ :=
                    WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                  rw [hEqStep] at evSeq
                  set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                  obtain ⟨_, hOpt1b, evAssert, evConsWrap⟩ := evalExprN_let_wildcard_inv evSeq
                  obtain ⟨vEq, hOpt1c, evHVar, evOne, _⟩ := evalExprN_assertEq_inv_se evAssert
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evOne
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  obtain ⟨hEq1, hEqZ⟩ := evalExprN_literal_inv evOne
                  rw [hEqZ] at evConsWrap
                  cases bs with
                  | nil =>
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                    rcases hStepRes with ⟨rfl, rfl, rfl⟩
                    exact absurd (Value.field.inj hEq1) zero_ne_one
                  | cons b rest =>
                    obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                    rcases hTupEq with ⟨rfl, rfl, rfl⟩
                    cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                    have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                        some (zbsByteVar c1, .field (b.toNat : F)) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar_se c1 c1)]
                    have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                        some (zbsRestVar c1, vR) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar_se c1 c1),
                        beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar_se c1 c1)]
                    have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se c1)
                      hBFind hRFind evConsWrap
                    have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                      (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                    let stepped0 : List (String × String × String) := (match scrut with
                      | .var sVar => if (loadMap.lookup sVar).isNone then
                          (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                      | _ => stepped)
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvStepped : StreamEnvRel2 d prog.enums closed (c1 + 1)
                        stepped0 loadMap env hOpt1a hOrig1a
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                      dsimp only [stepped0]
                      cases scrut with
                      | var sVar =>
                        dsimp only
                        split
                        · simp only [exprSafeForByteListElim] at hScrutSafe
                          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                          obtain ⟨hfindOrigS, _⟩ := evalExprN_var_inv evScrutO
                          exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                            hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                        · exact hEnvBase
                      | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                      | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                      | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                      | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                        exact hEnvBase
                    have hEnvCons := hEnvStepped.extend_cons
                      (k := c1) (b := b) (useLM := useLM)
                      (Nat.lt_succ_self c1) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel2 d prog.enums closed (c1 + 1)
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (consAbsEnvPrefix_se d p0 p1 ++ env)
                        (consOptHeap_se p1 useLM hOpt1a vR) hOrig1a
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap_se] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap_se p1 u hOpt1a vR) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                          loadMap1 (c1 + 1) eCons).1)
                        (consOptHeap_se p1 useLM hOpt1a vR)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => cases scrut <;> exact evBody
                      | bind q1 => cases scrut <;> exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                        hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh1a.mono_opt (hExtStep useLM)) evBody'
                    refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                      extOrig1a.trans extOrig2, hRelRes, hTyRes, hsh2⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue evScrutO
                      (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO
          · have hBLFalse : armsMatchByteList d arms = false := by
              cases h : armsMatchByteList d arms <;> simp_all
            simp only [hBLFalse, Bool.false_eq_true, ↓reduceIte] at hArmsCond
            rw [rewriteByteListExpr_matchValue_false d stepped loadMap c hBLFalse] at ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
              Function.comp_def] at ev ⊢
            cases ev with | matchValue evScrut hSel evBranch =>
            rename_i vSOpt hOpt1 bindsOpt armBodyOpt
            obtain ⟨vSOrig, hOrig1, evScrutO, extOpt1, extOrig1, hRelS, hTyS, hsh1⟩ :=
              ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env tScrut
                localsOpt localsOrig hOpt hOrig vSOpt hOpt1 hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
            have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c scrut
                (exprSafeForByteListElim_plain_se hScrutSafe)).2
            have hSelSim : ∀ {as : List (Pat × Expr)} {c0 : Nat},
                sizeOf as < sz →
                as.all (fun a => patSafeForByteListElim d a.1) = true →
                armsSafeForByteListElim d as = true →
                armsHintsFieldOnly extSet as = true →
                inferArmsAbsTy? prog d env tScrut as = some tOut →
                (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v as = true) →
                SourceSemantics.selectArm worldOpt [] hOpt1 vSOpt
                  ((rewriteByteListArms d stepped loadMap c0 as).1.map fun a =>
                    (qualifyPatF F a.1, qualifyExprF F a.2)) =
                  .ok (some (bindsOpt, armBodyOpt)) →
                ∃ (p : Pat) (b : Expr) (cArm : Nat) (bindsOrig : Environment F Nat)
                  (bindsAbs : List (String × ByteListAbsTy)),
                  c0 ≤ cArm ∧ sizeOf b < sz ∧
                  armBodyOpt = qualifyExprF F (rewriteByteListExpr d
                    (dropBoundStepped p.bindingNames stepped)
                    (dropBoundLoadMap p.bindingNames loadMap) cArm b).1 ∧
                  exprSafeForByteListElim d b = true ∧
                  exprHintsFieldOnly extSet b = true ∧
                  inferAbsTy? prog d (bindsAbs ++ env) b = some tOut ∧
                  (∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                    varOnlyLoadedIn v b = true) ∧
                  SourceSemantics.selectArm worldOrig [] hOrig1 vSOrig
                    (as.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
                    .ok (some (bindsOrig, qualifyExprF F b)) ∧
                  List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt1 hOrig1 a.2 b.2)
                    bindsOpt bindsOrig ∧
                  List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d prog.enums closed hOpt1 a.2 b.2)
                    bindsOpt bindsAbs ∧
                  (∀ b ∈ bindsOpt, !isZbsName b.1 = true) ∧
                  bindsOpt.map Prod.fst = p.bindingNames := by
              intro as
              induction as with
              | nil =>
                intro c0 _ _ _ _ _ _ hs
                simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
              | cons arm rest ihA =>
                rcases arm with ⟨p, b⟩
                intro c0 hszA hPAll hASafe hAHints hATy hALM hs
                simp only [List.all_cons, Bool.and_eq_true] at hPAll
                simp only [armsSafeForByteListElim, Bool.and_eq_true] at hASafe
                simp only [armsHintsFieldOnly, Bool.and_eq_true] at hAHints
                unfold inferArmsAbsTy? at hATy
                cases hbind : bindPatAbsTy? prog.enums p tScrut env with
                | none => rw [hbind] at hATy; simp at hATy
                | some env' =>
                  rw [hbind] at hATy; dsimp only at hATy
                  cases htb : inferAbsTy? prog d env' b with
                  | none => rw [htb] at hATy; simp at hATy
                  | some t1 =>
                    rw [htb] at hATy; dsimp only at hATy
                    have hArmRes : t1 = tOut ∧
                        (rest ≠ [] → inferArmsAbsTy? prog d env tScrut rest = some tOut) := by
                      cases rest with
                      | nil => simp only [Option.some.injEq] at hATy; exact ⟨hATy, fun h => absurd rfl h⟩
                      | cons a1 as1 =>
                        cases ht2 : inferArmsAbsTy? prog d env tScrut (a1 :: as1) with
                        | none => rw [ht2] at hATy; simp at hATy
                        | some t2 =>
                          rw [ht2] at hATy; dsimp only at hATy
                          split at hATy
                          · next heq =>
                            simp only [Option.some.injEq] at hATy
                            have heq' : t1 = t2 := beq_iff_eq.mp heq
                            exact ⟨hATy, fun _ => by rw [← heq', hATy]⟩
                          · cases hATy
                    simp only [rewriteByteListArms, List.map_cons, SourceSemantics.selectArm,
                      bind, Except.bind, pure, Except.pure] at hs ⊢
                    cases hmOpt : worldOpt.matchPattern [] hOpt1 (qualifyPatF F p) vSOpt with
                    | error _ => rw [hmOpt] at hs; cases hs
                    | ok optB =>
                      rw [hmOpt] at hs
                      cases optB with
                      | some bOpt =>
                        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        obtain ⟨bOrig, hmOrig, hRelB, hZbsB, hNmsB⟩ :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).1 bOpt hmOpt
                        obtain ⟨bAbs, rfl, hTyB⟩ :=
                          ValHasAbsTy2.matchPattern_bind hBridge.enumClosed hPAll.1 hTyS hbind hmOpt
                        rw [hmOrig]
                        have hszB : sizeOf b < sz := by simp at hszA; omega
                        have hLMB : ∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                            varOnlyLoadedIn v b = true := by
                          intro v hv
                          rw [lookup_dropBoundLoadMap_se] at hv
                          cases hct : p.bindingNames.contains v with
                          | true => rw [hct] at hv; simp at hv
                          | false =>
                            simp only [hct, Bool.not_false, ↓reduceIte] at hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, hct, Bool.false_or, Bool.and_eq_true] at ha
                            exact ha.1
                        exact ⟨p, b, c0, bOrig, bAbs, Nat.le_refl _, hszB, rfl, hASafe.1, hAHints.1,
                          by rw [htb, hArmRes.1], hLMB, rfl, hRelB, hTyB, hZbsB, hNmsB⟩
                      | none =>
                        simp only at hs
                        have hmOrig : worldOrig.matchPattern [] hOrig1 (qualifyPatF F p) vSOrig = Except.ok none :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).2 hmOpt
                        rw [hmOrig]; simp only
                        cases rest with
                        | nil =>
                          simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
                        | cons a1 as1 =>
                          have hszRest : sizeOf (a1 :: as1) < sz := by simp at hszA ⊢; omega
                          have hcBLe : c0 ≤ (rewriteByteListExpr d
                              (dropBoundStepped p.bindingNames stepped)
                              (dropBoundLoadMap p.bindingNames loadMap) c0 b).2 :=
                            (rewriteByteListExpr_plain d _ _ c0 b
                              (exprSafeForByteListElim_plain_se hASafe.1)).2
                          have hLMR : ∀ v, (loadMap.lookup v).isSome →
                              varOnlyLoadedInArms v (a1 :: as1) = true := by
                            intro v hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, Bool.and_eq_true] at ha
                            simpa only [varOnlyLoadedInArms, Bool.and_eq_true] using ha.2
                          obtain ⟨p', b', cArm, bOrig, bAbs, hcArmLe, hszB', hBodyEq, hBSafe',
                            hBHints', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
                            ihA hszRest hPAll.2 hASafe.2 hAHints.2 (hArmRes.2 (by simp)) hLMR hs
                          exact ⟨p', b', cArm, bOrig, bAbs, Nat.le_trans hcBLe hcArmLe, hszB',
                            hBodyEq, hBSafe', hBHints', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩
            have hszArms : sizeOf arms < sz := by simp at hsz; omega
            obtain ⟨p, b, cArm, bindsOrig, bindsAbs, hcArmLe, hszB, rfl, hBSafe, hBHints, hBTy, hLMB,
              hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
              hSelSim hszArms hArmsCond hArmsSafe hArmsHints hTy hLMarms hSel
            have hEnvArm := ((hEnv.mono extOpt1 extOrig1).weaken_c (Nat.le_trans hc1Le hcArmLe)).extend_pat
              hRelB hTyB hZbsB hNmsB
            obtain ⟨vOrig, hOrig2, evBranchO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
              ihSz (sizeOf b) hszB b (Nat.le_refl _)
                (dropBoundStepped p.bindingNames stepped)
                (dropBoundLoadMap p.bindingNames loadMap)
                cArm (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBSafe hBHints hBTy hLMB hEnvArm hsh1 evBranch
            exact ⟨vOrig, hOrig2, .matchValue evScrutO hSelO evBranchO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes, hsh2⟩
      | global _ _ | control _ _ | constructAs _ _ _ _ | record _ _
      | member _ _ | update _ _ | «repeat» _ _ | slice _ _ _ =>
        simp [exprSafeForByteListElim] at hSafe

/-- **Certified whole-program depth-preserving backward soundness of Stage A
(`rewriteByteListProgram_backward_N`, exact `dOrig = dOpt`, `+0` depth slack):**
any `EvalFnN worldOpt depth` derivation of any function `f ∈ prog.functions` on
`StreamValRel`-related, `ValHasAbsTy2`-typed arguments with `ShadowHeap` simulates back to an
`EvalFnN worldOrig depth` derivation of `f` in `worldOrig` at the **same depth `depth`**,
preserving `StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`. -/
theorem rewriteByteListProgram_backward_N {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
    {f : Fn} (hf : f ∈ prog.functions)
    {depth : Nat} {argsOpt argsOrig : List (SourceValue F)} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt)
      (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalFnN worldOpt depth (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN worldOrig depth (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' (absTyOfLower prog.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  by_cases hBound : f.name ∈ boundNames
  · exact hBridge.bound_call f hf hBound hRelArgs hTyArgs hsh ev
  · have hElig := hBridge.elig
    simp only [canElimByteList, Bool.and_eq_true] at hElig
    have hfAll := List.all_eq_true.mp hElig.2 f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfAll
    have hParamNd : (f.params.map Prod.fst).Nodup := namesNodup_iff_nodup_se.mp hfAll.1.1.1.1.2
    have hBodySafe : exprSafeForByteListElim d f.body = true := hfAll.1.2
    have hBodyTy : inferAbsTy? prog d
        (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
        some (absTyOfLower prog.enums f.result) := hfAll.2
    have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d f).body) = true := by
      rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
      exact (rewriteByteListExpr_plain d [] [] 0 f.body
        (exprSafeForByteListElim_plain_se hBodySafe)).1
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt f hf hBound) hPlainBody ev
    have hEnvInit := streamEnvRel2_init_params hParamNd hRelArgs hTyArgs
    obtain ⟨rOrig, hOrig', evBodyO, extOpt, extOrig, hRelRes, hTyRes, hsh'⟩ :=
      evalExprN_rewriteByteList_backward_N hBridge depth f.body [] [] 0
        (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty))
        (absTyOfLower prog.enums f.result)
        ((f.params.map Prod.fst).zip argsOpt)
        ((f.params.map Prod.fst).zip argsOrig)
        hOpt hOrig rOpt hOpt' hBodySafe (hBridge.hintsFieldOnly f hf hBound) hBodyTy
        (fun _ hv => by simp [List.lookup] at hv) hEnvInit hsh evBody
    exact ⟨rOrig, hOrig', .intro (hBridge.progOrig f hf hBound hRelArgs hTyArgs) evBodyO,
      extOpt, extOrig, hRelRes, hTyRes, hsh'⟩

end DepthPreservingBackward


end IxCC.AiurBackend.StreamElimBridge
