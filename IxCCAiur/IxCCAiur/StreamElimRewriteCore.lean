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


private theorem qualifyName_ne_of_safe_se_core {d : DataByteListDesc} {nm : String}
    (hne1 : nm ≠ d.enumName) (hne2 : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum :=
  qualifyName_ne_of_safe_se hne1 hne2 hNoDol

private theorem qualifyName_eq_qualified_of_noColon_se_core {nm : String}
    (h : hasDoubleColon nm.toList = false) : qualifyName nm = qualified nm :=
  qualifyName_eq_qualified_of_noColon_se h

private theorem find?_eq_some_of_mem_nodup_se_core {α : Type} {key : α → String}
    {xs : List α} (hnd : (xs.map key).Nodup) {x : α} (hmem : x ∈ xs) :
    xs.find? (fun a => key a == key x) = some x :=
  find?_eq_some_of_mem_nodup_se hnd hmem

private structure StreamBridgeElig_se (prog : Aiur.Generic.Program Nat)
    (d : DataByteListDesc) : Prop where
  hNoColD : hasDoubleColon d.enumName.toList = false
  hNeCtor : d.nilCtor ≠ d.consCtor
  hEnAnyD : prog.enums.any (·.name == d.enumName) = true
  hEnSomeD : (prog.enums.find? (·.name == d.enumName)).isSome = true
  hNilF : findEnumCtorFields prog.enums d.enumName d.nilCtor = some []
  hConsF : findEnumCtorFields prog.enums d.enumName d.consCtor =
    some [.field, .ptr (.named d.enumName [])]
  hEnumsAll' : ∀ ed ∈ prog.enums,
    hasDoubleColon ed.name.toList = false ∧ ed.name.toList.contains '$' = false ∧
    (ed.constructors.map (·.name)).Nodup
  hFnsAll' : ∀ f ∈ prog.functions,
    hasDoubleColon f.name.toList = false ∧
    f.typeParams.isEmpty = true ∧
    (f.params.map Prod.fst).Nodup ∧
    exprSafeForByteListElim d f.body = true ∧
    inferAbsTy? prog d (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
      some (absTyOfLower prog.enums f.result)

private theorem streamBridgeElig_of_elig_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} (hElig : canElimByteList d prog = true) :
    StreamBridgeElig_se prog d := by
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
  exact ⟨hNoColD, hNeCtor, hEnAnyD, hEnSomeD, hNilF, hConsF, hEnumsAll', hFnsAll'⟩

private abbrev RewriteExprIH_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F} (depth sz : Nat) : Prop :=
  ∀ m < sz, ∀ (e : Expr), sizeOf e ≤ m →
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
      ShadowHeap d hOpt' hOrig'

private abbrev RewriteArgsIH_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F} (depth sz : Nat) : Prop :=
  ∀ {xs : List Expr} {ts : List ByteListAbsTy}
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
      ShadowHeap d hOpt' hOrig'

private abbrev RewriteDepthIH_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F} (depth : Nat) : Prop :=
  ∀ m < depth, ∀ (e : Expr)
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
    EvalExprN worldOpt m [] localsOpt
      (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
    ∃ vOrig hOrig',
      EvalExprN worldOrig m [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig'

end DepthPreservingBackward

end IxCC.AiurBackend.StreamElimBridge
