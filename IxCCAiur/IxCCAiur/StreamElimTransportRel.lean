import IxCCAiur.StreamElimCore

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


/-! ## Section 3: Exact-Depth `HeapValRel` + `ShadowHeap` World Transport & Return-Safety Gate -/

section WorldTransportAndRetSafety

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 3.1 Exact-Depth `HeapValRel` + `ShadowHeap` Transport (`evalFnN_rel_shadow`) -/

mutual

/-- Structural predicate stating that every `.call` inside `e` (instantiated under `types`)
targets a symbol satisfying `pred` (structurally recursive so it unfolds definitionally). -/
def ExprPredClosed (pred : String → Prop) (types : Types) : Aiur.Generic.Expr F → Prop
  | .literal _ | .var _ | .global _ _ => True
  | .tuple xs | .array xs | .builtin _ xs | .update _ xs
  | .record _ xs | .construct _ _ _ xs | .constructAs _ _ _ xs =>
      ExprPredClosedList pred types xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x =>
      ExprPredClosed pred types x
  | .binary _ l r => ExprPredClosed pred types l ∧ ExprPredClosed pred types r
  | .letValue _ x b => ExprPredClosed pred types x ∧ ExprPredClosed pred types b
  | .call name targs xs =>
      pred (instanceName types name targs) ∧ ExprPredClosedList pred types xs
  | .matchValue scrut arms =>
      ExprPredClosed pred types scrut ∧ ExprPredClosedArms pred types arms

def ExprPredClosedList (pred : String → Prop) (types : Types) : List (Aiur.Generic.Expr F) → Prop
  | [] => True
  | x :: xs => ExprPredClosed pred types x ∧ ExprPredClosedList pred types xs

def ExprPredClosedArms (pred : String → Prop) (types : Types) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → Prop
  | [] => True
  | (_, b) :: rest => ExprPredClosed pred types b ∧ ExprPredClosedArms pred types rest

end

omit [Field F] [DecidableEq F] in
theorem ExprPredClosedArms.of_mem {pred : String → Prop} {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {p : Aiur.Generic.Pattern F} {b : Aiur.Generic.Expr F},
      ExprPredClosedArms pred types arms → (p, b) ∈ arms → ExprPredClosed pred types b
  | [], _, _, _, h => nomatch h
  | (_, _) :: _, _, _, hcl, hmem => by
    rcases List.mem_cons.mp hmem with h0 | h1
    · cases h0; exact hcl.1
    · exact ExprPredClosedArms.of_mem hcl.2 h1

omit [Field F] [DecidableEq F] in
private theorem mapM_constsToExpr_closed {pred : String → Prop} {types : Types} :
    ∀ {l : List (Aiur.Generic.Pattern F)} {es : List (Aiur.Generic.Expr F)},
      (∀ p ∈ l, ∀ e', Consts.toExpr p = .ok e' → ExprPredClosed pred types e') →
      l.mapM Consts.toExpr = .ok es → ExprPredClosedList pred types es := by
  intro l es ih hmap
  induction l generalizing es with
  | nil => simp [List.mapM_nil, pure, Except.pure] at hmap; subst hmap; trivial
  | cons a rest ihr =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hmap
    cases ha : Consts.toExpr a with
    | error _ => rw [ha] at hmap; cases hmap
    | ok e0 =>
      rw [ha] at hmap
      cases hr : rest.mapM Consts.toExpr with
      | error _ => rw [hr] at hmap; cases hmap
      | ok er =>
        rw [hr] at hmap; simp only [Except.ok.injEq] at hmap; subst hmap
        exact ⟨ih a List.mem_cons_self e0 ha,
          ihr (fun q hq => ih q (List.mem_cons_of_mem _ hq)) hr⟩

omit [Field F] [DecidableEq F] in
theorem exprPredClosed_of_constsToExpr {pred : String → Prop} {types : Types} :
    ∀ {p : Aiur.Generic.Pattern F} {e : Aiur.Generic.Expr F},
      Consts.toExpr p = .ok e → ExprPredClosed pred types e
  | .literal _, _, h => by simp [Consts.toExpr, pure, Except.pure] at h; subst h; trivial
  | .global _ _, _, h => by simp [Consts.toExpr, pure, Except.pure] at h; subst h; trivial
  | .orElse _ _ _, _, h | .wildcard, _, h | .bind _, _, h => by simp [Consts.toExpr] at h
  | .load p, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hp : Consts.toExpr p with
    | error _ => rw [hp] at h; cases h
    | ok e' =>
      rw [hp] at h; simp only [Except.ok.injEq] at h; subst h
      simp only [ExprPredClosed]
      exact exprPredClosed_of_constsToExpr hp
  | .repeat p _, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hp : Consts.toExpr p with
    | error _ => rw [hp] at h; cases h
    | ok e' =>
      rw [hp] at h; simp only [Except.ok.injEq] at h; subst h
      simp only [ExprPredClosed]
      exact exprPredClosed_of_constsToExpr hp
  | .tuple ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .array ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .record _ ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .construct (.named _ _) _ ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
  | .construct .field _ _, _, h | .construct (.param _) _ _, _, h
  | .construct (.ptr _) _ _, _, h | .construct (.tuple _) _ _, _, h
  | .construct (.array _ _) _ _, _, h => by simp [Consts.toExpr] at h
  | .constructAs _ _ _ ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind, pure, Except.pure] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact mapM_constsToExpr_closed (fun q hq _ hq' =>
        have _ := List.sizeOf_lt_of_mem hq
        exprPredClosed_of_constsToExpr hq') hm
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem map_constantExpr_closed {pred : String → Prop} {types : Types} :
    ∀ {cs : List (Constant F)},
      (∀ c ∈ cs, ExprPredClosed pred types (constantExpr c)) →
      ExprPredClosedList pred types (cs.map constantExpr)
  | [], _ => trivial
  | a :: _, ih =>
    ⟨ih a List.mem_cons_self, map_constantExpr_closed (fun c hc => ih c (List.mem_cons_of_mem _ hc))⟩

omit [Field F] [DecidableEq F] in
theorem exprPredClosed_constantExpr {pred : String → Prop} {types : Types} :
    ∀ c : Constant F, ExprPredClosed pred types (constantExpr c)
  | .field _ => by rw [constantExpr]; trivial
  | .ptr _ a => Empty.elim a
  | .tuple cs => by
    rw [constantExpr]
    exact map_constantExpr_closed fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      exprPredClosed_constantExpr c
  | .construct _ _ cs => by
    rw [constantExpr]
    exact map_constantExpr_closed fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      exprPredClosed_constantExpr c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hc
  all_goals omega

/-- Agreement between two worlds `w1` and `w2` on a callee-closed predicate `pred : String → Prop`:
for every symbol `nm` satisfying `pred nm`, `w1.prepare` and `w2.prepare` agree up to `HeapValRel`,
and every callee mentioned in the prepared body also satisfies `pred`. -/
structure WorldRelAgreeOn (w1 w2 : World F) (pred : String → Prop) : Prop where
  typed_mono : ∀ t c, w1.typed t c = true → w2.typed t c = true
  constant_mono : ∀ nm t pat, w1.constant nm t = .ok pat → w2.constant nm t = .ok pat
  constDepth_le : w1.constDepth ≤ w2.constDepth
  prepare_rel : ∀ nm h1 h2 args1 args2 types locals1 body,
    pred nm →
    List.Forall₂ (HeapValRel h1 h2) args1 args2 →
    w1.prepare nm args1 = .ok (types, locals1, body) →
    ExprPredClosed pred types body ∧
    ∃ locals2, EnvRel h1 h2 locals1 locals2 ∧ w2.prepare nm args2 = .ok (types, locals2, body)

omit [Field F] [DecidableEq F] in
private theorem loadValue_rel_se {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    (hvr : HeapValRel h1 h2 v1 v2) (hl : loadValue h1 v1 = .ok r1) :
    ∃ r2, loadValue h2 v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
  | field _ | tuple _ | construct _ => simp [loadValue] at hl
  | ptr h1At h2At ht1 ht2 hv =>
    simp [loadValue, h1At, ht1] at hl
    subst hl
    exact ⟨_, by simp [loadValue, h2At, ht2], hv⟩

omit [Field F] [DecidableEq F] in
private theorem reorderBindings_rel_se {h1 h2 : Heap F}
    {b1 b2 : Environment F Nat} (hb : EnvRel h1 h2 b1 b2) :
    ∀ {names : List String} {positions : List Nat} {out1 : Environment F Nat},
      reorderBindings names positions b1 = some out1 →
      ∃ out2, reorderBindings names positions b2 = some out2 ∧ EnvRel h1 h2 out1 out2
  | [], [], _, h => by
    simp only [reorderBindings, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | [], _ :: _, _, h => by simp [reorderBindings] at h
  | _ :: _, [], _, h => by simp [reorderBindings] at h
  | nm :: nms, idx :: idxs, out1, h => by
    simp only [reorderBindings, bind, Option.bind, pure] at h ⊢
    cases hget1 : b1[idx]? with
    | none => rw [hget1] at h; cases h
    | some p1 =>
      rw [hget1] at h; dsimp only at h
      have hlenEq : b1.length = b2.length := hb.length_eq
      have hlt : idx < b1.length := (List.getElem?_eq_some_iff.mp hget1).1
      have hlt2 : idx < b2.length := hlenEq ▸ hlt
      have hget2 : b2[idx]? = some b2[idx] := List.getElem?_eq_getElem hlt2
      have hpair := (List.forall₂_iff_get.mp hb).2 idx hlt hlt2
      simp only [List.get_eq_getElem] at hpair
      have hp1Eq : b1[idx] = p1 := (List.getElem?_eq_some_iff.mp hget1).2
      rw [hp1Eq] at hpair
      rw [hget2]; dsimp only
      cases hrec : reorderBindings nms idxs b1 with
      | none => rw [hrec] at h; cases h
      | some rest1 =>
        rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨rest2, hrec2, hrelRest⟩ := reorderBindings_rel_se hb hrec
        rw [hrec2]
        exact ⟨(nm, b2[idx].2) :: rest2, rfl, .cons ⟨rfl, hpair.2⟩ hrelRest⟩

omit [Field F] [DecidableEq F] in
private theorem recordHead_order_rel_se {α : Type} {R : α → α → Prop}
    (head : RecordHead) {xs ys : List α} {d1 d2 : α}
    (hxy : List.Forall₂ R xs ys) (hd : R d1 d2) :
    List.Forall₂ R (head.order xs d1) (head.order ys d2) := by
  unfold RecordHead.order
  rw [hxy.length_eq]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi1 hi2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  cases hslot : (head.positions ys.length)[i]'(by simpa using hi1) with
  | none => exact hd
  | some idx =>
    by_cases hlt : idx < xs.length
    · have hltY : idx < ys.length := hxy.length_eq ▸ hlt
      have h1 : xs[idx]? = some xs[idx] := List.getElem?_eq_getElem hlt
      have h2 : ys[idx]? = some ys[idx] := List.getElem?_eq_getElem hltY
      simpa [h1, h2] using (List.forall₂_iff_get.mp hxy).2 idx hlt hltY
    · have hltY : ¬ idx < ys.length := by rw [← hxy.length_eq]; exact hlt
      have h1 : xs[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      have h2 : ys[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hltY)
      simpa [h1, h2] using hd

omit [Field F] [DecidableEq F] in
private theorem matchListWith_rel_se {α : Type} {h1 h2 : Heap F}
    {f1 f2 : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a v1 v2 o1, HeapValRel h1 h2 v1 v2 → f1 a v1 = .ok o1 →
      match o1 with
      | none => f2 a v2 = .ok none
      | some b1 => ∃ b2, f2 a v2 = .ok (some b2) ∧ EnvRel h1 h2 b1 b2) :
    ∀ {ps : List α} {vs1 vs2 : List (SourceValue F)} {o1 : Option (Environment F Nat)},
      List.Forall₂ (HeapValRel h1 h2) vs1 vs2 →
      matchListWith f1 ps vs1 = .ok o1 →
      match o1 with
      | none => matchListWith f2 ps vs2 = .ok none
      | some b1 => ∃ b2, matchListWith f2 ps vs2 = .ok (some b2) ∧ EnvRel h1 h2 b1 b2
  | [], [], [], o1, .nil, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨[], rfl, .nil⟩
  | [], _ :: _, _ :: _, o1, .cons _ _, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | _ :: _, [], [], o1, .nil, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | p :: ps, v1 :: vs1, v2 :: vs2, o1, .cons hhd htl, h => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hm1 : f1 p v1 with
    | error _ => rw [hm1] at h; cases h
    | ok om1 =>
      rw [hm1] at h
      have h1' := hf p v1 v2 om1 hhd hm1
      cases om1 with
      | none =>
        simp only [Except.ok.injEq] at h; subst h
        simp [h1']
      | some b1 =>
        obtain ⟨b2, hm2, hb12⟩ := h1'
        simp only [hm2]
        dsimp only at h
        cases hr1 : matchListWith f1 ps vs1 with
        | error _ => rw [hr1] at h; cases h
        | ok or1 =>
          rw [hr1] at h
          have hr' := matchListWith_rel_se hf htl hr1
          cases or1 with
          | none =>
            simp only [Except.ok.injEq] at h; subst h
            simp [hr']
          | some r1 =>
            obtain ⟨r2, hr2, hr12⟩ := hr'
            simp only [Except.ok.injEq] at h; subst h
            exact ⟨b2 ++ r2, by simp [hr2], EnvRel.append hb12 hr12⟩

omit [Field F] in
private theorem matchPatternWith_rel_se {h1 h2 : Heap F}
    {c1 c2 : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    (hc : ∀ nm t p, c1 nm t = .ok p → c2 nm t = .ok p) :
    ∀ {d1 d2 : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v1 v2 : SourceValue F} {o1 : Option (Environment F Nat)},
      d1 ≤ d2 →
      HeapValRel h1 h2 v1 v2 →
      matchPatternWith c1 d1 types h1 pat v1 = .ok o1 →
      match o1 with
      | none => matchPatternWith c2 d2 types h2 pat v2 = .ok none
      | some b1 => ∃ b2, matchPatternWith c2 d2 types h2 pat v2 = .ok (some b2) ∧ EnvRel h1 h2 b1 b2
  | d1, d2, types, .literal x, v1, v2, o1, _, hvr, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h
    cases hvr with
    | field y =>
      by_cases hxy : x = y
      · subst hxy
        simp only [Aiur.Pattern.bindings, ↓reduceIte] at h; subst h
        exact ⟨[], by simp [matchPatternWith, Aiur.Pattern.bindings], .nil⟩
      · simp only [Aiur.Pattern.bindings, hxy, ↓reduceIte] at h; subst h
        simp [matchPatternWith, Aiur.Pattern.bindings, hxy]
    | tuple _ | construct _ | ptr _ _ _ _ _ =>
      simp only [Aiur.Pattern.bindings] at h; subst h
      simp [matchPatternWith, Aiur.Pattern.bindings]
  | d1, d2, types, .wildcard, v1, v2, o1, _, _, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[], by simp [matchPatternWith, pure, Except.pure], .nil⟩
  | d1, d2, types, .bind nm, v1, v2, o1, _, hvr, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨[(nm, v2)], by simp [matchPatternWith, pure, Except.pure], .cons ⟨rfl, hvr⟩ .nil⟩
  | d1, d2, types, .global nm ann, v1, v2, o1, hd, hvr, h => by
    cases ann with
    | none => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at h
    | some ty =>
      cases d1 with
      | zero => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at h
      | succ d1' =>
        cases d2 with
        | zero => omega
        | succ d2' =>
          simp only [matchPatternWith, bind, Except.bind] at h ⊢
          cases hlu : c1 nm (ty.subst types) with
          | error _ => rw [hlu] at h; cases h
          | ok body =>
            rw [hlu] at h; dsimp only at h
            rw [hc nm (ty.subst types) body hlu]; dsimp only
            exact matchPatternWith_rel_se hc (Nat.le_of_succ_le_succ hd) hvr h
  | d1, d2, types, .orElse left right layout, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind, pure, Except.pure, Except.map] at h ⊢
    cases hl1 : matchPatternWith c1 d1 types h1 left v1 with
    | error _ => rw [hl1] at h; cases h
    | ok ol1 =>
      rw [hl1] at h; dsimp only at h
      have hl' := matchPatternWith_rel_se hc hd hvr hl1
      cases ol1 with
      | some bl1 =>
        obtain ⟨bl2, hl2, hbl⟩ := hl'
        rw [hl2]; dsimp only at h ⊢
        cases hre1 : reorderBindings layout.names (List.range layout.names.length) bl1 with
        | none => rw [hre1] at h; cases h
        | some ord1 =>
          rw [hre1] at h; simp only [Except.ok.injEq] at h; subst h
          obtain ⟨ord2, hre2, hord⟩ := reorderBindings_rel_se hbl hre1
          exact ⟨ord2, by simp [hre2], hord⟩
      | none =>
        rw [hl']; dsimp only at h ⊢
        cases hr1 : matchPatternWith c1 d1 types h1 right v1 with
        | error _ => rw [hr1] at h; cases h
        | ok or1 =>
          rw [hr1] at h; dsimp only at h
          have hr' := matchPatternWith_rel_se hc hd hvr hr1
          cases or1 with
          | none =>
            rw [hr']; simp only [Except.ok.injEq] at h; subst h; rfl
          | some br1 =>
            obtain ⟨br2, hr2, hbr⟩ := hr'
            rw [hr2]; dsimp only at h ⊢
            cases hre1 : reorderBindings layout.names layout.rightOrder br1 with
            | none => rw [hre1] at h; cases h
            | some ord1 =>
              rw [hre1] at h; simp only [Except.ok.injEq] at h; subst h
              obtain ⟨ord2, hre2, hord⟩ := reorderBindings_rel_se hbr hre1
              exact ⟨ord2, by simp [hre2], hord⟩
  | d1, d2, types, .load pat, v1, v2, o1, hd, hvr, h => by
    simp only [matchPatternWith, bind, Except.bind] at h ⊢
    cases hl1 : loadValue h1 v1 with
    | error _ => rw [hl1] at h; cases h
    | ok u1 =>
      rw [hl1] at h; dsimp only at h
      obtain ⟨u2, hl2, hur⟩ := loadValue_rel_se hvr hl1
      rw [hl2]; dsimp only
      exact matchPatternWith_rel_se hc hd hur h
  | d1, d2, types, .tuple ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .array ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .repeat pat n, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @tuple xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (xs.length != n) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_se (fun _ u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
    | field _ | construct _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .record head ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases h1 : (nm != constructorName types head.type || ct != structConstructor) = true
      · simp only [h1, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : ((head.order (ps.attach.map some) none).length != xs.length) = true
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at h
          subst h; rw [← hlen]; simp only [h2, ↓reduceIte]
        · rw [← hlen]; simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          refine matchListWith_rel_se ?_ items h
          intro child u1 u2 o' hu ha
          cases child with
          | none => simp only [Except.ok.injEq] at ha; subst ha; exact ⟨[], rfl, .nil⟩
          | some sub => exact matchPatternWith_rel_se hc hd hu ha
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .construct t c ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (nm != constructorName types t || ct != c || ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
  | d1, d2, types, .constructAs params t c ps, v1, v2, o1, hd, hvr, h => by
    cases hvr with
    | @construct nm ct xs ys items =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at h ⊢
      have hlen := items.length_eq
      by_cases hne : (nm != constructorName types t || ct != c || ps.length != xs.length) = true
      · simp only [hne, ↓reduceIte, Except.ok.injEq] at h; subst h; simp [← hlen, hne]
      · rw [← hlen]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact matchListWith_rel_se
          (f1 := fun (a : { x // x ∈ ps }) val => matchPatternWith c1 d1 types h1 a.val val)
          (f2 := fun (a : { x // x ∈ ps }) val => matchPatternWith c2 d2 types h2 a.val val)
          (fun a u1 u2 o' hu ha => matchPatternWith_rel_se hc hd hu ha) items h
    | field _ | tuple _ | ptr _ _ _ _ _ =>
      simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp [matchPatternWith]
termination_by d1 _ _ pat _ _ _ => (d1, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  all_goals try have := List.sizeOf_lt_of_mem a.property
  all_goals try have := List.sizeOf_lt_of_mem sub.property
  all_goals omega

omit [Field F] in
private theorem selectArm_rel_se {w1 w2 : World F} {h1 h2 : Heap F}
    (hc : ∀ nm t p, w1.constant nm t = .ok p → w2.constant nm t = .ok p)
    (hd : w1.constDepth ≤ w2.constDepth)
    {types : Types} {v1 v2 : SourceValue F} (hvr : HeapValRel h1 h2 v1 v2) :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {b1 : Environment F Nat} {body : Aiur.Generic.Expr F},
      SourceSemantics.selectArm w1 types h1 v1 arms = .ok (some (b1, body)) →
      ∃ b2, SourceSemantics.selectArm w2 types h2 v2 arms = .ok (some (b2, body)) ∧
        EnvRel h1 h2 b1 b2 ∧ (∃ p, (p, body) ∈ arms)
  | [], _, _, h => by simp [SourceSemantics.selectArm, pure, Except.pure] at h
  | (pat, body0) :: rest, b1, body, h => by
    simp only [SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hm1 : w1.matchPattern types h1 pat v1 with
    | error _ => rw [hm1] at h; cases h
    | ok om1 =>
      rw [hm1] at h; dsimp only at h
      have hm' := matchPatternWith_rel_se hc hd hvr hm1
      cases om1 with
      | some bs1 =>
        obtain ⟨bs2, hm2, hbs⟩ := hm'
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hm2' : w2.matchPattern types h2 pat v2 = .ok (some bs2) := hm2
        rw [hm2']
        exact ⟨bs2, rfl, hbs, pat, List.mem_cons_self⟩
      | none =>
        have hm2' : w2.matchPattern types h2 pat v2 = .ok none := hm'
        rw [hm2']; dsimp only
        obtain ⟨bs2, hs2, hbs, p, hp⟩ := selectArm_rel_se hc hd hvr h
        exact ⟨bs2, hs2, hbs, p, List.mem_cons_of_mem _ hp⟩

omit [Field F] [DecidableEq F] in
private theorem projectValue_rel_se_rel {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F} {idx : Nat}
    (hvr : HeapValRel h1 h2 v1 v2) (hp : projectValue v1 idx = .ok r1) :
    ∃ r2, projectValue v2 idx = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
  | @tuple xs ys items =>
    simp only [projectValue] at hp ⊢
    cases hg1 : xs[idx]? with
    | none => rw [hg1] at hp; cases hp
    | some x1 =>
      rw [hg1] at hp; simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp
      have hlt : idx < xs.length := (List.getElem?_eq_some_iff.mp hg1).1
      have hlt2 : idx < ys.length := items.length_eq ▸ hlt
      have hg2 : ys[idx]? = some ys[idx] := List.getElem?_eq_getElem hlt2
      have hrel := (List.forall₂_iff_get.mp items).2 idx hlt hlt2
      simp only [List.get_eq_getElem] at hrel
      have hx1 : xs[idx] = x1 := (List.getElem?_eq_some_iff.mp hg1).2
      rw [hx1] at hrel
      exact ⟨ys[idx], by simp [hg2, pure, Except.pure], hrel⟩
  | field _ | construct _ | ptr _ _ _ _ _ =>
    simp [projectValue, throw, throwThe, MonadExceptOf.throw] at hp

omit [Field F] [DecidableEq F] in
private theorem sliceValue_rel_se {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F}
    {start : Nat} {stop : Option Nat}
    (hvr : HeapValRel h1 h2 v1 v2) (hs : sliceValue v1 start stop = .ok r1) :
    ∃ r2, sliceValue v2 start stop = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
  | @tuple xs ys items =>
    simp only [sliceValue, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hs ⊢
    have hlen := items.length_eq
    by_cases hbad : (decide (start > stop.getD xs.length) || decide (stop.getD xs.length > xs.length)) = true
    · simp only [hbad, ↓reduceIte] at hs; cases hs
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hs
      subst hs; rw [← hlen]; simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, .tuple ?_⟩
      have hdrop : ∀ (n : Nat) {l1 l2 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          List.Forall₂ (HeapValRel h1 h2) (l1.drop n) (l2.drop n) := by
        intro n; induction n with
        | zero => intro _ _ h; exact h
        | succ k ih => intro _ _ h; cases h with | nil => exact .nil | cons _ tl => exact ih tl
      have htake : ∀ (n : Nat) {l1 l2 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          List.Forall₂ (HeapValRel h1 h2) (l1.take n) (l2.take n) := by
        intro n; induction n with
        | zero => intro _ _ _; exact .nil
        | succ k ih => intro _ _ h; cases h with | nil => exact .nil | cons hd tl => exact .cons hd (ih tl)
      exact htake _ (hdrop _ items)
  | field _ | construct _ | ptr _ _ _ _ _ =>
    simp [sliceValue, throw, throwThe, MonadExceptOf.throw] at hs

omit [Field F] [DecidableEq F] in
private theorem memberValue_rel_se {h1 h2 : Heap F} {types : Types} {field : FieldRef}
    {v1 v2 r1 : SourceValue F}
    (hvr : HeapValRel h1 h2 v1 v2) (hm : memberValue types field v1 = .ok r1) :
    ∃ r2, memberValue types field v2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvr with
  | @construct nm ct xs ys items =>
    simp only [memberValue, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hm ⊢
    have hlen := items.length_eq
    by_cases hbad : (nm != constructorName types (field.owner.getD (.named "$invalid" [])) ||
        ct != structConstructor || xs.length != field.arity) = true
    · simp only [hbad, ↓reduceIte] at hm; cases hm
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hm
      rw [← hlen]; simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases hg1 : xs[field.index]? with
      | none => rw [hg1] at hm; cases hm
      | some x1 =>
        rw [hg1] at hm; simp only [Except.ok.injEq] at hm; subst hm
        have hlt : field.index < xs.length := (List.getElem?_eq_some_iff.mp hg1).1
        have hlt2 : field.index < ys.length := hlen ▸ hlt
        have hg2 : ys[field.index]? = some ys[field.index] := List.getElem?_eq_getElem hlt2
        have hrel := (List.forall₂_iff_get.mp items).2 field.index hlt hlt2
        simp only [List.get_eq_getElem] at hrel
        have hx1 : xs[field.index] = x1 := (List.getElem?_eq_some_iff.mp hg1).2
        rw [hx1] at hrel
        exact ⟨ys[field.index], by rw [hg2], hrel⟩
  | field _ | tuple _ | ptr _ _ _ _ _ =>
    simp [memberValue, throw, throwThe, MonadExceptOf.throw] at hm

omit [Field F] [DecidableEq F] in
private theorem updateReplace_rel_se {h1 h2 : Heap F} {types : Types} :
    ∀ (path : UpdatePath) {b1 b2 rep1 rep2 r1 : SourceValue F},
      HeapValRel h1 h2 b1 b2 → HeapValRel h1 h2 rep1 rep2 →
      Update.replace types path b1 rep1 = some r1 →
      ∃ r2, Update.replace types path b2 rep2 = some r2 ∧ HeapValRel h1 h2 r1 r2
  | [], _, _, _, _, _, _, hrep, h => by
    simp only [Update.replace, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hrep⟩
  | step :: rest, b1, b2, rep1, rep2, r1, hb, hrep, h => by
    simp only [Update.replace, bind, Option.bind, pure] at h ⊢
    have hunpack : ∀ {v1 v2 : SourceValue F} {xs1 : List (SourceValue F)},
        HeapValRel h1 h2 v1 v2 → Update.unpack types step v1 = some xs1 →
        ∃ xs2, Update.unpack types step v2 = some xs2 ∧ List.Forall₂ (HeapValRel h1 h2) xs1 xs2 := by
      intro v1 v2 xs1 hv hu
      cases hown : step.owner with
      | none =>
        cases hv with
        | field _ | construct _ | ptr _ _ _ _ _ => simp [Update.unpack, hown] at hu
        | tuple hxs =>
          simp only [Update.unpack, hown] at hu ⊢
          rw [← hxs.length_eq]
          split at hu
          · simp only [Option.some.injEq] at hu; subst hu; exact ⟨_, by simp [*], hxs⟩
          · cases hu
      | some ty =>
        cases hv with
        | field _ | tuple _ | ptr _ _ _ _ _ => simp [Update.unpack, hown] at hu
        | construct hxs =>
          simp only [Update.unpack, hown] at hu ⊢
          rw [← hxs.length_eq]
          split at hu
          · simp only [Option.some.injEq] at hu; subst hu; exact ⟨_, by simp [*], hxs⟩
          · cases hu
    cases hup1 : Update.unpack types step b1 with
    | none => rw [hup1] at h; cases h
    | some xs1 =>
      rw [hup1] at h
      obtain ⟨xs2, hup2, hxs⟩ := hunpack hb hup1
      rw [hup2]
      have hmapM : ∀ (off : Nat) {l1 l2 out1 : List (SourceValue F)},
          List.Forall₂ (HeapValRel h1 h2) l1 l2 →
          (l1.zipIdx off).mapM (fun (val, idx) =>
            if idx == step.position then Update.replace types rest val rep1 else some val) = some out1 →
          ∃ out2,
            (l2.zipIdx off).mapM (fun (val, idx) =>
              if idx == step.position then Update.replace types rest val rep2 else some val) = some out2 ∧
            List.Forall₂ (HeapValRel h1 h2) out1 out2 := by
        intro off l1 l2 out1 hl
        induction hl generalizing off out1 with
        | nil =>
          intro hm; simp only [List.zipIdx_nil, List.mapM_nil, pure, Option.some.injEq] at hm
          subst hm; exact ⟨[], rfl, .nil⟩
        | @cons a1 a2 t1 t2 hhd htl ih =>
          intro hm
          simp only [List.zipIdx_cons, List.mapM_cons, bind, Option.bind, pure] at hm ⊢
          by_cases hpos : off == step.position
          · simp only [hpos, ↓reduceIte] at hm ⊢
            cases hr1 : Update.replace types rest a1 rep1 with
            | none => rw [hr1] at hm; cases hm
            | some v1' =>
              rw [hr1] at hm; dsimp only at hm
              obtain ⟨v2', hr2, hrelV⟩ := updateReplace_rel_se rest hhd hrep hr1
              rw [hr2]; dsimp only
              cases htl1 : (t1.zipIdx (off + 1)).mapM (fun (val, idx) =>
                  if idx == step.position then Update.replace types rest val rep1 else some val) with
              | none => rw [htl1] at hm; cases hm
              | some rs1 =>
                rw [htl1] at hm; simp only [Option.some.injEq] at hm; subst hm
                obtain ⟨rs2, htl2, hrelRs⟩ := ih (off + 1) htl1
                exact ⟨v2' :: rs2, by rw [htl2], .cons hrelV hrelRs⟩
          · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            cases htl1 : (t1.zipIdx (off + 1)).mapM (fun (val, idx) =>
                if idx == step.position then Update.replace types rest val rep1 else some val) with
            | none => rw [htl1] at hm; cases hm
            | some rs1 =>
              rw [htl1] at hm; simp only [Option.some.injEq] at hm; subst hm
              obtain ⟨rs2, htl2, hrelRs⟩ := ih (off + 1) htl1
              exact ⟨a2 :: rs2, by rw [htl2], .cons hhd hrelRs⟩
      cases hm1 : List.mapM (fun (x : SourceValue F × Nat) =>
          match x with
          | (val, idx) => if idx == step.position then Update.replace types rest val rep1 else some val)
          (xs1.zipIdx 0) with
      | none => dsimp only at h; rw [hm1] at h; cases h
      | some out1 =>
        dsimp only at h; rw [hm1] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨out2, hm2, hrelOut⟩ := hmapM 0 hxs hm1
        dsimp only; rw [hm2]
        refine ⟨Update.pack types step out2, rfl, ?_⟩
        cases hown : step.owner with
        | none => simpa [Update.pack, hown] using HeapValRel.tuple hrelOut
        | some ty => simpa [Update.pack, hown] using HeapValRel.construct hrelOut

omit [Field F] [DecidableEq F] in
private theorem updateValue_rel_se {h1 h2 : Heap F} {types : Types}
    {paths : List UpdatePath} {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2)
    (hu : Update.value types paths vs1 = .ok r1) :
    ∃ r2, Update.value types paths vs2 = .ok r2 ∧ HeapValRel h1 h2 r1 r2 := by
  cases hvs with
  | nil => simp [Update.value] at hu
  | @cons b1 b2 r1s r2s hb hreps =>
    simp only [Update.value] at hu ⊢
    have happly : ∀ (ps : List UpdatePath) {b1 b2 : SourceValue F}
        {rs1 rs2 : List (SourceValue F)} {res1 : SourceValue F},
        HeapValRel h1 h2 b1 b2 → List.Forall₂ (HeapValRel h1 h2) rs1 rs2 →
        Update.apply types ps b1 rs1 = some res1 →
        ∃ res2, Update.apply types ps b2 rs2 = some res2 ∧ HeapValRel h1 h2 res1 res2 := by
      intro ps; induction ps with
      | nil =>
        intro b1 b2 rs1 rs2 res1 hbr hrs hap
        cases hrs with
        | nil => simp only [Update.apply, Option.some.injEq] at hap; subst hap; exact ⟨b2, rfl, hbr⟩
        | cons _ _ => simp [Update.apply] at hap
      | cons p ps ih =>
        intro b1 b2 rs1 rs2 res1 hbr hrs hap
        cases hrs with
        | nil => simp [Update.apply] at hap
        | @cons u1 u2 t1 t2 hr1 hrt =>
          simp only [Update.apply, bind, Option.bind] at hap ⊢
          cases hrep1 : Update.replace types p b1 u1 with
          | none => rw [hrep1] at hap; cases hap
          | some b1' =>
            rw [hrep1] at hap; dsimp only at hap
            obtain ⟨b2', hrep2, hbr'⟩ := updateReplace_rel_se p hbr hr1 hrep1
            rw [hrep2]; dsimp only
            exact ih hbr' hrt hap
    cases hap1 : Update.apply types paths b1 r1s with
    | none => rw [hap1] at hu; cases hu
    | some res1 =>
      rw [hap1] at hu; simp only [Except.ok.injEq] at hu; subst hu
      obtain ⟨res2, hap2, hres⟩ := happly paths hb hreps hap1
      exact ⟨res2, by simp [hap2], hres⟩

private theorem builtin_rel_se {h1 h2 : Heap F} {op : Aiur.Generic.Builtin}
    {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2)
    (hop : Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
      (fun t => (Aiur.Generic.Builtin.ascribe t).apply vs1 = .ok r1)
      (fun l => (Aiur.Generic.Builtin.debug l).apply vs1 = .ok r1)
      (fun a => (Aiur.Generic.Builtin.assertEq a).apply vs1 = .ok r1)
      (Aiur.Generic.Builtin.ptrEqEval h1 vs1 r1)
      op) :
    ∃ r2,
      Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
        (fun t => (Aiur.Generic.Builtin.ascribe t).apply vs2 = .ok r2)
        (fun l => (Aiur.Generic.Builtin.debug l).apply vs2 = .ok r2)
        (fun a => (Aiur.Generic.Builtin.assertEq a).apply vs2 = .ok r2)
        (Aiur.Generic.Builtin.ptrEqEval h2 vs2 r2)
        op ∧
      HeapValRel h1 h2 r1 r2 := by
  cases op with
  | ascribe t =>
    cases hvs with
    | nil => simp [Builtin.apply] at hop
    | cons h1' htl =>
      cases htl with
      | nil =>
        simp only [Builtin.apply, Except.ok.injEq] at hop; subst hop
        exact ⟨_, rfl, h1'⟩
      | cons _ _ => simp [Builtin.apply] at hop
  | debug l =>
    simp only [Builtin.apply, Except.ok.injEq] at hop; subst hop
    exact ⟨.tuple [], rfl, .tuple .nil⟩
  | assertEq a =>
    cases hvs with
    | nil => simp [Builtin.apply] at hop
    | cons h1' htl =>
      cases htl with
      | nil => simp [Builtin.apply] at hop
      | cons h2' htl2 =>
        cases htl2 with
        | cons _ _ => simp [Builtin.apply] at hop
        | nil =>
          simp only [Builtin.apply] at hop ⊢
          obtain ⟨hpf, heq, rfl⟩ := evalAssertEq_ok.mp hop
          have e1 := h1'.eq_of_pointerFree hpf
          have e2 := h2'.eq_of_pointerFree (heq ▸ hpf)
          rw [← e1, ← e2]
          exact ⟨.tuple [], evalAssertEq_ok.mpr ⟨hpf, heq, rfl⟩, .tuple .nil⟩
  | ptrEq =>
    dsimp only [Builtin.ptrEqEval] at hop ⊢
    cases hvs with
    | nil => simp at hop
    | cons h1' htl =>
      cases htl with
      | nil => simp at hop
      | cons h2' htl2 =>
        cases htl2 with
        | cons _ _ => simp at hop
        | nil =>
          cases h1' with
          | field _ | tuple _ | construct _ => simp at hop
          | ptr h1a h2a hta1 hta2 hva =>
            cases h2' with
            | field _ | tuple _ | construct _ => simp at hop
            | ptr h1b h2b htb1 htb2 hvb =>
              obtain ⟨rfl, _, _, eq, rfl, hveq⟩ := hop
              refine ⟨.field (if eq then 1 else 0), ?_, .field _⟩
              refine ⟨rfl, (List.getElem?_eq_some_iff.mp h2a).1,
                (List.getElem?_eq_some_iff.mp h2b).1, eq, rfl, fun heq => ?_⟩
              exact HeapValRel.heapValueEq (hveq heq)
                (.ptr h1a h2a hta1 hta2 hva) (.ptr h1b h2b htb1 htb2 hvb)

mutual

private theorem evalExprN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 r1},
      ExprPredClosed pred types e →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      EvalExprN w1 depth types loc1 e h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalExprN w2 depth types loc2 e h2 r2 h2'
  | _, _, _, _, _, _, _, _, _, _, hsh, .literal =>
    ⟨.field _, _, Heap.Extends.refl _, Heap.Extends.refl _, .field _, hsh, .literal⟩
  | _, _, _, _, _, _, _, _, _, hEnv, hsh, .var hf => by
    obtain ⟨v2, hf2, hvr⟩ := hEnv.find? hf
    exact ⟨v2, _, Heap.Extends.refl _, Heap.Extends.refl _, hvr, hsh, .var hf2⟩
  | _, _, _, _, _, _, _, _, _, _, hsh, .global hlu hi hv => by
    obtain ⟨r2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn
        (exprPredClosed_of_constsToExpr hi) .nil hsh hv
    exact ⟨r2, h2', ext1, ext2, hvr, hsh', .global (hAgree.constant_mono _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .tuple xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨.tuple vs2, h2', ext1, ext2, .tuple hvs, hsh', .tuple ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .array xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨.tuple vs2, h2', ext1, ext2, .tuple hvs, hsh', .array ev2⟩
  | _, _, _, .repeat _ len, _, h1', _, _, hcl, hEnv, hsh, .repeat (value := v1) x => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    have hrep : List.Forall₂ (HeapValRel h1' h2') (List.replicate len v1) (List.replicate len v2) := by
      induction len with
      | zero => exact .nil
      | succ k ih => exact .cons hvr ih
    exact ⟨.tuple (List.replicate len v2), h2', ext1, ext2, .tuple hrep, hsh', .repeat ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .index x hp => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_se_rel hvr hp
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .index ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .slice x hs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hs2, hrr⟩ := sliceValue_rel_se hvr hs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .slice ev2 hs2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .builtin xs ha => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    obtain ⟨r2, ha2, hrr⟩ := builtin_rel_se hvs ha
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .builtin ev2 ha2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .update xs hu => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    obtain ⟨r2, hu2, hrr⟩ := updateValue_rel_se hvs hu
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .update ev2 hu2⟩
  | _, _, _, .record head _, _, _, _, _, hcl, hEnv, hsh, .record xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨_, h2', ext1, ext2, .construct (recordHead_order_rel_se head hvs (.tuple .nil)), hsh',
      .record ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .member x hm => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hm2, hrr⟩ := memberValue_rel_se hvr hm
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .member ev2 hm2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .construct xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨_, h2', ext1, ext2, .construct hvs, hsh', .construct ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .constructAs xs => by
    obtain ⟨vs2, h2', ext1, ext2, hvs, hsh', ev2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨_, h2', ext1, ext2, .construct hvs, hsh', .constructAs ev2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .project x hp => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh x
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_se_rel hvr hp
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .project ev2 hp2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .letValue hv hm hb => by
    obtain ⟨inp2, hm2, ext1a, ext2a, hvr, hshM, evV2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    obtain ⟨bs2, hm2', hbsRel⟩ :=
      matchPatternWith_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .letValue evV2 hm2' evB2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .store (input := inp1) (middle := hm1) hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨inp2, hm2, ext1, ext2, hvr, hshM, evV2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    have hsh' : ShadowHeap dDesc (hm1 ++ [inp1]) (hm2 ++ [inp2]) :=
      hshM.snoc_both (ShadowValRel.ofHeapValRel hvr)
    have hteq : inp1.type = inp2.type := hvr.type_eq
    have hvr' : HeapValRel (hm1 ++ [inp1]) (hm2 ++ [inp2])
        (.ptr inp1.type hm1.length) (.ptr inp2.type hm2.length) := by
      rw [← hteq]
      exact .ptr (by simp) (by simp) rfl hteq.symm
        (hvr.mono (Heap.Extends.snoc _ _) (Heap.Extends.snoc _ _))
    exact ⟨.ptr inp2.type hm2.length, hm2 ++ [inp2],
      ext1.trans (Heap.Extends.snoc _ _), ext2.trans (Heap.Extends.snoc _ _),
      hvr', hsh', .store evV2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .load hp hload => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨p2, h2', ext1, ext2, hvr, hsh', evP2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hp
    obtain ⟨r2, hload2, hrr⟩ := loadValue_rel_se hvr hload
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .load evP2 hload2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .hint (witness := w) hk ht => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨_, h2', ext1, ext2, _, hsh', evK2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hk
    exact ⟨w.toValue, h2', ext1, ext2, HeapValRel.ofConstant w, hsh',
      .hint evK2 (hAgree.typed_mono _ _ ht)⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .neg hx hop => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, h2', ext1, ext2, hvr, hsh', evX2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hx
    cases hvr with
    | field _ => exact ⟨_, h2', ext1, ext2, by
        simp only [evalNeg, Except.ok.injEq] at hop; subst hop; exact .field _, hsh', .neg evX2 hop⟩
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalNeg] at hop
  | _, _, _, .binary op _ _, _, _, _, r1, hcl, hEnv, hsh, .binary hl hr hop => by
    obtain ⟨x2, hm2, ext1a, ext2a, hrx, hshM, evL2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hl
    obtain ⟨y2, h2', ext1b, ext2b, hry, hsh', evR2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM hr
    cases hrx with
    | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
    | field _ =>
      cases hry with
      | tuple _ | construct _ | ptr _ _ _ _ _ => simp [evalBinOp] at hop
      | field _ =>
        have hres : ∃ f : F, r1 = Value.field f := by
          cases op <;> simp only [evalBinOp] at hop
          · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
          · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
          · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
          · split at hop
            · cases hop
            · simp only [Except.ok.injEq] at hop; exact ⟨_, hop.symm⟩
        obtain ⟨f, hf⟩ := hres
        rw [hf] at hop ⊢
        exact ⟨.field f, h2', ext1a.trans ext1b, ext2a.trans ext2b, .field f, hsh',
          .binary evL2 evR2 hop⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .call hlt hargs hcal => by
    obtain ⟨vs2, hm2, ext1a, ext2a, hvs, hshM, evArgs2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnv hsh hargs
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evCal2⟩ :=
      ihFn _ hlt hcl.1 hvs hshM hcal
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .call hlt evArgs2 evCal2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .matchValue hs hsel hb => by
    obtain ⟨v2, hm2, ext1a, ext2a, hvr, hshM, evS2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hs
    obtain ⟨bs2, hsel2, hbsRel, p, hp⟩ :=
      selectArm_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hsel
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn (ExprPredClosedArms.of_mem hcl.2 hp) hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .matchValue evS2 hsel2 evB2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .block hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', evB2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hb
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .block evB2⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .blockExit hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', evB2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hb
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .blockExit evB2⟩

private theorem evalArgsN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 vs1},
      ExprPredClosedList pred types es →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      EvalArgsN w1 depth types loc1 es h1 vs1 h1' →
      ∃ vs2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        List.Forall₂ (HeapValRel h1' h2') vs1 vs2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalArgsN w2 depth types loc2 es h2 vs2 h2'
  | _, _, _, _, _, _, _, _, _, _, hsh, .nil =>
    ⟨[], _, Heap.Extends.refl _, Heap.Extends.refl _, .nil, hsh, .nil⟩
  | _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .cons hh ht => by
    obtain ⟨v2, hm2, ext1a, ext2a, hrv, hshM, evH2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hh
    obtain ⟨vs2, h2', ext1b, ext2b, hrvs, hsh', evT2⟩ :=
      evalArgsN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM ht
    exact ⟨v2 :: vs2, h2', ext1a.trans ext1b, ext2a.trans ext2b,
      .cons (hrv.mono ext1b ext2b) hrvs, hsh', .cons evH2 evT2⟩

private theorem evalExitN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 e h1 h1' h2 target r1},
      ExprPredClosed pred types e →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      Backward.EvalExitN w1 depth types loc1 e h1 target r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        Backward.EvalExitN w2 depth types loc2 e h2 target r2 h2'
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .exit hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .exit ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .exitPayload hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .exitPayload ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromBlock hne hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hb
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromBlock hne ev2⟩
  | _, _, _, _, _, _, _, _, _, _, _, hsh, .fromGlobal hlu hi hv => by
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn
        (exprPredClosed_of_constsToExpr hi) .nil hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromGlobal (hAgree.constant_mono _ _ _ hlu) hi ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromTuple xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromTuple ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromArray xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromArray ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromRepeat hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromRepeat ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromIndex hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromIndex ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromSlice hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromSlice ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromBuiltin xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromBuiltin ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromUpdate xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromUpdate ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromRecord xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromRecord ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromMember hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromMember ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromConstruct xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromConstruct ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromConstructAs xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromConstructAs ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromProject hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromProject ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromLetValue hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromLetValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .letBody hv hm hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨inp2, hm2, ext1a, ext2a, hvr, hshM, evV2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    obtain ⟨bs2, hm2', hbsRel⟩ :=
      matchPatternWith_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hm
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .letBody evV2 hm2' evB2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromStore hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromStore ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromLoad hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromLoad ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromHint hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromHint ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromNeg hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromNeg ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .binaryLeft hv => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hv
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .binaryLeft ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .binaryRight hl hr => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨_, hm2, ext1a, ext2a, _, hshM, evL2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hl
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evR2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM hr
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .binaryRight evL2 evR2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromCall xs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl.2 hEnv hsh xs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromCall ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .fromMatchValue hs => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hs
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .fromMatchValue ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .matchBody hs hsel hb => by
    simp only [ExprPredClosed] at hcl
    obtain ⟨v2, hm2, ext1a, ext2a, hvr, hshM, evS2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hs
    obtain ⟨bs2, hsel2, hbsRel, p, hp⟩ :=
      selectArm_rel_se hAgree.constant_mono hAgree.constDepth_le hvr hsel
    have hEnvM : EnvRel _ hm2 (_ ++ _) (bs2 ++ _) :=
      EnvRel.append hbsRel (hEnv.mono ext1a ext2a)
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evB2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn (ExprPredClosedArms.of_mem hcl.2 hp) hEnvM hshM hb
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .matchBody evS2 hsel2 evB2⟩

private theorem evalArgsExitN_rel_shadow_aux {dDesc : DataByteListDesc}
    {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args1 args2 h1 h1' h2 r1},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 d' nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 d' nm args2 h2 r2 h2') :
    ∀ {types loc1 loc2 es h1 h1' h2 target r1},
      ExprPredClosedList pred types es →
      EnvRel h1 h2 loc1 loc2 →
      ShadowHeap dDesc h1 h2 →
      Backward.EvalArgsExitN w1 depth types loc1 es h1 target r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        Backward.EvalArgsExitN w2 depth types loc2 es h2 target r2 h2'
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .head hh => by
    obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
      evalExitN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hh
    exact ⟨r2, h2', ext1, ext2, hrr, hsh', .head ev2⟩
  | _, _, _, _, _, _, _, _, _, hcl, hEnv, hsh, .tail hh ht => by
    obtain ⟨_, hm2, ext1a, ext2a, _, hshM, evH2⟩ :=
      evalExprN_rel_shadow_aux hAgree depth ihFn hcl.1 hEnv hsh hh
    obtain ⟨r2, h2', ext1b, ext2b, hrr, hsh', evT2⟩ :=
      evalArgsExitN_rel_shadow_aux hAgree depth ihFn hcl.2 (hEnv.mono ext1a ext2a) hshM ht
    exact ⟨r2, h2', ext1a.trans ext1b, ext2a.trans ext2b, hrr, hsh', .tail evH2 evT2⟩

end

/-- **Exact-Depth `HeapValRel` + `ShadowHeap` World Transport (`evalFnN_rel_shadow`):**
Whenever `w1` and `w2` agree on a callee-closed predicate `pred`, every `EvalFnN w1 depth`
evaluation on a symbol satisfying `pred` transports to `EvalFnN w2 depth` at the **exact same**
call depth `depth` (`+0` slack), preserving `HeapValRel` and `ShadowHeap`. -/
theorem evalFnN_rel_shadow {dDesc : DataByteListDesc} {w1 w2 : World F} {pred : String → Prop}
    (hAgree : WorldRelAgreeOn w1 w2 pred) :
    ∀ (depth : Nat) {nm : String} {args1 args2 : List (SourceValue F)}
      {h1 h1' h2 : Heap F} {r1 : SourceValue F},
      pred nm →
      List.Forall₂ (HeapValRel h1 h2) args1 args2 →
      ShadowHeap dDesc h1 h2 →
      EvalFnN w1 depth nm args1 h1 r1 h1' →
      ∃ r2 h2', Heap.Extends h1 h1' ∧ Heap.Extends h2 h2' ∧
        HeapValRel h1' h2' r1 r2 ∧ ShadowHeap dDesc h1' h2' ∧
        EvalFnN w2 depth nm args2 h2 r2 h2' := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro nm args1 args2 h1 h1' h2 r1 hpred hArgs hsh ev
    cases ev with
    | intro hprep hbody =>
      obtain ⟨hcl, loc2, hEnv, hprep2⟩ := hAgree.prepare_rel _ _ _ _ _ _ _ _ hpred hArgs hprep
      obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
        evalExprN_rel_shadow_aux hAgree depth (fun d' hd => ih d' hd) hcl hEnv hsh hbody
      exact ⟨r2, h2', ext1, ext2, hrr, hsh', .intro hprep2 ev2⟩
    | returned hprep hex =>
      obtain ⟨hcl, loc2, hEnv, hprep2⟩ := hAgree.prepare_rel _ _ _ _ _ _ _ _ hpred hArgs hprep
      obtain ⟨r2, h2', ext1, ext2, hrr, hsh', ev2⟩ :=
        evalExitN_rel_shadow_aux hAgree depth (fun d' hd => ih d' hd) hcl hEnv hsh hex
      exact ⟨r2, h2', ext1, ext2, hrr, hsh', .returned hprep2 ev2⟩


end WorldTransportAndRetSafety

end IxCC.AiurBackend.StreamElimBridge
