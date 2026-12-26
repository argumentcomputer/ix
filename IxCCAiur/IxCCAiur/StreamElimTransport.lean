import IxCCAiur.StreamElimCore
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

open private matchListWith_attach_se from IxCCAiur.StreamElimCore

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
private theorem projectValue_rel_se {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F} {idx : Nat}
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
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_se hvr hp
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
    obtain ⟨r2, hp2, hrr⟩ := projectValue_rel_se hvr hp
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

/-! ### 3.2 Decidable 2-Level Return-Safety Certificate (`RetShape`, `RetSafety`, `checkRetSafetyMap`) -/

/-- Decidable check that a core Aiur type contains only `.field` and `.tuple`
(zero `.ptr`, zero `.enum`). Any value of such a type is pointer-free and stream/D-free. -/
def coreTyFieldOnly : Aiur.Ty → Bool
  | .field => true
  | .tuple ts => coreTyFieldOnlyList ts
  | .ptr _ | .enum _ => false
where
  coreTyFieldOnlyList : List Aiur.Ty → Bool
    | [] => true
    | t :: ts => coreTyFieldOnly t && coreTyFieldOnlyList ts

omit [Field F] [DecidableEq F] in
theorem coreTyFieldOnlyList_iff (ts : List Aiur.Ty) :
    coreTyFieldOnly.coreTyFieldOnlyList ts = true ↔ ∀ t ∈ ts, coreTyFieldOnly t = true := by
  induction ts with
  | nil => simp [coreTyFieldOnly.coreTyFieldOnlyList]
  | cons a rest ih =>
    simp [coreTyFieldOnly.coreTyFieldOnlyList, ih]

omit [Field F] [DecidableEq F] in
theorem valNoStreamOrD_of_type_fieldOnly {d : DataByteListDesc} {h : Heap F} :
    ∀ {v : SourceValue F}, coreTyFieldOnly v.type = true → ValNoStreamOrD d h v
  | .field x, _ => .field x
  | .tuple vs, hty => by
    simp only [Value.type, coreTyFieldOnly, coreTyFieldOnlyList_iff] at hty
    refine .tuple ?_
    have aux : ∀ {l : List (SourceValue F)},
        (∀ x ∈ l, coreTyFieldOnly x.type = true → ValNoStreamOrD d h x) →
        (∀ t ∈ l.map Value.type, coreTyFieldOnly t = true) →
        ∀ x ∈ l, ValNoStreamOrD d h x := by
      intro l ih ht x hx
      exact ih x hx (ht x.type (List.mem_map.mpr ⟨x, hx, rfl⟩))
    exact aux (fun x hx htx =>
      have _ := List.sizeOf_lt_of_mem hx
      valNoStreamOrD_of_type_fieldOnly htx) hty
  | .ptr _ _, hty => by simp [Value.type, coreTyFieldOnly] at hty
  | .construct _ _ _, hty => by simp [coreTyFieldOnly] at hty
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hx
  all_goals omega

omit [Field F] [DecidableEq F] in
theorem valNoStreamOrD_of_constant_fieldOnly {d : DataByteListDesc} {h : Heap F}
    {enums : List Aiur.EnumDecl} {t : Aiur.Ty} {c : Constant F}
    (hfo : coreTyFieldOnly t = true) (ht : c.hasType enums t = true) :
    ValNoStreamOrD d h (c.toValue : SourceValue F) := by
  have hty : (c.toValue : SourceValue F).type = t := by
    simp only [Value.hasType, Bool.and_eq_true, decide_eq_true_eq] at ht
    simpa [Constant.toValue, Value.type_mapAddress] using ht.1
  exact valNoStreamOrD_of_type_fieldOnly (hty ▸ hfo)

/-- Decidable check that a nominal enum name is neither `Bytes::Stream` (`Lists::Node<UInt8::U8>`)
nor the eliminated byte-list enum `d.enumName` / `Prog::<d.enumName>`. -/
def enumNameSafeForNoD (d : DataByteListDesc) (nm : String) : Bool :=
  nm != Blake3Spec.byteStreamEnum && nm != d.enumName && nm != qualified d.enumName

omit [Field F] [DecidableEq F] in
theorem enumNameSafeForNoD_iff {d : DataByteListDesc} {nm : String} :
    enumNameSafeForNoD d nm = true ↔
      nm ≠ Blake3Spec.byteStreamEnum ∧ nm ≠ d.enumName ∧ nm ≠ qualified d.enumName := by
  simp [enumNameSafeForNoD, and_assoc]

/-- Pure field-only constant expression (no calls, loads, stores, constructors, or globals). -/
def exprFieldOnly : Aiur.Generic.Expr F → Bool
  | .literal _ => true
  | .tuple xs | .array xs => exprFieldOnlyList xs
  | .repeat x _ => exprFieldOnly x
  | _ => false
where
  exprFieldOnlyList : List (Aiur.Generic.Expr F) → Bool
    | [] => true
    | x :: xs => exprFieldOnly x && exprFieldOnlyList xs

mutual

theorem evalExprN_exprFieldOnly_safe {d : DataByteListDesc} {world : World F} {depth : Nat} :
    ∀ {types locals e h r h'},
      exprFieldOnly e = true →
      EvalExprN world depth types locals e h r h' →
      ValNoStreamOrD d h' r
  | _, _, _, _, _, _, _, .literal => .field _
  | _, _, _, _, _, _, hfo, .repeat hv => by
    simp only [exprFieldOnly] at hfo
    have h1 := evalExprN_exprFieldOnly_safe (d := d) hfo hv
    refine .tuple fun u hu => ?_
    rw [List.mem_replicate] at hu
    exact hu.2 ▸ h1
  | _, _, _, _, _, _, hfo, .tuple hargs => by
    simp only [exprFieldOnly] at hfo
    exact .tuple (evalArgsN_exprFieldOnly_safe hfo hargs)
  | _, _, _, _, _, _, hfo, .array hargs => by
    simp only [exprFieldOnly] at hfo
    exact .tuple (evalArgsN_exprFieldOnly_safe hfo hargs)
  | _, _, _, _, _, _, hfo, .var _ | _, _, _, _, _, _, hfo, .global _ _ _
  | _, _, _, _, _, _, hfo, .index _ _ | _, _, _, _, _, _, hfo, .slice _ _
  | _, _, _, _, _, _, hfo, .builtin _ _ | _, _, _, _, _, _, hfo, .update _ _
  | _, _, _, _, _, _, hfo, .record _ | _, _, _, _, _, _, hfo, .member _ _
  | _, _, _, _, _, _, hfo, .construct _ | _, _, _, _, _, _, hfo, .constructAs _
  | _, _, _, _, _, _, hfo, .project _ _ | _, _, _, _, _, _, hfo, .letValue _ _ _
  | _, _, _, _, _, _, hfo, .store _ | _, _, _, _, _, _, hfo, .load _ _
  | _, _, _, _, _, _, hfo, .hint _ _ | _, _, _, _, _, _, hfo, .neg _ _
  | _, _, _, _, _, _, hfo, .binary _ _ _ | _, _, _, _, _, _, hfo, .call _ _ _
  | _, _, _, _, _, _, hfo, .matchValue _ _ _ | _, _, _, _, _, _, hfo, .block _
  | _, _, _, _, _, _, hfo, .blockExit _ => by
    simp [exprFieldOnly] at hfo

theorem evalArgsN_exprFieldOnly_safe {d : DataByteListDesc} {world : World F} {depth : Nat} :
    ∀ {types locals es h vs h'},
      exprFieldOnly.exprFieldOnlyList es = true →
      EvalArgsN world depth types locals es h vs h' →
      ∀ u ∈ vs, ValNoStreamOrD d h' u
  | _, _, _, _, _, _, _, .nil => fun _ hu => nomatch hu
  | _, _, _, _, _, _, hfo, .cons hh ht => by
    simp only [exprFieldOnly.exprFieldOnlyList, Bool.and_eq_true] at hfo
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact (evalExprN_exprFieldOnly_safe hfo.1 hh).mono ht.heap_extends
    · exact evalArgsN_exprFieldOnly_safe hfo.2 ht u hu'

end

end WorldTransportAndRetSafety

section RetSafetyNoField

variable {F : Type}

/-- Tuple-aware abstract safety shape for return-safety checking (`RetShape`):
tracks `.safe` (`ValNoStreamOrD`), `.tuple` with component shapes (e.g., `IxVMIO::stream_step`
returning `(Field, Field, Bytes::Stream)` as `.tuple [.safe, .safe, .unknown]`), and `.unknown`. -/
inductive RetShape where
  | unknown : RetShape
  | safe : RetShape
  | tuple : List RetShape → RetShape
  deriving Repr

/-- Decidable check whether a `RetShape` guarantees `ValNoStreamOrD` as a whole. -/
def RetShape.isSafe : RetShape → Bool
  | .safe => true
  | .tuple shs => isSafeList shs
  | .unknown => false
where
  isSafeList : List RetShape → Bool
    | [] => true
    | s :: ss => s.isSafe && isSafeList ss

mutual

/-- Semantic interpretation of `RetShape` on a `SourceValue F` (structurally recursive). -/
def ValShapeSafe (d : DataByteListDesc) (h : Heap F) : RetShape → SourceValue F → Prop
  | .unknown, _ => True
  | .safe, v => ValNoStreamOrD d h v
  | .tuple shs, .tuple vs => ValShapeSafeList d h shs vs
  | .tuple _, _ => False

def ValShapeSafeList (d : DataByteListDesc) (h : Heap F) :
    List RetShape → List (SourceValue F) → Prop
  | [], [] => True
  | s :: ss, v :: vs => ValShapeSafe d h s v ∧ ValShapeSafeList d h ss vs
  | _, _ => False

end

theorem ValShapeSafeList_iff_forall₂ {d : DataByteListDesc} {h : Heap F} :
    ∀ {shs : List RetShape} {vs : List (SourceValue F)},
      ValShapeSafeList d h shs vs ↔ List.Forall₂ (ValShapeSafe d h) shs vs
  | [], [] => by simp [ValShapeSafeList]
  | [], _ :: _ => by simp [ValShapeSafeList]
  | _ :: _, [] => by simp [ValShapeSafeList]
  | s :: ss, v :: vs => by
    simp [ValShapeSafeList, ValShapeSafeList_iff_forall₂]

theorem ValShapeSafe_tuple_iff {d : DataByteListDesc} {h : Heap F}
    {shs : List RetShape} {v : SourceValue F} :
    ValShapeSafe d h (.tuple shs) v ↔ ∃ vs, v = .tuple vs ∧ List.Forall₂ (ValShapeSafe d h) shs vs := by
  cases v with
  | tuple vs => simp [ValShapeSafe, ValShapeSafeList_iff_forall₂]
  | field _ | ptr _ _ | construct _ _ _ => simp [ValShapeSafe]

mutual

theorem ValShapeSafe.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {sh : RetShape} {v : SourceValue F}, ValShapeSafe d h sh v → ValShapeSafe d h' sh v
  | .unknown, _, _ => trivial
  | .safe, _, hv => ValNoStreamOrD.mono ext hv
  | .tuple _, .tuple _, hv => ValShapeSafeList.mono ext hv
  | .tuple _, .field _, hv | .tuple _, .ptr _ _, hv | .tuple _, .construct _ _ _, hv => hv

theorem ValShapeSafeList.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {shs : List RetShape} {vs : List (SourceValue F)},
      ValShapeSafeList d h shs vs → ValShapeSafeList d h' shs vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨ValShapeSafe.mono ext h1, ValShapeSafeList.mono ext h2⟩
  | [], _ :: _, hv | _ :: _, [], hv => hv

end

theorem RetShape.isSafeList_iff (shs : List RetShape) :
    RetShape.isSafe.isSafeList shs = true ↔ ∀ s ∈ shs, s.isSafe = true := by
  induction shs with
  | nil => simp [RetShape.isSafe.isSafeList]
  | cons a rest ih => simp [RetShape.isSafe.isSafeList, ih]

mutual

theorem ValShapeSafe.toNoStreamOrD {d : DataByteListDesc} {h : Heap F} :
    ∀ {sh : RetShape} {v : SourceValue F},
      sh.isSafe = true → ValShapeSafe d h sh v → ValNoStreamOrD d h v
  | .unknown, _, hs, _ => by simp [RetShape.isSafe] at hs
  | .safe, _, _, hv => hv
  | .tuple _, .tuple _, hs, hv =>
    .tuple (ValShapeSafeList.toNoStreamOrD (by simpa [RetShape.isSafe] using hs) hv)
  | .tuple _, .field _, _, hv | .tuple _, .ptr _ _, _, hv | .tuple _, .construct _ _ _, _, hv =>
    False.elim hv

theorem ValShapeSafeList.toNoStreamOrD {d : DataByteListDesc} {h : Heap F} :
    ∀ {shs : List RetShape} {vs : List (SourceValue F)},
      RetShape.isSafe.isSafeList shs = true → ValShapeSafeList d h shs vs →
      ∀ u ∈ vs, ValNoStreamOrD d h u
  | [], [], _, _ => fun _ hu => nomatch hu
  | _ :: _, _ :: _, hs, ⟨h1, h2⟩ => by
    simp only [RetShape.isSafe.isSafeList, Bool.and_eq_true] at hs
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ValShapeSafe.toNoStreamOrD hs.1 h1
    · exact ValShapeSafeList.toNoStreamOrD hs.2 h2 u hu'
  | [], _ :: _, _, hv | _ :: _, [], _, hv => False.elim hv

end

/-- Subsumption check `a.le b = true` (`ValShapeSafe d h a v → ValShapeSafe d h b v`). -/
def RetShape.le : RetShape → RetShape → Bool
  | _, .unknown => true
  | a, .safe => a.isSafe
  | .tuple xs, .tuple ys => leList xs ys
  | _, _ => false
where
  leList : List RetShape → List RetShape → Bool
    | [], [] => true
    | x :: xs, y :: ys => x.le y && leList xs ys
    | _, _ => false

mutual

theorem ValShapeSafe.of_le {d : DataByteListDesc} {h : Heap F} :
    ∀ {a b : RetShape} {v : SourceValue F},
      a.le b = true → ValShapeSafe d h a v → ValShapeSafe d h b v
  | _, .unknown, _, _, _ => trivial
  | a, .safe, _, hle, hv => hv.toNoStreamOrD (by simpa [RetShape.le] using hle)
  | .tuple _, .tuple _, .tuple _, hle, hv =>
    ValShapeSafeList.of_le (by simpa [RetShape.le] using hle) hv
  | .tuple _, .tuple _, .field _, _, hv | .tuple _, .tuple _, .ptr _ _, _, hv
  | .tuple _, .tuple _, .construct _ _ _, _, hv => False.elim hv
  | .unknown, .tuple _, _, hle, _ | .safe, .tuple _, _, hle, _ => by simp [RetShape.le] at hle

theorem ValShapeSafeList.of_le {d : DataByteListDesc} {h : Heap F} :
    ∀ {xs ys : List RetShape} {vs : List (SourceValue F)},
      RetShape.le.leList xs ys = true → ValShapeSafeList d h xs vs → ValShapeSafeList d h ys vs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, hle, ⟨h1, h2⟩ => by
    simp only [RetShape.le.leList, Bool.and_eq_true] at hle
    exact ⟨ValShapeSafe.of_le hle.1 h1, ValShapeSafeList.of_le hle.2 h2⟩
  | [], _ :: _, _, hle, _ | _ :: _, [], _, hle, _ => by simp [RetShape.le.leList] at hle
  | [], [], _ :: _, _, hv | _ :: _, _ :: _, [], _, hv => False.elim hv

end

end RetSafetyNoField

section RetSafetyProof

variable {F : Type} [Field F] [DecidableEq F]

/-- Greatest lower bound (join of branch guarantees) of two `RetShape`s. -/
def RetShape.meet : RetShape → RetShape → RetShape
  | .safe, .safe => .safe
  | .safe, .tuple ys => if (RetShape.tuple ys).isSafe then .safe else .unknown
  | .tuple xs, .safe => if (RetShape.tuple xs).isSafe then .safe else .unknown
  | .tuple xs, .tuple ys =>
    if xs.length == ys.length then .tuple (meetList xs ys)
    else if (RetShape.tuple xs).isSafe && (RetShape.tuple ys).isSafe then .safe
    else .unknown
  | _, _ => .unknown
where
  meetList : List RetShape → List RetShape → List RetShape
    | x :: xs, y :: ys => x.meet y :: meetList xs ys
    | _, _ => []

omit [Field F] [DecidableEq F] in
theorem RetShape.le_meet_left : ∀ a b : RetShape, a.le (a.meet b) = true
  | .unknown, _ => by simp [RetShape.meet, RetShape.le]
  | .safe, .unknown => by simp [RetShape.meet, RetShape.le]
  | .safe, .safe => by simp [RetShape.meet, RetShape.le, RetShape.isSafe]
  | .safe, .tuple ys => by
    simp only [RetShape.meet]
    split <;> simp [RetShape.le, RetShape.isSafe]
  | .tuple xs, .unknown => by simp [RetShape.meet, RetShape.le]
  | .tuple xs, .safe => by
    simp only [RetShape.meet]
    split
    · next hs => simpa [RetShape.le] using hs
    · simp [RetShape.le]
  | .tuple xs, .tuple ys => by
    simp only [RetShape.meet]
    split
    · next hlen =>
      simp only [beq_iff_eq] at hlen
      simp only [RetShape.le]
      have aux : ∀ {l1 l2 : List RetShape},
          (∀ x ∈ l1, ∀ y : RetShape, x.le (x.meet y) = true) →
          l1.length = l2.length →
          RetShape.le.leList l1 (RetShape.meet.meetList l1 l2) = true := by
        intro l1 l2 ih hl
        induction l1 generalizing l2 with
        | nil => cases l2 <;> simp [RetShape.meet.meetList, RetShape.le.leList] at hl ⊢
        | cons x xs ihr =>
          cases l2 with
          | nil => simp at hl
          | cons y ys =>
            simp only [RetShape.meet.meetList, RetShape.le.leList, Bool.and_eq_true]
            exact ⟨ih x List.mem_cons_self y,
              ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha)) (by simpa using hl)⟩
      exact aux (fun x hx y =>
        have _ := List.sizeOf_lt_of_mem hx
        RetShape.le_meet_left x y) hlen
    · split
      · next hs =>
        simp only [Bool.and_eq_true] at hs
        simpa [RetShape.le] using hs.1
      · simp [RetShape.le]
termination_by a => sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] [DecidableEq F] in
theorem RetShape.le_meet_right : ∀ a b : RetShape, b.le (a.meet b) = true
  | .unknown, _ => by simp [RetShape.meet, RetShape.le]
  | .safe, .unknown => by simp [RetShape.meet, RetShape.le]
  | .safe, .safe => by simp [RetShape.meet, RetShape.le, RetShape.isSafe]
  | .safe, .tuple ys => by
    simp only [RetShape.meet]
    split
    · next hs => simpa [RetShape.le] using hs
    · simp [RetShape.le]
  | .tuple xs, .unknown => by simp [RetShape.meet, RetShape.le]
  | .tuple xs, .safe => by
    simp only [RetShape.meet]
    split <;> simp [RetShape.le, RetShape.isSafe]
  | .tuple xs, .tuple ys => by
    simp only [RetShape.meet]
    split
    · next hlen =>
      simp only [beq_iff_eq] at hlen
      simp only [RetShape.le]
      have aux : ∀ {l1 l2 : List RetShape},
          (∀ x ∈ l1, ∀ y : RetShape, y.le (x.meet y) = true) →
          l1.length = l2.length →
          RetShape.le.leList l2 (RetShape.meet.meetList l1 l2) = true := by
        intro l1 l2 ih hl
        induction l1 generalizing l2 with
        | nil =>
          cases l2 with
          | nil => simp [RetShape.meet.meetList, RetShape.le.leList]
          | cons _ _ => simp at hl
        | cons x xs ihr =>
          cases l2 with
          | nil => simp at hl
          | cons y ys =>
            simp only [RetShape.meet.meetList, RetShape.le.leList, Bool.and_eq_true]
            exact ⟨ih x List.mem_cons_self y,
              ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha)) (by simpa using hl)⟩
      exact aux (fun x hx y =>
        have _ := List.sizeOf_lt_of_mem hx
        RetShape.le_meet_right x y) hlen
    · split
      · next hs =>
        simp only [Bool.and_eq_true] at hs
        simpa [RetShape.le] using hs.2
      · simp [RetShape.le]
termination_by a => sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Return-safety specification for a callable symbol:
- `none`: no guarantee
- `cond`: if all arguments satisfy `ValNoStreamOrD`, the return value satisfies `ValNoStreamOrD`
- `uncond sh`: unconditionally returns a value satisfying `ValShapeSafe d h' sh`
- `both sh`: satisfies BOTH `uncond sh` AND `cond`. -/
inductive RetSafety where
  | none : RetSafety
  | cond : RetSafety
  | uncond : RetShape → RetSafety
  | both : RetShape → RetSafety
  deriving Repr

/-- Variables guaranteed to be bound whenever `matchPatternWith` succeeds on `p`. -/
def patGuaranteedBinds : Aiur.Generic.Pattern F → List String
  | .bind x => [x]
  | .load p => patGuaranteedBinds p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps =>
      patGuaranteedBindsList ps
  | _ => []
where
  patGuaranteedBindsList : List (Aiur.Generic.Pattern F) → List String
    | [] => []
    | p :: ps => patGuaranteedBinds p ++ patGuaranteedBindsList ps

/-- Simple pattern with no `.global`, `.orElse`, or `.record`, whose every emitted binding
name is in `patSimpleNames p`. -/
def patSimple : Aiur.Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .load p | .repeat p _ => patSimple p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps => patSimpleList ps
  | .global _ _ | .orElse _ _ _ | .record _ _ => false
where
  patSimpleList : List (Aiur.Generic.Pattern F) → Bool
    | [] => true
    | p :: ps => patSimple p && patSimpleList ps

def patSimpleNames : Aiur.Generic.Pattern F → List String
  | .bind x => [x]
  | .load p | .repeat p _ => patSimpleNames p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps => patSimpleNamesList ps
  | _ => []
where
  patSimpleNamesList : List (Aiur.Generic.Pattern F) → List String
    | [] => []
    | p :: ps => patSimpleNames p ++ patSimpleNamesList ps

/-- Environment safety invariant: every `(x, sh)` entry looked up in `env` is respected by
`locals.find? (·.1 == x)`. -/
def EnvShapeSafe (d : DataByteListDesc) (h : Heap F)
    (env : List (String × RetShape)) (locals : Environment F Nat) : Prop :=
  ∀ x sh v, env.lookup x = some sh →
    locals.find? (·.1 == x) = some (x, v) →
    ValShapeSafe d h sh v

omit [Field F] [DecidableEq F] in
theorem EnvShapeSafe.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h')
    {env : List (String × RetShape)} {locals : Environment F Nat}
    (hEnv : EnvShapeSafe d h env locals) : EnvShapeSafe d h' env locals :=
  fun x sh v hl hf => (hEnv x sh v hl hf).mono ext

omit [Field F] [DecidableEq F] in
private theorem lookup_append_se {α : Type} {l1 l2 : List (String × α)} {x : String} :
    (l1 ++ l2).lookup x = match l1.lookup x with | some v => some v | none => l2.lookup x := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, List.lookup]
    by_cases hkx : (x == k) = true
    · simp [hkx]
    · simp [hkx, ih]

omit [Field F] [DecidableEq F] in
private theorem find?_append_se {l1 l2 : Environment F Nat} {x : String} :
    (l1 ++ l2).find? (·.1 == x) =
      match l1.find? (·.1 == x) with | some v => some v | none => l2.find? (·.1 == x) := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, List.find?]
    cases p.1 == x <;> simp [ih]

omit [Field F] [DecidableEq F] in
private theorem lookup_map_const_se {α : Type} (c : α) (xs : List String) (x : String) :
    (xs.map fun k => (k, c)).lookup x = if x ∈ xs then some c else none := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbf : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
      simp [hbf, hxa, ih]

omit [Field F] [DecidableEq F] in
private theorem lookup_map_snd_se {α β : Type} (f : α → β) (l : List (String × α)) (x : String) :
    (l.map fun (k, v) => (k, f v)).lookup x = (l.lookup x).map f := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, List.lookup]
    by_cases hxk : (x == k) = true
    · simp [hxk]
    · simp [hxk, ih]

omit [Field F] [DecidableEq F] in
private theorem loadValue_valNoStreamOrD {d : DataByteListDesc} {h : Heap F}
    {v u : SourceValue F} (hv : ValNoStreamOrD d h v) (hl : loadValue h v = .ok u) :
    ValNoStreamOrD d h u := by
  cases hv with
  | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hl
  | ptr _ hget hty hu =>
    simp [loadValue, hget, hty] at hl
    subst hl; exact hu

omit [Field F] [DecidableEq F] in
private theorem matchListWith_valNoStreamOrD {α : Type} {d : DataByteListDesc} {h : Heap F}
    {f : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a v bs, ValNoStreamOrD d h v → f a v = .ok (some bs) →
      ∀ p ∈ bs, ValNoStreamOrD d h p.2) :
    ∀ {ps : List α} {vs : List (SourceValue F)} {bs : Environment F Nat},
      (∀ v ∈ vs, ValNoStreamOrD d h v) →
      matchListWith f ps vs = .ok (some bs) →
      ∀ p ∈ bs, ValNoStreamOrD d h p.2
  | [], [], bs, _, hm => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hp; cases hp
  | [], _ :: _, _, _, hm | _ :: _, [], _, _, hm => by
    simp [matchListWith, pure, Except.pure] at hm
  | a :: as, v :: vs, bs, hvs, hm => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm
    cases h1 : f a v with
    | error _ => rw [h1] at hm; cases hm
    | ok o1 =>
      rw [h1] at hm
      cases o1 with
      | none => simp at hm
      | some b1 =>
        dsimp only at hm
        cases h2 : matchListWith f as vs with
        | error _ => rw [h2] at hm; cases hm
        | ok o2 =>
          rw [h2] at hm
          cases o2 with
          | none => simp at hm
          | some b2 =>
            simp only [Except.ok.injEq, Option.some.injEq] at hm; subst hm
            intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hf a v b1 (hvs v List.mem_cons_self) h1 p hp1
            · exact matchListWith_valNoStreamOrD hf
                (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) h2 p hp2

omit [Field F] in
private theorem matchPatternWith_valNoStreamOrD {d : DataByteListDesc} {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)} :
    ∀ {depth : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v : SourceValue F} {bs : Environment F Nat},
      ValNoStreamOrD d h v →
      matchPatternWith c depth types h pat v = .ok (some bs) →
      ∀ p ∈ bs, ValNoStreamOrD d h p.2
  | _, _, .literal x, v, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field y =>
      by_cases hxy : x = y
      · simp [Aiur.Pattern.bindings, hxy] at hm; subst hm; intro _ hp; cases hp
      · simp [Aiur.Pattern.bindings, hxy] at hm
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
  | _, _, .wildcard, _, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hp; cases hp
  | _, _, .bind nm, _, _, hv, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro p hp; simp at hp; rcases hp with rfl; exact hv
  | depth, types, .global nm ann, v, bs, hv, hm => by
    cases ann with
    | none => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at hm
    | some ty =>
      cases depth with
      | zero => simp [matchPatternWith, throw, throwThe, MonadExceptOf.throw] at hm
      | succ d' =>
        simp only [matchPatternWith, bind, Except.bind] at hm
        cases hlu : c nm (ty.subst types) with
        | error _ => rw [hlu] at hm; cases hm
        | ok body =>
          rw [hlu] at hm; dsimp only at hm
          exact matchPatternWith_valNoStreamOrD hv hm
  | depth, types, .orElse left right layout, v, bs, hv, hm => by
    simp only [matchPatternWith, bind, Except.bind, pure, Except.pure, Except.map] at hm
    have hre : ∀ (names : List String) (positions : List Nat) {b0 out : Environment F Nat},
        (∀ p ∈ b0, ValNoStreamOrD d h p.2) →
        reorderBindings names positions b0 = some out →
        ∀ p ∈ out, ValNoStreamOrD d h p.2 := by
      intro names
      induction names with
      | nil =>
        intro pos b0 out _ hro
        cases pos with
        | nil => simp only [reorderBindings, Option.some.injEq] at hro; subst hro; intro _ hp; cases hp
        | cons _ _ => simp [reorderBindings] at hro
      | cons nm nms ih =>
        intro pos b0 out hb0 hro
        cases pos with
        | nil => simp [reorderBindings] at hro
        | cons idx idxs =>
          simp only [reorderBindings, bind, Option.bind, pure] at hro
          cases hg : b0[idx]? with
          | none => rw [hg] at hro; cases hro
          | some e =>
            rw [hg] at hro; dsimp only at hro
            cases hr : reorderBindings nms idxs b0 with
            | none => rw [hr] at hro; cases hro
            | some rs =>
              rw [hr] at hro; simp only [Option.some.injEq] at hro; subst hro
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hb0 e (List.mem_of_getElem? hg)
              · exact ih idxs hb0 hr p hp'
    cases hl : matchPatternWith c depth types h left v with
    | error _ => rw [hl] at hm; cases hm
    | ok ol =>
      rw [hl] at hm; dsimp only at hm
      cases ol with
      | some bl =>
        simp only at hm
        cases hro : reorderBindings layout.names (List.range layout.names.length) bl with
        | none => rw [hro] at hm; cases hm
        | some ord =>
          rw [hro] at hm; simp only [Except.ok.injEq, Option.some.injEq] at hm; subst hm
          exact hre _ _ (matchPatternWith_valNoStreamOrD hv hl) hro
      | none =>
        cases hr : matchPatternWith c depth types h right v with
        | error _ => rw [hr] at hm; cases hm
        | ok or_ =>
          rw [hr] at hm
          cases or_ with
          | none => simp at hm
          | some br =>
            dsimp only [Except.map, Functor.map] at hm
            cases hro : reorderBindings layout.names layout.rightOrder br with
            | none => rw [hro] at hm; cases hm
            | some ord =>
              rw [hro] at hm; simp only [Except.ok.injEq, Option.some.injEq] at hm; subst hm
              exact hre _ _ (matchPatternWith_valNoStreamOrD hv hr) hro
  | depth, types, .load pat, v, bs, hv, hm => by
    simp only [matchPatternWith, bind, Except.bind] at hm
    cases hl : loadValue h v with
    | error _ => rw [hl] at hm; cases hm
    | ok u =>
      rw [hl] at hm; dsimp only at hm
      exact matchPatternWith_valNoStreamOrD (loadValue_valNoStreamOrD hv hl) hm
  | depth, types, .tuple ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.tuple_inv hm
  | depth, types, .array ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.tuple_inv hm
  | depth, types, .repeat pat n, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun _ u b hu hmu => matchPatternWith_valNoStreamOrD hu hmu)
          hv.tuple_inv hm
  | depth, types, .record head ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · split at hm
        · simp at hm
        · refine matchListWith_valNoStreamOrD (fun child u b hu hmu => ?_) hv.construct_inv.2.2 hm
          cases child with
          | none =>
            simp only [Except.ok.injEq, Option.some.injEq] at hmu
            subst hmu; intro _ hp; cases hp
          | some pat =>
            have _ := List.sizeOf_lt_of_mem pat.property
            exact matchPatternWith_valNoStreamOrD hu hmu
  | depth, types, .construct t c0 ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.construct_inv.2.2 hm
  | depth, types, .constructAs params t c0 ps, v, bs, hv, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · exact matchListWith_valNoStreamOrD
          (fun pat u b hu hmu =>
            have _ := List.sizeOf_lt_of_mem pat.property
            matchPatternWith_valNoStreamOrD hu hmu)
          hv.construct_inv.2.2 hm
termination_by depth _ pat => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] in
private theorem patGuaranteedBinds_list_aux {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    {depth : Nat} {types : Types}
    {l : List (Aiur.Generic.Pattern F)} {us : List (SourceValue F)} {b : Environment F Nat}
    (ih : ∀ p ∈ l, ∀ u b0, matchPatternWith c depth types h p u = .ok (some b0) →
      ∀ x ∈ patGuaranteedBinds p, (b0.find? (·.1 == x)).isSome)
    (hml : matchListWith (fun p u => matchPatternWith c depth types h p u) l us = .ok (some b)) :
    ∀ x ∈ patGuaranteedBinds.patGuaranteedBindsList l, (b.find? (·.1 == x)).isSome := by
  induction l generalizing us b with
  | nil => intro _ hx; cases hx
  | cons a rest ihr =>
    cases us with
    | nil => simp [matchListWith, pure, Except.pure] at hml
    | cons u us' =>
      simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
      cases h1 : matchPatternWith c depth types h a u with
      | error _ => rw [h1] at hml; cases hml
      | ok o1 =>
        rw [h1] at hml
        cases o1 with
        | none => simp at hml
        | some b1 =>
          dsimp only at hml
          cases h2 : matchListWith (fun p u => matchPatternWith c depth types h p u) rest us' with
          | error _ => rw [h2] at hml; cases hml
          | ok o2 =>
            rw [h2] at hml
            cases o2 with
            | none => simp at hml
            | some b2 =>
              simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
              intro x hx
              rw [find?_append_se]
              rcases List.mem_append.mp hx with hx1 | hx2
              · have hs1 := ih a List.mem_cons_self u b1 h1 x hx1
                cases hf1 : b1.find? (·.1 == x) with
                | none => simp [hf1] at hs1
                | some _ => simp
              · have hs2 := ihr (fun q hq => ih q (List.mem_cons_of_mem _ hq)) h2 x hx2
                cases hf1 : b1.find? (·.1 == x) with
                | some _ => simp
                | none => exact hs2

omit [Field F] in
private theorem patGuaranteedBinds_bound {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)} :
    ∀ {depth : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v : SourceValue F} {bs : Environment F Nat},
      matchPatternWith c depth types h pat v = .ok (some bs) →
      ∀ x ∈ patGuaranteedBinds pat, (bs.find? (·.1 == x)).isSome
  | _, _, .bind nm, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro x hx; simp [patGuaranteedBinds] at hx; subst hx; simp
  | _, _, .load pat, v, _, hm => by
    simp only [matchPatternWith, bind, Except.bind] at hm
    cases hl : loadValue h v with
    | error _ => rw [hl] at hm; cases hm
    | ok u =>
      rw [hl] at hm; dsimp only at hm
      simpa [patGuaranteedBinds] using patGuaranteedBinds_bound hm
  | depth, types, .tuple ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | depth, types, .array ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | depth, types, .construct t c0 ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | depth, types, .constructAs params t c0 ps, v, bs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patGuaranteedBinds_list_aux (fun p hp u b0 hm0 =>
          have _ := List.sizeOf_lt_of_mem hp
          patGuaranteedBinds_bound hm0) hm
  | _, _, .literal _, _, _, _ | _, _, .wildcard, _, _, _ | _, _, .global _ _, _, _, _
  | _, _, .orElse _ _ _, _, _, _ | _, _, .repeat _ _, _, _, _ | _, _, .record _ _, _, _, _ => by
    intro _ hx; cases hx
termination_by depth _ pat => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] in
private theorem patSimple_list_aux {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    {depth : Nat} {types : Types}
    {l : List (Aiur.Generic.Pattern F)} {us : List (SourceValue F)} {b : Environment F Nat}
    (ih : ∀ q ∈ l, ∀ u b0, patSimple q = true →
      matchPatternWith c depth types h q u = .ok (some b0) →
      ∀ p ∈ b0, p.1 ∈ patSimpleNames q)
    (hsl : patSimple.patSimpleList l = true)
    (hml : matchListWith (fun q u => matchPatternWith c depth types h q u) l us = .ok (some b)) :
    ∀ p ∈ b, p.1 ∈ patSimpleNames.patSimpleNamesList l := by
  induction l generalizing us b with
  | nil =>
    cases us with
    | nil =>
      simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
      subst hml; intro _ hp; cases hp
    | cons _ _ => simp [matchListWith, pure, Except.pure] at hml
  | cons a rest ihr =>
    simp only [patSimple.patSimpleList, Bool.and_eq_true] at hsl
    cases us with
    | nil => simp [matchListWith, pure, Except.pure] at hml
    | cons u us' =>
      simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
      cases h1 : matchPatternWith c depth types h a u with
      | error _ => rw [h1] at hml; cases hml
      | ok o1 =>
        rw [h1] at hml
        cases o1 with
        | none => simp at hml
        | some b1 =>
          dsimp only at hml
          cases h2 : matchListWith (fun q u => matchPatternWith c depth types h q u) rest us' with
          | error _ => rw [h2] at hml; cases hml
          | ok o2 =>
            rw [h2] at hml
            cases o2 with
            | none => simp at hml
            | some b2 =>
              simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact List.mem_append_left _ (ih a List.mem_cons_self u b1 hsl.1 h1 p hp1)
              · exact List.mem_append_right _
                  (ihr (fun q hq => ih q (List.mem_cons_of_mem _ hq)) hsl.2 h2 p hp2)

omit [Field F] in
private theorem patSimple_mem_names {h : Heap F}
    {c : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)} :
    ∀ {depth : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
      {v : SourceValue F} {bs : Environment F Nat},
      patSimple pat = true →
      matchPatternWith c depth types h pat v = .ok (some bs) →
      ∀ p ∈ bs, p.1 ∈ patSimpleNames pat
  | _, _, .literal x, v, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field y =>
      by_cases hxy : x = y
      · simp [Aiur.Pattern.bindings, hxy] at hm; subst hm; intro _ hp; cases hp
      · simp [Aiur.Pattern.bindings, hxy] at hm
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
  | _, _, .wildcard, _, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hp; cases hp
  | _, _, .bind nm, _, _, _, hm => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro p hp; simp at hp; subst hp; simp [patSimpleNames]
  | _, _, .load pat, v, _, hs, hm => by
    simp only [matchPatternWith, bind, Except.bind] at hm
    simp only [patSimple] at hs
    cases hl : loadValue h v with
    | error _ => rw [hl] at hm; cases hm
    | ok u =>
      rw [hl] at hm; dsimp only at hm
      simpa [patSimpleNames] using patSimple_mem_names hs hm
  | depth, types, .repeat pat n, v, bs, hs, hm => by
    simp only [patSimple] at hs
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · have aux : ∀ {m : List Unit} {us : List (SourceValue F)} {b : Environment F Nat},
            matchListWith (fun _ u => matchPatternWith c depth types h pat u) m us = .ok (some b) →
            ∀ p ∈ b, p.1 ∈ patSimpleNames pat := by
          intro m us b hml
          induction m generalizing us b with
          | nil =>
            cases us with
            | nil =>
              simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
              subst hml; intro _ hp; cases hp
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hml
          | cons _ rest ih =>
            cases us with
            | nil => simp [matchListWith, pure, Except.pure] at hml
            | cons u us' =>
              simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
              cases h1 : matchPatternWith c depth types h pat u with
              | error _ => rw [h1] at hml; cases hml
              | ok o1 =>
                rw [h1] at hml
                cases o1 with
                | none => simp at hml
                | some b1 =>
                  dsimp only at hml
                  cases h2 : matchListWith (fun _ u => matchPatternWith c depth types h pat u) rest us' with
                  | error _ => rw [h2] at hml; cases hml
                  | ok o2 =>
                    rw [h2] at hml
                    cases o2 with
                    | none => simp at hml
                    | some b2 =>
                      simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
                      intro p hp
                      rcases List.mem_append.mp hp with hp1 | hp2
                      · exact patSimple_mem_names hs h1 p hp1
                      · exact ih h2 p hp2
        exact aux hm
  | depth, types, .tuple ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | depth, types, .array ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ => simp [matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | depth, types, .construct t c0 ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | depth, types, .constructAs params t c0 ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ => simp [matchPatternWith, pure, Except.pure] at hm
    | construct _ _ vs =>
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rw [matchListWith_attach_se] at hm
        exact patSimple_list_aux (fun q hq u b0 hsq hm0 =>
          have _ := List.sizeOf_lt_of_mem hq
          patSimple_mem_names hsq hm0) hs hm
  | _, _, .global _ _, _, _, hs, _ | _, _, .orElse _ _ _, _, _, hs, _
  | _, _, .record _ _, _, _, hs, _ => by simp [patSimple] at hs
termination_by depth _ pat => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals omega

mutual

/-- Extend a shape environment with pattern bindings from a scrutinee of shape `sh`. -/
def bindPatShape (p : Aiur.Generic.Pattern F) (sh : RetShape)
    (env : List (String × RetShape)) : List (String × RetShape) :=
  if sh.isSafe then
    ((patGuaranteedBinds p).map fun nm => (nm, .safe)) ++
    env.map fun (k, s) => (k, if s.isSafe then .safe else .unknown)
  else
    match p, sh with
    | .wildcard, _ | .literal _, _ => env
    | .bind x, s => (x, s) :: env
    | .tuple ps, .tuple shs | .array ps, .tuple shs =>
      if ps.length == shs.length then bindPatShapeList ps shs env
      else if patSimple p then ((patSimpleNames p).map fun nm => (nm, .unknown)) ++ env
      else []
    | _, _ =>
      if patSimple p then ((patSimpleNames p).map fun nm => (nm, .unknown)) ++ env
      else []

def bindPatShapeList : List (Aiur.Generic.Pattern F) → List RetShape →
    List (String × RetShape) → List (String × RetShape)
  | [], [], env => env
  | p :: ps, s :: shs, env => bindPatShape p s (bindPatShapeList ps shs env)
  | _, _, _ => []

end

omit [Field F] in
private theorem bindPatShape_safe_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} {p : Aiur.Generic.Pattern F} {sh : RetShape}
    {env : List (String × RetShape)} {locals bs : Environment F Nat} {v : SourceValue F}
    (hsf : sh.isSafe = true) (hEnv : EnvShapeSafe d h env locals)
    (hv : ValShapeSafe d h sh v) (hm : world.matchPattern types h p v = .ok (some bs)) :
    EnvShapeSafe d h
      (((patGuaranteedBinds p).map fun nm => (nm, .safe)) ++
        env.map fun (k, s) => (k, if s.isSafe then .safe else .unknown))
      (bs ++ locals) := by
  have hvNo := hv.toNoStreamOrD hsf
  intro x s u hlu hf
  rw [lookup_append_se, lookup_map_const_se] at hlu
  rw [find?_append_se] at hf
  cases hf1 : bs.find? (·.1 == x) with
  | some e =>
    rcases e with ⟨ex, eu⟩
    rw [hf1] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    have huNo := matchPatternWith_valNoStreamOrD hvNo hm (ex, eu) (List.mem_of_find?_eq_some hf1)
    by_cases hmem : ex ∈ patGuaranteedBinds p
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hlu; subst hlu; exact huNo
    · simp only [hmem, ↓reduceIte] at hlu
      rw [lookup_map_snd_se (fun s : RetShape => if s.isSafe then RetShape.safe else RetShape.unknown) env ex] at hlu
      cases h0 : env.lookup ex with
      | none => rw [h0] at hlu; cases hlu
      | some s0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        split
        · exact huNo
        · trivial
  | none =>
    rw [hf1] at hf
    by_cases hmem : x ∈ patGuaranteedBinds p
    · have hsome := patGuaranteedBinds_bound hm x hmem
      simp [hf1] at hsome
    · simp only [hmem, ↓reduceIte] at hlu
      rw [lookup_map_snd_se (fun s : RetShape => if s.isSafe then RetShape.safe else RetShape.unknown) env x] at hlu
      cases h0 : env.lookup x with
      | none => rw [h0] at hlu; cases hlu
      | some s0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        split
        · next hs0 => exact (hEnv x s0 u h0 hf).toNoStreamOrD hs0
        · trivial

omit [Field F] in
private theorem bindPatShape_fallback_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} {p : Aiur.Generic.Pattern F}
    {env : List (String × RetShape)} {locals bs : Environment F Nat} {v : SourceValue F}
    (hEnv : EnvShapeSafe d h env locals)
    (hm : world.matchPattern types h p v = .ok (some bs)) :
    EnvShapeSafe d h
      (if patSimple p then ((patSimpleNames p).map fun nm => (nm, .unknown)) ++ env else [])
      (bs ++ locals) := by
  split
  · next hsp =>
    intro x s u hlu hf
    rw [lookup_append_se, lookup_map_const_se] at hlu
    by_cases hmem : x ∈ patSimpleNames p
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hlu; subst hlu; trivial
    · simp only [hmem, ↓reduceIte] at hlu
      rw [find?_append_se] at hf
      cases hf1 : bs.find? (·.1 == x) with
      | some e =>
        have hme := List.mem_of_find?_eq_some hf1
        have hxe : e.1 = x := by simpa using List.find?_some hf1
        have hin := patSimple_mem_names hsp hm e hme
        rw [hxe] at hin
        exact False.elim (hmem hin)
      | none => rw [hf1] at hf; exact hEnv x s u hlu hf
  · intro _ _ _ hlu; simp [List.lookup] at hlu

end RetSafetyProof

section BindPatSound

variable {F : Type} [DecidableEq F]

mutual

private theorem bindPatShape_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} :
    ∀ {p : Aiur.Generic.Pattern F} {sh : RetShape} {env : List (String × RetShape)}
      {locals bs : Environment F Nat} {v : SourceValue F},
      EnvShapeSafe d h env locals →
      ValShapeSafe d h sh v →
      world.matchPattern types h p v = .ok (some bs) →
      EnvShapeSafe d h (bindPatShape p sh env) (bs ++ locals)
  | .literal x, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · have hbsNil : bs = [] := by
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        cases v with
        | field y =>
          by_cases hxy : x = y
          · simp [Aiur.Pattern.bindings, hxy] at hm; exact hm
          · simp [Aiur.Pattern.bindings, hxy] at hm
        | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
      subst hbsNil; exact hEnv
  | .wildcard, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · have hbsNil : bs = [] := by
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at hm
        exact hm.symm
      subst hbsNil; exact hEnv
  | .bind nm, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · have hbs : bs = [(nm, v)] := by
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at hm
        exact hm.symm
      subst hbs
      intro x s u hlu hf
      simp only [List.lookup] at hlu
      simp only [List.cons_append, List.nil_append, List.find?] at hf
      by_cases hxn : x = nm
      · subst hxn
        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hlu hf
        subst hlu hf; exact hv
      · have hbf1 : (x == nm) = false := beq_eq_false_iff_ne.mpr hxn
        have hbf2 : (nm == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxn)
        rw [hbf1] at hlu; rw [hbf2] at hf
        exact hEnv x s u hlu hf
  | .tuple ps, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · cases sh with
      | unknown | safe => exact bindPatShape_fallback_sound hEnv hm
      | tuple shs =>
        dsimp only
        split
        · obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp hv
          simp only [World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
          split at hm
          · simp at hm
          · rw [matchListWith_attach_se] at hm
            exact bindPatShapeList_sound hEnv hvs hm
        · exact bindPatShape_fallback_sound hEnv hm
  | .array ps, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · cases sh with
      | unknown | safe => exact bindPatShape_fallback_sound hEnv hm
      | tuple shs =>
        dsimp only
        split
        · obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp hv
          simp only [World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
          split at hm
          · simp at hm
          · rw [matchListWith_attach_se] at hm
            exact bindPatShapeList_sound hEnv hvs hm
        · exact bindPatShape_fallback_sound hEnv hm
  | .global _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .orElse _ _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .load _, sh, env, locals, bs, v, hEnv, hv, hm
  | .repeat _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .record _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .construct _ _ _, sh, env, locals, bs, v, hEnv, hv, hm
  | .constructAs _ _ _ _, sh, env, locals, bs, v, hEnv, hv, hm => by
    unfold bindPatShape
    split
    · next hsf => exact bindPatShape_safe_sound hsf hEnv hv hm
    · exact bindPatShape_fallback_sound hEnv hm

private theorem bindPatShapeList_sound {d : DataByteListDesc} {world : World F} {h : Heap F}
    {types : Types} :
    ∀ {ps : List (Aiur.Generic.Pattern F)} {shs : List RetShape}
      {env : List (String × RetShape)} {locals bs : Environment F Nat}
      {vs : List (SourceValue F)},
      EnvShapeSafe d h env locals →
      List.Forall₂ (ValShapeSafe d h) shs vs →
      matchListWith (fun q u => world.matchPattern types h q u) ps vs = .ok (some bs) →
      EnvShapeSafe d h (bindPatShapeList ps shs env) (bs ++ locals)
  | [], [], _, _, _, [], hEnv, .nil, hml => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
    subst hml; exact hEnv
  | [], _ :: _, _, _, _, _ :: _, _, .cons _ _, hml => by
    simp [matchListWith, pure, Except.pure] at hml
  | _ :: _, [], _, _, _, [], _, .nil, hml => by
    simp [matchListWith, pure, Except.pure] at hml
  | p :: ps, s :: shs, env, locals, bs, v :: vs, hEnv, .cons hhd htl, hml => by
    simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hml
    cases h1 : world.matchPattern types h p v with
    | error _ => rw [h1] at hml; cases hml
    | ok o1 =>
      rw [h1] at hml; dsimp only at hml
      cases o1 with
      | none => simp at hml
      | some b1 =>
        cases h2 : matchListWith (fun q u => world.matchPattern types h q u) ps vs with
        | error _ => rw [h2] at hml; cases hml
        | ok o2 =>
          rw [h2] at hml; dsimp only at hml
          cases o2 with
          | none => simp at hml
          | some b2 =>
            simp only [Except.ok.injEq, Option.some.injEq] at hml; subst hml
            have hRest := bindPatShapeList_sound hEnv htl h2
            have hAll := bindPatShape_sound hRest hhd h1
            simpa [bindPatShapeList, List.append_assoc] using hAll

end

end BindPatSound

section RetSafetyEval

variable {F : Type} [Field F] [DecidableEq F]

mutual

/-- Abstract return-shape evaluator over `Aiur.Generic.Expr F` under certificate `cert`. -/
def exprRetShape (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (types : Types)
    (env : List (String × RetShape)) : Aiur.Generic.Expr F → RetShape
  | .literal _ | .neg _ | .binary _ _ _ => .safe
  | .var x => (env.lookup x).getD .unknown
  | .global name (some t) =>
    match s.world.constant name (t.subst types) with
    | .ok pat =>
      match Consts.toExpr pat with
      | .ok body => if exprFieldOnly body then .safe else .unknown
      | .error _ => .unknown
    | .error _ => .unknown
  | .global _ none => .unknown
  | .tuple xs | .array xs => .tuple (exprRetShapeList s d cert types env xs)
  | .repeat x _ => if (exprRetShape s d cert types env x).isSafe then .safe else .unknown
  | .index x i | .project x i =>
    match exprRetShape s d cert types env x with
    | .safe => .safe
    | .tuple shs => shs.getD i .unknown
    | .unknown => .unknown
  | .slice x _ _ | .member x _ | .load x | .store x =>
    if (exprRetShape s d cert types env x).isSafe then .safe else .unknown
  | .builtin op xs =>
    match op, xs with
    | .ascribe _, [x] => exprRetShape s d cert types env x
    | .debug _, _ | .assertEq _, _ | .ptrEq, _ => .safe
    | _, _ => .unknown
  | .update _ xs =>
    if (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe else .unknown
  | .record head xs =>
    if enumNameSafeForNoD d (constructorName types head.type) &&
        (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe
    else .unknown
  | .construct nm targs _ xs =>
    if enumNameSafeForNoD d (instanceName types nm targs) &&
        (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe
    else .unknown
  | .constructAs _ t _ xs =>
    if enumNameSafeForNoD d (constructorName types t) &&
        (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe
    else .unknown
  | .hint t _ _ => if coreTyFieldOnly (t.subst types).toCore then .safe else .unknown
  | .letValue pat rhs body =>
    let rSh := exprRetShape s d cert types env rhs
    exprRetShape s d cert types (bindPatShape pat rSh env) body
  | .matchValue scrut arms =>
    let sSh := exprRetShape s d cert types env scrut
    exprRetShapeArms s d cert types env sSh arms
  | .call nm targs xs =>
    let callee := instanceName types nm targs
    match cert.lookup callee with
    | some (.uncond sh) => sh
    | some .cond =>
      if (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe else .unknown
    | some (.both sh) =>
      if (exprRetShapeList s d cert types env xs).all RetShape.isSafe then .safe else sh
    | some .none => .unknown
    | none =>
      if !InlineFuseProof.isProgQName callee && (s.program.sourceFunction? callee).isNone then
        match s.tables.findMap? callee with
        | some m => if coreTyFieldOnly m.result then .safe else .unknown
        | none => .unknown
      else .unknown
  | .control _ _ => .unknown

def exprRetShapeList (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (types : Types)
    (env : List (String × RetShape)) : List (Aiur.Generic.Expr F) → List RetShape
  | [] => []
  | x :: xs => exprRetShape s d cert types env x :: exprRetShapeList s d cert types env xs

def exprRetShapeArms (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (types : Types)
    (env : List (String × RetShape)) (sSh : RetShape) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → RetShape
  | [] => .safe
  | (pat, body) :: rest =>
    let bSh := exprRetShape s d cert types (bindPatShape pat sSh env) body
    match rest with
    | [] => bSh
    | _ :: _ => bSh.meet (exprRetShapeArms s d cert types env sSh rest)

end

def checkRetSafetyUncond (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (sh : RetShape) : Bool :=
  match s.program.sourceFunction? nm with
  | some sfn =>
    Blake3Spec.hasNoControl sfn.body &&
    let initEnv := sfn.params.map fun (p, t) =>
      (p, if coreTyFieldOnly t then .safe else .unknown)
    (exprRetShape s d cert sfn.types initEnv sfn.body).le sh
  | none =>
    match s.tables.findMap? nm with
    | some m => coreTyFieldOnly m.result && RetShape.safe.le sh
    | none => false

def checkRetSafetyCond (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) : Bool :=
  match s.program.sourceFunction? nm with
  | some sfn =>
    Blake3Spec.hasNoControl sfn.body &&
    let initEnv := sfn.params.map fun (p, _) => (p, .safe)
    (exprRetShape s d cert sfn.types initEnv sfn.body).isSafe
  | none =>
    match s.tables.findMap? nm with
    | some m => coreTyFieldOnly m.result
    | none => false

/-- Decidable return-safety certificate checker: verifies that every `(nm, rs) ∈ cert` is
soundly justified by either its source function body or a field-only precommitted map. -/
def checkRetSafetyEntry (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (rs : RetSafety) : Bool :=
  match rs with
  | .none => false
  | .uncond sh => checkRetSafetyUncond s d cert nm sh
  | .cond => checkRetSafetyCond s d cert nm
  | .both sh => checkRetSafetyUncond s d cert nm sh && checkRetSafetyCond s d cert nm

def checkRetSafetyMap (s : Generic.Source F) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) : Bool :=
  cert.all fun (nm, rs) => checkRetSafetyEntry s d cert nm rs

omit [Field F] [DecidableEq F] in
private theorem lookup_mem_se {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases hka : k = a
    · subst hka; simp at h; subst h; exact List.mem_cons_self
    · have hbf : (k == a) = false := beq_eq_false_iff_ne.mpr hka
      rw [hbf] at h
      exact List.mem_cons_of_mem _ (ih h)

omit [Field F] [DecidableEq F] in
private theorem valNoStreamOrD_updateReplace {d : DataByteListDesc} {h : Heap F} {types : Types} :
    ∀ (path : UpdatePath) {b rep r : SourceValue F},
      ValNoStreamOrD d h b → ValNoStreamOrD d h rep →
      Update.replace types path b rep = some r → ValNoStreamOrD d h r
  | [], _, _, _, _, hrep, hu => by
    simp only [Update.replace, Option.some.injEq] at hu; subst hu; exact hrep
  | step :: rest, b, rep, r, hb, hrep, hu => by
    simp only [Update.replace, bind, Option.bind, pure] at hu
    cases hup : Update.unpack types step b with
    | none => rw [hup] at hu; cases hu
    | some xs =>
      rw [hup] at hu; dsimp only at hu
      cases hm : (xs.zipIdx 0).mapM (fun (val, idx) =>
          if idx == step.position then Update.replace types rest val rep else some val) with
      | none => rw [hm] at hu; cases hu
      | some out =>
        rw [hm] at hu; simp only [Option.some.injEq] at hu; subst hu
        have hxsSafe : ∀ x ∈ xs, ValNoStreamOrD d h x := by
          cases hown : step.owner with
          | none =>
            cases b with
            | tuple vs =>
              simp only [Update.unpack, hown] at hup
              split at hup
              · simp only [Option.some.injEq] at hup; subst hup; exact hb.tuple_inv
              · cases hup
            | field _ | ptr _ _ | construct _ _ _ => simp [Update.unpack, hown] at hup
          | some ty =>
            cases b with
            | construct _ _ vs =>
              simp only [Update.unpack, hown] at hup
              split at hup
              · simp only [Option.some.injEq] at hup; subst hup; exact hb.construct_inv.2.2
              · cases hup
            | field _ | ptr _ _ | tuple _ => simp [Update.unpack, hown] at hup
        have houtSafe : ∀ (off : Nat) {l ys : List (SourceValue F)},
            (∀ x ∈ l, ValNoStreamOrD d h x) →
            (l.zipIdx off).mapM (fun (val, idx) =>
              if idx == step.position then Update.replace types rest val rep else some val) = some ys →
            ∀ y ∈ ys, ValNoStreamOrD d h y := by
          intro off l
          induction l generalizing off with
          | nil =>
            intro ys _ h0; simp [List.zipIdx_nil, List.mapM_nil, pure] at h0; subst h0
            intro _ hy; cases hy
          | cons a tl ih =>
            intro ys hl h0
            simp only [List.zipIdx_cons, List.mapM_cons, bind, Option.bind, pure] at h0
            have ha := hl a List.mem_cons_self
            have htl := fun x hx => hl x (List.mem_cons_of_mem _ hx)
            by_cases hpos : off == step.position
            · simp only [hpos, ↓reduceIte] at h0
              cases hr1 : Update.replace types rest a rep with
              | none => rw [hr1] at h0; cases h0
              | some v' =>
                rw [hr1] at h0; dsimp only at h0
                cases hr2 : (tl.zipIdx (off + 1)).mapM (fun (val, idx) =>
                    if idx == step.position then Update.replace types rest val rep else some val) with
                | none => rw [hr2] at h0; cases h0
                | some rs =>
                  rw [hr2] at h0; simp only [Option.some.injEq] at h0; subst h0
                  intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact valNoStreamOrD_updateReplace rest ha hrep hr1
                  · exact ih (off + 1) htl hr2 y hy'
            · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h0
              cases hr2 : (tl.zipIdx (off + 1)).mapM (fun (val, idx) =>
                  if idx == step.position then Update.replace types rest val rep else some val) with
              | none => rw [hr2] at h0; cases h0
              | some rs =>
                rw [hr2] at h0; simp only [Option.some.injEq] at h0; subst h0
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ha
                · exact ih (off + 1) htl hr2 y hy'
        have hout := houtSafe 0 hxsSafe hm
        cases hown : step.owner with
        | none =>
          simpa [Update.pack, hown] using ValNoStreamOrD.tuple hout
        | some ty =>
          cases b with
          | construct en ctor vs =>
            simp only [Update.unpack, hown] at hup
            split at hup
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              have hbn := hb.construct_inv
              rw [hcond.1.1] at hbn
              simpa [Update.pack, hown] using
                ValNoStreamOrD.construct hbn.1 hbn.2.1 hout
            · cases hup
          | field _ | ptr _ _ | tuple _ => simp [Update.unpack, hown] at hup

omit [Field F] [DecidableEq F] in
private theorem valNoStreamOrD_updateValue {d : DataByteListDesc} {h : Heap F} {types : Types}
    {paths : List UpdatePath} {vs : List (SourceValue F)} {r : SourceValue F}
    (hvs : ∀ v ∈ vs, ValNoStreamOrD d h v) (hu : Update.value types paths vs = .ok r) :
    ValNoStreamOrD d h r := by
  cases vs with
  | nil => simp [Update.value] at hu
  | cons b reps =>
    simp only [Update.value] at hu
    cases hap : Update.apply types paths b reps with
    | none => rw [hap] at hu; cases hu
    | some res =>
      rw [hap] at hu; simp only [Except.ok.injEq] at hu; subst hu
      have aux : ∀ (ps : List UpdatePath) {b0 : SourceValue F} {rs : List (SourceValue F)}
          {out : SourceValue F},
          ValNoStreamOrD d h b0 → (∀ x ∈ rs, ValNoStreamOrD d h x) →
          Update.apply types ps b0 rs = some out → ValNoStreamOrD d h out := by
        intro ps; induction ps with
        | nil =>
          intro b0 rs out hb0 _ h0
          cases rs with
          | nil => simp only [Update.apply, Option.some.injEq] at h0; subst h0; exact hb0
          | cons _ _ => simp [Update.apply] at h0
        | cons p rest ih =>
          intro b0 rs out hb0 hrs h0
          cases rs with
          | nil => simp [Update.apply] at h0
          | cons u us =>
            simp only [Update.apply, bind, Option.bind] at h0
            cases hr1 : Update.replace types p b0 u with
            | none => rw [hr1] at h0; cases h0
            | some b1 =>
              rw [hr1] at h0; dsimp only at h0
              exact ih (valNoStreamOrD_updateReplace p hb0 (hrs u List.mem_cons_self) hr1)
                (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) h0
      exact aux paths (hvs b List.mem_cons_self) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) hap

private theorem evalExprN_constantExpr_eq {world : World F} {d0 : Nat} :
    ∀ (c0 : Constant F) {h0 h1 : Heap F} {r0 : SourceValue F},
      EvalExprN world d0 [] [] (constantExpr c0) h0 r0 h1 →
      r0 = c0.toValue ∧ h1 = h0
  | .field x, _, _, _, he => by
    rw [constantExpr] at he; cases he; exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .ptr _ a, _, _, _, _ => Empty.elim a
  | .tuple cs, h0, h1, r0, he => by
    rw [constantExpr] at he
    cases he with | tuple ha =>
    have aux : ∀ {l : List (Constant F)} {h0 h1 : Heap F} {vs : List (SourceValue F)},
        (∀ c ∈ l, ∀ h0 h1 r0, EvalExprN world d0 [] [] (constantExpr c) h0 r0 h1 →
          r0 = c.toValue ∧ h1 = h0) →
        EvalArgsN world d0 [] [] (l.map constantExpr) h0 vs h1 →
        vs = l.map Constant.toValue ∧ h1 = h0 := by
      intro l h0 h1 vs ih ha
      induction l generalizing h0 h1 vs with
      | nil => cases ha; exact ⟨rfl, rfl⟩
      | cons a rest ihr =>
        cases ha with | cons hh ht =>
        obtain ⟨rfl, rfl⟩ := ih a List.mem_cons_self _ _ _ hh
        obtain ⟨rfl, rfl⟩ := ihr (fun c hc => ih c (List.mem_cons_of_mem _ hc)) ht
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := aux (fun c hc _ _ _ hce =>
      have _ := List.sizeOf_lt_of_mem hc
      evalExprN_constantExpr_eq c hce) ha
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .construct n c' cs, h0, h1, r0, he => by
    rw [constantExpr] at he
    cases he with | construct ha =>
    have aux : ∀ {l : List (Constant F)} {h0 h1 : Heap F} {vs : List (SourceValue F)},
        (∀ c ∈ l, ∀ h0 h1 r0, EvalExprN world d0 [] [] (constantExpr c) h0 r0 h1 →
          r0 = c.toValue ∧ h1 = h0) →
        EvalArgsN world d0 [] [] (l.map constantExpr) h0 vs h1 →
        vs = l.map Constant.toValue ∧ h1 = h0 := by
      intro l h0 h1 vs ih ha
      induction l generalizing h0 h1 vs with
      | nil => cases ha; exact ⟨rfl, rfl⟩
      | cons a rest ihr =>
        cases ha with | cons hh ht =>
        obtain ⟨rfl, rfl⟩ := ih a List.mem_cons_self _ _ _ hh
        obtain ⟨rfl, rfl⟩ := ihr (fun c hc => ih c (List.mem_cons_of_mem _ hc)) ht
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := aux (fun c hc _ _ _ hce =>
      have _ := List.sizeOf_lt_of_mem hc
      evalExprN_constantExpr_eq c hce) ha
    exact ⟨by simp [Constant.toValue, Value.mapAddress, instanceName, Instance.symbol], rfl⟩
termination_by c0 => sizeOf c0
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hc
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_constantExpr :
    ∀ c0 : Constant F, Blake3Spec.hasNoControl (constantExpr c0) = true
  | .field _ => by rw [constantExpr]; rfl
  | .ptr _ a => Empty.elim a
  | .tuple cs => by
    rw [constantExpr]; simp only [Blake3Spec.hasNoControl]
    have aux : ∀ {l : List (Constant F)},
        (∀ c ∈ l, Blake3Spec.hasNoControl (constantExpr c) = true) →
        Blake3Spec.hasNoControlList (l.map constantExpr) = true := by
      intro l ih
      induction l with
      | nil => rfl
      | cons a _ ihr =>
        simp [Blake3Spec.hasNoControlList, ih a List.mem_cons_self,
          ihr fun c hc => ih c (List.mem_cons_of_mem _ hc)]
    exact aux fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      hasNoControl_constantExpr c
  | .construct _ _ cs => by
    rw [constantExpr]; simp only [Blake3Spec.hasNoControl]
    have aux : ∀ {l : List (Constant F)},
        (∀ c ∈ l, Blake3Spec.hasNoControl (constantExpr c) = true) →
        Blake3Spec.hasNoControlList (l.map constantExpr) = true := by
      intro l ih
      induction l with
      | nil => rfl
      | cons a _ ihr =>
        simp [Blake3Spec.hasNoControlList, ih a List.mem_cons_self,
          ihr fun c hc => ih c (List.mem_cons_of_mem _ hc)]
    exact aux fun c hc =>
      have _ := List.sizeOf_lt_of_mem hc
      hasNoControl_constantExpr c
termination_by c0 => sizeOf c0
decreasing_by
  all_goals simp_wf
  all_goals have _ := List.sizeOf_lt_of_mem hc
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem all_isSafe_valNoStreamOrD {d : DataByteListDesc} {h : Heap F}
    {ls : List RetShape} {us : List (SourceValue F)}
    (ha : ls.all RetShape.isSafe = true) (hfl : List.Forall₂ (ValShapeSafe d h) ls us) :
    ∀ u ∈ us, ValNoStreamOrD d h u := by
  induction hfl with
  | nil => intro _ hu; cases hu
  | cons hhd htl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hhd.toNoStreamOrD ha.1
    · exact ih ha.2 u hu'

omit [Field F] [DecidableEq F] in
private theorem forall₂_valShapeSafe_getD {d : DataByteListDesc} {h : Heap F}
    {ls : List RetShape} {us : List (SourceValue F)} {i : Nat} {u0 : SourceValue F}
    (hfl : List.Forall₂ (ValShapeSafe d h) ls us) (hi : us[i]? = some u0) :
    ValShapeSafe d h (ls.getD i .unknown) u0 := by
  induction hfl generalizing i with
  | nil => simp at hi
  | cons hhd htl ih =>
    cases i with
    | zero => simp at hi; subst hi; simpa [List.getD] using hhd
    | succ k => simpa [List.getD] using ih hi

omit [Field F] in
private theorem selectArm_retShape_of {s : Generic.Source F} {world : World F}
    {d : DataByteListDesc} {cert : List (String × RetSafety)} {types : Types}
    {env : List (String × RetShape)} {sSh : RetShape} {hmid : Heap F} {inp : SourceValue F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world types hmid inp arms = .ok (some (bs, body))) :
    ∃ p, world.matchPattern types hmid p inp = .ok (some bs) ∧
      ∀ {h' : Heap F} {r : SourceValue F},
        ValShapeSafe d h' (exprRetShape s d cert types (bindPatShape p sSh env) body) r →
        ValShapeSafe d h' (exprRetShapeArms s d cert types env sSh arms) r := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | cons arm rest ih =>
    rcases arm with ⟨p0, b0⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure] at hsel
    cases hm0 : world.matchPattern types hmid p0 inp with
    | error _ => rw [hm0] at hsel; cases hsel
    | ok o0 =>
      rw [hm0] at hsel
      cases o0 with
      | some bs0 =>
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        refine ⟨p0, hm0, fun hcur => ?_⟩
        cases rest with
        | nil => exact hcur
        | cons _ _ => exact hcur.of_le (RetShape.le_meet_left _ _)
      | none =>
        cases rest with
        | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
        | cons a1 rest1 =>
          obtain ⟨p, hmp, hof⟩ := ih hsel
          exact ⟨p, hmp, fun hcur => (hof hcur).of_le (RetShape.le_meet_right _ _)⟩

mutual

private theorem evalExprN_ret_shape_aux {s : Generic.Source F} {world : World F}
    {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (haux : InlineFuseProof.SameAuxWorld world s.world)
    (hMapSub : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      world.prepare nm args = .ok res → s.world.prepare nm args = .ok res)
    (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args h r h'},
      EvalFnN world d' nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r)) :
    ∀ {types env locals e h r h'},
      EnvShapeSafe d h env locals →
      EvalExprN world depth types locals e h r h' →
      ValShapeSafe d h' (exprRetShape s d cert types env e) r
  | _, _, _, _, _, _, _, _, .literal => ValNoStreamOrD.field _
  | _, env, _, .var x, _, _, _, hEnv, .var hfind => by
    simp only [exprRetShape]
    cases hlu : env.lookup x with
    | none => trivial
    | some sh => exact hEnv x sh _ hlu hfind
  | _, _, _, _, _, _, _, _, .global hlu hint hev => by
    rw [haux.constant_eq] at hlu
    simp only [exprRetShape, hlu, hint]
    split
    · next hfo => exact evalExprN_exprFieldOnly_safe (d := d) hfo hev
    · trivial
  | _, _, _, _, _, _, _, hEnv, .tuple hargs => by
    simp only [exprRetShape]
    exact ValShapeSafeList_iff_forall₂.mpr (evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs)
  | _, _, _, _, _, _, _, hEnv, .array hargs => by
    simp only [exprRetShape]
    exact ValShapeSafeList_iff_forall₂.mpr (evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs)
  | _, _, _, .repeat _ len, _, _, _, hEnv, .repeat hv => by
    simp only [exprRetShape]
    split
    · next hsf =>
      have h1 := (evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv).toNoStreamOrD hsf
      refine ValNoStreamOrD.tuple fun u hu => ?_
      rw [List.mem_replicate] at hu; exact hu.2 ▸ h1
    · trivial
  | types, env, _, .index e0 idx, _, _, _, hEnv, .index hv hproj => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    cases hsh : exprRetShape s d cert types env e0 with
    | unknown => trivial
    | safe =>
      rw [hsh] at h1
      cases h1 with
      | @tuple vs hvs =>
        simp only [projectValue, pure, Except.pure] at hproj
        cases hg : vs[idx]? with
        | none => rw [hg] at hproj; cases hproj
        | some u =>
          rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
          exact hvs u (List.mem_of_getElem? hg)
      | field _ | ptr _ _ _ _ | construct _ _ _ => simp [projectValue] at hproj
    | tuple shs =>
      rw [hsh] at h1
      obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp h1
      simp only [projectValue, pure, Except.pure] at hproj
      cases hg : vs[idx]? with
      | none => rw [hg] at hproj; cases hproj
      | some u =>
        rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
        exact forall₂_valShapeSafe_getD hvs hg
  | types, env, _, .project e0 idx, _, _, _, hEnv, .project hv hproj => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    cases hsh : exprRetShape s d cert types env e0 with
    | unknown => trivial
    | safe =>
      rw [hsh] at h1
      cases h1 with
      | @tuple vs hvs =>
        simp only [projectValue, pure, Except.pure] at hproj
        cases hg : vs[idx]? with
        | none => rw [hg] at hproj; cases hproj
        | some u =>
          rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
          exact hvs u (List.mem_of_getElem? hg)
      | field _ | ptr _ _ _ _ | construct _ _ _ => simp [projectValue] at hproj
    | tuple shs =>
      rw [hsh] at h1
      obtain ⟨vs, rfl, hvs⟩ := ValShapeSafe_tuple_iff.mp h1
      simp only [projectValue, pure, Except.pure] at hproj
      cases hg : vs[idx]? with
      | none => rw [hg] at hproj; cases hproj
      | some u =>
        rw [hg] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
        exact forall₂_valShapeSafe_getD hvs hg
  | _, _, _, _, _, _, _, hEnv, .slice hv hsl => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf =>
      have hno := h1.toNoStreamOrD hsf
      cases hno with
      | @tuple vs hvs =>
        simp only [sliceValue, pure, Except.pure] at hsl
        split at hsl
        · cases hsl
        · simp only [bind, Except.bind, Except.ok.injEq] at hsl; subst hsl
          exact ValNoStreamOrD.tuple fun u hu => hvs u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
      | field _ | ptr _ _ _ _ | construct _ _ _ => simp [sliceValue] at hsl
    · trivial
  | _, _, _, .member _ field, _, _, _, hEnv, .member hv hmem => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf =>
      have hno := h1.toNoStreamOrD hsf
      cases hno with
      | @construct _ _ vs _ _ hvs =>
        simp only [memberValue, pure, Except.pure] at hmem
        split at hmem
        · cases hmem
        · cases hg : vs[field.index]? with
          | none => rw [hg] at hmem; cases hmem
          | some u =>
            rw [hg] at hmem; simp only [bind, Except.bind, Except.ok.injEq] at hmem; subst hmem
            exact hvs u (List.mem_of_getElem? hg)
      | field _ | ptr _ _ _ _ | tuple _ => simp [memberValue] at hmem
    · trivial
  | _, _, _, _, _, _, _, hEnv, .load hv hload => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf => exact loadValue_valNoStreamOrD (h1.toNoStreamOrD hsf) hload
    · trivial
  | _, _, _, _, _, _, _, hEnv, .store hv => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    simp only [exprRetShape]
    split
    · next hsf =>
      have hno := h1.toNoStreamOrD hsf
      exact ValNoStreamOrD.ptr hno.type_noStreamOrD (by simp) rfl (hno.mono (Heap.Extends.snoc _ _))
    · trivial
  | _, _, _, _, _, _, _, _, .neg (input := inp) _ hop => by
    simp only [exprRetShape]
    cases inp <;> simp [evalNeg] at hop
    subst hop; exact ValNoStreamOrD.field _
  | _, _, _, .binary op _ _, _, _, _, _, .binary (x := vx) (y := vy) _ _ hop => by
    simp only [exprRetShape]
    cases vx <;> simp [evalBinOp] at hop
    cases vy <;> simp at hop
    cases op <;> simp at hop
    · subst hop; exact ValNoStreamOrD.field _
    · subst hop; exact ValNoStreamOrD.field _
    · subst hop; exact ValNoStreamOrD.field _
    · split at hop
      · cases hop
      · simp only [Except.ok.injEq] at hop; subst hop; exact ValNoStreamOrD.field _
  | _, _, _, .builtin op es, _, _, _, hEnv, .builtin (values := vs) hargs happ => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    cases op with
    | ascribe t =>
      cases es with
      | nil => cases hvs; simp [Builtin.apply] at happ
      | cons e0 erest =>
        cases erest with
        | nil =>
          cases hvs with | cons h1 ht =>
          cases ht
          simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
          simpa [exprRetShape, exprRetShapeList] using h1
        | cons _ _ =>
          cases hvs with | cons _ ht =>
          cases ht with | cons _ _ =>
          simp [Builtin.apply] at happ
    | debug l =>
      simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
      exact ValNoStreamOrD.tuple fun _ hu => by cases hu
    | assertEq a =>
      simp only [Builtin.apply] at happ
      cases vs with
      | nil => simp at happ
      | cons v1 r1 =>
        cases r1 with
        | nil => simp at happ
        | cons v2 r2 =>
          cases r2 with
          | cons _ _ => simp at happ
          | nil =>
            obtain ⟨_, _, rfl⟩ := evalAssertEq_ok.mp happ
            exact ValNoStreamOrD.tuple fun _ hu => by cases hu
    | ptrEq =>
      dsimp only [Builtin.ptrEqEval] at happ
      cases vs with
      | nil => simp at happ
      | cons a rest =>
        cases rest with
        | nil => simp at happ
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => simp at happ
          | nil =>
            cases a <;> cases b <;> simp at happ
            obtain ⟨_, _, _, hdisj⟩ := happ
            rcases hdisj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ValNoStreamOrD.field _
  | _, _, _, _, _, _, _, hEnv, .update hargs hu => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hall => exact valNoStreamOrD_updateValue (all_isSafe_valNoStreamOrD hall hvs) hu
    · trivial
  | _, _, _, .record head _, _, _, _, hEnv, .record (values := vs) hargs => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hc =>
      simp only [Bool.and_eq_true, enumNameSafeForNoD_iff] at hc
      have hsafe := all_isSafe_valNoStreamOrD hc.2 hvs
      refine ValNoStreamOrD.construct hc.1.2.2 hc.1.1 fun u hu => ?_
      simp only [RecordHead.order, List.mem_map] at hu
      obtain ⟨p, _, rfl⟩ := hu
      cases p with
      | none => exact ValNoStreamOrD.tuple fun _ hx => by cases hx
      | some i =>
        simp only [Option.bind_some]
        cases hg : vs[i]? with
        | none => exact ValNoStreamOrD.tuple fun _ hx => by cases hx
        | some v => exact hsafe v (List.mem_of_getElem? hg)
    · trivial
  | _, _, _, _, _, _, _, hEnv, .construct hargs => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hc =>
      simp only [Bool.and_eq_true, enumNameSafeForNoD_iff] at hc
      exact ValNoStreamOrD.construct hc.1.2.2 hc.1.1 (all_isSafe_valNoStreamOrD hc.2 hvs)
    · trivial
  | _, _, _, _, _, _, _, hEnv, .constructAs hargs => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    simp only [exprRetShape]
    split
    · next hc =>
      simp only [Bool.and_eq_true, enumNameSafeForNoD_iff] at hc
      exact ValNoStreamOrD.construct hc.1.2.2 hc.1.1 (all_isSafe_valNoStreamOrD hc.2 hvs)
    · trivial
  | types, _, _, .hint t _ _, _, _, _, _, .hint (witness := w) _ hty => by
    simp only [exprRetShape]
    split
    · next hfo =>
      rw [haux.typed_eq] at hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at hty
      have htyv : (Constant.toValue w : SourceValue F).type = (t.subst types).toCore := by
        simpa [Constant.toValue, Value.type_mapAddress] using hty.1
      exact valNoStreamOrD_of_type_fieldOnly (htyv ▸ hfo)
    · trivial
  | _, _, _, _, _, _, _, hEnv, .letValue hv hm hb => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hv
    have hEnv' := bindPatShape_sound (hEnv.mono hv.heap_extends) h1 hm
    simp only [exprRetShape]
    exact evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv' hb
  | types, env, _, .matchValue scrut arms, _, _, _, hEnv, .matchValue hs hsel hb => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hs
    have hEnvM := hEnv.mono hs.heap_extends
    obtain ⟨p, hm, hof⟩ := selectArm_retShape_of (s := s) (world := world) (d := d) (cert := cert)
      (env := env) (sSh := exprRetShape s d cert types env scrut) hsel
    have hbSafe := evalExprN_ret_shape_aux haux hMapSub depth ihFn (bindPatShape_sound hEnvM h1 hm) hb
    simpa [exprRetShape] using hof hbSafe
  | types, _, _, .call nm targs _, _, _, _, hEnv, .call hlt hargs hcal => by
    have hvs := evalArgsN_ret_shape_aux haux hMapSub depth ihFn hEnv hargs
    have ⟨hUncond, hCond⟩ := ihFn _ hlt hcal
    simp only [exprRetShape]
    cases hlu : cert.lookup (instanceName types nm targs) with
    | some rs =>
      cases rs with
      | none => trivial
      | uncond sh => exact hUncond sh (Or.inl hlu)
      | cond =>
        dsimp only
        split
        · next hall => exact hCond (Or.inl hlu) (all_isSafe_valNoStreamOrD hall hvs)
        · trivial
      | both sh =>
        dsimp only
        split
        · next hall => exact hCond (Or.inr ⟨sh, hlu⟩) (all_isSafe_valNoStreamOrD hall hvs)
        · exact hUncond sh (Or.inr hlu)
    | none =>
      dsimp only
      split
      · next hnoFn =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnoFn
        cases hmap : s.tables.findMap? (instanceName types nm targs) with
        | none => trivial
        | some m =>
          dsimp only
          split
          · next hfo =>
            cases hcal with
            | intro hprep hbody =>
              have hprepS := hMapSub _ _ _ hnoFn.1 hprep
              simp only [Source.world, sourceWorld, Option.isNone_iff_eq_none.mp hnoFn.2,
                bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables _ _ with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS
                simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
                rw [hmap, Option.some.injEq] at hm'; subst hm'
                obtain ⟨rfl, _⟩ := evalExprN_constantExpr_eq c hbody
                exact valNoStreamOrD_of_constant_fieldOnly hfo hcty
            | returned hprep hex =>
              have hprepS := hMapSub _ _ _ hnoFn.1 hprep
              simp only [Source.world, sourceWorld, Option.isNone_iff_eq_none.mp hnoFn.2,
                bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables _ _ with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS
                simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                exact False.elim (Blake3Spec.no_evalExit_of_noControl
                  (hasNoControl_constantExpr c) hex.toEvalExit)
          · trivial
      · trivial
  | _, _, _, _, _, _, _, _, .block _ => trivial
  | _, _, _, _, _, _, _, _, .blockExit _ => trivial

private theorem evalArgsN_ret_shape_aux {s : Generic.Source F} {world : World F}
    {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (haux : InlineFuseProof.SameAuxWorld world s.world)
    (hMapSub : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      world.prepare nm args = .ok res → s.world.prepare nm args = .ok res)
    (depth : Nat)
    (ihFn : ∀ d' < depth, ∀ {nm args h r h'},
      EvalFnN world d' nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r)) :
    ∀ {types env locals es h vs h'},
      EnvShapeSafe d h env locals →
      EvalArgsN world depth types locals es h vs h' →
      List.Forall₂ (ValShapeSafe d h') (exprRetShapeList s d cert types env es) vs
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, hEnv, .cons hh ht => by
    have h1 := evalExprN_ret_shape_aux haux hMapSub depth ihFn hEnv hh
    have h2 := evalArgsN_ret_shape_aux haux hMapSub depth ihFn (hEnv.mono hh.heap_extends) ht
    exact .cons (h1.mono ht.heap_extends) h2

end

/-- **Soundness of `checkRetSafetyMap` (`evalFnN_ret_shape`):**
If `checkRetSafetyMap s d cert = true`, then every `EvalFnN s.world depth` call to a certified
symbol honors its `RetSafety` specification (`uncond sh` or `cond`). -/
theorem evalFnN_ret_shape {s : Generic.Source F} {d : DataByteListDesc}
    {cert : List (String × RetSafety)} (hchk : checkRetSafetyMap s d cert = true) :
    ∀ (depth : Nat) {nm : String} {args : List (SourceValue F)} {h r h'},
      EvalFnN s.world depth nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r) := by
  have hall := List.all_eq_true.mp hchk
  have hEvalC := @evalExprN_constantExpr_eq F _ _ s.world
  have hNoCtrlC := @hasNoControl_constantExpr F
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro nm args h r h' ev
    constructor
    · intro sh hlu
      have hent : checkRetSafetyUncond s d cert nm sh = true := by
        rcases hlu with hlu | hlu
        · simpa [checkRetSafetyEntry] using hall (nm, .uncond sh) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkRetSafetyEntry, Bool.and_eq_true] at h
          exact h.1
      simp only [checkRetSafetyUncond] at hent
      cases hsf : s.program.sourceFunction? nm with
      | some sfn =>
        rw [hsf] at hent
        simp only [Bool.and_eq_true] at hent
        cases ev with
        | returned hprep hex =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨_, _, rfl⟩ := hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          · cases hprep
        | intro hprep hbody =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · next htywf =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            have hEnvInit : EnvShapeSafe d h
                (sfn.params.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown))
                ((sfn.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 hf0
              have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                  ps.map Prod.snd = vs.map Value.type →
                  (ps.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown)).lookup x = some s0 →
                  ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                  ValShapeSafe d h s0 u := by
                intro ps vs hts h1 h2
                induction ps generalizing vs with
                | nil => simp at h1
                | cons p rest ihp =>
                  rcases p with ⟨pn, pt⟩
                  cases vs with
                  | nil => simp at hts
                  | cons v vs' =>
                    simp only [List.map_cons, List.cons.injEq] at hts
                    simp only [List.map_cons, List.lookup] at h1
                    simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                    by_cases hxp : x = pn
                    · subst hxp
                      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                      subst h1 h2
                      split
                      · next hfo => exact valNoStreamOrD_of_type_fieldOnly (hts.1 ▸ hfo)
                      · trivial
                    · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                      have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                      rw [hbf1] at h1; rw [hbf2] at h2
                      exact ihp hts.2 h1 h2
              exact aux htywf.1 hlu0 hf0
            exact (evalExprN_ret_shape_aux (InlineFuseProof.SameAuxWorld.refl _) (fun _ _ _ _ h => h)
              depth (fun d' hd => ih d' hd) hEnvInit hbody).of_le hent.2
          · cases hprep
      | none =>
        rw [hsf] at hent
        cases hmap : s.tables.findMap? nm with
        | none => rw [hmap] at hent; cases hent
        | some m =>
          rw [hmap] at hent
          simp only [Bool.and_eq_true] at hent
          cases ev with
          | returned hprep hex =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨_, _, rfl⟩ := hprep
              exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
          | intro hprep hbody =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨rfl, rfl, rfl⟩ := hprep
              obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
              rw [hmap, Option.some.injEq] at hm'; subst hm'
              obtain ⟨rfl, _⟩ := hEvalC c hbody
              exact ValShapeSafe.of_le (a := .safe) hent.2
                (valNoStreamOrD_of_constant_fieldOnly hent.1 hcty)
    · intro hlu hArgsNo
      have hent : checkRetSafetyCond s d cert nm = true := by
        rcases hlu with hlu | ⟨sh, hlu⟩
        · simpa [checkRetSafetyEntry] using hall (nm, .cond) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkRetSafetyEntry, Bool.and_eq_true] at h
          exact h.2
      simp only [checkRetSafetyCond] at hent
      cases hsf : s.program.sourceFunction? nm with
      | some sfn =>
        rw [hsf] at hent
        simp only [Bool.and_eq_true] at hent
        cases ev with
        | returned hprep hex =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨_, _, rfl⟩ := hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          · cases hprep
        | intro hprep hbody =>
          simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
          split at hprep
          · next htywf =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            have hEnvInit : EnvShapeSafe d h
                (sfn.params.map fun (p, _) => (p, .safe))
                ((sfn.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 hf0
              have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                  (∀ a ∈ vs, ValNoStreamOrD d h a) →
                  (ps.map fun (p, _) => (p, RetShape.safe)).lookup x = some s0 →
                  ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                  ValShapeSafe d h s0 u := by
                intro ps vs hav h1 h2
                induction ps generalizing vs with
                | nil => simp at h1
                | cons p rest ihp =>
                  rcases p with ⟨pn, pt⟩
                  cases vs with
                  | nil => simp at h2
                  | cons v vs' =>
                    simp only [List.map_cons, List.lookup] at h1
                    simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                    by_cases hxp : x = pn
                    · subst hxp
                      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                      subst h1 h2
                      exact hav v List.mem_cons_self
                    · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                      have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                      rw [hbf1] at h1; rw [hbf2] at h2
                      exact ihp (fun a ha => hav a (List.mem_cons_of_mem _ ha)) h1 h2
              exact aux hArgsNo hlu0 hf0
            exact (evalExprN_ret_shape_aux (InlineFuseProof.SameAuxWorld.refl _) (fun _ _ _ _ h => h)
              depth (fun d' hd => ih d' hd) hEnvInit hbody).toNoStreamOrD hent.2
          · cases hprep
      | none =>
        rw [hsf] at hent
        cases hmap : s.tables.findMap? nm with
        | none => rw [hmap] at hent; cases hent
        | some m =>
          rw [hmap] at hent
          cases ev with
          | returned hprep hex =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨_, _, rfl⟩ := hprep
              exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
          | intro hprep hbody =>
            simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
            cases hlk : Aiur.lookupMap s.tables nm args with
            | error _ => rw [hlk] at hprep; cases hprep
            | ok c =>
              rw [hlk] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨rfl, rfl, rfl⟩ := hprep
              obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
              rw [hmap, Option.some.injEq] at hm'; subst hm'
              obtain ⟨rfl, _⟩ := hEvalC c hbody
              exact valNoStreamOrD_of_constant_fieldOnly hent hcty

/-- Convenience corollary: if `cert.lookup nm` is `.uncond sh` with `sh.isSafe = true` or `.cond`
(with `ValNoStreamOrD` args), then `ValNoStreamOrD d h' r`. -/
theorem evalFnN_ret_valNoStreamOrD {s : Generic.Source F} {d : DataByteListDesc}
    {cert : List (String × RetSafety)} (hchk : checkRetSafetyMap s d cert = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h r h'}
    (hArgsNo : ∀ a ∈ args, ValNoStreamOrD d h a)
    (hCert : match cert.lookup nm with
      | some (.uncond sh) => sh.isSafe = true
      | some .cond => True
      | some (.both _) => True
      | _ => False)
    (ev : EvalFnN s.world depth nm args h r h') :
    ValNoStreamOrD d h' r := by
  have ⟨hU, hC⟩ := evalFnN_ret_shape hchk depth ev
  cases hlu : cert.lookup nm with
  | none => rw [hlu] at hCert; exact False.elim hCert
  | some rs =>
    rw [hlu] at hCert
    cases rs with
    | none => exact False.elim hCert
    | uncond sh => exact (hU sh (Or.inl hlu)).toNoStreamOrD hCert
    | cond => exact hC (Or.inl hlu) hArgsNo
    | both sh => exact hC (Or.inr ⟨sh, hlu⟩) hArgsNo

/-- Total bounded-BFS discovery of reachable monomorphized symbols in `s.program` starting from
`seeds`, plus optimistic fixed-point computation of `RetSafety` (verified independently by
`checkRetSafetyMap`). -/
def collectReachableSymbols (s : Generic.Source F) (seeds : List String)
    (fuel : Nat := 256) : List String :=
  go fuel seeds []
where
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, nm :: rest, seen =>
      if seen.contains nm then go fuel rest seen
      else
        let seen' := nm :: seen
        let nexts := match s.program.sourceFunction? nm with
          | some sfn => (Generic.sourceCalls sfn.types sfn.body).map Instance.symbol
          | none => []
        go fuel (nexts ++ rest) seen'

mutual

def retShapeHasSafe : RetShape → Bool
  | .safe => true
  | .tuple shs => retShapeHasSafeList shs
  | .unknown => false

def retShapeHasSafeList : List RetShape → Bool
  | [] => false
  | s :: ss => retShapeHasSafe s || retShapeHasSafeList ss

end

def stepRetSafetyMap (s : Generic.Source F) (d : DataByteListDesc)
    (syms : List String) (cert : List (String × RetSafety)) : List (String × RetSafety) :=
  syms.filterMap fun nm =>
    match s.program.sourceFunction? nm with
    | some sfn =>
      if !Blake3Spec.hasNoControl sfn.body then none
      else
        let envU := sfn.params.map fun (p, t) =>
          (p, if coreTyFieldOnly t then .safe else .unknown)
        let shU := exprRetShape s d cert sfn.types envU sfn.body
        if shU.isSafe then some (nm, .uncond .safe)
        else
          let envC := sfn.params.map fun (p, _) => (p, .safe)
          let shC := exprRetShape s d cert sfn.types envC sfn.body
          if shC.isSafe && retShapeHasSafe shU then some (nm, .both shU)
          else if shC.isSafe then some (nm, .cond)
          else if retShapeHasSafe shU then some (nm, .uncond shU)
          else none
    | none =>
      match s.tables.findMap? nm with
      | some m => if coreTyFieldOnly m.result then some (nm, .uncond .safe) else none
      | none => none

def computeRetSafetyMap (s : Generic.Source F) (d : DataByteListDesc)
    (seeds : List String) (rounds : Nat := 16) : List (String × RetSafety) :=
  let syms := collectReachableSymbols s seeds
  let init := syms.map fun nm => (nm, RetSafety.uncond .safe)
  go rounds syms init
where
  go : Nat → List String → List (String × RetSafety) → List (String × RetSafety)
    | 0, _, cur => cur
    | n + 1, syms, cur => go n syms (stepRetSafetyMap s d syms cur)

def checkCombinedRetSafetyUncond (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (sh : RetShape) : Bool :=
  if InlineFuseProof.isProgQName nm then
    match fnsRun.find? (fun f => qualified f.name == nm) with
    | none => false
    | some f =>
      let bodyF := qualifyExprF F f.body
      Blake3Spec.hasNoControl bodyF &&
      let initEnv := f.params.map fun (p, _) => (p, RetShape.unknown)
      (exprRetShape s d cert [] initEnv bodyF).le sh
  else
    checkRetSafetyUncond s d cert nm sh

def checkCombinedRetSafetyCond (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) : Bool :=
  if InlineFuseProof.isProgQName nm then
    match fnsRun.find? (fun f => qualified f.name == nm) with
    | none => false
    | some f =>
      let bodyF := qualifyExprF F f.body
      Blake3Spec.hasNoControl bodyF &&
      let initEnv := f.params.map fun (p, _) => (p, RetShape.safe)
      (exprRetShape s d cert [] initEnv bodyF).isSafe
  else
    checkRetSafetyCond s d cert nm

/-- Combined return-safety certificate entry checker covering BOTH non-`Prog` library functions
in `s` AND `Prog::*` functions in `fnsRun` (e.g. the 21 non-`f13` bound functions and `_ixvm_*`
helpers such as `_ixvm_stream_to_D254`) under `unfusedWorldExcept skip s.world fnsRun`. -/
def checkCombinedRetSafetyEntry (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) (nm : String) (rs : RetSafety) : Bool :=
  match rs with
  | .none => false
  | .uncond sh => checkCombinedRetSafetyUncond s fnsRun d cert nm sh
  | .cond => checkCombinedRetSafetyCond s fnsRun d cert nm
  | .both sh =>
    checkCombinedRetSafetyUncond s fnsRun d cert nm sh &&
    checkCombinedRetSafetyCond s fnsRun d cert nm

def checkCombinedRetSafetyMap (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (cert : List (String × RetSafety)) : Bool :=
  decide (fnsRun.map (·.name)).Nodup &&
  cert.all fun (nm, rs) => checkCombinedRetSafetyEntry s fnsRun d cert nm rs

private theorem unfusedWorldExcept_prepare_nonProg_sub {skip : List String}
    {s : Generic.Source F} {fnsRun : List Fn}
    {nm : String} {args : List (SourceValue F)}
    {res : Types × Environment F Nat × Aiur.Generic.Expr F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (hprep : (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun).prepare nm args = .ok res) :
    s.world.prepare nm args = .ok res := by
  rw [InlineFuseDriverBridge.unfusedWorldExcept,
      InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args] at hprep
  exact (InlineFuseDriverBridge.worldSub_stripProgAndSkipWorld skip s.world).prepare_sub _ _ _ hprep

/-- **Combined Soundness of `checkCombinedRetSafetyMap` on `unfusedWorldExcept`:**
if `checkCombinedRetSafetyMap s fnsRun d cert = true`, every `EvalFnN (unfusedWorldExcept skip
s.world fnsRun) depth` call to any certified library OR `Prog::*` symbol honors its `RetSafety`
specification (`uncond sh` or `cond`). -/
theorem evalFnN_ret_shape_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn} {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (hchk : checkCombinedRetSafetyMap s fnsRun d cert = true) :
    ∀ (depth : Nat) {nm : String} {args : List (SourceValue F)} {h r h'},
      EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) depth nm args h r h' →
      (∀ sh, (cert.lookup nm = some (.uncond sh) ∨ cert.lookup nm = some (.both sh)) → ValShapeSafe d h' sh r) ∧
      ((cert.lookup nm = some .cond ∨ ∃ sh, cert.lookup nm = some (.both sh)) →
        (∀ a ∈ args, ValNoStreamOrD d h a) → ValNoStreamOrD d h' r) := by
  simp only [checkCombinedRetSafetyMap, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hnd, hallB⟩ := hchk
  have hall := List.all_eq_true.mp hallB
  set w := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  have haux : InlineFuseProof.SameAuxWorld w s.world :=
    InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
  have hMapSub : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      w.prepare nm args = .ok res → s.world.prepare nm args = .ok res :=
    fun _ _ _ hnp hprep => unfusedWorldExcept_prepare_nonProg_sub hnp hprep
  have hEvalC := @evalExprN_constantExpr_eq F _ _ w
  have hNoCtrlC := @hasNoControl_constantExpr F
  have hHasFns := InlineFuseProof.overlayWorld_hasFns
    (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world) hnd
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro nm args h r h' ev
    constructor
    · intro sh hlu
      have hent : checkCombinedRetSafetyUncond s fnsRun d cert nm sh = true := by
        rcases hlu with hlu | hlu
        · simpa [checkCombinedRetSafetyEntry] using hall (nm, .uncond sh) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkCombinedRetSafetyEntry, Bool.and_eq_true] at h
          exact h.1
      simp only [checkCombinedRetSafetyUncond] at hent
      cases hpr : InlineFuseProof.isProgQName nm with
      | true =>
        simp only [hpr, ↓reduceIte] at hent
        cases hf : fnsRun.find? (fun f => qualified f.name == nm) with
        | none => rw [hf] at hent; cases hent
        | some f =>
          rw [hf] at hent
          simp only [Bool.and_eq_true] at hent
          have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
          have hnmEq : qualified f.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
          have hwf : WorldHasFn w nm (f.params.map Prod.fst) (qualifyExprF F f.body) :=
            hnmEq ▸ hHasFns f hfMem
          cases ev with
          | returned hprep hex =>
            obtain ⟨_, _, _, rfl⟩ := hwf args _ _ _ hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          | intro hprep hbody =>
            obtain ⟨rfl, _, rfl, rfl⟩ := hwf args _ _ _ hprep
            have hEnvInit : EnvShapeSafe d h
                (f.params.map fun (p, _) => (p, RetShape.unknown))
                ((f.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 _
              have hs0 : s0 = .unknown := by
                have hmem := lookup_mem_se hlu0
                simp only [List.mem_map] at hmem
                obtain ⟨_, _, hp⟩ := hmem
                exact (Prod.mk.inj hp).2.symm
              subst hs0; trivial
            exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).of_le hent.2
      | false =>
        simp only [hpr, Bool.false_eq_true, ↓reduceIte, checkRetSafetyUncond] at hent
        cases hsf : s.program.sourceFunction? nm with
        | some sfn =>
          rw [hsf] at hent
          simp only [Bool.and_eq_true] at hent
          cases ev with
          | returned hprep hex =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨_, _, rfl⟩ := hprepS
              exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
            · cases hprepS
          | intro hprep hbody =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · next htywf =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨rfl, rfl, rfl⟩ := hprepS
              have hEnvInit : EnvShapeSafe d h
                  (sfn.params.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown))
                  ((sfn.params.map Prod.fst).zip args) := by
                intro x s0 u hlu0 hf0
                have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                    ps.map Prod.snd = vs.map Value.type →
                    (ps.map fun (p, t) => (p, if coreTyFieldOnly t then .safe else .unknown)).lookup x = some s0 →
                    ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                    ValShapeSafe d h s0 u := by
                  intro ps vs hts h1 h2
                  induction ps generalizing vs with
                  | nil => simp at h1
                  | cons p rest ihp =>
                    rcases p with ⟨pn, pt⟩
                    cases vs with
                    | nil => simp at hts
                    | cons v vs' =>
                      simp only [List.map_cons, List.cons.injEq] at hts
                      simp only [List.map_cons, List.lookup] at h1
                      simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                      by_cases hxp : x = pn
                      · subst hxp
                        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                        subst h1 h2
                        split
                        · next hfo => exact valNoStreamOrD_of_type_fieldOnly (hts.1 ▸ hfo)
                        · trivial
                      · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                        have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                        rw [hbf1] at h1; rw [hbf2] at h2
                        exact ihp hts.2 h1 h2
                exact aux htywf.1 hlu0 hf0
              exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).of_le hent.2
            · cases hprepS
        | none =>
          rw [hsf] at hent
          cases hmap : s.tables.findMap? nm with
          | none => rw [hmap] at hent; cases hent
          | some m =>
            rw [hmap] at hent
            simp only [Bool.and_eq_true] at hent
            cases ev with
            | returned hprep hex =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨_, _, rfl⟩ := hprepS
                exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
            | intro hprep hbody =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
                rw [hmap, Option.some.injEq] at hm'; subst hm'
                obtain ⟨rfl, _⟩ := hEvalC c hbody
                exact ValShapeSafe.of_le (a := .safe) hent.2
                  (valNoStreamOrD_of_constant_fieldOnly hent.1 hcty)
    · intro hlu hArgsNo
      have hent : checkCombinedRetSafetyCond s fnsRun d cert nm = true := by
        rcases hlu with hlu | ⟨sh, hlu⟩
        · simpa [checkCombinedRetSafetyEntry] using hall (nm, .cond) (lookup_mem_se hlu)
        · have h := hall (nm, .both sh) (lookup_mem_se hlu)
          simp only [checkCombinedRetSafetyEntry, Bool.and_eq_true] at h
          exact h.2
      simp only [checkCombinedRetSafetyCond] at hent
      cases hpr : InlineFuseProof.isProgQName nm with
      | true =>
        simp only [hpr, ↓reduceIte] at hent
        cases hf : fnsRun.find? (fun f => qualified f.name == nm) with
        | none => rw [hf] at hent; cases hent
        | some f =>
          rw [hf] at hent
          simp only [Bool.and_eq_true] at hent
          have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
          have hnmEq : qualified f.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
          have hwf : WorldHasFn w nm (f.params.map Prod.fst) (qualifyExprF F f.body) :=
            hnmEq ▸ hHasFns f hfMem
          cases ev with
          | returned hprep hex =>
            obtain ⟨_, _, _, rfl⟩ := hwf args _ _ _ hprep
            exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
          | intro hprep hbody =>
            obtain ⟨rfl, _, rfl, rfl⟩ := hwf args _ _ _ hprep
            have hEnvInit : EnvShapeSafe d h
                (f.params.map fun (p, _) => (p, RetShape.safe))
                ((f.params.map Prod.fst).zip args) := by
              intro x s0 u hlu0 hf0
              have aux : ∀ {ps : List (String × Lower.Ty)} {vs : List (SourceValue F)},
                  (∀ a ∈ vs, ValNoStreamOrD d h a) →
                  (ps.map fun (p, _) => (p, RetShape.safe)).lookup x = some s0 →
                  ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                  ValShapeSafe d h s0 u := by
                intro ps vs hav h1 h2
                induction ps generalizing vs with
                | nil => simp at h1
                | cons p rest ihp =>
                  rcases p with ⟨pn, pt⟩
                  cases vs with
                  | nil => simp at h2
                  | cons v vs' =>
                    simp only [List.map_cons, List.lookup] at h1
                    simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                    by_cases hxp : x = pn
                    · subst hxp
                      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                      subst h1 h2
                      exact hav v List.mem_cons_self
                    · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                      have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                      rw [hbf1] at h1; rw [hbf2] at h2
                      exact ihp (fun a ha => hav a (List.mem_cons_of_mem _ ha)) h1 h2
              exact aux hArgsNo hlu0 hf0
            exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).toNoStreamOrD hent.2
      | false =>
        simp only [hpr, Bool.false_eq_true, ↓reduceIte, checkRetSafetyCond] at hent
        cases hsf : s.program.sourceFunction? nm with
        | some sfn =>
          rw [hsf] at hent
          simp only [Bool.and_eq_true] at hent
          cases ev with
          | returned hprep hex =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨_, _, rfl⟩ := hprepS
              exact False.elim (Blake3Spec.no_evalExit_of_noControl hent.1 hex.toEvalExit)
            · cases hprepS
          | intro hprep hbody =>
            have hprepS := hMapSub nm args _ hpr hprep
            simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS
            split at hprepS
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
              obtain ⟨rfl, rfl, rfl⟩ := hprepS
              have hEnvInit : EnvShapeSafe d h
                  (sfn.params.map fun (p, _) => (p, .safe))
                  ((sfn.params.map Prod.fst).zip args) := by
                intro x s0 u hlu0 hf0
                have aux : ∀ {ps : List (String × Aiur.Ty)} {vs : List (SourceValue F)},
                    (∀ a ∈ vs, ValNoStreamOrD d h a) →
                    (ps.map fun (p, _) => (p, RetShape.safe)).lookup x = some s0 →
                    ((ps.map Prod.fst).zip vs).find? (·.1 == x) = some (x, u) →
                    ValShapeSafe d h s0 u := by
                  intro ps vs hav h1 h2
                  induction ps generalizing vs with
                  | nil => simp at h1
                  | cons p rest ihp =>
                    rcases p with ⟨pn, pt⟩
                    cases vs with
                    | nil => simp at h2
                    | cons v vs' =>
                      simp only [List.map_cons, List.lookup] at h1
                      simp only [List.map_cons, List.zip_cons_cons, List.find?] at h2
                      by_cases hxp : x = pn
                      · subst hxp
                        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h1 h2
                        subst h1 h2
                        exact hav v List.mem_cons_self
                      · have hbf1 : (x == pn) = false := beq_eq_false_iff_ne.mpr hxp
                        have hbf2 : (pn == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxp)
                        rw [hbf1] at h1; rw [hbf2] at h2
                        exact ihp (fun a ha => hav a (List.mem_cons_of_mem _ ha)) h1 h2
                exact aux hArgsNo hlu0 hf0
              exact (evalExprN_ret_shape_aux haux hMapSub depth (fun d' hd => ih d' hd) hEnvInit hbody).toNoStreamOrD hent.2
            · cases hprepS
        | none =>
          rw [hsf] at hent
          cases hmap : s.tables.findMap? nm with
          | none => rw [hmap] at hent; cases hent
          | some m =>
            rw [hmap] at hent
            cases ev with
            | returned hprep hex =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨_, _, rfl⟩ := hprepS
                exact False.elim (Blake3Spec.no_evalExit_of_noControl (hNoCtrlC c) hex.toEvalExit)
            | intro hprep hbody =>
              have hprepS := hMapSub nm args _ hpr hprep
              simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS
              cases hlk : Aiur.lookupMap s.tables nm args with
              | error _ => rw [hlk] at hprepS; cases hprepS
              | ok c =>
                rw [hlk] at hprepS; simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
                obtain ⟨rfl, rfl, rfl⟩ := hprepS
                obtain ⟨m', _, hm', _, _, _, _, hcty⟩ := Aiur.lookupMap_spec hlk
                rw [hmap, Option.some.injEq] at hm'; subst hm'
                obtain ⟨rfl, _⟩ := hEvalC c hbody
                exact valNoStreamOrD_of_constant_fieldOnly hent hcty

/-- Decidable predicate that `cert.lookup nm` certifies `ValNoStreamOrD` (either unconditionally
safe or safe on safe args). -/
def retCertGuaranteesNoD (cert : List (String × RetSafety)) (nm : String) : Bool :=
  match cert.lookup nm with
  | some (.uncond sh) => sh.isSafe
  | some .cond | some (.both _) => true
  | _ => false

theorem evalFnN_ret_valNoStreamOrD_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn} {d : DataByteListDesc} {cert : List (String × RetSafety)}
    (hchk : checkCombinedRetSafetyMap s fnsRun d cert = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h r h'}
    (hArgsNo : ∀ a ∈ args, ValNoStreamOrD d h a)
    (hCert : retCertGuaranteesNoD cert nm = true)
    (ev : EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) depth nm args h r h') :
    ValNoStreamOrD d h' r := by
  have ⟨hU, hC⟩ := evalFnN_ret_shape_unfusedWorldExcept hchk depth ev
  unfold retCertGuaranteesNoD at hCert
  cases hlu : cert.lookup nm with
  | none => rw [hlu] at hCert; cases hCert
  | some rs =>
    rw [hlu] at hCert
    cases rs with
    | none => cases hCert
    | uncond sh => exact (hU sh (Or.inl hlu)).toNoStreamOrD hCert
    | cond => exact hC (Or.inl hlu) hArgsNo
    | both sh => exact hC (Or.inr ⟨sh, hlu⟩) hArgsNo

/-- Total bounded-BFS discovery of reachable symbols across BOTH `fnsRun` (`Prog::*`) and
`s.program` (non-`Prog`), plus optimistic fixed-point computation of `RetSafety` verified
independently by `checkCombinedRetSafetyMap`. -/
def collectCombinedReachableSymbols (s : Generic.Source F) (fnsRun : List Fn)
    (seeds : List String) (fuel : Nat := 1024) : List String :=
  go fuel seeds []
where
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, nm :: rest, seen =>
      if seen.contains nm then go fuel rest seen
      else
        let seen' := nm :: seen
        let nexts :=
          if InlineFuseProof.isProgQName nm then
            match fnsRun.find? (fun f => qualified f.name == nm) with
            | some f => (Generic.sourceCalls [] (qualifyExprF F f.body)).map Instance.symbol
            | none => []
          else
            match s.program.sourceFunction? nm with
            | some sfn => (Generic.sourceCalls sfn.types sfn.body).map Instance.symbol
            | none => []
        go fuel (nexts ++ rest) seen'

def stepCombinedRetSafetyMap (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (syms : List String) (cert : List (String × RetSafety)) : List (String × RetSafety) :=
  syms.filterMap fun nm =>
    if InlineFuseProof.isProgQName nm then
      match fnsRun.find? (fun f => qualified f.name == nm) with
      | none => none
      | some f =>
        let bodyF := qualifyExprF F f.body
        if !Blake3Spec.hasNoControl bodyF then none
        else
          let envU := f.params.map fun (p, _) => (p, RetShape.unknown)
          let shU := exprRetShape s d cert [] envU bodyF
          if shU.isSafe then some (nm, .uncond .safe)
          else
            let envC := f.params.map fun (p, _) => (p, RetShape.safe)
            let shC := exprRetShape s d cert [] envC bodyF
            if shC.isSafe && retShapeHasSafe shU then some (nm, .both shU)
            else if shC.isSafe then some (nm, .cond)
            else if retShapeHasSafe shU then some (nm, .uncond shU)
            else none
    else
      match s.program.sourceFunction? nm with
      | some sfn =>
        if !Blake3Spec.hasNoControl sfn.body then none
        else
          let envU := sfn.params.map fun (p, t) =>
            (p, if coreTyFieldOnly t then .safe else .unknown)
          let shU := exprRetShape s d cert sfn.types envU sfn.body
          if shU.isSafe then some (nm, .uncond .safe)
          else
            let envC := sfn.params.map fun (p, _) => (p, .safe)
            let shC := exprRetShape s d cert sfn.types envC sfn.body
            if shC.isSafe && retShapeHasSafe shU then some (nm, .both shU)
            else if shC.isSafe then some (nm, .cond)
            else if retShapeHasSafe shU then some (nm, .uncond shU)
            else none
      | none =>
        match s.tables.findMap? nm with
        | some m => if coreTyFieldOnly m.result then some (nm, .uncond .safe) else none
        | none => none

def computeCombinedRetSafetyMap (s : Generic.Source F) (fnsRun : List Fn) (d : DataByteListDesc)
    (seeds : List String) (rounds : Nat := 16) : List (String × RetSafety) :=
  let syms := collectCombinedReachableSymbols s fnsRun seeds
  let init := syms.map fun nm => (nm, RetSafety.uncond .safe)
  go rounds syms init
where
  go : Nat → List String → List (String × RetSafety) → List (String × RetSafety)
    | 0, _, cur => cur
    | n + 1, syms, cur => go n syms (stepCombinedRetSafetyMap s fnsRun d syms cur)

end RetSafetyEval


end IxCC.AiurBackend.StreamElimBridge
