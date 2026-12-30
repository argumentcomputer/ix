import IxCCAiur.PartialEvalNonVacCore

set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalNonVac

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms pruneUnreachable)
open IxCC.AiurBackend.PartialEval
open IxCC.AiurBackend.PartialEvalProof
  (SameAuxWorld WorldHasFns WorldProvidesFn WorldProvidesFns WorldSub
   isProgQName isProgQName_qualified overlayWorld sameAuxWorld_overlayWorld
   qualified_inj find?_eq_of_nodup overlayWorld_hasFns overlayWorld_prepare_nonProg
   isSimplePat isCleanExpr isCleanList isCleanArms
   scopedExpr scopedList scopedArms NotPEGe SEnvNotPEGe SValNotPEGe SValListNotPEGe
   peExpr_syntax_props peExprList_syntax_props selectArmSVal_clean_and_scoped
   freshPat_props freshPat_matchPattern_sound matchPatSVal_sound matchPatSVal_notPEGe_aux
   selectArmSVal_sound lookup_ne_none_of_mem_map_fst map_fst_zip_eq svalListNotPEGe_iff_forall
   ValEq ValEqList valEqList_iff_forall₂ EnvValEq
   evalNeg_valEq evalBinOp_valEq projectValue_valEq sliceValue_valEq memberValue_valEq
   loadValue_valEq builtin_apply_valEq recordHead_order_valEq update_value_valEq
   matchPattern_valEq selectArm_valEq
   SValDenotes SValListDenotes EnvDenotes BindsDenote
   svalListDenotes_length_eq svalListDenotes_getElem?_some
   envDenotes_zip envDenotes_init instanceName_nil map_qualifyExpr_map_cast map_qualifyArms
   evalExprN_reifySVal_backward evalArgsN_reifySValList_backward
   find?_append_skip_of_binds_inRange find?_append_of_some
   EvalLetsN evalExprN_wrapLetsTail_inv evalLetsN_emitResidual_inv
   Arith56WorldSpec isCleanExpr_imp_isPlainExpr notPEGe_of_not_hasPEPrefix
   qualifyName_of_noDoubleColon callsAnyArms_of_mem mem_fns_of_mem_fnMap
   peFn_name peFn_params partialEvalFns_map_name)

/-! ## Section 3: Depth-Tracked `Arith56WorldSpecN` & Depth-Tracked `ValEq` Transfer -/

section DepthTrackedTransfer

variable {F : Type} [Field F] [DecidableEq F]

/-- Depth-bounded demand-guarded specification of the 9 pure arithmetic helpers folded by
`PartialEval.tryFoldHelperCall`. -/
structure Arith56WorldSpecN (fns : List Fn) (w : World F) (arithD : Nat) : Prop where
  check_u8 :
    (∃ f ∈ fns, callsAny ["check_u8"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 256 →
      EvalFnN w arithD (qualifyName "check_u8") [.field (k : F)] h (.tuple []) h
  check_u16 :
    (∃ f ∈ fns, callsAny ["check_u16"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 65536 →
      EvalFnN w arithD (qualifyName "check_u16") [.field (k : F)] h (.tuple []) h
  check_u24 :
    (∃ f ∈ fns, callsAny ["check_u24"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 16777216 →
      EvalFnN w arithD (qualifyName "check_u24") [.field (k : F)] h (.tuple []) h
  check_u56 :
    (∃ f ∈ fns, callsAny ["check_u56"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFnN w arithD (qualifyName "check_u56") [.field (k : F)] h (.tuple []) h
  sub_borrow_56 :
    (∃ f ∈ fns, callsAny ["sub_borrow_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → b < natLimit →
      EvalFnN w arithD (qualifyName "sub_borrow_56") [.field (a : F), .field (b : F)] h
        (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h
  split_32_24 :
    (∃ f ∈ fns, callsAny ["split_32_24"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFnN w arithD (qualifyName "split_32_24") [.field (k : F)] h
        (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h
  mul_56 :
    (∃ f ∈ fns, callsAny ["mul_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → b < natLimit → a * b < natLimit →
      EvalFnN w arithD (qualifyName "mul_56") [.field (a : F), .field (b : F)] h
        (.field ((a * b : Nat) : F)) h
  divmod_56 :
    (∃ f ∈ fns, callsAny ["divmod_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → 0 < b → b < natLimit →
      EvalFnN w arithD (qualifyName "divmod_56") [.field (a : F), .field (b : F)] h
        (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h
  fields_is_zero :
    (∃ f ∈ fns, callsAny ["Fields::is_zero"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFnN w arithD (qualifyName "Fields::is_zero") [.field (k : F)] h
        (.field ((if k == 0 then 1 else 0 : Nat) : F)) h

theorem Arith56WorldSpecN.lift_worldSub {fns : List Fn} {w1 w2 : World F} {arithD : Nat}
    (hsub : WorldSub w1 w2) (h : Arith56WorldSpecN fns w1 arithD) :
    Arith56WorldSpecN fns w2 arithD where
  check_u8 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u8 hc k hp hk)
  check_u16 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u16 hc k hp hk)
  check_u24 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u24 hc k hp hk)
  check_u56 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u56 hc k hp hk)
  sub_borrow_56 hc a b hp ha hb := evalFnN_of_worldSub hsub (h.sub_borrow_56 hc a b hp ha hb)
  split_32_24 hc k hp hk := evalFnN_of_worldSub hsub (h.split_32_24 hc k hp hk)
  mul_56 hc a b hp ha hb hm := evalFnN_of_worldSub hsub (h.mul_56 hc a b hp ha hb hm)
  divmod_56 hc a b hp ha hb1 hb2 := evalFnN_of_worldSub hsub (h.divmod_56 hc a b hp ha hb1 hb2)
  fields_is_zero hc k hp hk := evalFnN_of_worldSub hsub (h.fields_is_zero hc k hp hk)

theorem Arith56WorldSpec.lift_worldSub {fns : List Fn} {w1 w2 : World F}
    (hsub : WorldSub w1 w2) (h : Arith56WorldSpec fns w1) :
    Arith56WorldSpec fns w2 where
  check_u8 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u8 hc k hp hk)
  check_u16 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u16 hc k hp hk)
  check_u24 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u24 hc k hp hk)
  check_u56 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u56 hc k hp hk)
  sub_borrow_56 hc a b hp ha hb := PartialEvalProof.evalFn_of_worldSub hsub (h.sub_borrow_56 hc a b hp ha hb)
  split_32_24 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.split_32_24 hc k hp hk)
  mul_56 hc a b hp ha hb hm := PartialEvalProof.evalFn_of_worldSub hsub (h.mul_56 hc a b hp ha hb hm)
  divmod_56 hc a b hp ha hb1 hb2 := PartialEvalProof.evalFn_of_worldSub hsub (h.divmod_56 hc a b hp ha hb1 hb2)
  fields_is_zero hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.fields_is_zero hc k hp hk)

/-- Depth-tracked soundness of `PartialEval.tryFoldHelperCall`. -/
theorem tryFoldHelperCall_sound_N {fns : List Fn} {wOrig : World F} {arithD : Nat}
    (hspec : Arith56WorldSpecN fns wOrig arithD)
    {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {nm : String} {svArgs : List SVal} {vsOrig : List (SourceValue F)} {svRes : SVal}
    (hcalled : ∃ f ∈ fns, callsAny [nm] f.body = true)
    (hargs : SValListDenotes hOpt hOrig locOpt svArgs vsOrig)
    (hfold : tryFoldHelperCall nm svArgs = some svRes) :
    ∃ vRes,
      EvalFnN wOrig arithD (qualifyName nm) vsOrig hOrig vRes hOrig ∧
      SValDenotes hOpt hOrig locOpt svRes vRes := by
  unfold tryFoldHelperCall at hfold
  split at hfold
  · -- check_u8
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u8 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u16
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u16 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u24
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u24 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u56
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u56 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- sub_borrow_56
    rename_i a b; split at hfold
    · next hcond =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩; rcases hargs.2.1 with ⟨_, rfl⟩
            refine ⟨_, hspec.sub_borrow_56 hcalled a b hOrig hcond.1 hcond.2, ⟨_, rfl, ?_, ?_, trivial⟩⟩
            · exact ⟨by omega, rfl⟩
            · split <;> exact ⟨by unfold natLimit; omega, rfl⟩
    · cases hfold
  · -- split_32_24
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          refine ⟨_, hspec.split_32_24 hcalled k hOrig hk, ⟨_, rfl, ?_, ?_, trivial⟩⟩
          · exact ⟨by unfold natLimit at hk ⊢; omega, rfl⟩
          · exact ⟨by unfold natLimit at hk ⊢; omega, rfl⟩
    · cases hfold
  · -- mul_56
    rename_i a b; split at hfold
    · next hcond =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩; rcases hargs.2.1 with ⟨_, rfl⟩
            exact ⟨_, hspec.mul_56 hcalled a b hOrig hcond.1.1 hcond.1.2 hcond.2, ⟨hcond.2, rfl⟩⟩
    · cases hfold
  · -- divmod_56
    rename_i a b; split at hfold
    · next hcond =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩; rcases hargs.2.1 with ⟨_, rfl⟩
            refine ⟨_, hspec.divmod_56 hcalled a b hOrig hcond.1.1 hcond.1.2 hcond.2,
              ⟨_, rfl, ?_, ?_, trivial⟩⟩
            · exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self a b) hcond.1.1, rfl⟩
            · exact ⟨Nat.lt_trans (Nat.mod_lt a hcond.1.2) hcond.2, rfl⟩
    · cases hfold
  · -- Fields::is_zero
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          refine ⟨_, hspec.fields_is_zero hcalled k hOrig hk, ?_⟩
          by_cases hkz : (k == 0) = true <;> simp [SValDenotes, hkz, natLimit]
    · cases hfold
  · cases hfold

private theorem forall₂_replicate_local {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    (h : R a b) : ∀ n, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (forall₂_replicate_local h n)

/-! ### Explicit-Depth `EvalExprN` / `EvalExitN` Transfer Under `ValEq` -/

mutual

theorem evalExprN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExprN wOpt d types locOpt e hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExprN wOrig dOut types locOrig e hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, .literal =>
    ⟨_, _, .literal, by rw [ValEq]⟩
  | _, _, _, _, _, _, _, _, henv, .var hl =>
    let ⟨vOrig, hlOrig, hv⟩ := henv.find?_some hl
    ⟨vOrig, _, .var hlOrig, hv⟩
  | _, _, _, _, _, _, _, _, _, .global hl hi v =>
    let ⟨rOrig, hOrig2, ev', hr⟩ :=
      evalExprN_valEq_transfer_N haux hcall (EnvValEq.nil _ _ _) v
    ⟨rOrig, hOrig2, .global (by rw [← haux.constant_eq]; exact hl) hi ev', hr⟩
  | _, _, _, _, _, _, _, _, henv, .tuple xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨.tuple vsOrig, hOrig2, .tuple ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, henv, .array xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨.tuple vsOrig, hOrig2, .array ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, henv, .repeat x => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    refine ⟨.tuple (List.replicate _ vOrig), hOrig2, .repeat ev', ?_⟩
    rw [ValEq, valEqList_iff_forall₂]
    exact forall₂_replicate_local hv _
  | _, _, _, _, _, _, _, _, henv, .index x hp => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .index ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, henv, .slice x hs => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hs', hr⟩ := sliceValue_valEq hv hs
    exact ⟨rOrig, hOrig2, .slice ev' hs', hr⟩
  | _, _, _, _, _, _, _, _, henv, .builtin xs ha => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    obtain ⟨rOrig, ha', hr⟩ := builtin_apply_valEq hvs ha
    exact ⟨rOrig, hOrig2, .builtin ev' ha', hr⟩
  | _, _, _, _, _, _, _, _, henv, .update xs hu => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    obtain ⟨rOrig, hu', hr⟩ := update_value_valEq hvs hu
    exact ⟨rOrig, hOrig2, .update ev' hu', hr⟩
  | _, _, _, _, _, _, _, _, henv, .record xs => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    refine ⟨_, hOrig2, .record ev', ?_⟩
    rw [ValEq]
    exact ⟨rfl, rfl, recordHead_order_valEq _ hvs (by simp [ValEq, ValEqList])⟩
  | _, _, _, _, _, _, _, _, henv, .member x hm => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hm', hr⟩ := memberValue_valEq hv hm
    exact ⟨rOrig, hOrig2, .member ev' hm', hr⟩
  | _, _, _, _, _, _, _, _, henv, .construct xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨_, hOrig2, .construct ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, henv, .constructAs xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨_, hOrig2, .constructAs ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, henv, .project x hp => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .project ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, henv, .letValue v hm body => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq haux hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer_N haux hcall (hb.append henvM) body
    exact ⟨rOrig, hOrig2, .letValue evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .store v => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    refine ⟨.ptr inOrig.type hOrigM.length, hOrigM ++ [inOrig], .store evV, ?_⟩
    rw [ValEq]
    refine ⟨hin.type_eq, by simp, _, inOrig, by simp, by simp, rfl, rfl, ?_⟩
    exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.append_right _ _) (Nat.le_refl _) hin
  | _, _, _, _, _, _, _, _, henv, .load v hl => by
    obtain ⟨pOrig, hOrig2, evV, hp⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨rOrig, hlOrig, hr⟩ := loadValue_valEq hp hl
    exact ⟨rOrig, hOrig2, .load evV hlOrig, hr⟩
  | _, _, _, _, _, _, _, _, henv, .hint k ht => by
    obtain ⟨_, hOrig2, evK, _⟩ := evalExprN_valEq_transfer_N haux hcall henv k
    exact ⟨_, hOrig2, .hint evK (by rw [← haux.typed_eq]; exact ht),
      ValEq.refl_of_pointerFree (Constant.toValue_pointerFree _)⟩
  | _, _, _, _, _, _, _, _, henv, .neg v hop => by
    obtain ⟨inOrig, hOrig2, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨hop', hr⟩ := evalNeg_valEq hin hop
    exact ⟨_, hOrig2, .neg evV hop', hr⟩
  | _, _, _, _, _, _, _, _, henv, .binary l r hop => by
    obtain ⟨xOrig, hOrigM, evL, hx⟩ := evalExprN_valEq_transfer_N haux hcall henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨yOrig, hOrig2, evR, hy⟩ := evalExprN_valEq_transfer_N haux hcall henvM r
    have hx2 := hx.mono_heaps r.heap_extends evR.heap_extends
    obtain ⟨hop', hr⟩ := evalBinOp_valEq hx2 hy hop
    exact ⟨_, hOrig2, .binary evL evR hop', hr⟩
  | _, _, _, _, _, _, _, _, henv, .call hlt xs cal => by
    obtain ⟨vsOrig, hOrigM, evArgs, hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    obtain ⟨dSub, rOrig, hOrig2, hltOut, evCal, hr⟩ := hcall hlt hvs cal
    exact ⟨rOrig, hOrig2, .call hltOut evArgs evCal, hr⟩
  | _, _, _, _, _, _, _, _, henv, .matchValue v hs br => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq haux hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer_N haux hcall (hb.append henvM) br
    exact ⟨rOrig, hOrig2, .matchValue evV hsOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .block b =>
    let ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer_N haux hcall henv b
    ⟨rOrig, hOrig2, .block evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .blockExit b =>
    let ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv b
    ⟨rOrig, hOrig2, .blockExit evB, hr⟩

theorem evalArgsN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {vsOpt : List (SourceValue F)},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsN wOpt d types locOpt es hOpt1 vsOpt hOpt2 →
      ∃ vsOrig hOrig2,
        EvalArgsN wOrig dOut types locOrig es hOrig1 vsOrig hOrig2 ∧
        ValEqList hOpt2 hOrig2 hOpt2.length vsOpt vsOrig
  | _, _, _, _, _, _, _, _, _, .nil =>
    ⟨[], _, .nil, by simp [ValEqList]⟩
  | _, _, _, _, _, _, _, _, henv, .cons hd tl => by
    obtain ⟨vOrig, hOrigM, evHd, hv⟩ := evalExprN_valEq_transfer_N haux hcall henv hd
    have henvM := henv.mono hd.heap_extends evHd.heap_extends hd.heap_extends.length_le
    obtain ⟨vsOrig, hOrig2, evTl, hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henvM tl
    have hv2 := hv.mono_heaps tl.heap_extends evTl.heap_extends
    exact ⟨vOrig :: vsOrig, hOrig2, .cons evHd evTl, by rw [ValEqList]; exact ⟨hv2, hvs⟩⟩

theorem evalExitN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExitN wOpt d types locOpt e hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExitN wOrig dOut types locOrig e hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, henv, .exit v =>
    let ⟨r, h, ev, hr⟩ := evalExprN_valEq_transfer_N haux hcall henv v; ⟨r, h, .exit ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .exitPayload v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .exitPayload ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromBlock hd b =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv b; ⟨r, h, .fromBlock hd ev, hr⟩
  | _, _, _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall (EnvValEq.nil _ _ _) v
    ⟨r, h, .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromTuple xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromTuple ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromArray xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromArray ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromRepeat v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromRepeat ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromIndex v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromIndex ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromSlice v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromSlice ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromBuiltin xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromBuiltin ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromUpdate xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromUpdate ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromRecord xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromRecord ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromMember v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromMember ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromConstruct xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromConstruct ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromConstructAs xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromConstructAs ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromProject v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromProject ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromLetValue v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromLetValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .letBody v hm b => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq haux hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer_N haux hcall (hb.append henvM) b
    exact ⟨rOrig, hOrig2, .letBody evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromStore v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromStore ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromLoad v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromLoad ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromHint v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromHint ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromNeg v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromNeg ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .binaryLeft v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .binaryLeft ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .binaryRight l r => by
    obtain ⟨_, hOrigM, evL, _⟩ := evalExprN_valEq_transfer_N haux hcall henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evR, hr⟩ := evalExitN_valEq_transfer_N haux hcall henvM r
    exact ⟨rOrig, hOrig2, .binaryRight evL evR, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromCall xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromCall ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromMatchValue v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromMatchValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .matchBody v hs b => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq haux hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer_N haux hcall (hb.append henvM) b
    exact ⟨rOrig, hOrig2, .matchBody evV hsOrig evB, hr⟩

theorem evalArgsExitN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsExitN wOpt d types locOpt es hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalArgsExitN wOrig dOut types locOrig es hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, henv, .head v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .head ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .tail hd tl => by
    obtain ⟨_, hOrigM, evHd, _⟩ := evalExprN_valEq_transfer_N haux hcall henv hd
    have henvM := henv.mono hd.heap_extends evHd.heap_extends hd.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evTl, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henvM tl
    exact ⟨rOrig, hOrig2, .tail evHd evTl, hr⟩

end

end DepthTrackedTransfer


end IxCC.AiurBackend.PartialEvalNonVac
