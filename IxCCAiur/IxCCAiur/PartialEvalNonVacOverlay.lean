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

/-! ## Section 2: Core-Type Soundness & Exact-Depth `overlayWorld` → Typed `wOrig` Lowering -/

section CoreTyping

variable {F : Type} [Field F] [DecidableEq F]

abbrev CoreTyEnv := List (String × Aiur.Ty)
abbrev CoreFnSigs := String → Option (List Aiur.Ty × Aiur.Ty)

/-- A runtime value has core type `t` and is `Generic.wellFormed` under `enums`. -/
def ValCoreOk (enums : String → Option Aiur.EnumDecl) (v : SourceValue F) (t : Aiur.Ty) : Prop :=
  v.type = t ∧ Generic.wellFormed enums v = true

/-- Every binding in `Γ` resolves in `loc` to a `ValCoreOk` value. -/
def EnvCoreOk (enums : String → Option Aiur.EnumDecl) (Γ : CoreTyEnv) (loc : Environment F Nat) :
    Prop :=
  ∀ x t, Γ.lookup x = some t → ∃ v, loc.find? (·.1 == x) = some (x, v) ∧ ValCoreOk enums v t

/-- Every allocated heap cell is `Generic.wellFormed` under `enums`. -/
def HeapWellFormed (enums : String → Option Aiur.EnumDecl) (h : Heap F) : Prop :=
  ∀ v ∈ h, Generic.wellFormed enums v = true

/-- World hint-typing check `w.typed` implies `ValCoreOk` on the lifted constant value. -/
def WorldTypedCoreOk (enums : String → Option Aiur.EnumDecl) (w : World F) : Prop :=
  ∀ (t : Aiur.Ty) (c : Constant F), w.typed t c = true → ValCoreOk enums c.toValue t

omit [Field F] [DecidableEq F] in
private theorem wellFormed_toValue (enums : String → Option Aiur.EnumDecl) :
    ∀ (v : Constant F),
      Generic.wellFormed enums (v.toValue : SourceValue F) = Generic.wellFormed enums v
  | .field _ => by simp [Constant.toValue, Value.mapAddress, Generic.wellFormed]
  | .ptr _ a => a.elim
  | .tuple xs => by
    simp only [Constant.toValue, Value.mapAddress, Generic.wellFormed, List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => by
      have _ : sizeOf x < sizeOf (Value.tuple xs) := by
        have := List.sizeOf_lt_of_mem hx; simp [Value.tuple.sizeOf_spec]; omega
      exact wellFormed_toValue enums x
  | .construct en c xs => by
    simp only [Constant.toValue, Value.mapAddress, Generic.wellFormed, List.map_map]
    have htyEq : xs.map (Value.type ∘ Value.mapAddress (Empty.elim : Empty → Nat)) =
        xs.map Value.type :=
      List.map_congr_left fun x _ => by simp [Value.type_mapAddress]
    have hwfEq : xs.map (Generic.wellFormed enums ∘ Value.mapAddress (Empty.elim : Empty → Nat)) =
        xs.map (Generic.wellFormed enums) :=
      List.map_congr_left fun x hx => by
        have _ : sizeOf x < sizeOf (Value.construct en c xs) := by
          have := List.sizeOf_lt_of_mem hx; simp [Value.construct.sizeOf_spec]; omega
        exact wellFormed_toValue enums x
    rw [htyEq, hwfEq]
termination_by v => sizeOf v

omit [Field F] in
/-- Every real `Generic.Source F` satisfies `WorldTypedCoreOk s.program.enum? s.world`. -/
theorem worldTypedCoreOk_of_source (s : Generic.Source F) :
    WorldTypedCoreOk s.program.enum? s.world := by
  intro t c ht
  simp only [Generic.Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
    decide_eq_true_eq] at ht
  refine ⟨?_, ?_⟩
  · simpa [Constant.toValue, Value.type_mapAddress] using ht.1
  · rw [wellFormed_toValue s.program.enum? c]; exact ht.2

omit [Field F] [DecidableEq F] in
theorem valCoreOk_zip_env {enums : String → Option Aiur.EnumDecl}
    {params : List (String × Aiur.Ty)} {args : List (SourceValue F)}
    (hargs : List.Forall₂ (ValCoreOk enums) args (params.map Prod.snd)) :
    EnvCoreOk enums params ((params.map Prod.fst).zip args) := by
  intro x t hl
  induction params generalizing args with
  | nil => simp [List.lookup] at hl
  | cons p ps ih =>
    cases args with
    | nil => cases hargs
    | cons a as =>
      rcases p with ⟨k, pt⟩
      cases hargs with
      | cons hhd htl =>
        simp only [List.lookup, List.map_cons, List.zip_cons_cons, List.find?_cons] at hl ⊢
        by_cases hkx : x = k
        · subst hkx
          simp only [beq_self_eq_true, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨a, rfl, hhd⟩
        · have hne1 : (x == k) = false := beq_false_of_ne hkx
          have hne2 : (k == x) = false := beq_false_of_ne (Ne.symm hkx)
          rw [hne1] at hl
          rw [hne2]
          exact ih htl hl

omit [Field F] [DecidableEq F] in
theorem valCoreOk_list_of_type_wf {enums : String → Option Aiur.EnumDecl}
    {ts : List Aiur.Ty} {args : List (SourceValue F)}
    (hty : args.map Value.type = ts)
    (hwf : ∀ a ∈ args, Generic.wellFormed enums a = true) :
    List.Forall₂ (ValCoreOk enums) args ts := by
  induction args generalizing ts with
  | nil => cases ts with | nil => exact .nil | cons _ _ => simp at hty
  | cons a as ih =>
    cases ts with
    | nil => simp at hty
    | cons t ts' =>
      simp only [List.map_cons, List.cons.injEq] at hty
      exact .cons ⟨hty.1, hwf a List.mem_cons_self⟩
        (ih hty.2 fun x hx => hwf x (List.mem_cons_of_mem _ hx))

omit [Field F] [DecidableEq F] in
theorem valCoreOk_list_map_type {enums : String → Option Aiur.EnumDecl}
    {args : List (SourceValue F)} {ts : List Aiur.Ty}
    (h : List.Forall₂ (ValCoreOk enums) args ts) :
    args.map Value.type = ts := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => simp [hhd.1, ih]

omit [Field F] [DecidableEq F] in
theorem valCoreOk_list_all_wf {enums : String → Option Aiur.EnumDecl}
    {args : List (SourceValue F)} {ts : List Aiur.Ty}
    (h : List.Forall₂ (ValCoreOk enums) args ts) :
    (args.map (Generic.wellFormed enums)).all id = true := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => simp [hhd.2, ih]

omit [Field F] [DecidableEq F] in
theorem envCoreOk_append {enums : String → Option Aiur.EnumDecl}
    {Δ Γ : CoreTyEnv} {bs loc : Environment F Nat}
    (hb : List.Forall₂ (fun p q => p.1 = q.1 ∧ ValCoreOk enums q.2 p.2) Δ bs)
    (hΓ : EnvCoreOk enums Γ loc) :
    EnvCoreOk enums (Δ ++ Γ) (bs ++ loc) := by
  intro x t hl
  induction hb with
  | nil => exact hΓ x t hl
  | @cons p q ps qs hhd _ ih =>
    rcases p with ⟨k1, t1⟩; rcases q with ⟨k2, v2⟩
    obtain ⟨rfl, hok⟩ := hhd
    simp only [List.cons_append, List.lookup, List.find?_cons] at hl ⊢
    by_cases hkx : x = k1
    · subst hkx
      simp only [beq_self_eq_true, Option.some.injEq] at hl ⊢
      subst hl
      exact ⟨v2, rfl, hok⟩
    · rw [beq_false_of_ne hkx] at hl
      rw [beq_false_of_ne (Ne.symm hkx)]
      exact ih hl

mutual

/-- Core-type judgement for simple patterns produced by `Lower`/`TypedLower`. -/
inductive PatCoreTy (enums : String → Option Aiur.EnumDecl) :
    Pat → Aiur.Ty → CoreTyEnv → Prop where
  | literal (n : Nat) : PatCoreTy enums (.literal n) .field []
  | wildcard (t : Aiur.Ty) : PatCoreTy enums .wildcard t []
  | bind (x : String) (t : Aiur.Ty) : PatCoreTy enums (.bind x) t [(x, t)]
  | tuple {ps : List Pat} {ts : List Aiur.Ty} {Δ : CoreTyEnv}
      (hps : PatCoreTyList enums ps ts Δ) :
      PatCoreTy enums (.tuple ps) (.tuple ts) Δ
  | array {ps : List Pat} {ts : List Aiur.Ty} {Δ : CoreTyEnv}
      (hps : PatCoreTyList enums ps ts Δ) :
      PatCoreTy enums (.array ps) (.tuple ts) Δ
  | construct {ty : Lower.Ty} {en c : String} {ps : List Pat}
      {decl : Aiur.EnumDecl} {ctor : Aiur.ConstructorDecl} {Δ : CoreTyEnv}
      (hty : ((qualifyTy ty).subst []).toCore = .enum en)
      (hen : enums en = some decl)
      (hctor : decl.constructors.find? (·.name == c) = some ctor)
      (hps : PatCoreTyList enums ps ctor.fields Δ) :
      PatCoreTy enums (.construct ty c ps) (.enum en) Δ

inductive PatCoreTyList (enums : String → Option Aiur.EnumDecl) :
    List Pat → List Aiur.Ty → CoreTyEnv → Prop where
  | nil : PatCoreTyList enums [] [] []
  | cons {p : Pat} {ps : List Pat} {t : Aiur.Ty} {ts : List Aiur.Ty} {Δ1 Δ2 : CoreTyEnv}
      (hd : PatCoreTy enums p t Δ1)
      (tl : PatCoreTyList enums ps ts Δ2) :
      PatCoreTyList enums (p :: ps) (t :: ts) (Δ1 ++ Δ2)

end

mutual

/-- Lightweight core-type judgement for lowered `Prog` expressions, sufficient to guarantee
exact `Value.type` and `Generic.wellFormed` preservation at every specialized and residual
call boundary without any 32-bit range-check overhead. -/
inductive CoreHasTy (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl) :
    CoreTyEnv → Expr → Aiur.Ty → Prop where
  | literal {Γ : CoreTyEnv} {n : Nat} : CoreHasTy sigs enums Γ (.literal n) .field
  | var {Γ : CoreTyEnv} {x : String} {t : Aiur.Ty} (hl : Γ.lookup x = some t) :
      CoreHasTy sigs enums Γ (.var x) t
  | tuple {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.tuple xs) (.tuple ts)
  | array {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.array xs) (.tuple ts)
  | «repeat» {Γ : CoreTyEnv} {x : Expr} {t : Aiur.Ty} {n : Nat}
      (hx : CoreHasTy sigs enums Γ x t) :
      CoreHasTy sigs enums Γ (.repeat x n) (.tuple (List.replicate n t))
  | index {Γ : CoreTyEnv} {x : Expr} {ts : List Aiur.Ty} {i : Nat} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x (.tuple ts)) (hi : ts[i]? = some t) :
      CoreHasTy sigs enums Γ (.index x i) t
  | project {Γ : CoreTyEnv} {x : Expr} {ts : List Aiur.Ty} {i : Nat} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x (.tuple ts)) (hi : ts[i]? = some t) :
      CoreHasTy sigs enums Γ (.project x i) t
  | slice {Γ : CoreTyEnv} {x : Expr} {ts : List Aiur.Ty} {s : Nat} {stop : Option Nat}
      (hx : CoreHasTy sigs enums Γ x (.tuple ts)) :
      CoreHasTy sigs enums Γ (.slice x s stop) (.tuple ((ts.drop s).take (stop.getD ts.length - s)))
  | construct {Γ : CoreTyEnv} {en c : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
      {decl : Aiur.EnumDecl} {ctor : Aiur.ConstructorDecl}
      (hen : enums (instanceName [] (qualifyName en) (targs.map (List.map qualifyTy))) = some decl)
      (hctor : decl.constructors.find? (·.name == c) = some ctor)
      (hxs : CoreHasTyList sigs enums Γ xs ctor.fields) :
      CoreHasTy sigs enums Γ (.construct en targs c xs)
        (.enum (instanceName [] (qualifyName en) (targs.map (List.map qualifyTy))))
  | store {Γ : CoreTyEnv} {x : Expr} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x t) :
      CoreHasTy sigs enums Γ (.store x) (.ptr t)
  | load {Γ : CoreTyEnv} {x : Expr} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x (.ptr t)) :
      CoreHasTy sigs enums Γ (.load x) t
  | hint {Γ : CoreTyEnv} {ty : Lower.Ty} {k : Expr} {tk : Aiur.Ty} {ch : String}
      (hk : CoreHasTy sigs enums Γ k tk) :
      CoreHasTy sigs enums Γ (.hint ty k ch) ((qualifyTy ty).subst []).toCore
  | neg {Γ : CoreTyEnv} {x : Expr}
      (hx : CoreHasTy sigs enums Γ x .field) :
      CoreHasTy sigs enums Γ (.neg x) .field
  | binary {Γ : CoreTyEnv} {op : BinOp} {l r : Expr}
      (hl : CoreHasTy sigs enums Γ l .field) (hr : CoreHasTy sigs enums Γ r .field) :
      CoreHasTy sigs enums Γ (.binary op l r) .field
  | builtinAssertEq {Γ : CoreTyEnv} {a : Assertion} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.builtin (.assertEq a) xs) (.tuple [])
  | builtinDebug {Γ : CoreTyEnv} {l : String} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.builtin (.debug l) xs) (.tuple [])
  | builtinAscribe {Γ : CoreTyEnv} {ty : Lower.Ty} {x : Expr} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x t) :
      CoreHasTy sigs enums Γ (.builtin (.ascribe ty) [x]) t
  | builtinPtrEq {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.builtin .ptrEq xs) .field
  | letValue {Γ : CoreTyEnv} {p : Pat} {rhs body : Expr} {tr tb : Aiur.Ty} {Δ : CoreTyEnv}
      (hrhs : CoreHasTy sigs enums Γ rhs tr)
      (hp : PatCoreTy enums p tr Δ)
      (hbody : CoreHasTy sigs enums (Δ ++ Γ) body tb) :
      CoreHasTy sigs enums Γ (.letValue p rhs body) tb
  | matchValue {Γ : CoreTyEnv} {scrut : Expr} {arms : List (Pat × Expr)} {ts tb : Aiur.Ty}
      (hscrut : CoreHasTy sigs enums Γ scrut ts)
      (harms : CoreHasTyArms sigs enums Γ ts arms tb) :
      CoreHasTy sigs enums Γ (.matchValue scrut arms) tb
  | call {Γ : CoreTyEnv} {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
      {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      (hsig : sigs (instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy))) =
        some (ptys, rty))
      (hxs : CoreHasTyList sigs enums Γ xs ptys) :
      CoreHasTy sigs enums Γ (.call nm targs xs) rty

inductive CoreHasTyList (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl) :
    CoreTyEnv → List Expr → List Aiur.Ty → Prop where
  | nil {Γ : CoreTyEnv} : CoreHasTyList sigs enums Γ [] []
  | cons {Γ : CoreTyEnv} {x : Expr} {xs : List Expr} {t : Aiur.Ty} {ts : List Aiur.Ty}
      (hd : CoreHasTy sigs enums Γ x t) (tl : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTyList sigs enums Γ (x :: xs) (t :: ts)

inductive CoreHasTyArms (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl) :
    CoreTyEnv → Aiur.Ty → List (Pat × Expr) → Aiur.Ty → Prop where
  | nil {Γ : CoreTyEnv} {ts tb : Aiur.Ty} : CoreHasTyArms sigs enums Γ ts [] tb
  | cons {Γ : CoreTyEnv} {p : Pat} {b : Expr} {rest : List (Pat × Expr)}
      {ts tb : Aiur.Ty} {Δ : CoreTyEnv}
      (hp : PatCoreTy enums p ts Δ)
      (hb : CoreHasTy sigs enums (Δ ++ Γ) b tb)
      (tl : CoreHasTyArms sigs enums Γ ts rest tb) :
      CoreHasTyArms sigs enums Γ ts ((p, b) :: rest) tb

end

/-- Every function in `fns` is core-well-typed with signature registered in `sigs`. -/
structure ProgCoreWellTyped (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl)
    (fns : List Fn) : Prop where
  sigs_fns : ∀ f ∈ fns,
    sigs (qualified f.name) = some ((fnCoreParams f).map Prod.snd, fnCoreRet f)
  bodies_typed : ∀ f ∈ fns,
    CoreHasTy sigs enums (fnCoreParams f) f.body (fnCoreRet f)

/-- External (non-`fns`) call specification: library functions and static lookup maps do not
call back into `fns` (so `overlayWorld` evaluations lower to `wOrig` at exact depth `d`) and
preserve core value types and heap well-formedness. -/
structure LibCoreSpec (wOrig : World F) (fns : List Fn) (sigs : CoreFnSigs)
    (enums : String → Option Aiur.EnumDecl) : Prop where
  sigs_nonBogus : ∀ nm ptys rty, sigs nm = some (ptys, rty) → NonBogusSymbol nm
  selfContained : ∀ d nm args h1 r h2,
    NonBogusSymbol nm →
    (∀ f ∈ fns, qualified f.name ≠ nm) →
    EvalFnN (overlayWorld wOrig fns) d nm args h1 r h2 →
    EvalFnN wOrig d nm args h1 r h2
  typed : ∀ d nm ptys rty args h1 r h2,
    (∀ f ∈ fns, qualified f.name ≠ nm) →
    sigs nm = some (ptys, rty) →
    List.Forall₂ (ValCoreOk enums) args ptys →
    HeapWellFormed enums h1 →
    EvalFnN wOrig d nm args h1 r h2 →
    ValCoreOk enums r rty ∧ HeapWellFormed enums h2

private theorem forall₂_append_local {α β : Type} {R : α → β → Prop} :
    ∀ {xs1 xs2 : List α} {ys1 ys2 : List β},
      List.Forall₂ R xs1 ys1 → List.Forall₂ R xs2 ys2 →
      List.Forall₂ R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 t1, h2 => .cons h1 (forall₂_append_local t1 h2)

mutual

theorem patCoreTy_matchPattern {enums : String → Option Aiur.EnumDecl} {w : World F}
    {h : Heap F} :
    ∀ {p : Pat} {t : Aiur.Ty} {Δ : CoreTyEnv} {v : SourceValue F} {bs : Environment F Nat},
      PatCoreTy enums p t Δ →
      ValCoreOk enums v t →
      w.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ ValCoreOk enums b.2 a.2) Δ bs
  | .literal _, _, _, v, bs, .literal _, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field x =>
      simp only [Aiur.Pattern.bindings] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; subst hm; exact .nil
      · cases hm
    | _ => simp [Aiur.Pattern.bindings] at hm
  | .wildcard, _, _, _, bs, .wildcard _, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .nil
  | .bind x, _, _, v, bs, .bind _ _, hv, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .cons ⟨rfl, hv⟩ .nil
  | .tuple ps, _, _, v, bs, .tuple (ts := ts) hps, hv, hm => by
    cases v with
    | tuple vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · have hvList : List.Forall₂ (ValCoreOk enums) vs ts := by
          rcases hv with ⟨hty, hwf⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwf
          exact valCoreOk_list_of_type_wf hty (fun x hx => hwf _ ⟨x, hx, rfl⟩)
        exact patCoreTyList_matchList hps hvList hm
    | _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .array ps, _, _, v, bs, .array (ts := ts) hps, hv, hm => by
    cases v with
    | tuple vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · have hvList : List.Forall₂ (ValCoreOk enums) vs ts := by
          rcases hv with ⟨hty, hwf⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwf
          exact valCoreOk_list_of_type_wf hty (fun x hx => hwf _ ⟨x, hx, rfl⟩)
        exact patCoreTyList_matchList hps hvList hm
    | _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .construct ty c ps, _, _, v, bs, .construct (en := en) (ctor := ctor) hty hen hctor hps, hv, hm => by
    cases v with
    | construct name ctor' vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · rename_i hne
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hne
        obtain ⟨⟨hnm, hceq⟩, _⟩ := hne
        have hcn : constructorName [] (qualifyTy ty) = en := by
          unfold constructorName; rw [hty]
        rw [hcn] at hnm
        subst hnm; rw [hceq] at hv
        rcases hv with ⟨_, hwf⟩
        simp only [Generic.wellFormed, hen, bind, Option.bind, hctor, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true, id_eq, List.mem_map] at hwf
        have hvList : List.Forall₂ (ValCoreOk enums) vs ctor.fields :=
          valCoreOk_list_of_type_wf hwf.1 (fun x hx => hwf.2 _ ⟨x, hx, rfl⟩)
        exact patCoreTyList_matchList hps hvList hm
    | _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm

theorem patCoreTyList_matchList {enums : String → Option Aiur.EnumDecl} {w : World F}
    {h : Heap F} :
    ∀ {ps : List Pat} {ts : List Aiur.Ty} {Δ : CoreTyEnv}
      {vs : List (SourceValue F)} {bs : Environment F Nat},
      PatCoreTyList enums ps ts Δ →
      List.Forall₂ (ValCoreOk enums) vs ts →
      matchListWith
        (fun pat val => matchPatternWith w.constant w.constDepth [] h pat.val val)
        ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach vs = .ok (some bs) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ ValCoreOk enums b.2 a.2) Δ bs
  | [], [], [], [], bs, .nil, .nil, hm => by
    change Except.ok (some []) = Except.ok (some bs) at hm
    simp only [Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .nil
  | p :: ps, t :: ts, _, v :: vs, bs, .cons hd tl, .cons hv hvs, hm => by
    rw [List.map_cons, List.map_cons, List.attach_cons] at hm
    simp only [matchListWith, bind, Except.bind] at hm
    have hpEq : (Aiur.Generic.Pattern.map Nat.cast (qualifyPat p)) = qualifyPatF F p := rfl
    rw [hpEq] at hm
    cases hm1 : matchPatternWith w.constant w.constDepth [] h (qualifyPatF F p) v with
    | error _ => rw [hm1] at hm; cases hm
    | ok opt1 =>
      rw [hm1] at hm
      cases opt1 with
      | none => simp [pure, Except.pure] at hm
      | some bs1 =>
        simp only at hm
        have hmlEq :
            matchListWith
              (fun (pat : { x // x ∈ qualifyPatF F p :: (ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast) })
                   val => matchPatternWith w.constant w.constDepth [] h pat.val val)
              (List.map (fun x => ⟨x.val, List.mem_cons_of_mem _ x.property⟩)
                ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach) vs =
            matchListWith
              (fun pat val => matchPatternWith w.constant w.constDepth [] h pat.val val)
              ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach vs := by
          clear hm hm1 hd tl hv hvs
          generalize ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map (Nat.cast (R := F)))).attach = qs
          induction qs generalizing vs with
          | nil => cases vs <;> rfl
          | cons q qs ih =>
            cases vs with
            | nil => rfl
            | cons v' vs' =>
              simp only [List.map_cons, matchListWith, ih]
        rw [hmlEq] at hm
        cases hm2 : matchListWith
            (fun pat val => matchPatternWith w.constant w.constDepth [] h pat.val val)
            ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach vs with
        | error _ => rw [hm2] at hm; cases hm
        | ok opt2 =>
          rw [hm2] at hm
          cases opt2 with
          | none => simp [pure, Except.pure] at hm
          | some bs2 =>
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            have h1 := patCoreTy_matchPattern hd hv hm1
            have h2 := patCoreTyList_matchList tl hvs hm2
            exact forall₂_append_local h1 h2

end

private theorem selectArm_core_inv {w : World F} {h : Heap F} {v : SourceValue F}
    {arms : List (Pat × Expr)} {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm w [] h v
      (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) = .ok (some (bs, body))) :
    ∃ p b, (p, b) ∈ arms ∧ body = qualifyExprF F b ∧
      w.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hs
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : w.matchPattern [] h (qualifyPatF F p) v with
    | error _ => rw [hm] at hs; cases hs
    | ok opt =>
      rw [hm] at hs
      cases opt with
      | some bs' =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨p, b, List.mem_cons_self, rfl, hm⟩
      | none =>
        obtain ⟨p', b', hmem, rfl, hm'⟩ := ih hs
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, rfl, hm'⟩

omit [Field F] [DecidableEq F] in
private theorem coreHasTyArms_mem {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl}
    {Γ : CoreTyEnv} {ts tb : Aiur.Ty} :
    ∀ {arms : List (Pat × Expr)} {p : Pat} {b : Expr},
      CoreHasTyArms sigs enums Γ ts arms tb → (p, b) ∈ arms →
      ∃ Δ, PatCoreTy enums p ts Δ ∧ CoreHasTy sigs enums (Δ ++ Γ) b tb
  | _, _, _, .nil, hmem => by cases hmem
  | _, _, _, .cons hp hb tl, hmem => by
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨_, hp, hb⟩
    · exact coreHasTyArms_mem tl htl

mutual

theorem CoreHasTy.isPlain {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl} :
    ∀ {Γ : CoreTyEnv} {e : Expr} {t : Aiur.Ty},
      CoreHasTy sigs enums Γ e t → isPlainExpr e = true
  | _, _, _, .literal | _, _, _, .var _ => rfl
  | _, _, _, .tuple hxs | _, _, _, .array hxs | _, _, _, .construct _ _ hxs
  | _, _, _, .builtinAssertEq hxs | _, _, _, .builtinDebug hxs | _, _, _, .builtinPtrEq hxs
  | _, _, _, .call _ hxs => hxs.isPlain
  | _, _, _, .builtinAscribe hx => by simp [isPlainExpr, isPlainList, hx.isPlain]
  | _, _, _, .repeat hx | _, _, _, .index hx _ | _, _, _, .project hx _ | _, _, _, .slice hx
  | _, _, _, .store hx | _, _, _, .load hx | _, _, _, .hint hx | _, _, _, .neg hx => hx.isPlain
  | _, _, _, .binary hl hr => by simp [isPlainExpr, hl.isPlain, hr.isPlain]
  | _, _, _, .letValue hrhs _ hbody => by simp [isPlainExpr, hrhs.isPlain, hbody.isPlain]
  | _, _, _, .matchValue hscrut harms => by simp [isPlainExpr, hscrut.isPlain, harms.isPlain]

theorem CoreHasTyList.isPlain {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl} :
    ∀ {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty},
      CoreHasTyList sigs enums Γ xs ts → isPlainList xs = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by simp [isPlainList, hd.isPlain, tl.isPlain]

theorem CoreHasTyArms.isPlain {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl} :
    ∀ {Γ : CoreTyEnv} {ts : Aiur.Ty} {arms : List (Pat × Expr)} {tb : Aiur.Ty},
      CoreHasTyArms sigs enums Γ ts arms tb → isPlainArms arms = true
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ hb tl => by simp [isPlainArms, hb.isPlain, tl.isPlain]

end

mutual

private theorem evalExprN_overlay_to_typed_aux {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn} {d : Nat}
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F},
      d' < d →
      sigs nm = some (ptys, rty) →
      List.Forall₂ (ValCoreOk enums) args ptys →
      HeapWellFormed enums h1 →
      EvalFnN (overlayWorld wOrig fns) d' nm args h1 r h2 →
      EvalFnN wOrig d' nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2) :
    ∀ {Γ : CoreTyEnv} {loc : Environment F Nat} {e : Expr} {t : Aiur.Ty}
      {h1 h2 : Heap F} {r : SourceValue F},
      CoreHasTy sigs enums Γ e t →
      EnvCoreOk enums Γ loc →
      HeapWellFormed enums h1 →
      EvalExprN (overlayWorld wOrig fns) d [] loc (qualifyExprF F e) h1 r h2 →
      EvalExprN wOrig d [] loc (qualifyExprF F e) h1 r h2 ∧
        ValCoreOk enums r t ∧ HeapWellFormed enums h2
  | _, _, _, _, _, _, _, .literal, _, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev
    exact ⟨.literal, ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf⟩
  | _, _, _, _, _, _, _, .var hl, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | var hfound =>
      obtain ⟨v, hfound', hv⟩ := henv _ _ hl
      rw [hfound] at hfound'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hfound'
      subst hfound'
      exact ⟨.var hfound, hv, hwf⟩
  | _, _, _, _, _, _, _, .tuple hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | tuple evArgs =>
      obtain ⟨evArgs', hvs, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      refine ⟨.tuple evArgs', ⟨?_, ?_⟩, hwf'⟩
      · simp [Value.type, valCoreOk_list_map_type hvs]
      · simp [Generic.wellFormed, valCoreOk_list_all_wf hvs]
  | _, _, _, _, _, _, _, .array hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | array evArgs =>
      obtain ⟨evArgs', hvs, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      refine ⟨.array evArgs', ⟨?_, ?_⟩, hwf'⟩
      · simp [Value.type, valCoreOk_list_map_type hvs]
      · simp [Generic.wellFormed, valCoreOk_list_all_wf hvs]
  | _, _, _, _, _, _, _, .repeat (n := n) hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» evX =>
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      refine ⟨.repeat evX', ⟨?_, ?_⟩, hwf'⟩
      · simp [Value.type, hv.1]
      · simp [Generic.wellFormed, hv.2]
  | _, _, _, t, _, _, _, .index (i := i) hx hi, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index evX hp =>
      rename_i vVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases vVal with
      | tuple vs =>
        have hp0 := hp
        simp only [projectValue] at hp
        cases hget : vs[i]? with
        | none => simp [hget] at hp
        | some vi =>
          simp only [hget, pure, Except.pure, Except.ok.injEq] at hp
          subst hp
          rcases hv with ⟨hty, hwfV⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          have htyI : vi.type = t := by
            have h1 := congrArg (·[i]?) hty
            rw [List.getElem?_map, hget, hi] at h1
            simpa using h1
          have hwfI : Generic.wellFormed enums vi = true := by
            simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwfV
            exact hwfV _ ⟨vi, List.mem_of_getElem? hget, rfl⟩
          exact ⟨.index evX' hp0, ⟨htyI, hwfI⟩, hwf'⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hp
  | _, _, _, t, _, _, _, .project (i := i) hx hi, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project evX hp =>
      rename_i vVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases vVal with
      | tuple vs =>
        have hp0 := hp
        simp only [projectValue] at hp
        cases hget : vs[i]? with
        | none => simp [hget] at hp
        | some vi =>
          simp only [hget, pure, Except.pure, Except.ok.injEq] at hp
          subst hp
          rcases hv with ⟨hty, hwfV⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          have htyI : vi.type = t := by
            have h1 := congrArg (·[i]?) hty
            rw [List.getElem?_map, hget, hi] at h1
            simpa using h1
          have hwfI : Generic.wellFormed enums vi = true := by
            simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwfV
            exact hwfV _ ⟨vi, List.mem_of_getElem? hget, rfl⟩
          exact ⟨.project evX' hp0, ⟨htyI, hwfI⟩, hwf'⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hp
  | _, _, _, _, _, _, _, .slice (ts := ts) (s := s) (stop := stop) hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice evX hs =>
      rename_i vVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases vVal with
      | tuple vs =>
        have hs0 := hs
        simp only [sliceValue, bind, Except.bind, pure, Except.pure] at hs
        split at hs
        · cases hs
        · simp only [Except.ok.injEq] at hs
          subst hs
          rcases hv with ⟨hty, hwfV⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          have hlen : vs.length = ts.length := by
            have := congrArg List.length hty; simpa using this
          refine ⟨.slice evX' hs0, ⟨?_, ?_⟩, hwf'⟩
          · simp only [Value.type, List.map_take, List.map_drop, hty, hlen]
          · simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwfV ⊢
            rintro _ ⟨x, hxMem, rfl⟩
            exact hwfV _ ⟨x, List.mem_of_mem_drop (List.mem_of_mem_take hxMem), rfl⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [sliceValue] at hs
  | _, _, _, _, _, _, _, .construct hen hctor hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | construct evArgs =>
      obtain ⟨evArgs', hvs, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      refine ⟨.construct evArgs', ⟨by simp [Value.type], ?_⟩, hwf'⟩
      simp [Generic.wellFormed, hen, hctor, valCoreOk_list_map_type hvs, valCoreOk_list_all_wf hvs]
  | _, _, _, _, _, _, _, .store hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store evX =>
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      refine ⟨.store evX', ⟨by simp [Value.type, hv.1], by simp [Generic.wellFormed]⟩, ?_⟩
      intro v hvMem
      rcases List.mem_append.mp hvMem with h1 | h2
      · exact hwf' v h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv.2
  | _, _, _, _, _, h2, _, .load hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load evX hl =>
      rename_i pVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases pVal with
      | ptr target addr =>
        have hl0 := hl
        rcases hv with ⟨htyP, _⟩
        simp only [Value.type, Aiur.Ty.ptr.injEq] at htyP
        subst htyP
        simp only [loadValue] at hl
        cases ha : h2[addr]? with
        | none => simp [ha] at hl
        | some cell =>
          rw [ha] at hl
          simp only [bind, Except.bind] at hl
          split at hl
          · cases hl
          · rename_i hne
            simp only [pure, Except.pure, Except.ok.injEq] at hl
            subst hl
            have htyEq : cell.type = target := Classical.not_not.mp hne
            exact ⟨.load evX' hl0, ⟨htyEq, hwf' cell (List.mem_of_getElem? ha)⟩, hwf'⟩
      | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hl
  | _, _, _, _, _, _, _, .hint hk, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint evK ht =>
      obtain ⟨evK', _, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hk henv hwf evK
      exact ⟨.hint evK' ht, hTyped _ _ ht, hwf'⟩
  | _, _, _, _, _, _, _, .neg hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg evX hop =>
      rename_i inVal
      obtain ⟨evX', _, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      have hop0 := hop
      cases inVal with
      | field x =>
        simp only [evalNeg, Except.ok.injEq] at hop; subst hop
        exact ⟨.neg evX' hop0, ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [evalNeg] at hop
  | _, _, _, _, _, _, _, .binary (op := op) hl hr, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evL evR hop =>
      rename_i xVal _ yVal
      obtain ⟨evL', _, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hl henv hwf evL
      obtain ⟨evR', _, hwf2⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hr henv hwfM evR
      have hop0 := hop
      cases xVal with
      | field a =>
        cases yVal with
        | field b =>
          cases op with
          | add | sub | mul =>
            simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
            exact ⟨.binary evL' evR' hop0,
              ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf2⟩
          | div =>
            simp only [evalBinOp] at hop
            split at hop
            · cases hop
            · simp only [Except.ok.injEq] at hop; subst hop
              exact ⟨.binary evL' evR' hop0,
                ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf2⟩
        | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hop
      | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hop
  | _, _, _, _, _, _, _, .builtinAssertEq hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      rename_i vsVal
      obtain ⟨evArgs', _, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      have ha0 := ha
      cases vsVal with
      | cons v1 rest =>
        cases rest with
        | cons v2 rest2 =>
          cases rest2 with
          | nil =>
            dsimp only at ha
            simp only [Builtin.apply, evalAssertEq] at ha
            split at ha
            · split at ha
              · simp only [Except.ok.injEq] at ha; subst ha
                exact ⟨.builtin evArgs' ha0,
                  ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
              · cases ha
            · cases ha
          | cons _ _ => dsimp only at ha; simp [Builtin.apply] at ha
        | nil => dsimp only at ha; simp [Builtin.apply] at ha
      | nil => dsimp only at ha; simp [Builtin.apply] at ha
  | _, _, _, _, _, _, _, .builtinDebug hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      obtain ⟨evArgs', _, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      have ha0 := ha
      dsimp only at ha
      simp only [Builtin.apply, Except.ok.injEq] at ha; subst ha
      exact ⟨.builtin evArgs' ha0,
        ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
  | _, _, _, _, _, _, _, .builtinAscribe hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      cases evArgs with
      | cons evX evNil =>
        cases evNil
        obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
        have ha0 := ha
        dsimp only at ha
        simp only [Builtin.apply, Except.ok.injEq] at ha; subst ha
        exact ⟨.builtin (.cons evX' .nil) ha0, hv, hwf'⟩
  | _, _, _, _, _, _, _, .builtinPtrEq hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      rename_i vsVal
      obtain ⟨evArgs', _, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      have ha0 := ha
      cases vsVal with
      | nil => simp [Builtin.ptrEqEval] at ha
      | cons v1 rest =>
        cases rest with
        | nil => simp [Builtin.ptrEqEval] at ha
        | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => simp [Builtin.ptrEqEval] at ha
          | nil =>
            cases v1 with
            | ptr _ _ =>
              cases v2 with
              | ptr _ _ =>
                simp only [Builtin.ptrEqEval] at ha
                rcases ha with ⟨_, _, _, eqb, rfl, _⟩
                exact ⟨.builtin evArgs' ha0,
                  ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
              | field _ | tuple _ | construct _ _ _ => simp [Builtin.ptrEqEval] at ha
            | field _ | tuple _ | construct _ _ _ => simp [Builtin.ptrEqEval] at ha
  | _, _, _, _, _, _, _, .letValue hrhs hp hbody, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evRhs hm evBody =>
      obtain ⟨evRhs', hvRhs, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hrhs henv hwf evRhs
      have hbs := patCoreTy_matchPattern hp hvRhs hm
      obtain ⟨evBody', hvBody, hwf2⟩ :=
        evalExprN_overlay_to_typed_aux hTyped hcall hbody (envCoreOk_append hbs henv) hwfM evBody
      exact ⟨.letValue evRhs' hm evBody', hvBody, hwf2⟩
  | _, _, _, _, _, _, _, .matchValue hscrut harms, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyArms] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      obtain ⟨evS', hvS, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hscrut henv hwf evS
      have hsel' := (sameAuxWorld_overlayWorld wOrig fns).selectArm_eq [] _ _ _ ▸ hsel
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_core_inv hsel'
      obtain ⟨Δ, hp, hb⟩ := coreHasTyArms_mem harms hmem
      have hbs := patCoreTy_matchPattern hp hvS hm
      obtain ⟨evB', hvB, hwf2⟩ :=
        evalExprN_overlay_to_typed_aux hTyped hcall hb (envCoreOk_append hbs henv) hwfM evB
      exact ⟨.matchValue evS' hsel' evB', hvB, hwf2⟩
  | _, _, _, _, _, _, _, .call hsig hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | call hlt evArgs evFn =>
      obtain ⟨evArgs', hvs, hwfM⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      obtain ⟨evFn', hvR, hwf2⟩ := hcall hlt hsig hvs hwfM evFn
      exact ⟨.call hlt evArgs' evFn', hvR, hwf2⟩
termination_by _ _ e _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_overlay_to_typed_aux {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn} {d : Nat}
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F},
      d' < d →
      sigs nm = some (ptys, rty) →
      List.Forall₂ (ValCoreOk enums) args ptys →
      HeapWellFormed enums h1 →
      EvalFnN (overlayWorld wOrig fns) d' nm args h1 r h2 →
      EvalFnN wOrig d' nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2) :
    ∀ {Γ : CoreTyEnv} {loc : Environment F Nat} {xs : List Expr} {ts : List Aiur.Ty}
      {h1 h2 : Heap F} {vs : List (SourceValue F)},
      CoreHasTyList sigs enums Γ xs ts →
      EnvCoreOk enums Γ loc →
      HeapWellFormed enums h1 →
      EvalArgsN (overlayWorld wOrig fns) d [] loc (xs.map (qualifyExprF F)) h1 vs h2 →
      EvalArgsN wOrig d [] loc (xs.map (qualifyExprF F)) h1 vs h2 ∧
        List.Forall₂ (ValCoreOk enums) vs ts ∧ HeapWellFormed enums h2
  | _, _, _, _, _, _, _, .nil, _, hwf, ev => by
    cases ev; exact ⟨.nil, .nil, hwf⟩
  | _, _, _, _, _, _, _, .cons hd tl, henv, hwf, ev => by
    cases ev with
    | cons evHd evTl =>
      obtain ⟨evHd', hvHd, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hd henv hwf evHd
      obtain ⟨evTl', hvTl, hwf2⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall tl henv hwfM evTl
      exact ⟨.cons evHd' evTl', .cons hvHd hvTl, hwf2⟩
termination_by _ _ xs _ _ _ _ _ _ _ _ => sizeOf xs

end

/-- Exact-depth lowering from `overlayWorld wOrig fns` back to the real typed world `wOrig`
for any function call registered in `sigs` (with `WorldProvidesFnsTyped wOrig fns`). -/
theorem evalFnN_overlay_to_typed {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn}
    (hNodup : (fns.map (·.name)).Nodup)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns) :
    ∀ (d : Nat) {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F},
      sigs nm = some (ptys, rty) →
      List.Forall₂ (ValCoreOk enums) args ptys →
      HeapWellFormed enums h1 →
      EvalFnN (overlayWorld wOrig fns) d nm args h1 r h2 →
      EvalFnN wOrig d nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro nm ptys rty args h1 h2 r hsig hargs hwf ev
    by_cases hmem : ∃ f ∈ fns, qualified f.name = nm
    · obtain ⟨f, hf, rfl⟩ := hmem
      have hsigF := hWT.sigs_fns f hf
      rw [hsig] at hsigF
      simp only [Option.some.injEq, Prod.mk.injEq] at hsigF
      obtain ⟨rfl, rfl⟩ := hsigF
      have hhas := overlayWorld_hasFns wOrig hNodup f hf
      have hplain : isPlainExpr (qualifyExprF F f.body) = true := by
        rw [isPlainExpr_qualifyExprF]; exact (hWT.bodies_typed f hf).isPlain
      obtain ⟨_, evBody⟩ := Backward.evalFnN_plain_inv hhas hplain ev
      have htyArgs : args.map Value.type = (fnCoreParams f).map Prod.snd :=
        valCoreOk_list_map_type hargs
      have hprepOrig := hOrigProv f hf args htyArgs
      rw [fnCoreParams_map_fst] at hprepOrig
      have henv := valCoreOk_zip_env hargs
      rw [fnCoreParams_map_fst] at henv
      obtain ⟨evBodyOrig, hvR, hwf2⟩ :=
        evalExprN_overlay_to_typed_aux hTyped (fun hlt hs ha hw e => ih _ hlt hs ha hw e)
          (hWT.bodies_typed f hf) henv hwf evBody
      exact ⟨.intro hprepOrig evBodyOrig, hvR, hwf2⟩
    · have hnot : ∀ f ∈ fns, qualified f.name ≠ nm := fun f hf heq => hmem ⟨f, hf, heq⟩
      have evOrig := hLib.selfContained d nm args h1 r h2 (hLib.sigs_nonBogus nm ptys rty hsig) hnot ev
      obtain ⟨hvR, hwf2⟩ := hLib.typed d nm ptys rty args h1 r h2 hnot hsig hargs hwf evOrig
      exact ⟨evOrig, hvR, hwf2⟩

/-- Exact-depth expression lowering from `overlayWorld wOrig fns` back to the real typed
world `wOrig`. -/
theorem evalExprN_overlay_to_typed {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn}
    (hNodup : (fns.map (·.name)).Nodup)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    {d : Nat} {Γ : CoreTyEnv} {loc : Environment F Nat} {e : Expr} {t : Aiur.Ty}
    {h1 h2 : Heap F} {r : SourceValue F}
    (hty : CoreHasTy sigs enums Γ e t)
    (henv : EnvCoreOk enums Γ loc)
    (hwf : HeapWellFormed enums h1)
    (ev : EvalExprN (overlayWorld wOrig fns) d [] loc (qualifyExprF F e) h1 r h2) :
    EvalExprN wOrig d [] loc (qualifyExprF F e) h1 r h2 ∧
      ValCoreOk enums r t ∧ HeapWellFormed enums h2 :=
  evalExprN_overlay_to_typed_aux hTyped
    (fun _ hs ha hw e => evalFnN_overlay_to_typed hNodup hOrigProv hTyped hLib hWT _ hs ha hw e)
    hty henv hwf ev

/-- Unbounded `EvalFn` lowering from `overlayWorld wOrig fns` back to the real typed world `wOrig`. -/
theorem evalFn_overlay_to_typed {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn}
    (hNodup : (fns.map (·.name)).Nodup)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
    {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F}
    (hsig : sigs nm = some (ptys, rty))
    (hargs : List.Forall₂ (ValCoreOk enums) args ptys)
    (hwf : HeapWellFormed enums h1)
    (ev : EvalFn (overlayWorld wOrig fns) nm args h1 r h2) :
    EvalFn wOrig nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2 := by
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  obtain ⟨evOrigN, hvR, hwf2⟩ :=
    evalFnN_overlay_to_typed hNodup hOrigProv hTyped hLib hWT d hsig hargs hwf evN
  exact ⟨evOrigN.toEvalFn, hvR, hwf2⟩

end CoreTyping


end IxCC.AiurBackend.PartialEvalNonVac
