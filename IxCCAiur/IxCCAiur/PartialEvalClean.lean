import IxCCAiur.PartialEvalWorld

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.TypedLower
  (checkU8Fn checkU16Fn checkU24Fn checkU56Fn subBorrow56Fn split32_24Fn mul56Fn divmod56Fn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms patBoundVars pruneUnreachable)
open IxCC.AiurBackend.PartialEval

/-! ## Section 2: Clean/Scoped Expressions & Strict Alpha-Freshness -/

section CleanAndFresh

mutual

/-- Patterns produced by `Lower`/`TypedLower`: literals, wildcards, binders, tuples,
arrays, and enum constructors (no `.orElse`, `.global`, `.load`, `.repeat`, `.record`, `.constructAs`). -/
def isSimplePat : Pat → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .tuple ps | .array ps | .construct _ _ ps => isSimplePatList ps
  | _ => false

def isSimplePatList : List Pat → Bool
  | [] => true
  | p :: ps => isSimplePat p && isSimplePatList ps

end

mutual

/-- Plain expression whose `letValue`/`matchValue` patterns are all `isSimplePat`. -/
def isCleanExpr : Expr → Bool
  | .literal _ | .var _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => isCleanList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => isCleanExpr x
  | .binary _ l r => isCleanExpr l && isCleanExpr r
  | .letValue p rhs body => isSimplePat p && isCleanExpr rhs && isCleanExpr body
  | .matchValue scrut arms => isCleanExpr scrut && isCleanArms arms
  | .global _ _ | .control _ _ => false

def isCleanList : List Expr → Bool
  | [] => true
  | x :: xs => isCleanExpr x && isCleanList xs

def isCleanArms : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest => isSimplePat p && isCleanExpr b && isCleanArms rest

end

mutual

theorem isCleanExpr_to_plain : ∀ e : Expr, isCleanExpr e = true → isPlainExpr e = true
  | .literal _, _ | .var _, _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h =>
    isCleanList_to_plain xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h => isCleanExpr_to_plain x h
  | .binary _ l r, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isCleanExpr_to_plain l h.1, isCleanExpr_to_plain r h.2]
  | .letValue p rhs body, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isCleanExpr_to_plain rhs h.1.2, isCleanExpr_to_plain body h.2]
  | .matchValue scrut arms, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isCleanExpr_to_plain scrut h.1, isCleanArms_to_plain arms h.2]
  | .global _ _, h | .control _ _, h => by cases h

theorem isCleanList_to_plain : ∀ xs : List Expr, isCleanList xs = true → isPlainList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isCleanList, Bool.and_eq_true] at h
    simp [isPlainList, isCleanExpr_to_plain x h.1, isCleanList_to_plain xs h.2]

theorem isCleanArms_to_plain : ∀ arms : List (Pat × Expr),
    isCleanArms arms = true → isPlainArms arms = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [isCleanArms, Bool.and_eq_true] at h
    simp [isPlainArms, isCleanExpr_to_plain b h.1.2, isCleanArms_to_plain rest h.2]

end

mutual

/-- Every `.var x` occurring in `e` is bound in `bound` (or by an enclosing `let`/`match` pattern). -/
def scopedExpr (bound : List String) : Expr → Bool
  | .literal _ | .global _ _ => true
  | .var x => bound.contains x
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => scopedList bound xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => scopedExpr bound x
  | .binary _ l r => scopedExpr bound l && scopedExpr bound r
  | .letValue p rhs body => scopedExpr bound rhs && scopedExpr (patBoundVars p ++ bound) body
  | .matchValue scrut arms => scopedExpr bound scrut && scopedArms bound arms
  | .control _ _ => false

def scopedList (bound : List String) : List Expr → Bool
  | [] => true
  | x :: xs => scopedExpr bound x && scopedList bound xs

def scopedArms (bound : List String) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest => scopedExpr (patBoundVars p ++ bound) b && scopedArms bound rest

end

mutual

theorem scopedExpr_mono {b1 b2 : List String} (hsub : ∀ x, x ∈ b1 → x ∈ b2) :
    ∀ e : Expr, scopedExpr b1 e = true → scopedExpr b2 e = true
  | .literal _, _ | .global _ _, _ => rfl
  | .var x, h => List.contains_iff_mem.mpr (hsub x (List.contains_iff_mem.mp h))
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h =>
    scopedList_mono hsub xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h => scopedExpr_mono hsub x h
  | .binary _ l r, h => by
    simp only [scopedExpr, Bool.and_eq_true] at h ⊢
    exact ⟨scopedExpr_mono hsub l h.1, scopedExpr_mono hsub r h.2⟩
  | .letValue p rhs body, h => by
    simp only [scopedExpr, Bool.and_eq_true] at h ⊢
    refine ⟨scopedExpr_mono hsub rhs h.1, scopedExpr_mono (fun x hx => ?_) body h.2⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (hsub x h2)
  | .matchValue scrut arms, h => by
    simp only [scopedExpr, Bool.and_eq_true] at h ⊢
    exact ⟨scopedExpr_mono hsub scrut h.1, scopedArms_mono hsub arms h.2⟩
  | .control _ _, h => by cases h

theorem scopedList_mono {b1 b2 : List String} (hsub : ∀ x, x ∈ b1 → x ∈ b2) :
    ∀ xs : List Expr, scopedList b1 xs = true → scopedList b2 xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [scopedList, Bool.and_eq_true] at h ⊢
    exact ⟨scopedExpr_mono hsub x h.1, scopedList_mono hsub xs h.2⟩

theorem scopedArms_mono {b1 b2 : List String} (hsub : ∀ x, x ∈ b1 → x ∈ b2) :
    ∀ arms : List (Pat × Expr), scopedArms b1 arms = true → scopedArms b2 arms = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [scopedArms, Bool.and_eq_true] at h ⊢
    refine ⟨scopedExpr_mono (fun x hx => ?_) b h.1, scopedArms_mono hsub rest h.2⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (hsub x h2)

end

theorem peVarName_inj {i j : Nat} (h : peVarName i = peVarName j) : i = j := by
  unfold peVarName at h
  have h1 := congrArg String.toList h
  simp only [String.toList_ofList, List.cons.injEq, true_and] at h1
  apply Lower.localName_inj
  unfold Lower.localName
  exact congrArg String.ofList (congrArg (List.cons 'l') h1)

theorem hasPEPrefix_peVarName (n : Nat) : hasPEPrefix (peVarName n) = true := by
  unfold hasPEPrefix peVarName
  simp only [String.toList_ofList]
  rfl

/-- Variable name `y` is distinct from every residual binder `peVarName n` with `c ≤ n`. -/
def NotPEGe (c : Nat) (y : String) : Prop :=
  ∀ n, c ≤ n → y ≠ peVarName n

theorem NotPEGe.mono {c1 c2 : Nat} {y : String} (hle : c1 ≤ c2) (h : NotPEGe c1 y) :
    NotPEGe c2 y :=
  fun n hn => h n (Nat.le_trans hle hn)

theorem notPEGe_zero_of_no_prefix {y : String} (h : hasPEPrefix y = false) : NotPEGe 0 y := by
  intro n _ heq
  subst heq
  rw [hasPEPrefix_peVarName] at h
  cases h

theorem notPEGe_peVarName_of_lt {m c : Nat} (hlt : m < c) : NotPEGe c (peVarName m) := by
  intro n hn heq
  have := peVarName_inj heq
  omega

mutual

/-- Every `.var y` inside `sv` satisfies `NotPEGe c y`. -/
def SValNotPEGe (c : Nat) : SVal → Prop
  | .lit _ | .subLit _ _ => True
  | .var y => NotPEGe c y
  | .tuple svs | .array svs | .ctor _ _ svs => SValListNotPEGe c svs
  | .ptr inner => SValNotPEGe c inner

def SValListNotPEGe (c : Nat) : List SVal → Prop
  | [] => True
  | sv :: svs => SValNotPEGe c sv ∧ SValListNotPEGe c svs

end

theorem svalListNotPEGe_iff_forall {c : Nat} {svs : List SVal} :
    SValListNotPEGe c svs ↔ ∀ sv ∈ svs, SValNotPEGe c sv := by
  induction svs with
  | nil => simp [SValListNotPEGe]
  | cons sv svs ih =>
    simp only [SValListNotPEGe, List.mem_cons, forall_eq_or_imp, ih]

mutual

theorem SValNotPEGe.mono {c1 c2 : Nat} (hle : c1 ≤ c2) :
    ∀ {sv : SVal}, SValNotPEGe c1 sv → SValNotPEGe c2 sv
  | .lit _, _ | .subLit _ _, _ => trivial
  | .var _, h => NotPEGe.mono hle h
  | .tuple _, h | .array _, h | .ctor _ _ _, h => SValListNotPEGe.mono hle h
  | .ptr inner, h => SValNotPEGe.mono hle (sv := inner) h

theorem SValListNotPEGe.mono {c1 c2 : Nat} (hle : c1 ≤ c2) :
    ∀ {svs : List SVal}, SValListNotPEGe c1 svs → SValListNotPEGe c2 svs
  | [], _ => trivial
  | _ :: _, ⟨hd, tl⟩ => ⟨hd.mono hle, tl.mono hle⟩

end

/-- Every value stored in static environment `senv` satisfies `SValNotPEGe c`. -/
def SEnvNotPEGe (c : Nat) (senv : SEnv) : Prop :=
  ∀ p ∈ senv, SValNotPEGe c p.2

theorem SEnvNotPEGe.mono {c1 c2 : Nat} (hle : c1 ≤ c2) {senv : SEnv}
    (h : SEnvNotPEGe c1 senv) : SEnvNotPEGe c2 senv :=
  fun p hp => (h p hp).mono hle

theorem SEnvNotPEGe.append {c : Nat} {s1 s2 : SEnv}
    (h1 : SEnvNotPEGe c s1) (h2 : SEnvNotPEGe c s2) : SEnvNotPEGe c (s1 ++ s2) := by
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact h1 p hp1
  · exact h2 p hp2

theorem SEnvNotPEGe.lookup {c : Nat} {senv : SEnv} (h : SEnvNotPEGe c senv)
    {x : String} {sv : SVal} (hl : senv.lookup x = some sv) : SValNotPEGe c sv :=
  h (x, sv) (PartialEval.mem_of_lookup_eq_some hl)

mutual

/-- Every `.bind y` occurring in pattern `p` is `peVarName n` with `lo ≤ n < hi`. -/
def PatBindsInRange (lo hi : Nat) : Pat → Prop
  | .bind y => ∃ n, lo ≤ n ∧ n < hi ∧ y = peVarName n
  | .literal _ | .wildcard => True
  | .tuple ps | .array ps | .construct _ _ ps => PatListBindsInRange lo hi ps
  | _ => False

def PatListBindsInRange (lo hi : Nat) : List Pat → Prop
  | [] => True
  | p :: ps => PatBindsInRange lo hi p ∧ PatListBindsInRange lo hi ps

end

theorem patListBindsInRange_iff_forall {lo hi : Nat} {ps : List Pat} :
    PatListBindsInRange lo hi ps ↔ ∀ p ∈ ps, PatBindsInRange lo hi p := by
  induction ps with
  | nil => simp [PatListBindsInRange]
  | cons p ps ih =>
    simp only [PatListBindsInRange, List.mem_cons, forall_eq_or_imp, ih]

mutual

theorem PatBindsInRange.mono {lo1 hi1 lo2 hi2 : Nat} (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    ∀ {p : Pat}, PatBindsInRange lo1 hi1 p → PatBindsInRange lo2 hi2 p
  | .bind _, ⟨n, hn1, hn2, hEq⟩ => ⟨n, Nat.le_trans hlo hn1, Nat.lt_of_lt_of_le hn2 hhi, hEq⟩
  | .literal _, _ | .wildcard, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _, h => PatListBindsInRange.mono hlo hhi h
  | .global _ _, h | .orElse _ _ _, h | .load _, h | .repeat _ _, h
  | .record _ _, h | .constructAs _ _ _ _, h => False.elim h

theorem PatListBindsInRange.mono {lo1 hi1 lo2 hi2 : Nat} (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    ∀ {ps : List Pat}, PatListBindsInRange lo1 hi1 ps → PatListBindsInRange lo2 hi2 ps
  | [], _ => trivial
  | _ :: _, ⟨hd, tl⟩ => ⟨hd.mono hlo hhi, tl.mono hlo hhi⟩

end

/-- Every emitted binding `(p, rhs)` in `binds` binds only fresh `_p<n>` with `lo ≤ n < hi`. -/
def BindsInRange (lo hi : Nat) (binds : LetBinds) : Prop :=
  ∀ b ∈ binds, PatBindsInRange lo hi b.1

theorem BindsInRange.mono {lo1 hi1 lo2 hi2 : Nat} (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    {binds : LetBinds} (h : BindsInRange lo1 hi1 binds) : BindsInRange lo2 hi2 binds :=
  fun b hb => (h b hb).mono hlo hhi

theorem BindsInRange.nil (lo hi : Nat) : BindsInRange lo hi [] :=
  fun _ h => by cases h

theorem BindsInRange.append {lo hi : Nat} {b1 b2 : LetBinds}
    (h1 : BindsInRange lo hi b1) (h2 : BindsInRange lo hi b2) : BindsInRange lo hi (b1 ++ b2) := by
  intro b hb
  rcases List.mem_append.mp hb with hb1 | hb2
  · exact h1 b hb1
  · exact h2 b hb2

mutual

theorem matchPatSVal_notPEGe_aux {c : Nat} :
    ∀ (p : Pat) (sv : SVal) (sbinds : SEnv),
      SValNotPEGe c sv →
      matchPatSVal p sv = .matched sbinds →
      SEnvNotPEGe c sbinds ∧ sbinds.map Prod.fst = patBoundVars p
  | .wildcard, _, sbinds, _, hm => by
    simp only [matchPatSVal, MatchDec.matched.injEq] at hm
    subst hm; exact ⟨(fun _ h => by cases h), rfl⟩
  | .bind x, sv, sbinds, hsv, hm => by
    simp only [matchPatSVal, MatchDec.matched.injEq] at hm
    subst hm
    refine ⟨fun q hq => ?_, rfl⟩
    simp only [List.mem_singleton] at hq; subst hq; exact hsv
  | .literal n, .lit m, sbinds, _, hm => by
    unfold matchPatSVal at hm
    split at hm
    · split at hm
      · simp only [MatchDec.matched.injEq] at hm; subst hm; exact ⟨(fun _ h => by cases h), rfl⟩
      · cases hm
    · cases hm
  | .literal _, .subLit _ _, _, _, hm => by
    unfold matchPatSVal at hm; split at hm <;> cases hm
  | .literal _, .var _, _, _, hm | .literal _, .tuple _, _, _, hm
  | .literal _, .array _, _, _, hm | .literal _, .ctor _ _ _, _, _, hm
  | .literal _, .ptr _, _, _, hm => by cases hm
  | .tuple ps, .tuple svs, sbinds, hsv, hm
  | .tuple ps, .array svs, sbinds, hsv, hm
  | .array ps, .tuple svs, sbinds, hsv, hm
  | .array ps, .array svs, sbinds, hsv, hm => by
    unfold matchPatSVal at hm
    split at hm
    · exact matchPatListSVal_notPEGe_aux ps svs sbinds hsv hm
    · cases hm
  | .tuple _, .lit _, _, _, hm | .tuple _, .subLit _ _, _, _, hm
  | .tuple _, .var _, _, _, hm | .tuple _, .ctor _ _ _, _, _, hm
  | .tuple _, .ptr _, _, _, hm | .array _, .lit _, _, _, hm
  | .array _, .subLit _ _, _, _, hm | .array _, .var _, _, _, hm
  | .array _, .ctor _ _ _, _, _, hm | .array _, .ptr _, _, _, hm => by cases hm
  | .construct ty c' ps, sv, sbinds, hsv, hm => by
    cases ty with
    | named tyNm targs =>
      cases targs with
      | nil =>
        cases sv with
        | ctor ty' c'' svs =>
          unfold matchPatSVal at hm
          split at hm
          · exact matchPatListSVal_notPEGe_aux ps svs sbinds hsv hm
          · cases hm
        | _ => cases hm
      | cons _ _ => cases hm
    | _ => cases hm
  | .global _ _, _, _, _, hm | .orElse _ _ _, _, _, _, hm | .load _, _, _, _, hm
  | .repeat _ _, _, _, _, hm | .record _ _, _, _, _, hm | .constructAs _ _ _ _, _, _, _, hm => by
    cases hm
termination_by p _ _ _ _ => sizeOf p

theorem matchPatListSVal_notPEGe_aux {c : Nat} :
    ∀ (ps : List Pat) (svs : List SVal) (sbinds : SEnv),
      SValListNotPEGe c svs →
      matchPatListSVal ps svs = .matched sbinds →
      SEnvNotPEGe c sbinds ∧ sbinds.map Prod.fst = InlineFuse.patListBoundVars ps
  | [], [], sbinds, _, hm => by
    simp only [matchPatListSVal, MatchDec.matched.injEq] at hm
    subst hm; exact ⟨(fun _ h => by cases h), rfl⟩
  | p :: ps, sv :: svs, sbinds, ⟨hsv, hsvs⟩, hm => by
    unfold matchPatListSVal at hm
    cases h1 : matchPatSVal p sv with
    | noMatch => rw [h1] at hm; cases hm
    | unknown => rw [h1] at hm; cases hm
    | matched b1 =>
      rw [h1] at hm
      cases h2 : matchPatListSVal ps svs with
      | noMatch => rw [h2] at hm; cases hm
      | unknown => rw [h2] at hm; cases hm
      | matched b2 =>
        rw [h2] at hm
        simp only [MatchDec.matched.injEq] at hm; subst hm
        have ⟨hb1, hn1⟩ := matchPatSVal_notPEGe_aux p sv b1 hsv h1
        have ⟨hb2, hn2⟩ := matchPatListSVal_notPEGe_aux ps svs b2 hsvs h2
        exact ⟨hb1.append hb2, by simp [InlineFuse.patListBoundVars, hn1, hn2]⟩
  | [], _ :: _, _, _, hm | _ :: _, [], _, _, hm => by cases hm
termination_by ps _ _ _ _ => sizeOf ps

end

mutual

theorem freshPat_props :
    ∀ (p : Pat) (st : PEState),
      isSimplePat p = true →
      let res := freshPat p st
      st.nextId ≤ res.2.nextId ∧
      PatBindsInRange st.nextId res.2.nextId res.1.1 ∧
      SEnvNotPEGe res.2.nextId res.1.2 ∧
      res.1.2.map Prod.fst = patBoundVars p
  | .bind x, st, _ => by
    simp only [freshPat, allocFresh, patBoundVars]
    refine ⟨by omega, ⟨st.nextId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩, ?_, rfl⟩
    intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact notPEGe_peVarName_of_lt (Nat.lt_succ_self _)
  | .literal _, st, _ => ⟨Nat.le_refl _, trivial, (fun _ h => by cases h), rfl⟩
  | .wildcard, st, _ => ⟨Nat.le_refl _, trivial, (fun _ h => by cases h), rfl⟩
  | .tuple ps, st, h | .array ps, st, h | .construct _ _ ps, st, h => by
    have ih := freshPatList_props ps st h
    unfold freshPat
    rcases hres : freshPatList ps st with ⟨⟨ps', bs⟩, st'⟩
    rw [hres] at ih; dsimp only at ih ⊢
    exact ih
  | .global _ _, _, h | .orElse _ _ _, _, h | .load _, _, h | .repeat _ _, _, h
  | .record _ _, _, h | .constructAs _ _ _ _, _, h => by cases h

theorem freshPatList_props :
    ∀ (ps : List Pat) (st : PEState),
      isSimplePatList ps = true →
      let res := freshPatList ps st
      st.nextId ≤ res.2.nextId ∧
      PatListBindsInRange st.nextId res.2.nextId res.1.1 ∧
      SEnvNotPEGe res.2.nextId res.1.2 ∧
      res.1.2.map Prod.fst = InlineFuse.patListBoundVars ps
  | [], st, _ => ⟨Nat.le_refl _, trivial, (fun _ h => by cases h), rfl⟩
  | p :: ps, st, h => by
    simp only [isSimplePatList, Bool.and_eq_true] at h
    have hp := freshPat_props p st h.1
    unfold freshPatList
    rcases h1 : freshPat p st with ⟨⟨p', b1⟩, st1⟩
    rw [h1] at hp; dsimp only at hp ⊢
    have hps := freshPatList_props ps st1 h.2
    rcases h2 : freshPatList ps st1 with ⟨⟨ps', b2⟩, st2⟩
    rw [h2] at hps; dsimp only at hps ⊢
    refine ⟨Nat.le_trans hp.1 hps.1,
      ⟨hp.2.1.mono (Nat.le_refl _) hps.1, hps.2.1.mono hp.1 (Nat.le_refl _)⟩,
      (hp.2.2.1.mono hps.1).append hps.2.2.1, ?_⟩
    simp [InlineFuse.patListBoundVars, hp.2.2.2, hps.2.2.2]

end

theorem tryFoldHelperCall_notPEGe {c : Nat} {nm : String} {svArgs : List SVal} {svRes : SVal}
    (hf : tryFoldHelperCall nm svArgs = some svRes) : SValNotPEGe c svRes := by
  unfold tryFoldHelperCall at hf
  split at hf <;> (try split at hf) <;>
    simp only [Option.some.injEq, reduceCtorEq] at hf <;>
    subst hf <;>
    simp [SValNotPEGe, SValListNotPEGe]

private theorem emitResidual_syntax_props {lo : Nat} (bs : LetBinds) (rhs : Expr) (st : PEState)
    (hle : lo ≤ st.nextId) (hbs : BindsInRange lo st.nextId bs) :
    let res := emitResidual bs rhs st
    lo ≤ res.2.nextId ∧ BindsInRange lo res.2.nextId res.1.1 ∧
      SValNotPEGe res.2.nextId res.1.2 := by
  unfold emitResidual allocFresh; dsimp only
  refine ⟨by omega, ?_, notPEGe_peVarName_of_lt (Nat.lt_succ_self _)⟩
  refine (hbs.mono (Nat.le_refl _) (Nat.le_succ _)).append ?_
  intro b hb
  simp only [List.mem_singleton] at hb; subst hb
  exact ⟨st.nextId, hle, Nat.lt_succ_self _, rfl⟩

theorem selectArmSVal_clean_and_scoped {sv : SVal} {arms : List (Pat × Expr)}
    {sbinds : SEnv} {armBody : Expr} {c : Nat} {bound : List String}
    (hsv : SValNotPEGe c sv)
    (hclean : isCleanArms arms = true)
    (hscoped : scopedArms bound arms = true)
    (hsel : selectArmSVal sv arms = some (sbinds, armBody)) :
    isCleanExpr armBody = true ∧
    SEnvNotPEGe c sbinds ∧
    scopedExpr (sbinds.map Prod.fst ++ bound) armBody = true := by
  induction arms with
  | nil => cases hsel
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp only [isCleanArms, scopedArms, Bool.and_eq_true] at hclean hscoped
    unfold selectArmSVal at hsel
    cases hm : matchPatSVal p sv with
    | matched bs =>
      rw [hm] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have ⟨hnb, hnames⟩ := matchPatSVal_notPEGe_aux p sv bs hsv hm
      refine ⟨hclean.1.2, hnb, ?_⟩
      rw [hnames]; exact hscoped.1
    | noMatch =>
      rw [hm] at hsel
      exact ih hclean.2 hscoped.2 hsel
    | unknown => rw [hm] at hsel; cases hsel

theorem lookup_ne_none_of_mem_map_fst {α : Type} {xs : List (String × α)} {x : String}
    (hx : x ∈ xs.map Prod.fst) : xs.lookup x ≠ none := by
  induction xs with
  | nil => simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.mem_cons] at hx
    unfold List.lookup
    cases hkx : (x == k) with
    | true => simp
    | false =>
      rcases hx with rfl | hmem
      · simp at hkx
      · exact ih hmem

theorem map_fst_zip_eq {α β : Type} {xs : List α} {ys : List β} (hlen : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, ih (Nat.succ.inj hlen)]

mutual

/-- Unified syntactic invariants of `peExpr`: monotonic counter, emitted bindings strictly
in `[st.nextId, st'.nextId)`, and result `SVal` free of `_p<n>` with `n ≥ st'.nextId`. -/
theorem peExpr_syntax_props (cfg : PEConfig) (fnMap : List (String × Fn))
    (hfnClean : ∀ p ∈ fnMap, isCleanExpr p.2.body = true)
    (hfnScoped : ∀ p ∈ fnMap, scopedExpr (p.2.params.map Prod.fst) p.2.body = true) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (e : Expr) (st : PEState),
      isCleanExpr e = true →
      scopedExpr (senv.map Prod.fst) e = true →
      SEnvNotPEGe st.nextId senv →
      let res := peExpr cfg fnMap fuel curFn dynFns senv e st
      st.nextId ≤ res.2.nextId ∧
      BindsInRange st.nextId res.2.nextId res.1.1 ∧
      SValNotPEGe res.2.nextId res.1.2
  | _, _, _, _, .literal n, st, _, _, _ => by
    rw [peExpr]
    split
    · exact ⟨Nat.le_refl _, BindsInRange.nil _ _, trivial⟩
    · exact emitResidual_syntax_props [] _ st (Nat.le_refl _) (BindsInRange.nil _ _)
  | _, _, _, senv, .var x, st, _, hsc, hsenv => by
    rw [peExpr]
    cases hl : senv.lookup x with
    | some sv => exact ⟨Nat.le_refl _, BindsInRange.nil _ _, hsenv.lookup hl⟩
    | none =>
      exact absurd hl (lookup_ne_none_of_mem_map_fst (List.contains_iff_mem.mp hsc))
  | _, _, _, _, .global _ _, _, h, _, _ => by cases h
  | _, _, _, _, .control _ _, _, h, _, _ => by cases h
  | fuel, cur, dyn, senv, .tuple xs, st, h, hsc, hsenv => by
    rw [peExpr]
    have hxs := peExprList_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv xs st h hsc hsenv
    rcases h1 : peExprList cfg fnMap fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at hxs; dsimp only at hxs ⊢
    exact hxs
  | fuel, cur, dyn, senv, .array xs, st, h, hsc, hsenv => by
    rw [peExpr]
    have hxs := peExprList_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv xs st h hsc hsenv
    rcases h1 : peExprList cfg fnMap fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at hxs; dsimp only at hxs ⊢
    exact hxs
  | fuel, cur, dyn, senv, .construct en targs c xs, st, h, hsc, hsenv => by
    rw [peExpr]
    have hxs := peExprList_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv xs st h hsc hsenv
    rcases h1 : peExprList cfg fnMap fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at hxs; dsimp only at hxs ⊢
    cases targs with
    | none => exact emitResidual_syntax_props bs _ st1 hxs.1 hxs.2.1
    | some ts =>
      cases ts with
      | nil => exact hxs
      | cons _ _ => exact emitResidual_syntax_props bs _ st1 hxs.1 hxs.2.1
  | fuel, cur, dyn, senv, .constructAs _ _ _ xs, st, h, hsc, hsenv
  | fuel, cur, dyn, senv, .record _ xs, st, h, hsc, hsenv
  | fuel, cur, dyn, senv, .update _ xs, st, h, hsc, hsenv => by
    rw [peExpr]
    have hxs := peExprList_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv xs st h hsc hsenv
    rcases h1 : peExprList cfg fnMap fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at hxs; dsimp only at hxs ⊢
    exact emitResidual_syntax_props bs _ st1 hxs.1 hxs.2.1
  | fuel, cur, dyn, senv, .repeat x _, st, h, hsc, hsenv
  | fuel, cur, dyn, senv, .slice x _ _, st, h, hsc, hsenv
  | fuel, cur, dyn, senv, .member x _, st, h, hsc, hsenv
  | fuel, cur, dyn, senv, .hint _ x _, st, h, hsc, hsenv => by
    rw [peExpr]
    have hx := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv x st h hsc hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at hx; dsimp only at hx ⊢
    exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
  | fuel, cur, dyn, senv, .store x, st, h, hsc, hsenv => by
    rw [peExpr]
    have hx := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv x st h hsc hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at hx; dsimp only at hx ⊢
    cases cfg.deferStore with
    | true => simp only [↓reduceIte]; exact hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
  | fuel, cur, dyn, senv, .load x, st, h, hsc, hsenv => by
    rw [peExpr]
    have hx := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv x st h hsc hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at hx; dsimp only at hx ⊢
    cases sv with
    | ptr inner => exact hx
    | _ => exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
  | fuel, cur, dyn, senv, .project x i, st, h, hsc, hsenv => by
    rw [peExpr]
    have hx := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv x st h hsc hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at hx; dsimp only at hx ⊢
    cases sv with
    | tuple svs | array svs =>
      dsimp only
      cases hi : svs[i]? with
      | some svi =>
        exact ⟨hx.1, hx.2.1, svalListNotPEGe_iff_forall.mp hx.2.2 svi (List.mem_of_getElem? hi)⟩
      | none => exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
    | _ => exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
  | fuel, cur, dyn, senv, .index x i, st, h, hsc, hsenv => by
    rw [peExpr]
    have hx := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv x st h hsc hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at hx; dsimp only at hx ⊢
    cases sv with
    | tuple svs | array svs =>
      dsimp only
      cases hi : svs[i]? with
      | some svi =>
        exact ⟨hx.1, hx.2.1, svalListNotPEGe_iff_forall.mp hx.2.2 svi (List.mem_of_getElem? hi)⟩
      | none => exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
    | _ => exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
  | fuel, cur, dyn, senv, .neg x, st, h, hsc, hsenv => by
    rw [peExpr]
    have hx := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv x st h hsc hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at hx; dsimp only at hx ⊢
    cases sv with
    | lit n =>
      cases n with
      | zero => exact ⟨hx.1, hx.2.1, trivial⟩
      | succ _ => exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
    | _ => exact emitResidual_syntax_props bs _ st1 hx.1 hx.2.1
  | fuel, cur, dyn, senv, .binary op l r, st, h, hsc, hsenv => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at h hsc
    rw [peExpr]
    have hl := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv l st h.1 hsc.1 hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv l st with ⟨⟨b1, sv1⟩, st1⟩
    rw [h1] at hl; dsimp only at hl ⊢
    have hr := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv r st1 h.2 hsc.2 (hsenv.mono hl.1)
    rcases h2 : peExpr cfg fnMap fuel cur dyn senv r st1 with ⟨⟨b2, sv2⟩, st2⟩
    rw [h2] at hr; dsimp only at hr ⊢
    have hle : st.nextId ≤ st2.nextId := Nat.le_trans hl.1 hr.1
    have hboth : BindsInRange st.nextId st2.nextId (b1 ++ b2) :=
      (hl.2.1.mono (Nat.le_refl _) hr.1).append (hr.2.1.mono hl.1 (Nat.le_refl _))
    split
    · split
      · exact ⟨hle, hboth, trivial⟩
      · exact emitResidual_syntax_props _ _ st2 hle hboth
    · split
      · split
        · exact ⟨hle, hboth, trivial⟩
        · exact ⟨hle, hboth, trivial⟩
      · exact emitResidual_syntax_props _ _ st2 hle hboth
    · split
      · exact ⟨hle, hboth, trivial⟩
      · exact emitResidual_syntax_props _ _ st2 hle hboth
    · exact emitResidual_syntax_props _ _ st2 hle hboth
  | fuel, cur, dyn, senv, .builtin op xs, st, h, hsc, hsenv => by
    rw [peExpr]
    have hxs := peExprList_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv xs st h hsc hsenv
    rcases h1 : peExprList cfg fnMap fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at hxs; dsimp only at hxs ⊢
    split
    · split
      · exact ⟨hxs.1, hxs.2.1, trivial⟩
      · exact emitResidual_syntax_props bs _ st1 hxs.1 hxs.2.1
    · exact emitResidual_syntax_props bs _ st1 hxs.1 hxs.2.1
  | fuel, cur, dyn, senv, .letValue p rhs body, st, h, hsc, hsenv => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at h hsc
    rw [peExpr]
    have hrhs := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv rhs st h.1.2 hsc.1 hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv rhs st with ⟨⟨bRhs, svRhs⟩, st1⟩
    rw [h1] at hrhs; dsimp only at hrhs ⊢
    cases hm : matchPatSVal p svRhs with
    | matched sbinds =>
      dsimp only
      have ⟨hnb, hnames⟩ := matchPatSVal_notPEGe_aux p svRhs sbinds hrhs.2.2 hm
      have hscBody : scopedExpr ((sbinds ++ senv).map Prod.fst) body = true := by
        rw [List.map_append, hnames]; exact hsc.2
      have hbody := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn (sbinds ++ senv) body st1
        h.2 hscBody (hnb.append (hsenv.mono hrhs.1))
      rcases h2 : peExpr cfg fnMap fuel cur dyn (sbinds ++ senv) body st1 with ⟨⟨bBody, svBody⟩, st2⟩
      rw [h2] at hbody; dsimp only at hbody ⊢
      exact ⟨Nat.le_trans hrhs.1 hbody.1,
        (hrhs.2.1.mono (Nat.le_refl _) hbody.1).append (hbody.2.1.mono hrhs.1 (Nat.le_refl _)),
        hbody.2.2⟩
    | noMatch | unknown =>
      dsimp only
      have hfp := freshPat_props p st1 h.1.1
      rcases hf : freshPat p st1 with ⟨⟨p', pBinds⟩, st2⟩
      rw [hf] at hfp; dsimp only at hfp ⊢
      have hscBody : scopedExpr ((pBinds ++ senv).map Prod.fst) body = true := by
        rw [List.map_append, hfp.2.2.2]; exact hsc.2
      have hbody := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn (pBinds ++ senv) body st2
        h.2 hscBody (hfp.2.2.1.append (hsenv.mono (Nat.le_trans hrhs.1 hfp.1)))
      rcases h2 : peExpr cfg fnMap fuel cur dyn (pBinds ++ senv) body st2 with ⟨⟨bBody, svBody⟩, st3⟩
      rw [h2] at hbody; dsimp only at hbody ⊢
      refine ⟨Nat.le_trans hrhs.1 (Nat.le_trans hfp.1 hbody.1), ?_, hbody.2.2⟩
      refine ((hrhs.2.1.mono (Nat.le_refl _) (Nat.le_trans hfp.1 hbody.1)).append ?_).append
        (hbody.2.1.mono (Nat.le_trans hrhs.1 hfp.1) (Nat.le_refl _))
      intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      exact hfp.2.1.mono hrhs.1 hbody.1
  | fuel, cur, dyn, senv, .matchValue scrut arms, st, h, hsc, hsenv => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at h hsc
    rw [peExpr.eq_def]; dsimp only
    have hscS := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv scrut st h.1 hsc.1 hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv scrut st with ⟨⟨bScrut, svScrut⟩, st1⟩
    rw [h1] at hscS; dsimp only at hscS ⊢
    cases hsel : selectArmSVal svScrut arms with
    | some sb =>
      rcases sb with ⟨sbinds, armBody⟩
      dsimp only
      have _ : sizeOf armBody < sizeOf arms := selectArmSVal_sizeOf hsel
      have ⟨hcleanArm, hnb, hscArm⟩ := selectArmSVal_clean_and_scoped hscS.2.2 h.2 hsc.2 hsel
      have hscArm' : scopedExpr ((sbinds ++ senv).map Prod.fst) armBody = true := by
        rw [List.map_append]; exact hscArm
      have harm := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn (sbinds ++ senv) armBody st1
        hcleanArm hscArm' (hnb.append (hsenv.mono hscS.1))
      rcases h2 : peExpr cfg fnMap fuel cur dyn (sbinds ++ senv) armBody st1 with ⟨⟨bArm, svArm⟩, st2⟩
      rw [h2] at harm; dsimp only at harm ⊢
      exact ⟨Nat.le_trans hscS.1 harm.1,
        (hscS.2.1.mono (Nat.le_refl _) harm.1).append (harm.2.1.mono hscS.1 (Nat.le_refl _)),
        harm.2.2⟩
    | none =>
      dsimp only
      let dyn' := match cur with | some nm => if dyn.contains nm then dyn else nm :: dyn | none => dyn
      have harms := peArms_state_mono cfg fnMap hfnClean hfnScoped fuel cur dyn' senv arms st1
        h.2 hsc.2 (hsenv.mono hscS.1)
      rcases h2 : peArms cfg fnMap fuel cur dyn' senv arms st1 with ⟨arms', st2⟩
      rw [h2] at harms; dsimp only at harms ⊢
      exact emitResidual_syntax_props bScrut _ st2 (Nat.le_trans hscS.1 harms)
        (hscS.2.1.mono (Nat.le_refl _) harms)
  | fuel, cur, dyn, senv, .call nm targs xs, st, h, hsc, hsenv => by
    rw [peExpr]
    have hxs := peExprList_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv xs st h hsc hsenv
    rcases h1 : peExprList cfg fnMap fuel cur dyn senv xs st with ⟨⟨bArgs, svArgs⟩, st1⟩
    rw [h1] at hxs; dsimp only at hxs ⊢
    cases targs with
    | none => exact emitResidual_syntax_props bArgs _ st1 hxs.1 hxs.2.1
    | some ts =>
      cases ts with
      | cons _ _ => exact emitResidual_syntax_props bArgs _ st1 hxs.1 hxs.2.1
      | nil =>
        dsimp only
        cases hf : tryFoldHelperCall nm svArgs with
        | some svRes => exact ⟨hxs.1, hxs.2.1, tryFoldHelperCall_notPEGe hf⟩
        | none =>
          dsimp only
          cases fuel with
          | zero => exact emitResidual_syntax_props bArgs _ st1 hxs.1 hxs.2.1
          | succ fuel' =>
            dsimp only
            cases hcal : lookupEligibleCallee cfg fnMap dyn nm svArgs st1.specSteps with
            | none => exact emitResidual_syntax_props bArgs _ st1 hxs.1 hxs.2.1
            | some callee =>
              dsimp only
              have hspec := PartialEval.lookupEligibleCallee_spec hcal
              have hcp := hfnClean (nm, callee) hspec.1
              have hscCal : scopedExpr (((callee.params.map Prod.fst).zip svArgs).map Prod.fst) callee.body = true := by
                rw [map_fst_zip_eq (by simp [hspec.2.2])]
                exact hfnScoped (nm, callee) hspec.1
              have hcalSEnv : SEnvNotPEGe st1.nextId ((callee.params.map Prod.fst).zip svArgs) := by
                intro p hp
                exact svalListNotPEGe_iff_forall.mp hxs.2.2 p.2 (List.of_mem_zip hp).2
              have hbody := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel' (some nm) dyn
                ((callee.params.map Prod.fst).zip svArgs) callee.body
                { st1 with specSteps := st1.specSteps - 1 } hcp hscCal hcalSEnv
              rcases h2 : peExpr cfg fnMap fuel' (some nm) dyn
                  ((callee.params.map Prod.fst).zip svArgs) callee.body
                  { st1 with specSteps := st1.specSteps - 1 } with ⟨⟨bCal, svRes⟩, st3⟩
              rw [h2] at hbody; dsimp only at hbody ⊢
              exact ⟨Nat.le_trans hxs.1 hbody.1,
                (hxs.2.1.mono (Nat.le_refl _) hbody.1).append (hbody.2.1.mono hxs.1 (Nat.le_refl _)),
                hbody.2.2⟩
termination_by fuel _ _ _ e _ _ _ _ => (fuel, sizeOf e)

theorem peExprList_syntax_props (cfg : PEConfig) (fnMap : List (String × Fn))
    (hfnClean : ∀ p ∈ fnMap, isCleanExpr p.2.body = true)
    (hfnScoped : ∀ p ∈ fnMap, scopedExpr (p.2.params.map Prod.fst) p.2.body = true) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (xs : List Expr) (st : PEState),
      isCleanList xs = true →
      scopedList (senv.map Prod.fst) xs = true →
      SEnvNotPEGe st.nextId senv →
      let res := peExprList cfg fnMap fuel curFn dynFns senv xs st
      st.nextId ≤ res.2.nextId ∧
      BindsInRange st.nextId res.2.nextId res.1.1 ∧
      SValListNotPEGe res.2.nextId res.1.2
  | _, _, _, _, [], st, _, _, _ => by
    rw [peExprList]; exact ⟨Nat.le_refl _, BindsInRange.nil _ _, trivial⟩
  | fuel, cur, dyn, senv, x :: xs, st, h, hsc, hsenv => by
    simp only [isCleanList, scopedList, Bool.and_eq_true] at h hsc
    rw [peExprList]
    have hx := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv x st h.1 hsc.1 hsenv
    rcases h1 : peExpr cfg fnMap fuel cur dyn senv x st with ⟨⟨b1, sv1⟩, st1⟩
    rw [h1] at hx; dsimp only at hx ⊢
    have hxs := peExprList_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn senv xs st1 h.2 hsc.2 (hsenv.mono hx.1)
    rcases h2 : peExprList cfg fnMap fuel cur dyn senv xs st1 with ⟨⟨b2, svs⟩, st2⟩
    rw [h2] at hxs; dsimp only at hxs ⊢
    exact ⟨Nat.le_trans hx.1 hxs.1,
      (hx.2.1.mono (Nat.le_refl _) hxs.1).append (hxs.2.1.mono hx.1 (Nat.le_refl _)),
      ⟨hx.2.2.mono hxs.1, hxs.2.2⟩⟩
termination_by fuel _ _ _ xs _ _ _ _ => (fuel, sizeOf xs)

theorem peArms_state_mono (cfg : PEConfig) (fnMap : List (String × Fn))
    (hfnClean : ∀ p ∈ fnMap, isCleanExpr p.2.body = true)
    (hfnScoped : ∀ p ∈ fnMap, scopedExpr (p.2.params.map Prod.fst) p.2.body = true) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (arms : List (Pat × Expr)) (st : PEState),
      isCleanArms arms = true →
      scopedArms (senv.map Prod.fst) arms = true →
      SEnvNotPEGe st.nextId senv →
      st.nextId ≤ (peArms cfg fnMap fuel curFn dynFns senv arms st).2.nextId
  | _, _, _, _, [], st, _, _, _ => by rw [peArms]
  | fuel, cur, dyn, senv, (p, b) :: rest, st, h, hsc, hsenv => by
    simp only [isCleanArms, scopedArms, Bool.and_eq_true] at h hsc
    rw [peArms]
    have hfp := freshPat_props p st h.1.1
    rcases hf : freshPat p st with ⟨⟨p', pBinds⟩, st1⟩
    rw [hf] at hfp; dsimp only at hfp ⊢
    have hscB : scopedExpr ((pBinds ++ senv).map Prod.fst) b = true := by
      rw [List.map_append, hfp.2.2.2]; exact hsc.1
    have hb := peExpr_syntax_props cfg fnMap hfnClean hfnScoped fuel cur dyn (pBinds ++ senv) b st1
      h.1.2 hscB (hfp.2.2.1.append (hsenv.mono hfp.1))
    rcases h1 : peExpr cfg fnMap fuel cur dyn (pBinds ++ senv) b st1 with ⟨⟨bArm, svArm⟩, st2⟩
    rw [h1] at hb; dsimp only at hb ⊢
    have hrest := peArms_state_mono cfg fnMap hfnClean hfnScoped fuel cur dyn senv rest st2 h.2 hsc.2
      (hsenv.mono (Nat.le_trans hfp.1 hb.1))
    rcases h2 : peArms cfg fnMap fuel cur dyn senv rest st2 with ⟨rest', st3⟩
    rw [h2] at hrest; dsimp only at hrest ⊢
    exact Nat.le_trans hfp.1 (Nat.le_trans hb.1 hrest)
termination_by fuel _ _ _ arms _ _ _ _ => (fuel, sizeOf arms)

end

end CleanAndFresh


end IxCC.AiurBackend.PartialEvalProof
