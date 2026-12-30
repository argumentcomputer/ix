import IxCC.Lam.Erase.Proof.Reg
import IxCC.Lam.Erase.Proof.Str

/-! # Erasure registers every constructor key it emits

Every builder of `Lam.Erase` keeps the constructor table's rows and
invariant (`CtorInv`) and returns terms whose constructor keys all have rows
in the final table (`RegT`): `ctorForm`, `ruleAlt` and `projForm` register a
key before they emit it, and everything else only combines terms. -/

set_option autoImplicit false

namespace IxCC.Lam.Erase.Proof

open IxCC.Src (CId Head Profile Levels)

/-- The recursive call erasure's helpers receive registers its keys. -/
def RecReg (I : Input) (rec : Rec) : Prop :=
  ∀ cx t, CSound I (rec cx t) fun t' T => RegT T t'

/-- An alternative whose key has a row and whose body registers its keys. -/
def AltReg (T : CTab) (a : Alt) : Prop :=
  ∃ k n b, a = .mk k n b ∧ (∃ n', T k n') ∧ RegT T b

theorem RegT.case_of {T : CTab} {s : Term} {alts : List Alt} {d : Option Term} (hs : RegT T s)
    (ha : ∀ a ∈ alts, AltReg T a) (hd : ∀ t ∈ d, RegT T t) : RegT T (.case s alts d) :=
  .case hs (fun k n b h => by
      obtain ⟨k', n', b', e, hk, _⟩ := ha _ h
      cases e
      exact hk)
    (fun k n b h => by
      obtain ⟨k', n', b', e, _, hb⟩ := ha _ h
      cases e
      exact hb) hd

theorem CSound.filterMapM_all {I : Input} {γ β : Type} {f : γ → M (Option β)}
    {P : β → CTab → Prop} :
    ∀ {xs : List γ}, (∀ x ∈ xs, CSound I (f x) fun o T => ∀ y ∈ o, P y T) →
      CSound I (xs.filterMapM f) fun ys T => ∀ y ∈ ys, P y T
  | [], _ => CSound.pure fun _ _ h => by cases h
  | x :: xs, h => by
    rw [List.filterMapM_cons]
    refine CSound.bind (h x List.mem_cons_self) fun o => ?_
    have ih := CSound.filterMapM_all (f := f) (P := P) fun z hz => h z (List.mem_cons_of_mem _ hz)
    cases o with
    | none => exact ih.imp fun ys T hys _ => hys
    | some y =>
      exact CSound.bind ih fun ys => CSound.pure fun T hys hy z hz =>
        (List.mem_cons.1 hz).elim (fun e => e ▸ hy y rfl) (hys z)

/-! ## Arguments -/

section Args

variable {I : Input} {rec : Rec} (hrec : RecReg I rec)
include hrec

theorem reg_strictArg (cx : Cx) (x : Src.Term.Arg) :
    CSound I (strictArg rec cx x) fun y T => RegT T y.1 := by
  obtain ⟨a, m, r⟩ := x
  unfold strictArg
  by_cases hr : r.irrP cx.prof = true
  · simp only [hr, ↓reduceIte]
    exact CSound.pure fun _ => .box
  · have hr' : r.irrP cx.prof = false := by simpa using hr
    simp only [hr', Bool.false_eq_true, ↓reduceIte]
    cases m with
    | strict => exact CSound.bind (hrec cx a) fun t => CSound.pure fun _ ht => ht
    | byName => exact CSound.decline

theorem reg_strictArgs (cx : Cx) (args : List Src.Term.Arg) :
    CSound I (strictArgs rec cx args) fun ys T => ∀ y ∈ ys, RegT T y.1 :=
  CSound.mapM_all fun x _ => reg_strictArg hrec cx x

theorem reg_bindArgs : ∀ (cx : Cx) (xs : List (Src.Term.Arg × Bool)),
    CSound I (bindArgs rec cx xs) fun r T => ∀ v ∈ r.1, RegT T v
  | cx, [] => by
    unfold bindArgs
    exact CSound.pure fun _ _ h => by cases h
  | cx, ((a, m, r), ok) :: rest => by
    unfold bindArgs
    by_cases hr : r.irrP cx.prof = true
    · simp only [hr, ↓reduceIte]
      exact CSound.bind (reg_bindArgs cx rest) fun ⟨ls, rs, cx'⟩ =>
        CSound.pure fun _ h => h
    · have hr' : r.irrP cx.prof = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, ↓reduceIte]
      cases m with
      | byName =>
        dsimp only
        cases ok with
        | true =>
          simp only [↓reduceIte]
          exact CSound.bind (reg_bindArgs cx rest) fun ⟨ls, rs, cx'⟩ =>
            CSound.pure fun _ h => h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact CSound.decline_bind
      | strict =>
        exact CSound.bind (hrec cx a) fun v =>
          CSound.bind (reg_bindArgs (cx.extra 1) rest) fun ⟨ls, rs, cx'⟩ =>
            CSound.pure fun _ h hv w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ hv) (h w)

theorem reg_refTerm (cx : Cx) (ref : Ref) :
    CSound I (refTerm rec cx ref) fun t T => RegT T t := by
  cases ref with
  | box => exact CSound.pure fun _ => .box
  | lvl l => exact CSound.pure fun _ => .var _
  | name a => exact hrec cx a

omit hrec in
theorem fieldArgs_reg {T : CTab} (cx : Cx) (fields : List (Option Nat)) :
    ∀ a ∈ fields.map (fun
      | some l => (cx.lvl l, Mode.strict)
      | none => (Term.box, Mode.strict)), RegT T a.1 := by
  intro a ha
  obtain ⟨o, _, rfl⟩ := List.mem_map.1 ha
  cases o with
  | some l => exact .var _
  | none => exact .box

theorem reg_minorApp (cx : Cx) (minor : Ref) (fields : List (Option Nat)) :
    CSound I (minorApp rec cx minor fields) fun t T => RegT T t := by
  unfold minorApp
  cases minor with
  | box => exact CSound.pure fun _ => RegT.apps .box (fieldArgs_reg cx fields)
  | lvl l => exact CSound.pure fun _ => RegT.apps (.var _) (fieldArgs_reg cx fields)
  | name m =>
    dsimp only
    exact CSound.bind (hrec _ _) fun body' =>
      CSound.pure fun _ h => RegT.apps (.tick h) fun a ha =>
        fieldArgs_reg cx fields a (List.mem_of_mem_drop ha)

end Args

/-! ## `ruleAlt` -/

theorem reg_ruleAlt (I : Input) (r : CId) (q : Profile) (base : Nat) (ind : CId) (j : Nat)
    (rule : Src.Rule) :
    CSound I (ruleAlt I r q base ind j rule) fun x T => T x.1 x.2.1 := by
  unfold ruleAlt
  split
  · next s lv ind' cidx np nf ty hd =>
    dsimp only
    split
    · next hc =>
      exact CSound.bind (csound_registerCtor I _ _ _
        ⟨rule.ctor, s, lv, ind', cidx, np, nf, ty, hd, rfl, Input.keptCount_prof I _ _ _⟩)
        fun _ => CSound.pure fun _ h => h
    · exact CSound.decline_bind
  · exact CSound.decline

/-! ## Saturated forms -/

section Forms

variable {I : Input} {rec : Rec} (hrec : RecReg I rec)
include hrec

theorem reg_primForm (wf : ProgWF I) (cx : Cx) (op : Src.PrimOp) (args : List Src.Term.Arg) :
    CSound I (primForm I rec cx op args) fun t T => RegT T t := by
  unfold primForm
  dsimp only
  have hk : CSound I (strictArgs rec cx args >>= fun args' =>
      (Pure.pure (Term.prim (Prim.ofSrc op) (args'.map (·.1))) : M Term)) fun t T => RegT T t :=
    CSound.bind (reg_strictArgs hrec cx args) fun args' => CSound.pure fun _ h =>
      .prim fun a ha => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        exact h y hy
  split
  · exact CSound.bind (csound_registerBool I wf) fun _ => hk.imp fun _ _ h _ => h
  · exact hk

theorem reg_wordForm (cx : Cx) (w : Src.Width) (op : Src.WordOp) (args : List Src.Term.Arg) :
    CSound I (wordForm I rec cx w op args) fun t T => RegT T t := by
  unfold wordForm
  dsimp only
  refine CSound.ite (fun _ => ?_) fun _ => CSound.decline_bind
  by_cases hdw : (w == .w64 && op.isDivWide) = true
  · simp only [hdw, ↓reduceIte]
    cases args with
    | nil => exact CSound.decline
    | cons a0 r0 => cases r0 with
      | nil => exact CSound.decline
      | cons a1 r1 => cases r1 with
        | nil => exact CSound.decline
        | cons a2 r2 => cases r2 with
          | nil => exact CSound.decline
          | cons a3 r3 => cases r3 with
            | cons _ _ => split <;> first | exact CSound.decline | (exfalso; simp_all)
            | nil =>
              rcases a3 with ⟨t3, m3, rel3⟩
              cases rel3 with
              | proof pw =>
                cases pw with
                | allZero ps =>
                  cases ps with
                  | nil =>
                    exact CSound.bind (reg_strictArgs hrec cx [a0, a1, a2]) fun args' => CSound.pure fun _ h =>
                      .prim fun a ha => by
                        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
                        exact h y hy
                  | cons _ _ => exact CSound.decline
                | never => exact CSound.decline
              | type => exact CSound.decline
              | rel => exact CSound.decline
  · simp only [hdw, Bool.false_eq_true, ↓reduceIte]
    exact CSound.bind (reg_strictArgs hrec cx args) fun args' => CSound.pure fun _ h =>
      .prim fun a ha => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        exact h y hy

omit hrec in
theorem reg_arrayPrimTerm {T : CTab} {bt bf : CId} {op : Src.ArrayOp} {v1 v2 v3 body : Term}
    (hbody : arrayPrimTerm bt bf op v1 v2 v3 = some body)
    (hbt : T (.src bt) 0) (hbf : T (.src bf) 0)
    (h1 : RegT T v1) (h2 : RegT T v2) (h3 : RegT T v3) : RegT T body := by
  cases op with
  | mk | emptyWithCapacity | size | pop | toLimbs | ofLimbs =>
    simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
    exact .prim fun a ha => by simp at ha; subst ha; exact h1
  | push | getInternal =>
    simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
    exact .prim fun a ha => by simp at ha; rcases ha with rfl | rfl <;> assumption
  | getD =>
    simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
    refine RegT.case_of (.prim fun a ha => ?_) (fun a ha => ?_) (fun _ h => by cases h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h2
      · exact .prim fun b hb => by simp at hb; subst hb; exact h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨.src bt, 0, _, rfl, ⟨0, hbt⟩, .prim fun b hb => by
          simp at hb; rcases hb with rfl | rfl <;> assumption⟩
      · exact ⟨.src bf, 0, _, rfl, ⟨0, hbf⟩, h3⟩
  | set | setIfInBounds =>
    simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
    refine RegT.case_of (.prim fun a ha => ?_) (fun a ha => ?_) (fun _ h => by cases h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h2
      · exact .prim fun b hb => by simp at hb; subst hb; exact h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨.src bt, 0, _, rfl, ⟨0, hbt⟩, .prim fun b hb => by
          simp at hb; rcases hb with rfl | rfl | rfl <;> assumption⟩
      · exact ⟨.src bf, 0, _, rfl, ⟨0, hbf⟩, h1⟩
  | extract | copySlice | swap => simp [arrayPrimTerm] at hbody

theorem reg_arrayForm (wf : ProgWF I) (cx : Cx) (op : Src.ArrayOp) (args : List Src.Term.Arg) :
    CSound I (arrayForm I rec cx op args) fun t T => RegT T t := by
  unfold arrayForm
  dsimp only
  refine CSound.ite (fun hc => ?_) fun _ => CSound.decline_bind
  simp only [Bool.and_eq_true] at hc
  have hp := arrayPinsOk_of_B hc.2
  split
  · next bf hbf =>
    split
    · next bt hbt =>
      have hbfEq : bf = hp.bf := by rw [hp.hBf] at hbf; cases hbf; rfl
      have hbtEq : bt = hp.bt := by rw [hp.hBt] at hbt; cases hbt; rfl
      subst hbfEq; subst hbtEq
      refine CSound.ite (fun _ => ?_) fun _ => CSound.decline_bind
      refine CSound.bind (csound_registerArrayPins I wf hp) fun _ =>
        CSound.bind (reg_bindArgs hrec cx _) fun ⟨lets, refs, cx'⟩ =>
          CSound.bind (reg_refTerm hrec cx' _) fun v1 =>
            CSound.bind (reg_refTerm hrec cx' _) fun v2 =>
              CSound.bind (reg_refTerm hrec cx' _) fun v3 => ?_
      split
      · next body hbody =>
        exact CSound.pure fun _ hr3 hr2 hr1 hlets hbools =>
          RegT.wrapLets hlets (reg_arrayPrimTerm hbody hbools.2 hbools.1 hr1 hr2 hr3)
      · exact CSound.decline
    · exact CSound.decline
  · exact CSound.decline

theorem reg_quotMkForm (cx : Cx) (args : List Src.Term.Arg) :
    CSound I (quotMkForm rec cx args) fun t T => RegT T t := by
  unfold quotMkForm
  exact CSound.bind (reg_bindArgs hrec cx _) fun ⟨lets, refs, cx'⟩ =>
    CSound.bind (reg_refTerm hrec cx' _) fun e => CSound.pure fun _ he hb => RegT.wrapLets hb he

theorem reg_quotLiftForm (cx : Cx) (args : List Src.Term.Arg) :
    CSound I (quotLiftForm rec cx args) fun t T => RegT T t := by
  unfold quotLiftForm
  exact CSound.bind (reg_bindArgs hrec cx _) fun ⟨lets, refs, cx'⟩ =>
    CSound.bind (reg_refTerm hrec cx' _) fun f =>
      CSound.bind (reg_refTerm hrec cx' _) fun x =>
        CSound.pure fun _ hx hf hb => RegT.wrapLets hb (.tick (.app hf hx))

theorem reg_ctorForm (cx : Cx) (c : CId) (q : Profile) (args : List Src.Term.Arg) :
    CSound I (ctorForm I rec cx c q args) fun t T => RegT T t := by
  unfold ctorForm
  split
  · next sf lv ind cidx np nf ty hd =>
    split
    · exact CSound.pure fun _ => .lit _
    · refine CSound.bind (reg_bindArgs hrec cx _) fun ⟨lets, refs, cx'⟩ => ?_
      dsimp only
      split
      · exact CSound.bind (reg_strictArgs hrec cx' _) fun fs =>
          CSound.pure fun _ hf hb => RegT.wrapLets hb (.prim fun a ha => by
            rcases List.mem_append.1 ha with ha | ha
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
              exact hf y hy
            · simp only [List.mem_singleton] at ha
              subst ha
              exact .lit _)
      · refine CSound.bind (CSound.filterMapM_all (P := fun f T => RegT T f)
          fun x _ => ?_) fun fields => ?_
        · obtain ⟨⟨a, m, r⟩, j⟩ := x
          dsimp only
          split
          · exact CSound.bind (reg_strictArg hrec cx' (a, m, r)) fun y =>
              CSound.pure fun _ hy z hz => by cases hz; exact hy
          · split
            · exact CSound.decline_bind
            · exact CSound.pure fun _ _ h => by cases h
        · refine CSound.ite (fun _ => CSound.decline) fun _ => ?_
          split
          · split
            · next f =>
              exact CSound.pure fun _ hF hb => RegT.wrapLets hb (hF f List.mem_cons_self)
            · exact CSound.decline
          · exact CSound.bind (csound_registerCtor I _ _ _
              ⟨c, sf, lv, ind, cidx, np, nf, ty, hd, rfl, Input.keptCount_prof I _ _ _⟩)
              fun _ => CSound.pure fun _ hk hF hb => RegT.wrapLets hb (.con ⟨_, hk⟩ hF)
  · exact CSound.decline

theorem reg_casesForm (wf : ProgWF I) (cx : Cx) (c r : CId) (q : Profile) (args : List Src.Term.Arg) :
    CSound I (casesForm I rec cx c r q args) fun t T => RegT T t := by
  unfold casesForm
  split
  · next sf k lv np nmot nmin ni ind rules ty hd =>
    dsimp only
    refine CSound.bind (reg_bindArgs hrec cx _) fun ⟨lets, refs, cx'⟩ => ?_
    dsimp only
    split
    · exact CSound.bind (CSound.pure (R := fun b _ => b = Term.trap.tick) fun _ => rfl) fun body =>
        CSound.pure fun _ hbody hb => by subst hbody; exact RegT.wrapLets hb (.tick .trap)
    · exact CSound.bind (reg_minorApp hrec cx' _ _) fun body =>
        CSound.pure fun _ hm hb => RegT.wrapLets hb (.tick hm)
    · split
      · exact CSound.decline_bind
      · split
        · exact CSound.bind (reg_minorApp hrec cx' _ _) fun body =>
            CSound.pure fun _ hm hb => RegT.wrapLets hb (.tick hm)
        · refine CSound.ite (fun _ => ?_) fun _ => ?_
          · refine CSound.ite (fun hpB => ?_) fun _ => CSound.decline_bind
            have hp := arrayPinsOk_of_B hpB
            exact CSound.bind (csound_registerArrayPins I wf hp) fun _ =>
              CSound.bind (reg_refTerm hrec cx' _) fun scrut =>
                CSound.bind (reg_minorApp hrec _ _ _) fun body =>
                  CSound.pure fun _ hm hsc _ hb =>
                    RegT.wrapLets hb (.tick (.letE (.prim fun a ha => by
                      simp at ha; subst ha; exact hsc) hm))
          · refine CSound.bind (reg_refTerm hrec cx' _) fun scrut =>
              CSound.bind (CSound.mapM_all (P := fun a T => AltReg T a) fun x _ => ?_) fun alts =>
                CSound.bind (CSound.pure (R := fun b _ => b = (scrut.case alts none).tick)
                  fun _ => rfl) fun body => CSound.pure fun _ hbody halts hsc hb => ?_
            · obtain ⟨rule, j⟩ := x
              dsimp only
              exact CSound.bind (reg_ruleAlt I r q cx'.depth ind j rule) fun ⟨key, arity, fields⟩ =>
                CSound.bind (reg_minorApp hrec _ _ _) fun body =>
                  CSound.pure fun _ hm ha => ⟨key, arity, body, rfl, ⟨_, ha⟩, hm⟩
            · subst hbody
              exact RegT.wrapLets hb (.tick (RegT.case_of hsc halts fun _ h => by cases h))
    · exact CSound.decline_bind
  · exact CSound.decline

theorem reg_recForm (cx : Cx) (r : CId) (q : Profile) (args : List Src.Term.Arg) :
    CSound I (recForm I rec cx r q args) fun t T => RegT T t := by
  unfold recForm
  split
  · next sf k lv np nmot nmin ni ind rules ty hd =>
    dsimp only
    refine CSound.bind (reg_bindArgs hrec cx _) fun ⟨lets, refs, cx'⟩ => ?_
    dsimp only
    refine CSound.ite (fun _ => CSound.decline_bind) fun _ => ?_
    refine CSound.bind (CSound.mapM_all (P := fun y T => RegT T y.1) fun x _ => ?_) fun argTerms =>
      CSound.bind (csound_globalId I _) fun g =>
        CSound.pure fun _ _ ha hb => RegT.wrapLets hb (RegT.apps (.glob g) ha)
    obtain ⟨ref, i⟩ := x
    dsimp only
    refine CSound.ite (fun _ => ?_) fun _ => ?_
    · exact CSound.bind (reg_refTerm hrec cx' ref) fun t => CSound.pure fun _ h => h
    · cases ref with
      | box =>
        dsimp only
        refine CSound.ite (fun _ => CSound.decline_bind) fun _ => ?_
        exact CSound.pure fun _ => .box
      | lvl l =>
        dsimp only
        refine CSound.ite (fun _ => CSound.decline_bind) fun _ => ?_
        refine CSound.ite (fun _ => CSound.decline_bind) fun _ => ?_
        exact CSound.pure fun _ => .var _
      | name m =>
        dsimp only
        refine CSound.ite (fun _ => CSound.decline_bind) fun _ => ?_
        refine CSound.ite (fun _ => ?_) fun _ => ?_
        · exact CSound.bind (hrec cx' m) fun t => CSound.pure fun _ ht => ht
        · split
          · split
            · refine CSound.ite (fun _ => ?_) fun _ => CSound.decline
              exact CSound.pure fun _ => .var _
            · exact CSound.decline
          · refine CSound.ite (fun _ => CSound.decline_bind) fun _ => ?_
            refine CSound.bind (hrec cx' m) fun t => ?_
            split
            · next t' hs => exact CSound.pure fun _ ht => RegT.setModes hs ht
            · exact CSound.decline
  · exact CSound.decline

theorem reg_saturated (wf : ProgWF I) (cx : Cx) (h : Head) (q : Profile)
    (args : List Src.Term.Arg) :
    CSound I (saturated I rec cx h q args) fun t T => RegT T t := by
  unfold saturated
  cases h with
  | prim op => exact reg_primForm hrec wf cx op args
  | word w op => exact reg_wordForm hrec cx w op args
  | array op => exact reg_arrayForm hrec wf cx op args
  | limb _ => exact CSound.decline
  | ctor c => exact reg_ctorForm hrec cx c q args
  | quotMk c => exact reg_quotMkForm hrec cx args
  | quotLift c => exact reg_quotLiftForm hrec cx args
  | cases c =>
    dsimp only
    split
    · next r hres => exact reg_casesForm hrec wf cx c r q args
    · exact CSound.decline
  | recr r => exact reg_recForm hrec cx r q args

end Forms

/-! ## Spines and terms -/

section Spines

variable {I : Input} {rec : Rec} (hrec : RecReg I rec)
include hrec

theorem reg_special (wf : ProgWF I) (cx : Cx) (h : Head) (q : Profile) (args : List Src.Term.Arg) :
    CSound I (special I rec cx h q args) fun t T => RegT T t := by
  unfold special
  dsimp only
  refine CSound.ite (fun _ => ?_) fun _ => ?_
  · exact CSound.bind (csound_globalId I _) fun g =>
      CSound.bind (reg_strictArgs hrec cx args) fun args' =>
        CSound.pure fun _ ha _ => RegT.apps (.glob g) ha
  · exact CSound.bind (reg_saturated hrec wf cx h _ _) fun t =>
      CSound.bind (reg_strictArgs hrec cx _) fun args' =>
        CSound.pure fun _ ha hs => RegT.apps hs ha

theorem reg_plainConst (cx : Cx) (c : CId) (q : Profile) (args : List Src.Term.Arg) :
    CSound I (plainConst I rec cx c q args) fun t T => RegT T t := by
  unfold plainConst
  dsimp only
  split
  · refine CSound.bind (CSound.mapM_all (P := fun y T => RegT T y.1) fun x _ => ?_) fun lazyArgs =>
      CSound.bind (csound_globalId I _) fun g =>
        CSound.bind (reg_strictArgs hrec cx _) fun rest' =>
          CSound.pure fun _ hr _ hl => RegT.apps (.glob g) fun a ha =>
            (List.mem_append.1 ha).elim (hl a) (hr a)
    obtain ⟨⟨x, sm, r⟩, i⟩ := x
    dsimp only
    split
    · exact CSound.pure fun _ => .box
    · exact CSound.bind (hrec cx x) fun t => CSound.pure fun _ ht => ht
    · exact CSound.decline
    · exact CSound.decline
  · exact CSound.bind (csound_globalId I _) fun g =>
      CSound.bind (reg_strictArgs hrec cx args) fun args' =>
        CSound.pure fun _ ha _ => RegT.apps (.glob g) ha

theorem reg_constSpine (wf : ProgWF I) (cx : Cx) (c : CId) (us : List Ixon.Univ)
    (args : List Src.Term.Arg) :
    CSound I (constSpine I rec cx c us args) fun t T => RegT T t := by
  unfold constSpine
  dsimp only
  refine CSound.ite (fun _ => CSound.decline_bind) fun _ => ?_
  split
  · exact reg_special hrec wf cx _ _ args
  · exact reg_special hrec wf cx _ _ args
  · exact reg_special hrec wf cx _ _ args
  · exact CSound.decline
  · exact reg_special hrec wf cx _ _ args
  · exact reg_plainConst hrec cx c _ args
  · exact reg_plainConst hrec cx c _ args
  · split
    · exact reg_special hrec wf cx _ _ args
    · exact reg_special hrec wf cx _ _ args
    · exact reg_special hrec wf cx _ _ args
    · exact reg_special hrec wf cx _ _ args
    · exact reg_plainConst hrec cx c _ args
    · refine CSound.ite (fun _ => ?_) fun _ => CSound.decline
      exact reg_plainConst hrec cx c _ args
    · exact CSound.decline
    · exact CSound.decline

theorem reg_projForm (wf : ProgWF I) (cx : Cx) (s i : Nat) (e : Src.Term) :
    CSound I (projForm I rec cx s i e) fun t T => RegT T t := by
  unfold projForm
  refine CSound.bind (hrec cx e) fun e' => ?_
  split
  · next k hk =>
    split
    · next fields hf =>
      split
      · next cls hcls =>
        refine CSound.ite (fun _ => CSound.pure fun _ he => .letE he .box) fun _ => ?_
        refine CSound.ite (fun _ => ?_) fun _ => ?_
        · refine CSound.ite (fun hpB => ?_) fun _ => CSound.decline_bind
          exact CSound.bind (csound_registerArrayPins I wf (arrayPinsOk_of_B hpB)) fun _ =>
            CSound.pure fun _ _ he => .prim fun a ha => by simp at ha; subst ha; exact he
        · refine CSound.ite (fun _ => CSound.pure fun _ he => he) fun _ => ?_
          split
          · next sf lv ind cidx np nf ty hd =>
            exact CSound.bind (csound_registerCtor I _ _ _
              ⟨k, sf, lv, ind, cidx, np, nf, ty, hd, rfl, rfl⟩)
              fun _ => CSound.pure fun _ hr he => .proj ⟨_, hr⟩ he
          · exact CSound.decline
      · exact CSound.decline
    · exact CSound.decline
  · exact CSound.decline

end Spines

/-- A byte list spine registers its keys where both `List` constructors have rows. -/
theorem regT_byteList {T : CTab} {cNil cCons : CId} (hn : T (.src cNil) 0) (hc : T (.src cCons) 2) :
    ∀ bs : List Nat, RegT T (byteList cNil cCons bs)
  | [] => .con ⟨0, hn⟩ (by simp)
  | b :: bs => .con ⟨2, hc⟩ (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact .lit _
      · exact regT_byteList hn hc bs)

/-- A `List` spine registers its keys where both `List` constructors have rows and its elements
register theirs. -/
theorem regT_listTerm {T : CTab} {cNil cCons : CId} (hn : T (.src cNil) 0) (hc : T (.src cCons) 2) :
    ∀ {ts : List Term}, (∀ t ∈ ts, RegT T t) → RegT T (listTerm cNil cCons ts)
  | [], _ => .con ⟨0, hn⟩ (by simp)
  | _ :: _, h => .con ⟨2, hc⟩ (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact h _ List.mem_cons_self
      · exact regT_listTerm hn hc fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem valTerm_src (I : Input) (c : CId) (fs : List Val) :
    valTerm I (.con (.src c) fs) = .con (.src c) (valTerms I fs) := rfl

theorem mem_valTerms {I : Input} :
    ∀ {ws : List Val} {t : Term}, t ∈ valTerms I ws → ∃ w ∈ ws, t = valTerm I w
  | [], _, h => by simp [valTerms] at h
  | w :: _, _, h => by
    simp only [valTerms, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨w, List.mem_cons_self, rfl⟩
    · obtain ⟨w', hw', rfl⟩ := mem_valTerms h
      exact ⟨w', List.mem_cons_of_mem _ hw', rfl⟩

/-- The elements of a `List` spine whose term registers its keys register theirs. -/
theorem regT_asList {T : CTab} {I : Input} {nilK : Key.CtorKey} {cCons : CId} :
    ∀ {l : Val} {xs : List Val}, Val.asList nilK (.src cCons) l = some xs →
      RegT T (valTerm I l) → ∀ x ∈ xs, RegT T (valTerm I x)
  | .con _ [], _, h, _, _, hx => by
    unfold Val.asList at h
    split at h
    · cases h; cases hx
    · cases h
  | .con k [hd, tl], _, h, hl, x, hx => by
    unfold Val.asList at h
    split at h
    · next hk =>
      subst hk
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [valTerm_src] at hl
      cases hl with
      | con _ hf =>
        have hhd : RegT T (valTerm I hd) := hf _ (by simp [valTerms])
        have htl : RegT T (valTerm I tl) := hf _ (by simp [valTerms])
        rcases List.mem_cons.1 hx with he | hx
        · exact he ▸ hhd
        · exact regT_asList hys htl x hx
    · cases h
  | .con _ [_], _, h, _, _, _ => by simp [Val.asList] at h
  | .con _ (_ :: _ :: _ :: _), _, h, _, _, _ => by simp [Val.asList] at h
  | .clos .., _, h, _, _, _ => by simp [Val.asList] at h
  | .lit _, _, h, _, _, _ => by simp [Val.asList] at h
  | .box, _, h, _, _, _ => by simp [Val.asList] at h

mutual

/-- The rows `registerForm` registers for a value: its kept fields', and its own as erasure keeps
it (the `List` rows of a native array, the row of a constructor kept under its key). -/
def RegV (I : Input) (T : CTab) : Src.Value → Prop
  | .con c ls _ fs =>
    match I.decl? c with
    | some (.ctor _ _ ind _ _ nf _) =>
      RegVFields I T c (Profile.normalize (Src.profileOf ls) (I.lvls c)) 0 fs ∧
        (if I.hasArray && some c == I.known.arrayMk then
          T (.src (I.known.listNil.getD 0)) 0 ∧ T (.src (I.known.listCons.getD 0)) 2
        else
          match I.unbox? ind (Profile.normalize (Src.profileOf ls) (I.lvls c)) with
          | some _ => True
          | none => T (I.ctorKey c) (I.keptCount c (Profile.normalize (Src.profileOf ls) (I.lvls c)) nf))
    | _ => True
  | _ => True

def RegVFields (I : Input) (T : CTab) (c : CId) (q : Profile) : Nat → List Src.Value → Prop
  | _, [] => True
  | j, f :: fs => (I.kept c q j = true → RegV I T f) ∧ RegVFields I T c q (j + 1) fs

end

theorem RegVFields.get {I : Input} {T : CTab} {c : CId} {q : Profile} :
    ∀ {i : Nat} {fs : List Src.Value}, RegVFields I T c q i fs →
      ∀ k f, fs[k]? = some f → I.kept c q (i + k) = true → RegV I T f
  | _, [], _, _, _, hk, _ => by simp at hk
  | i, g :: fs, h, k, f, hk, hkept => by
    simp only [RegVFields] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact h.1 hkept
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      exact RegVFields.get h.2 k f hk (by rw [← hkept]; congr 1; omega)

theorem CSound.check_bind {I : Input} {β : Type} {c : Bool} {code message : String}
    {k : Option CId} {f : Unit → M β} {R : β → CTab → Prop} (h : c = true → CSound I (f ()) R) :
    CSound I ((if c = true then Pure.pure () else Erase.decline code message k : M Unit) >>= f) R := by
  cases c with
  | true => simp only [↓reduceIte, pure_bind]; exact h rfl
  | false => exact CSound.decline_bind

mutual

theorem csound_registerForm (I : Input) (wf : ProgWF I) :
    ∀ v : Src.Value, CSound I (registerForm I v) fun _ T => RegV I T v
  | .con c ls ps fs => by
    unfold registerForm
    split
    · next sf lv ind cidx np nf ty hd =>
      refine CSound.bind (csound_registerFormFields I wf c _ 0 fs) fun _ => ?_
      refine CSound.ite (fun harr => ?_) fun harr => ?_
      · refine CSound.check_bind fun hpB => ?_
        have hp := arrayPinsOk_of_B hpB
        exact (csound_registerArrayPins_rows I wf hp).imp fun _ T h hf => by
          simp only [RegV, hd, harr, ↓reduceIte]
          exact ⟨hf, h.2.2.1, h.2.2.2⟩
      · split
        · next j hu =>
          exact CSound.ite (fun _ => CSound.pure fun T hf => by
              simp only [RegV, hd, harr, hu]
              exact ⟨hf, trivial⟩)
            fun _ => CSound.decline
        · next hu =>
          exact (csound_registerCtor I _ cidx _
            ⟨c, sf, lv, ind, cidx, np, nf, ty, hd, rfl, Input.keptCount_prof I c _ nf⟩).imp
            fun _ T h hf => by
              simp only [RegV, hd, harr, Bool.false_eq_true, ↓reduceIte, hu]
              exact ⟨hf, h⟩
    · next hd => exact CSound.decline
  | .lit _ => CSound.pure fun _ => by simp [RegV]
  | .str _ => CSound.pure fun _ => by simp [RegV]
  | .irr .. => CSound.pure fun _ => by simp [RegV]
  | .clo .. => CSound.pure fun _ => by simp [RegV]
  | .pap .. => CSound.pure fun _ => by simp [RegV]

theorem csound_registerFormFields (I : Input) (wf : ProgWF I) (c : CId) (q : Profile) :
    ∀ (j : Nat) (fs : List Src.Value),
      CSound I (registerFormFields I c q j fs) fun _ T => RegVFields I T c q j fs
  | _, [] => CSound.pure fun _ => by simp [RegVFields]
  | j, f :: fs => by
    unfold registerFormFields
    refine CSound.bind (R₁ := fun _ T => I.kept c q j = true → RegV I T f) ?_ fun _ =>
      (csound_registerFormFields I wf c q (j + 1) fs).imp fun _ T h hf => by
        simp only [RegVFields]
        exact ⟨hf, h⟩
    refine CSound.ite (fun _ => (csound_registerForm I wf f).imp fun _ _ h _ => h) fun hk => ?_
    exact CSound.ite (fun _ => CSound.pure fun _ h => absurd h hk) fun _ => CSound.decline

end

section

variable {I : Input} {G : Key.GKey → GlobalId → Prop} {T : CTab}

mutual

/-- **The term of a checked constructor value's erasure registers its keys** where
`registerForm` registered the value's rows. -/
theorem regT_of_regV : ∀ {v : Src.Value} {w : Val}, VR I G v w → formOkB I v = true →
    RegV I T v → RegT T (valTerm I w)
  | _, _, .lit, _, _ => .lit _
  | _, _, .irr, _, _ => .box
  | _, _, .str _, hf, _ | _, _, .strE9 _ _, hf, _ | _, _, .strForm _ _ _ _, hf, _ => by
    simp [formOkB] at hf
  | _, _, .clo .., hf, _ => by simp [formOkB] at hf
  | _, _, .pap .., hf, _ => by simp [formOkB] at hf
  | _, _, .quot hd _, hf, _ => by simp [formOkB, hd] at hf
  | _, _, .unboxed hd _ hu hj ha _, hf, hr => by
    simp only [formOkB, hd, hu, beq_iff_eq, Bool.and_eq_true] at hf
    simp only [RegV, hd] at hr
    exact regT_of_regV ha (formOkNthB_get hf.2.1.2 hj)
      (RegVFields.get hr.1 _ _ hj (by rw [Nat.zero_add, Input.kept_prof]; exact hf.2.1.1))
  | _, _, .con (c := c) hd _ hu hna hk, hf, hr => by
    simp only [formOkB, hd, hu, beq_iff_eq, Bool.and_eq_true] at hf
    have harr : ¬(I.hasArray = true ∧ I.known.arrayMk = some c) := fun ⟨a, b⟩ => hna a b
    simp only [harr, ↓reduceIte] at hf
    have harr' : ¬(I.hasArray = true ∧ some c = I.known.arrayMk) := fun ⟨a, b⟩ => hna a b.symm
    simp only [RegV, hd, beq_iff_eq, Bool.and_eq_true, harr', ↓reduceIte, Input.unbox?_prof,
      hu] at hr
    unfold Input.ctorKey at hr ⊢
    rw [valTerm_src]
    exact .con ⟨_, hr.2⟩ fun t ht => by
      obtain ⟨f', hf', rfl⟩ := mem_valTerms ht
      exact regT_of_keptR hk hf.2 hr.1 f' hf'
  | _, _, .arr ha hp hmk _ _ hl has, hf, hr => by
    rw [hp.hMk] at hmk
    cases hmk
    obtain ⟨_, _, _, hdMk⟩ := hp.dMk
    rw [formOkB, hdMk] at hf
    dsimp only at hf
    rw [hp.noUnboxArr] at hf
    dsimp only at hf
    have hbeq : (I.known.arrayMk == some hp.cMk) = true := by rw [hp.hMk]; exact beq_iff_eq.2 rfl
    rw [ha, hbeq] at hf
    simp only [Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hf
    rw [RegV, hdMk] at hr
    dsimp only at hr
    have hbeq' : (some hp.cMk == I.known.arrayMk) = true := by rw [hp.hMk]; exact beq_iff_eq.2 rfl
    rw [ha, hbeq'] at hr
    simp only [Bool.and_self, ↓reduceIte, RegVFields] at hr
    have hl' := regT_of_regV hl (formOkNthB_get hf.2.2 rfl)
      (hr.1.1 (by rw [Input.kept_prof]; exact hf.2.1.2))
    exact .prim fun a ha' => by
      simp only [List.mem_singleton] at ha'
      subst ha'
      exact regT_listTerm hr.2.1 hr.2.2 fun t ht => by
        obtain ⟨x, hx, rfl⟩ := mem_valTerms ht
        exact regT_asList has hl' x hx

theorem regT_of_keptR {q : Profile} : ∀ {c : CId} {i : Nat} {fs : List Src.Value} {fs' : List Val},
    KeptR I G c i fs fs' → formOkKeptB I c i fs = true → RegVFields I T c q i fs →
      ∀ f' ∈ fs', RegT T (valTerm I f')
  | _, _, _, _, .nil, _, _, _, hf' => by cases hf'
  | _, _, _, _, .kept hk hv hr, hf, hreg, f', hf' => by
    simp only [formOkKeptB, hk, ↓reduceIte, Bool.and_eq_true] at hf
    simp only [RegVFields] at hreg
    have ih := regT_of_regV hv hf.1 (hreg.1 (by rw [Input.kept_prof]; exact hk))
    rcases List.mem_cons.1 hf' with he | hf'
    · exact he ▸ ih
    · exact regT_of_keptR hr hf.2 hreg.2 f' hf'
  | _, _, _, _, .drop hk _ hr, hf, hreg, f', hf' => by
    simp only [formOkKeptB, hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
    simp only [RegVFields] at hreg
    exact regT_of_keptR hr hf.2 hreg.2 f' hf'

end

end

theorem reg_strForm (I : Input) (wf : ProgWF I) (s : String) :
    CSound I (strForm I s) fun t T => RegT T t := by
  unfold strForm
  split
  · exact CSound.pure fun _ => .lit _
  · next v h =>
    refine CSound.ite (fun hc => ?_) fun hc => ?_
    · simp only [Input.strArrB, Bool.and_eq_true] at hc
      have hp := arrayPinsOk_of_B hc.1.1.1.2
      exact CSound.bind (csound_registerArrayPins_rows I wf hp) fun _ =>
        CSound.pure fun _ h => .prim fun a ha => by
          simp only [List.mem_singleton] at ha
          subst ha
          exact regT_byteList h.2.2.1 h.2.2.2 _
    · have hc' : I.strArrB = false := by simpa using hc
      unfold strFormBoxed
      refine CSound.bind (csound_registerForm I wf v) fun _ => ?_
      refine CSound.bind (CSound.ite (R := fun _ _ => formOkB I v = true)
        (fun hok => CSound.pure fun _ => hok) fun _ => CSound.decline) fun _ => ?_
      split
      · next w hw =>
        exact CSound.pure fun _ hok hreg =>
          regT_of_regV (G := fun _ _ => True) (vr_of_formOkB hok ((strImage_of_form I h hc') ▸ hw))
            hok hreg
      · exact CSound.decline

/-- Erasure of terms registers its keys at every fuel. -/
theorem reg_term (I : Input) (wf : ProgWF I) : ∀ n : Nat, RecReg I (term I n)
  | 0 => fun cx t => by
    unfold term
    exact CSound.decline
  | n + 1 => fun cx t => by
    have ih := reg_term I wf n
    unfold term
    dsimp only
    cases t with
    | var i =>
      dsimp only
      split
      · exact CSound.pure fun _ => .var _
      · exact CSound.pure fun _ => .box
      · exact CSound.decline
    | sort u => exact CSound.pure fun _ => .box
    | pi b d c => exact CSound.pure fun _ => .box
    | natLit k => exact CSound.pure fun _ => .lit _
    | strLit s => exact reg_strForm I wf s
    | lam b d body =>
      exact CSound.bind (ih cx.bind body) fun t => CSound.pure fun _ h => .lam h
    | letE nd m r ty v b =>
      dsimp only
      refine CSound.ite (fun _ => ?_) fun _ => ?_
      · exact CSound.bind (CSound.pure (R := fun v' _ => v' = Term.box) fun _ => rfl) fun v' =>
          CSound.bind (ih cx.bind b) fun b' => CSound.pure fun _ hb hv => by
            subst hv; exact .letE .box hb
      · exact CSound.bind (ih cx v) fun v' => CSound.bind (ih cx.bind b) fun b' =>
          CSound.pure fun _ hb hv => .letE hv hb
    | proj s i e => exact reg_projForm ih wf cx s i e
    | const c us =>
      dsimp only
      exact reg_constSpine ih wf cx c us []
    | app f a m r =>
      dsimp only
      split
      · exact reg_constSpine ih wf cx _ _ _
      · exact CSound.bind (ih cx _) fun h' =>
          CSound.bind (reg_strictArgs ih cx _) fun args' =>
            CSound.pure fun _ ha hh => RegT.apps hh ha

end IxCC.Lam.Erase.Proof
