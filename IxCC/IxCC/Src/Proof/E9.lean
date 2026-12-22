import IxCC.Src.Proof.Unfold
import IxCC.Sem.Agrees

/-! # SrcEval: E9 only extends

E9 (`Program.strExpand?`) reads a string literal as its constructor form where a projection or a
recursor's major reads a constructor. Without it (`Program.noE9`: the `String.ofByteArray` pin
dropped, so `strExpand?` is `none`) those positions are stuck on a literal. `eval_e9_extends`:
every outcome of SrcEval without E9 other than `stuck` is the outcome with E9, for `eval`,
`apply`, `applyAll`, `fire`, `force`, `forceAll`, `evalConst` and `run`, at the same clock. So E9
changes only computations that were stuck.

Strong induction on the clock, in the order of `Src.Proof.Mono`. -/

namespace IxCC.Src

open IxCC.Sem (Result later)

/-- The program without E9: the same program with the `String.ofByteArray` pin dropped. -/
def Program.noE9 (p : Program) : Program :=
  { p with known := { p.known with stringOfByteArray := none } }

/-- `r'` is `r` wherever `r` is not stuck. -/
def Extends {α : Type} (r' r : Result α) : Prop := r ≠ .stuck → r' = r

namespace Extends

variable {α β : Type}

theorem refl (r : Result α) : Extends r r := fun _ => rfl

theorem of_eq {r' r : Result α} (h : r' = r) : Extends r' r := fun _ => h

theorem of_stuck {r' : Result α} : Extends r' .stuck := fun h => absurd rfl h

theorem bind {r r' : Result α} {f f' : α → Result β} (hr : Extends r' r)
    (hf : ∀ v, r = .ok v → Extends (f' v) (f v)) : Extends (r'.bind f') (r.bind f) := by
  intro hne
  cases r with
  | ok v => rw [hr (by simp)]; exact hf v rfl hne
  | stuck => exact absurd rfl hne
  | _ => rw [hr (by simp)]; rfl

end Extends

variable (p : Program)

theorem noE9_decl : p.noE9.decl? = p.decl? := rfl

theorem noE9_table : p.noE9.table = p.table := rfl

theorem noE9_headArity : p.noE9.headArity = p.headArity := rfl

theorem noE9_isQuotCtor : p.noE9.isQuotCtor = p.isQuotCtor := rfl

theorem noE9_strExpand (s : String) : p.noE9.strExpand? s = none := rfl

theorem noE9_natRepValue : p.noE9.natRepValue = p.natRepValue := by
  funext op ls vs
  have ha : p.noE9.asArray? = p.asArray? := funext (Program.asArray?_congr rfl rfl rfl)
  have hm : p.noE9.mkArray? = p.mkArray? := Program.mkArray?_congr rfl rfl rfl
  have hw : p.noE9.mkWord? = p.mkWord? := Program.mkWord?_congr rfl rfl rfl
  have hu : p.noE9.asWord? = p.asWord? := rfl
  have hk : p.noE9.known.uint64 = p.known.uint64 := rfl
  unfold Program.natRepValue
  rw [ha, hm, hw, hu, hk]

theorem noE9_arrayValue : p.noE9.arrayValue = p.arrayValue := by
  funext op ls sα vs
  have hl : p.noE9.asList? = p.asList? := funext (Program.asList?_congr rfl rfl)
  have ha : p.noE9.asArray? = p.asArray? := funext (Program.asArray?_congr rfl rfl rfl)
  have hm : p.noE9.mkArray? = p.mkArray? := Program.mkArray?_congr rfl rfl rfl
  unfold Program.arrayValue
  rw [hl, ha, hm, noE9_natRepValue]

theorem noE9_projectField_extends (s i : Nat) (v : Value) :
    Extends (p.projectField s i v) (p.noE9.projectField s i v) := by
  cases v with
  | str t => exact .of_stuck
  | _ => exact .refl _

theorem noE9_selectRule_extends (ind np : CId) (v : Value) :
    Extends (Result.ofOption (p.selectRule ind np v))
      (Result.ofOption (p.noE9.selectRule ind np v)) := by
  cases v with
  | str t => exact .of_stuck
  | _ => exact .refl _

/-- Every function of SrcEval extends its E9-free outcome at clock `k`. -/
structure E9At (k : Nat) : Prop where
  eval : ∀ ls ρ t, Extends (eval p k ls ρ t) (eval p.noE9 k ls ρ t)
  apply : ∀ f s, Extends (apply p k f s) (apply p.noE9 k f s)
  applyAll : ∀ f ss, Extends (applyAll p k f ss) (applyAll p.noE9 k f ss)
  fire : ∀ h ls args, Extends (fire p k h ls args) (fire p.noE9 k h ls args)
  force : ∀ s, Extends (force p k s) (force p.noE9 k s)
  forceAll : ∀ ss, Extends (forceAll p k ss) (forceAll p.noE9 k ss)
  evalConst : ∀ ls c, Extends (evalConst p k ls c) (evalConst p.noE9 k ls c)

section

variable {p} {k : Nat} (ih : ∀ j < k, E9At p j)
include ih

theorem e9_later {α : Type} {f f' : Nat → Result α} (h : ∀ j < k, Extends (f' j) (f j)) :
    Extends (later k f') (later k f) := by
  cases k with
  | zero => exact .refl _
  | succ j => exact h j (by omega)

theorem e9_force (s : Slot) : Extends (force p k s) (force p.noE9 k s) := by
  cases s with
  | val v => rw [force_val, force_val]; exact .refl _
  | name t ρ' ls' =>
    rw [force_name, force_name]
    exact e9_later ih fun j hj => (ih j hj).eval ls' ρ' t

theorem e9_forceAll : ∀ ss, Extends (forceAll p k ss) (forceAll p.noE9 k ss)
  | [] => by rw [forceAll_nil, forceAll_nil]; exact .refl _
  | s :: ss => by
    rw [forceAll_cons, forceAll_cons]
    exact .bind (e9_force ih s) fun _ _ => .bind (e9_forceAll ss) fun _ _ => .refl _

end

theorem e9_recChosen {k : Nat} (hf : ∀ s, Extends (force p k s) (force p.noE9 k s))
    (ls : Levels) (kind : RecKind) (ind np : CId) (majorIdx : Nat) (indices args : List Slot) :
    Extends (recChosen p k ls kind ind np majorIdx indices args)
      (recChosen p.noE9 k ls kind ind np majorIdx indices args) := by
  cases kind with
  | empty => exact .refl _
  | ordinary =>
    exact .bind (hf _) fun v _ => noE9_selectRule_extends p ind np v
  | subsingleton _ _ => exact .refl _

section

variable {p} {k : Nat} (ih : ∀ j < k, E9At p j)
include ih

theorem e9_fire (h : Head) (ls : Levels) (args : List Slot) :
    Extends (fire p k h ls args) (fire p.noE9 k h ls args) := by
  cases h with
  | ctor c =>
    rw [fire_ctor, fire_ctor, noE9_decl]
    cases p.decl? c with
    | none => exact .refl _
    | some d =>
      cases d with
      | ctor _ _ _ _ np _ _ =>
        exact .bind (e9_forceAll ih _) fun _ _ => .refl _
      | _ => exact .refl _
  | quotMk c =>
    rw [fire_quotMk, fire_quotMk]
    match args with
    | [_, _, a] => exact .bind (e9_force ih a) fun _ _ => .refl _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact .refl _
  | quotLift c =>
    rw [fire_quotLift, fire_quotLift]
    refine e9_later ih fun j hj => ?_
    match args with
    | [_, _, _, f, _, q] =>
      refine .bind ((ih j hj).force q) fun qv _ => ?_
      match qv with
      | .con c' _ _ [a] =>
        dsimp only
        rw [noE9_isQuotCtor]
        split
        · exact .bind ((ih j hj).force f) fun fv _ => (ih j hj).apply fv _
        · exact .refl _
      | .con _ _ _ [] | .con _ _ _ (_ :: _ :: _) | .lit _ | .str _ | .clo .. | .pap .. | .irr .. =>
        exact .refl _
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => exact .refl _
  | recr r =>
    rw [fire_recr, fire_recr]
    refine e9_later ih fun j hj => ?_
    rw [noE9_decl, noE9_table]
    cases p.decl? r with
    | none => exact .refl _
    | some d =>
      cases d with
      | recr _ _ _ np nmot nmin ni ind rules _ =>
        cases (p.table.recKindOf r).map (·.atLevels ls) with
        | none => exact .refl _
        | some kind =>
          refine .bind (e9_recChosen p (ih j hj).force ls kind ind np _ _ args) fun jf _ => ?_
          dsimp only
          cases rules[jf.1]? with
          | none => exact .refl _
          | some rule =>
            dsimp only
            cases peelLams (args.take (np + nmot + nmin) ++ jf.2).length rule.rhs with
            | none => exact .refl _
            | some body => exact (ih j hj).eval ls _ body
      | _ => cases (p.table.recKindOf r).map (·.atLevels ls) <;> exact .refl _
  | cases c =>
    rw [fire_cases, fire_cases]
    refine e9_later ih fun j hj => ?_
    rw [noE9_decl, noE9_table]
    cases p.table.resolveOf c with
    | none => exact .refl _
    | some res =>
      cases res with
      | case r =>
        dsimp only
        cases p.decl? r with
        | none => exact .refl _
        | some d =>
          cases d with
          | recr _ _ _ np _ _ ni ind _ _ =>
            cases (p.table.recKindOf r).map (·.atLevels ls) with
            | none => exact .refl _
            | some kind =>
              exact .bind (e9_recChosen p (ih j hj).force ls kind ind np _ _ args)
                fun jf _ => .bind ((ih j hj).force _) fun minor _ =>
                  (ih j hj).applyAll minor jf.2
          | _ => cases (p.table.recKindOf r).map (·.atLevels ls) <;> exact .refl _
      | _ => exact .refl _
  | prim op =>
    rw [fire_prim, fire_prim]
    exact .bind (e9_forceAll ih args) fun _ _ => .refl _
  | word w op =>
    rw [fire_word, fire_word]
    cases Program.wordForceSlots w op args with
    | none => exact .refl _
    | some toForce => exact .bind (e9_forceAll ih toForce) fun _ _ => .refl _
  | array op =>
    rw [fire_array, fire_array]
    cases Program.arrayForceSlots op args with
    | none => exact .refl _
    | some pair =>
      exact .bind (e9_forceAll ih pair.2) fun _ _ => by rw [noE9_arrayValue]; exact .refl _
  | limb op =>
    rw [fire_limb, fire_limb]
    cases Program.limbForceSlots op args with
    | none => exact .refl _
    | some toForce => exact .bind (e9_forceAll ih toForce) fun _ _ => .refl _

theorem e9_apply (f : Value) (s : Slot) : Extends (apply p k f s) (apply p.noE9 k f s) := by
  cases f with
  | clo b d body ρ' ls' =>
    rw [apply_clo, apply_clo]
    split
    · exact e9_later ih fun j hj => (ih j hj).eval ls' _ body
    · exact .refl _
  | pap h ls' args =>
    rw [apply_pap, apply_pap, noE9_headArity]
    split
    · exact e9_fire ih h ls' _
    · exact .refl _
  | _ =>
    rw [apply_other p k _ s (by intros; nofun) (by intros; nofun),
      apply_other p.noE9 k _ s (by intros; nofun) (by intros; nofun)]
    exact .refl _

theorem e9_applyAll : ∀ (f : Value) (ss : List Slot),
    Extends (applyAll p k f ss) (applyAll p.noE9 k f ss)
  | f, [] => by rw [applyAll_nil, applyAll_nil]; exact .refl _
  | f, s :: ss => by
    rw [applyAll_cons, applyAll_cons]
    exact .bind (e9_apply ih f s) fun v _ => e9_applyAll v ss

theorem e9_headValue (ls : Levels) (h : Head) :
    Extends (headValue p k ls h) (headValue p.noE9 k ls h) := by
  rw [headValue_eq, headValue_eq]
  rw [noE9_headArity]
  split
  · exact e9_fire ih h ls []
  · exact .refl _

theorem e9_evalConst (ls : Levels) (c : CId) :
    Extends (evalConst p k ls c) (evalConst p.noE9 k ls c) := by
  have hl : ∀ (t : Term), Extends (later k fun j => eval p j ls [] t)
      (later k fun j => eval p.noE9 j ls [] t) := fun t =>
    e9_later ih fun j hj => (ih j hj).eval ls [] t
  rw [evalConst_eq, evalConst_eq]
  rw [noE9_decl, noE9_table]
  cases p.table.resolveOf c with
  | some res =>
    cases res with
    | prim op => exact e9_headValue ih ls _
    | word w op _ => exact e9_headValue ih ls _
    | array op _ => exact e9_headValue ih ls _
    | limb op _ => exact e9_headValue ih ls _
    | csimp g vs _ => exact hl _
    | eqn _ body => exact hl _
    | case _ => exact e9_headValue ih ls _
  | none =>
    dsimp only
    cases p.decl? c with
    | none => exact .refl _
    | some d =>
      cases d with
      | ctor => exact e9_headValue ih ls _
      | recr => exact e9_headValue ih ls _
      | quot kind _ _ =>
        cases kind with
        | ctor => exact e9_headValue ih ls _
        | lift => exact e9_headValue ih ls _
        | _ => exact .refl _
      | defn kind safety _ _ v =>
        cases kind <;> cases safety <;> try exact .refl _
        · exact hl _
        · dsimp only
          split
          · exact hl _
          · exact .refl _
      | _ => exact .refl _

theorem e9_eval (ls : Levels) :
    ∀ (ρ : Env) (t : Term), Extends (eval p k ls ρ t) (eval p.noE9 k ls ρ t)
  | ρ, .var i => by
    rw [eval_var, eval_var]
    cases ρ[i]? with
    | some s => exact e9_force ih s
    | none => exact .refl _
  | ρ, .sort _ => by rw [eval_sort, eval_sort]; exact .refl _
  | ρ, .pi .. => by rw [eval_pi, eval_pi]; exact .refl _
  | ρ, .natLit _ => by rw [eval_natLit, eval_natLit]; exact .refl _
  | ρ, .strLit _ => by rw [eval_strLit, eval_strLit]; exact .refl _
  | ρ, .lam .. => by rw [eval_lam, eval_lam]; exact .refl _
  | ρ, .letE nonDep m r ty v body => by
    rw [eval_letE, eval_letE]
    split
    · exact e9_eval ls _ body
    · exact .bind (e9_eval ls ρ v) fun x _ => e9_eval ls _ body
  | ρ, .proj s i e => by
    rw [eval_proj, eval_proj]
    exact .bind (e9_eval ls ρ e) fun v _ => noE9_projectField_extends p s i v
  | ρ, .app f a m r => by
    rw [eval_app, eval_app]
    refine .bind (e9_eval ls ρ f) fun fv _ => ?_
    split
    · exact e9_apply ih fv _
    · cases m with
      | strict => exact .bind (e9_eval ls ρ a) fun x _ => e9_apply ih fv _
      | byName => exact e9_apply ih fv _
  | ρ, .const c us => by
    rw [eval_const, eval_const]
    exact e9_evalConst ih _ c

end

/-- Every clock level extends its E9-free outcome. -/
theorem e9At : ∀ k, E9At p k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    exact
      { eval := fun ls ρ t => e9_eval ih ls ρ t
        apply := fun f s => e9_apply ih f s
        applyAll := fun f ss => e9_applyAll ih f ss
        fire := fun h ls args => e9_fire ih h ls args
        force := fun s => e9_force ih s
        forceAll := fun ss => e9_forceAll ih ss
        evalConst := fun ls c => e9_evalConst ih ls c }

/-- **E9 only extends SrcEval**: an outcome without E9 other than `stuck` is the outcome with
it. -/
theorem eval_e9_extends (k : Nat) (ls : Levels) (ρ : Env) (t : Term) :
    eval p.noE9 k ls ρ t ≠ .stuck → eval p k ls ρ t = eval p.noE9 k ls ρ t :=
  (e9At p k).eval ls ρ t

theorem run_e9_extends (k : Nat) (root : CId) (xs : List Value) :
    run p.noE9 k root xs ≠ .stuck → run p k root xs = run p.noE9 k root xs := by
  rw [run_eq, run_eq]
  exact Extends.bind ((e9At p k).evalConst [] root) fun f _ => (e9At p k).applyAll f _

end IxCC.Src
