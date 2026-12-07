import IxCC.Fir.Unit.Syntax
import IxCC.Fir.Proof.Unfold
import IxCC.Fir.Proof.Mono
import IxCC.Src.Proof.NatMap
import IxCC.Sem.Simulation

/-! # Compositional per-unit soundness (`UnitSound`) & certified DAG linking

Defines the open-world per-unit Fir evaluator (`evalUnit` / `evalUnitCall`)
parameterized by an abstract `ImportEnv`, states compositional per-unit
semantic soundness (`UnitSound`), and proves:

* `evalUnit_eq_linked`: exact clock-for-clock equality between open-world
  evaluation of a unit under the linked import environment and whole-program
  `Fir.eval` on the alpha-renamed linked `Fir.Program`.
* `linkUnits_sound` / `linkUnits_sound_export`: induction over the validated
  acyclic import DAG proving that if every unit satisfies `UnitSound` locally
  and `linkUnitsDetailed units = .ok L`, then every exported symbol of the
  linked `Fir.Program` refines its specification under whole-program `Fir.run`.
* `linkUnits_behaviour_sound`: full behavioural refinement (`Sem.Behaviour.Refines`,
  covering termination, non-wrongness, and divergence) via `Sem.Sim.refines`.
* `linkUnits_exact_eq`: exact clock-for-clock `Fir.run` equality under
  `UnitExactEq`.
* `relink_unchanged_unit` / `relink_leaf_edit` / `relink_preserve_export_spec`:
  incremental separate-compilation theorems proving that editing a single unit
  preserves `UnitSound` of every unaffected unit without re-verification. -/

set_option autoImplicit false

namespace IxCC.Fir.Unit

open IxCC.Sem (Result Behaviour ClockMono Sim later)

/-! ## 1. Open-world per-unit evaluator -/

/-- Abstract clocked semantics of a unit's imported functions, keyed by the
unit's local `FunId` slots (`≥ u.prog.size`). -/
abbrev ImportEnv := FunId → Nat → List Val → Result Val

mutual

/-- Open-world clocked evaluator for a single `FirUnit`: local functions
`f < u.prog.size` are evaluated directly in `u.prog`; external calls
`f ≥ u.prog.size` delegate to `impEnv`. -/
def evalUnit (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (c : Code) : Result Val :=
  match c with
  | .bind x (.call f as) c' =>
    match evalArgs ρ as with
    | some vs =>
      match evalUnitCall u impEnv k f vs with
      | .ok v => evalUnit u impEnv k (ρ.insert x v) J c'
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck
    | none => .stuck
  | .bind x r c' =>
    match evalRhs u.prog ρ r with
    | .ok v => evalUnit u impEnv k (ρ.insert x v) J c'
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck
  | .jp j ps r b c' =>
    evalUnit u impEnv k ρ
      ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J) c'
  | .jmp j as =>
    match _h : lookupJ j J, evalArgs ρ as with
    | some (e, rest), some vs =>
      if vs.length = e.params.length then
        if _hc : e.charged then
          match k with
          | 0 => .timeout
          | k + 1 => evalUnit u impEnv k (bindAll e.env e.params vs) (e.after rest) e.body
        else evalUnit u impEnv k (bindAll e.env e.params vs) (e.after rest) e.body
      else .stuck
    | _, _ => .stuck
  | .case x alts d =>
    match ρ.get? x with
    | some v =>
      match v.asCtor u.prog.known with
      | some (key, _) => evalUnitAlts u impEnv k ρ J key alts d
      | none => .stuck
    | none => .stuck
  | .ret a => Result.ofOption (a.eval ρ)
  | .tcall f as =>
    match evalArgs ρ as with
    | some vs => evalUnitCall u impEnv k f vs
    | none => .stuck
  | .trap => .trap
termination_by (k, c.size + jweight J)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       have hw := lookupJ_weight j _h
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, _hc, Bool.false_eq_true, ↓reduceIte] at hw
       simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
       omega)
    | (apply Prod.Lex.right
       simp only [Code.size]
       omega)

def evalUnitAlts (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (key : Key.CtorKey) (alts : List Alt) (d : Option Code) : Result Val :=
  match alts with
  | [] =>
    match d with
    | some c => evalUnit u impEnv k ρ J c
    | none => .stuck
  | .mk key' body :: rest =>
    if key' = key then evalUnit u impEnv k ρ J body
    else evalUnitAlts u impEnv k ρ J key rest d
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

def evalUnitCall (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (f : FunId)
    (vs : List Val) : Result Val :=
  if f < u.prog.size then
    match u.prog.fun? f with
    | some fd =>
      if vs.length = fd.params.length then
        match k with
        | 0 => .timeout
        | k + 1 => evalUnit u impEnv k (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
      else .stuck
    | none => .stuck
  else
    impEnv f k vs
termination_by (k, 0)

end

/-- Run a function `f` inside unit `u` under import environment `impEnv`. -/
def runUnit (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (f : FunId) (args : List Val) :
    Result Val :=
  evalUnitCall u impEnv k f args

/-! ### Unfolding equations for `evalUnit` -/

theorem evalUnit_bindCall (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (x : Var) (f : FunId) (as : List Arg) (c : Code) :
    evalUnit u impEnv k ρ J (.bind x (.call f as) c) =
      (Result.ofOption (evalArgs ρ as)).bind fun vs =>
        (evalUnitCall u impEnv k f vs).bind fun v => evalUnit u impEnv k (ρ.insert x v) J c := by
  rw [evalUnit]
  cases evalArgs ρ as with
  | none => rfl
  | some vs =>
    simp only [Result.ofOption, Result.bind_ok]
    cases evalUnitCall u impEnv k f vs <;> rfl

theorem evalUnit_bindRhs (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (x : Var) (r : Rhs) (c : Code) (hr : ∀ f as, r ≠ .call f as) :
    evalUnit u impEnv k ρ J (.bind x r c) =
      (evalRhs u.prog ρ r).bind fun v => evalUnit u impEnv k (ρ.insert x v) J c := by
  cases r with
  | call f as => exact absurd rfl (hr f as)
  | _ =>
    rw [evalUnit]
    all_goals first
      | (intro _ _ h; cases h)
      | (cases evalRhs u.prog ρ _ <;> rfl)

theorem evalUnit_jp (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (j : JoinId) (ps : List Var) (r : Bool) (b c : Code) :
    evalUnit u impEnv k ρ J (.jp j ps r b c) =
      evalUnit u impEnv k ρ
        ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J) c := by
  rw [evalUnit]

theorem evalUnit_jmp (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (j : JoinId) (as : List Arg) :
    evalUnit u impEnv k ρ J (.jmp j as) =
      (Result.ofOption (lookupJ j J)).bind fun p =>
        (Result.ofOption (evalArgs ρ as)).bind fun vs =>
          if vs.length = p.1.params.length then
            if p.1.charged then
              later k fun k => evalUnit u impEnv k (bindAll p.1.env p.1.params vs) (p.1.after p.2) p.1.body
            else evalUnit u impEnv k (bindAll p.1.env p.1.params vs) (p.1.after p.2) p.1.body
          else .stuck := by
  rw [evalUnit]
  cases lookupJ j J with
  | none => rfl
  | some p =>
    cases evalArgs ρ as with
    | none => rfl
    | some vs =>
      simp only [Result.ofOption, Result.bind_ok]
      split
      · split
        · cases k <;> rfl
        · rfl
      · rfl

theorem evalUnit_case (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (x : Var) (alts : List Alt) (d : Option Code) :
    evalUnit u impEnv k ρ J (.case x alts d) =
      (Result.ofOption (ρ.get? x)).bind fun v =>
        (Result.ofOption (v.asCtor u.prog.known)).bind fun kf =>
          evalUnitAlts u impEnv k ρ J kf.1 alts d := by
  rw [evalUnit]
  cases ρ.get? x with
  | none => rfl
  | some v =>
    simp only [Result.ofOption, Result.bind_ok]
    cases v.asCtor u.prog.known <;> rfl

theorem evalUnit_ret (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (a : Arg) : evalUnit u impEnv k ρ J (.ret a) = Result.ofOption (a.eval ρ) := by
  rw [evalUnit]

theorem evalUnit_tcall (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (f : FunId) (as : List Arg) :
    evalUnit u impEnv k ρ J (.tcall f as) =
      (Result.ofOption (evalArgs ρ as)).bind fun vs => evalUnitCall u impEnv k f vs := by
  rw [evalUnit]
  cases evalArgs ρ as <;> rfl

theorem evalUnit_trap (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry) :
    evalUnit u impEnv k ρ J .trap = .trap := by
  rw [evalUnit]

theorem evalUnitAlts_nil (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (key : Key.CtorKey) (d : Option Code) :
    evalUnitAlts u impEnv k ρ J key [] d =
      match d with | some c => evalUnit u impEnv k ρ J c | none => .stuck := by
  rw [evalUnitAlts.eq_def]

theorem evalUnitAlts_cons (u : FirUnit) (impEnv : ImportEnv) (k : Nat) (ρ : Env) (J : List JEntry)
    (key key' : Key.CtorKey) (body : Code) (rest : List Alt) (d : Option Code) :
    evalUnitAlts u impEnv k ρ J key (.mk key' body :: rest) d =
      if key' = key then evalUnit u impEnv k ρ J body
      else evalUnitAlts u impEnv k ρ J key rest d := by
  rw [evalUnitAlts.eq_def]

theorem evalUnitCall_local {u : FirUnit} (impEnv : ImportEnv) (k : Nat) {f : FunId}
    (hf : f < u.prog.size) (vs : List Val) :
    evalUnitCall u impEnv k f vs =
      (Result.ofOption (u.prog.fun? f)).bind fun fd =>
        if vs.length = fd.params.length then
          later k fun k => evalUnit u impEnv k (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
        else .stuck := by
  rw [evalUnitCall]
  simp only [hf, ↓reduceIte]
  cases u.prog.fun? f with
  | none => rfl
  | some fd =>
    simp only [Result.ofOption, Result.bind_ok]
    split
    · cases k <;> rfl
    · rfl

theorem evalUnitCall_import {u : FirUnit} (impEnv : ImportEnv) (k : Nat) {f : FunId}
    (hf : ¬ f < u.prog.size) (vs : List Val) :
    evalUnitCall u impEnv k f vs = impEnv f k vs := by
  rw [evalUnitCall]
  simp only [hf, ↓reduceIte]

/-! ### Shallow `UnitKey` congruence -/

theorem unitKey_fun?_eq {u₁ u₂ : FirUnit} (hk : u₁.unitKey = u₂.unitKey) {f : FunId}
    (hf : f < u₁.prog.size) : u₁.prog.fun? f = u₂.prog.fun? f := by
  have hsz : u₁.prog.size = u₂.prog.size := congrArg UnitKey.size hk
  have hlf : u₁.unitKey.localFuns = u₂.unitKey.localFuns := congrArg UnitKey.localFuns hk
  have h1 : u₁.unitKey.localFuns[f]? = some (u₁.prog.fun? f) := by
    simp [FirUnit.unitKey, List.getElem?_map, List.getElem?_range hf]
  have h2 : u₂.unitKey.localFuns[f]? = some (u₂.prog.fun? f) := by
    simp [FirUnit.unitKey, List.getElem?_map, List.getElem?_range (hsz ▸ hf)]
  rw [hlf] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem evalRhs_congr {P Q : Fir.Program}
    (hkn : P.known = Q.known)
    (hbool : ∀ b, boolVal P b = boolVal Q b)
    (hlist : listCtors P.ctors P.known = listCtors Q.ctors Q.known)
    (ρ : Env) (r : Rhs) : evalRhs P ρ r = evalRhs Q ρ r := by
  cases r with
  | arg a => rfl
  | ctor c as => rfl
  | proj x c i => simp [evalRhs, hkn]
  | prim op as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => rfl
    | some vs =>
      dsimp only
      unfold primResult
      cases natArgs vs with
      | none => dsimp only; rw [hlist]
      | some ns =>
        dsimp only
        cases op.sem ns with
        | none => dsimp only; rw [hlist]
        | some res =>
          cases res with
          | nat n => rfl
          | bool b => dsimp only; rw [hbool]
  | call f as => rfl

section UnitKeyCongr

private theorem evalUnit_congr_unitKey_aux (u₁ u₂ : FirUnit) (impEnv : ImportEnv)
    (hk : u₁.unitKey = u₂.unitKey) :
    ∀ k,
      (∀ ρ J c, evalUnit u₁ impEnv k ρ J c = evalUnit u₂ impEnv k ρ J c) ∧
      (∀ f vs, evalUnitCall u₁ impEnv k f vs = evalUnitCall u₂ impEnv k f vs) := by
  have hsz : u₁.prog.size = u₂.prog.size := congrArg UnitKey.size hk
  have hct : u₁.prog.ctors = u₂.prog.ctors := congrArg UnitKey.ctors hk
  have hkn : u₁.prog.known = u₂.prog.known := congrArg UnitKey.known hk
  have hbool : ∀ b, boolVal u₁.prog b = boolVal u₂.prog b := by
    intro b; simp [boolVal, Program.ctorInfo?, hct, hkn]
  have hlist : listCtors u₁.prog.ctors u₁.prog.known = listCtors u₂.prog.ctors u₂.prog.known := by
    rw [hct, hkn]
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hcall : ∀ f vs, evalUnitCall u₁ impEnv k f vs = evalUnitCall u₂ impEnv k f vs := by
      intro f vs
      by_cases hf : f < u₁.prog.size
      · rw [evalUnitCall_local impEnv k hf, evalUnitCall_local impEnv k (hsz ▸ hf)]
        rw [unitKey_fun?_eq hk hf]
        cases u₂.prog.fun? f with
        | none => rfl
        | some fd =>
          simp only [Result.ofOption, Result.bind_ok]
          split
          · cases k with
            | zero => rfl
            | succ k' => exact (ih k' (Nat.lt_succ_self k')).1 _ [] fd.body
          · rfl
      · rw [evalUnitCall_import impEnv k hf, evalUnitCall_import impEnv k (hsz ▸ hf)]
    have hcode : ∀ m ρ J c, c.size + jweight J ≤ m →
        evalUnit u₁ impEnv k ρ J c = evalUnit u₂ impEnv k ρ J c := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro ρ J c hm
        match c with
        | .bind x (.call f as) c' =>
          rw [evalUnit_bindCall, evalUnit_bindCall]
          refine Result.bind_congr _ fun vs => ?_
          rw [hcall]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c' (Nat.le_refl _)
        | .bind x (.arg a) c' =>
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalRhs_congr hkn hbool hlist]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c' (Nat.le_refl _)
        | .bind x (.ctor ci as) c' =>
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalRhs_congr hkn hbool hlist]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c' (Nat.le_refl _)
        | .bind x (.proj y ci i) c' =>
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalRhs_congr hkn hbool hlist]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c' (Nat.le_refl _)
        | .bind x (.prim op as) c' =>
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              evalRhs_congr hkn hbool hlist]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c' (Nat.le_refl _)
        | .jp j ps r b c' =>
          rw [evalUnit_jp, evalUnit_jp]
          have hlt : c'.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J) < m := by
            simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            omega
          exact ihm _ hlt ρ _ c' (Nat.le_refl _)
        | .jmp j as =>
          rw [evalUnit_jmp, evalUnit_jmp]
          cases hlu : lookupJ j J with
          | none => rfl
          | some p =>
            simp only [Result.ofOption, Result.bind_ok]
            refine Result.bind_congr _ fun vs => ?_
            split
            · split
              · cases k with
                | zero => rfl
                | succ k' => exact (ih k' (Nat.lt_succ_self k')).1 _ _ p.1.body
              · next hc =>
                have hw := jump_measure hlu (by simpa using hc)
                have hlt : p.1.body.size + jweight (p.1.after p.2) < m := by
                  simp only [Code.size] at hm hw
                  omega
                exact ihm _ hlt _ (p.1.after p.2) p.1.body (Nat.le_refl _)
            · rfl
        | .case x alts d =>
          rw [evalUnit_case, evalUnit_case, hkn]
          refine Result.bind_congr _ fun v => Result.bind_congr _ fun kf => ?_
          have halts : ∀ alts' : List Alt,
              Code.altsSize alts' + Code.optSize d + jweight J + 2 ≤ m →
              evalUnitAlts u₁ impEnv k ρ J kf.1 alts' d =
                evalUnitAlts u₂ impEnv k ρ J kf.1 alts' d := by
            intro alts'
            induction alts' with
            | nil =>
              intro ha
              rw [evalUnitAlts_nil, evalUnitAlts_nil]
              cases d with
              | none => rfl
              | some cd =>
                exact ihm (cd.size + jweight J)
                  (by simp only [Code.altsSize, Code.optSize] at ha; omega) ρ J cd (Nat.le_refl _)
            | cons alt rest iha =>
              intro ha
              cases alt with
              | mk key' body =>
                rw [evalUnitAlts_cons, evalUnitAlts_cons]
                split
                · exact ihm (body.size + jweight J)
                    (by simp only [Code.altsSize] at ha; omega) ρ J body (Nat.le_refl _)
                · exact iha (by simp only [Code.altsSize] at ha; have := Code.size_pos body; omega)
          exact halts alts (by simp only [Code.size] at hm; omega)
        | .ret a => rw [evalUnit_ret, evalUnit_ret]
        | .tcall f as =>
          rw [evalUnit_tcall, evalUnit_tcall]
          exact Result.bind_congr _ fun vs => hcall f vs
        | .trap => rw [evalUnit_trap, evalUnit_trap]
    exact ⟨fun ρ J c => hcode (c.size + jweight J) ρ J c (Nat.le_refl _), hcall⟩

end UnitKeyCongr

theorem evalUnitCall_congr_unitKey {u₁ u₂ : FirUnit} (hk : u₁.unitKey = u₂.unitKey)
    (impEnv : ImportEnv) (k : Nat) (f : FunId) (vs : List Val) :
    evalUnitCall u₁ impEnv k f vs = evalUnitCall u₂ impEnv k f vs :=
  (evalUnit_congr_unitKey_aux u₁ u₂ impEnv hk k).2 f vs

/-! ## 2. Alpha-renaming preservation & exact relocation simulation -/

mutual

theorem renameCode_size (reloc : FunId → FunId) : (c : Code) → (renameCode reloc c).size = c.size
  | .bind _ _ k => by simp [renameCode, Code.size, renameCode_size reloc k]
  | .jp _ _ _ b k => by simp [renameCode, Code.size, renameCode_size reloc b, renameCode_size reloc k]
  | .jmp _ _ => rfl
  | .case _ alts d => by
    simp [renameCode, Code.size, renameAlts_size reloc alts, renameOpt_size reloc d]
  | .ret _ => rfl
  | .tcall _ _ => rfl
  | .trap => rfl

theorem renameAlts_size (reloc : FunId → FunId) :
    (alts : List Alt) → Code.altsSize (renameAlts reloc alts) = Code.altsSize alts
  | [] => rfl
  | .mk _ b :: rest => by
    simp [renameAlts, Code.altsSize, renameCode_size reloc b, renameAlts_size reloc rest]

theorem renameOpt_size (reloc : FunId → FunId) :
    (d : Option Code) → Code.optSize (renameOpt reloc d) = Code.optSize d
  | none => rfl
  | some c => by simp [renameOpt, Code.optSize, renameCode_size reloc c]

end

theorem renameJEntry_weight (reloc : FunId → FunId) (e : JEntry) :
    (renameJEntry reloc e).weight = e.weight := by
  simp [renameJEntry, JEntry.weight, renameCode_size]

theorem renameJStack_jweight (reloc : FunId → FunId) :
    ∀ (J : List JEntry), jweight (J.map (renameJEntry reloc)) = jweight J
  | [] => rfl
  | e :: rest => by
    simp [jweight, renameJEntry_weight, renameJStack_jweight reloc rest]

theorem lookupJ_map_rename (reloc : FunId → FunId) (j : JoinId) :
    ∀ (J : List JEntry),
      lookupJ j (J.map (renameJEntry reloc)) =
        (lookupJ j J).map fun p => (renameJEntry reloc p.1, p.2.map (renameJEntry reloc))
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, lookupJ, renameJEntry]
    split
    · rfl
    · exact lookupJ_map_rename reloc j rest

theorem renameJEntry_after (reloc : FunId → FunId) (e : JEntry) (rest : List JEntry) :
    (renameJEntry reloc e).after (rest.map (renameJEntry reloc)) =
      (e.after rest).map (renameJEntry reloc) := by
  unfold JEntry.after renameJEntry
  split <;> rfl

theorem callTargetValid_cases {u : FirUnit} {f : FunId} {n : Nat}
    (h : callTargetValid u f n = true) :
    f < u.prog.size ∨ (¬ f < u.prog.size ∧ ∃ imp ∈ u.imports, imp.localId = f) := by
  unfold callTargetValid at h
  by_cases hf : f < u.prog.size
  · exact .inl hf
  · simp only [hf, ↓reduceIte] at h
    cases hfind : u.imports.find? (·.localId == f) with
    | none => simp [hfind] at h
    | some imp =>
      have hmem := List.mem_of_find?_eq_some hfind
      have heq := List.find?_some hfind
      simp only [beq_iff_eq] at heq
      exact .inr ⟨hf, imp, hmem, heq⟩

/-- Context certifying that a single `FirUnit u` sits faithfully inside a linked
whole-program `P : Fir.Program` under relocation map `reloc` and matching import
environment `impEnv`. -/
structure RelocContext (u : FirUnit) (P : Fir.Program) (reloc : FunId → FunId)
    (impEnv : ImportEnv) : Prop where
  known_eq : P.known = u.prog.known
  boolVal_eq : ∀ b, boolVal P b = boolVal u.prog b
  listCtors_eq : listCtors P.ctors P.known = listCtors u.prog.ctors u.prog.known
  local_funs : ∀ f, f < u.prog.size → ∃ fd,
    u.prog.fun? f = some fd ∧
    P.fun? (reloc f) = some (renameFun reloc fd) ∧
    codeCallsValid u fd.body = true
  imp_agree : ∀ imp ∈ u.imports, ∀ k vs,
    impEnv imp.localId k vs = Fir.evalCall P k (reloc imp.localId) vs

private theorem evalUnit_eq_linked_aux {u : FirUnit} {P : Fir.Program} {reloc : FunId → FunId}
    {impEnv : ImportEnv} (ctx : RelocContext u P reloc impEnv) :
    ∀ k,
      (∀ ρ J c,
        codeCallsValid u c = true →
        (∀ e ∈ J, codeCallsValid u e.body = true) →
        evalUnit u impEnv k ρ J c =
          Fir.eval P k ρ (J.map (renameJEntry reloc)) (renameCode reloc c)) ∧
      (∀ f vs,
        (f < u.prog.size ∨ (¬ f < u.prog.size ∧ ∃ imp ∈ u.imports, imp.localId = f)) →
        evalUnitCall u impEnv k f vs = Fir.evalCall P k (reloc f) vs) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hcall : ∀ f vs,
        (f < u.prog.size ∨ (¬ f < u.prog.size ∧ ∃ imp ∈ u.imports, imp.localId = f)) →
        evalUnitCall u impEnv k f vs = Fir.evalCall P k (reloc f) vs := by
      intro f vs htarget
      rcases htarget with hf | ⟨hnf, imp, himp, heq⟩
      · obtain ⟨fd, hufd, hpfd, hvalid⟩ := ctx.local_funs f hf
        rw [evalUnitCall_local impEnv k hf, hufd, Fir.evalCall_of P k hpfd]
        simp only [Result.ofOption, Result.bind_ok, Fir.callFun, renameFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases k with
          | zero => rfl
          | succ k' =>
            exact (ih k' (Nat.lt_succ_self k')).1 _ [] fd.body hvalid (by intro _ h; cases h)
        · simp only [hlen, ↓reduceIte]
      · rw [evalUnitCall_import impEnv k hnf, ← heq]
        exact ctx.imp_agree imp himp k vs
    have hcode : ∀ m ρ J c, c.size + jweight J ≤ m →
        codeCallsValid u c = true →
        (∀ e ∈ J, codeCallsValid u e.body = true) →
        evalUnit u impEnv k ρ J c =
          Fir.eval P k ρ (J.map (renameJEntry reloc)) (renameCode reloc c) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro ρ J c hm hc hJ
        match c with
        | .bind x (.call f as) c' =>
          simp only [codeCallsValid, Bool.and_eq_true] at hc
          simp only [renameCode, renameRhs]
          rw [evalUnit_bindCall, Fir.eval_bindCall]
          refine Result.bind_congr _ fun vs => ?_
          rw [hcall f vs (callTargetValid_cases hc.1)]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c'
              (Nat.le_refl _) hc.2 hJ
        | .bind x (.arg a) c' =>
          simp only [codeCallsValid] at hc
          simp only [renameCode, renameRhs]
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              Fir.eval_bind_arg, evalRhs_congr ctx.known_eq ctx.boolVal_eq ctx.listCtors_eq]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c'
              (Nat.le_refl _) hc hJ
        | .bind x (.ctor ci as) c' =>
          simp only [codeCallsValid] at hc
          simp only [renameCode, renameRhs]
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              Fir.eval_bind_ctor, evalRhs_congr ctx.known_eq ctx.boolVal_eq ctx.listCtors_eq]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c'
              (Nat.le_refl _) hc hJ
        | .bind x (.proj y ci i) c' =>
          simp only [codeCallsValid] at hc
          simp only [renameCode, renameRhs]
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              Fir.eval_bind_proj, evalRhs_congr ctx.known_eq ctx.boolVal_eq ctx.listCtors_eq]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c'
              (Nat.le_refl _) hc hJ
        | .bind x (.prim op as) c' =>
          simp only [codeCallsValid] at hc
          simp only [renameCode, renameRhs]
          rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
              Fir.eval_bind_prim, evalRhs_congr ctx.known_eq ctx.boolVal_eq ctx.listCtors_eq]
          exact Result.bind_congr _ fun v =>
            ihm (c'.size + jweight J) (by simp only [Code.size] at hm; omega) _ J c'
              (Nat.le_refl _) hc hJ
        | .jp j ps r b c' =>
          simp only [codeCallsValid, Bool.and_eq_true] at hc
          simp only [renameCode]
          rw [evalUnit_jp, Fir.eval_jp]
          let eNew : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := r }
          have hJ' : ∀ e ∈ eNew :: J, codeCallsValid u e.body = true := by
            intro e he
            rcases List.mem_cons.mp he with rfl | hmem
            · exact hc.1
            · exact hJ e hmem
          have hlt : c'.size + jweight (eNew :: J) < m := by
            simp only [Code.size, jweight, JEntry.weight, eNew, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            omega
          exact ihm _ hlt ρ (eNew :: J) c' (Nat.le_refl _) hc.2 hJ'
        | .jmp j as =>
          simp only [renameCode]
          rw [evalUnit_jmp, Fir.eval_jmp, lookupJ_map_rename]
          cases hlu : lookupJ j J with
          | none => rfl
          | some p =>
            obtain ⟨e, rest⟩ := p
            have hmemE : e ∈ J ∧ ∀ e' ∈ rest, e' ∈ J := by
              clear hm hc hJ hcall ihm ih
              induction J with
              | nil => simp [lookupJ] at hlu
              | cons hd tl ihJ =>
                simp only [lookupJ] at hlu
                split at hlu
                · simp only [Option.some.injEq, Prod.mk.injEq] at hlu
                  obtain ⟨rfl, rfl⟩ := hlu
                  exact ⟨List.mem_cons_self .., fun _ h => List.mem_cons_of_mem _ h⟩
                · obtain ⟨h1, h2⟩ := ihJ hlu
                  exact ⟨List.mem_cons_of_mem _ h1, fun _ h => List.mem_cons_of_mem _ (h2 _ h)⟩
            have hbe : codeCallsValid u e.body = true := hJ e hmemE.1
            have hJafter : ∀ e' ∈ e.after rest, codeCallsValid u e'.body = true := by
              intro e' he'
              unfold JEntry.after at he'
              split at he'
              · rcases List.mem_cons.mp he' with rfl | hr
                · exact hbe
                · exact hJ e' (hmemE.2 e' hr)
              · exact hJ e' (hmemE.2 e' he')
            simp only [Option.map_some, Result.ofOption, Result.bind_ok]
            refine Result.bind_congr _ fun vs => ?_
            unfold Fir.jumpTo
            simp only [renameJEntry_after]
            by_cases hlen : vs.length = e.params.length
            · simp only [renameJEntry, hlen, ↓reduceIte]
              by_cases hc' : e.charged = true
              · simp only [hc', ↓reduceIte]
                cases k with
                | zero => rfl
                | succ k' =>
                  exact (ih k' (Nat.lt_succ_self k')).1 _ (e.after rest) e.body hbe hJafter
              · simp only [hc']
                have hw := jump_measure hlu (Bool.eq_false_iff.mpr hc')
                have hlt : e.body.size + jweight (e.after rest) < m := by
                  simp only [Code.size] at hm hw
                  omega
                exact ihm _ hlt _ (e.after rest) e.body (Nat.le_refl _) hbe hJafter
            · simp only [renameJEntry, hlen, ↓reduceIte]
        | .case x alts d =>
          simp only [codeCallsValid, Bool.and_eq_true] at hc
          simp only [renameCode]
          rw [evalUnit_case, Fir.eval_case, ctx.known_eq]
          refine Result.bind_congr _ fun v => ?_
          cases v.asCtor u.prog.known with
          | none => rfl
          | some kf =>
            simp only [Result.ofOption, Result.bind_ok]
            have halts : ∀ alts' : List Alt,
                altsCallsValid u alts' = true →
                Code.altsSize alts' + Code.optSize d + jweight J + 2 ≤ m →
                evalUnitAlts u impEnv k ρ J kf.1 alts' d =
                  Fir.evalAlts P k ρ (J.map (renameJEntry reloc)) kf.1
                    (renameAlts reloc alts') (renameOpt reloc d) := by
              intro alts'
              induction alts' with
              | nil =>
                intro _ ha
                simp only [renameAlts]
                rw [evalUnitAlts_nil, Fir.evalAlts_nil]
                cases d with
                | none => rfl
                | some cd =>
                  simp only [optCallsValid] at hc
                  simp only [renameOpt]
                  exact ihm (cd.size + jweight J)
                    (by simp only [Code.altsSize, Code.optSize] at ha; omega) ρ J cd
                    (Nat.le_refl _) hc.2 hJ
              | cons alt rest iha =>
                intro haValid haSize
                cases alt with
                | mk key' body =>
                  simp only [altsCallsValid, Bool.and_eq_true] at haValid
                  simp only [renameAlts]
                  rw [evalUnitAlts_cons, Fir.evalAlts_cons]
                  split
                  · exact ihm (body.size + jweight J)
                      (by simp only [Code.altsSize] at haSize; omega) ρ J body
                      (Nat.le_refl _) haValid.1 hJ
                  · exact iha haValid.2
                      (by simp only [Code.altsSize] at haSize; have := Code.size_pos body; omega)
            exact halts alts hc.1 (by simp only [Code.size] at hm; omega)
        | .ret a => simp only [renameCode]; rw [evalUnit_ret, Fir.eval_ret]
        | .tcall f as =>
          simp only [codeCallsValid] at hc
          simp only [renameCode]
          rw [evalUnit_tcall, Fir.eval_tcall]
          exact Result.bind_congr _ fun vs => hcall f vs (callTargetValid_cases hc)
        | .trap => simp only [renameCode]; rw [evalUnit_trap, Fir.eval_trap]
    exact ⟨fun ρ J c hc hJ => hcode (c.size + jweight J) ρ J c (Nat.le_refl _) hc hJ, hcall⟩

/-- Exact clock-for-clock equality between open-world per-unit evaluation and
whole-program `Fir.eval` on the alpha-renamed linked program. -/
theorem evalUnit_eq_linked {u : FirUnit} {P : Fir.Program} {reloc : FunId → FunId}
    {impEnv : ImportEnv} (ctx : RelocContext u P reloc impEnv)
    (k : Nat) (ρ : Env) (J : List JEntry) (c : Code)
    (hc : codeCallsValid u c = true) (hJ : ∀ e ∈ J, codeCallsValid u e.body = true) :
    evalUnit u impEnv k ρ J c =
      Fir.eval P k ρ (J.map (renameJEntry reloc)) (renameCode reloc c) :=
  (evalUnit_eq_linked_aux ctx k).1 ρ J c hc hJ

/-- Exact clock-for-clock equality for any local function call in a linked unit. -/
theorem evalUnitCall_eq_linked {u : FirUnit} {P : Fir.Program} {reloc : FunId → FunId}
    {impEnv : ImportEnv} (ctx : RelocContext u P reloc impEnv)
    (k : Nat) {f : FunId} (hf : f < u.prog.size) (vs : List Val) :
    evalUnitCall u impEnv k f vs = Fir.evalCall P k (reloc f) vs :=
  (evalUnit_eq_linked_aux ctx k).2 f vs (.inl hf)

/-! ## 3. Linker & DAG invariants -/

theorem firstDup_eq_none_iff {α : Type} [DecidableEq α] :
    ∀ (xs : List α), firstDup xs = none ↔ xs.Nodup
  | [] => by simp [firstDup]
  | x :: xs => by
    simp only [firstDup, List.nodup_cons]
    by_cases hx : x ∈ xs
    · simp [hx]
    · simp [hx, firstDup_eq_none_iff xs]

/-- A prefix `placed` satisfies the topological DAG property: every import of
`placed[i]` refers to a unit placed strictly earlier (`j < i`). -/
def TopoOrdered (placed : List FirUnit) : Prop :=
  ∀ (i : Nat) (hi : i < placed.length),
    ∀ imp ∈ placed[i].imports,
      ∃ (j : Nat) (hj : j < i), placed[j].id = imp.fromUnit

private theorem perm_filter_not {α : Type} (p : α → Bool) :
    ∀ (xs : List α), List.Perm (xs.filter p ++ xs.filter fun x => !p x) xs
  | [] => by simp
  | x :: xs => by
    have ih := perm_filter_not p xs
    cases hx : p x with
    | true =>
      simp only [List.filter_cons, hx, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons x ih
    | false =>
      simp only [List.filter_cons, hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (List.Perm.cons x ih)

private theorem topoSortAux_inv :
    ∀ (fuel : Nat) (placed : List FirUnit) (rem sorted : List FirUnit),
      TopoOrdered placed →
      ((placed ++ rem).map (·.id)).Nodup →
      topoSortAux placed (placed.map (·.id)) fuel rem = .ok sorted →
      TopoOrdered sorted ∧
      (sorted.map (·.id)).Nodup ∧
      (∀ u, u ∈ sorted ↔ u ∈ placed ∨ u ∈ rem)
  | _, placed, [], sorted, htopo, hnodup, h => by
    simp only [topoSortAux, Except.ok.injEq] at h
    subst h
    refine ⟨htopo, by simpa using hnodup, fun u => by simp⟩
  | 0, _, _ :: _, _, _, _, h => by simp [topoSortAux] at h
  | fuel + 1, placed, r0 :: rs, sorted, htopo, hnodup, h => by
    unfold topoSortAux at h
    dsimp only at h
    let rem : List FirUnit := r0 :: rs
    let isReady : FirUnit → Bool := fun u => u.imports.all fun imp => (placed.map (·.id)).contains imp.fromUnit
    let ready : List FirUnit := rem.filter isReady
    let rest : List FirUnit := rem.filter fun u => !isReady u
    change (if ready.isEmpty = true then .error (.cyclicImport (rem.map (·.id)))
      else topoSortAux (placed ++ ready) (placed.map (·.id) ++ ready.map (·.id)) fuel rest) = .ok sorted at h
    split at h
    · cases h
    · have hmap : placed.map (·.id) ++ ready.map (·.id) = (placed ++ ready).map (·.id) := by
        rw [List.map_append]
      rw [hmap] at h
      have htopo' : TopoOrdered (placed ++ ready) := by
        intro i hi imp himp
        by_cases hlt : i < placed.length
        · have heq : (placed ++ ready)[i] = placed[i] := List.getElem_append_left hlt
          rw [heq] at himp
          obtain ⟨j, hj, hjd⟩ := htopo i hlt imp himp
          exact ⟨j, hj, by rw [List.getElem_append_left (Nat.lt_trans hj hlt)]; exact hjd⟩
        · have hge : placed.length ≤ i := Nat.le_of_not_lt hlt
          have hri : i - placed.length < ready.length := by
            simp only [List.length_append] at hi; omega
          have heq : (placed ++ ready)[i] = ready[i - placed.length] := by
            rw [List.getElem_append_right hge]
          rw [heq] at himp
          have hmemReady : ready[i - placed.length] ∈ ready := List.getElem_mem hri
          have hisReady : isReady ready[i - placed.length] = true :=
            (List.mem_filter.mp hmemReady).2
          have hall := List.all_eq_true.mp hisReady imp himp
          have hmemIds : imp.fromUnit ∈ placed.map (·.id) := List.contains_iff_mem.mp hall
          obtain ⟨uPrev, huPrevMem, huPrevId⟩ := List.mem_map.mp hmemIds
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huPrevMem
          exact ⟨j, Nat.lt_of_lt_of_le hj hge,
            by rw [List.getElem_append_left hj]; exact huPrevId⟩
      have hperm : List.Perm (ready ++ rest) rem := perm_filter_not isReady rem
      have hpermAll : List.Perm ((placed ++ ready) ++ rest) (placed ++ rem) := by
        rw [List.append_assoc]
        exact List.Perm.append_left placed hperm
      have hnodup' : (((placed ++ ready) ++ rest).map (·.id)).Nodup :=
        (hpermAll.map (·.id)).nodup_iff.mpr hnodup
      obtain ⟨h1, h2, h3⟩ := topoSortAux_inv fuel (placed ++ ready) rest sorted htopo' hnodup' h
      refine ⟨h1, h2, fun u => ?_⟩
      rw [h3 u]
      constructor
      · intro hu
        have : u ∈ (placed ++ ready) ++ rest := by
          rcases hu with hpl | hr
          · exact List.mem_append_left _ hpl
          · exact List.mem_append_right _ hr
        exact List.mem_append.mp (hpermAll.subset this)
      · intro hu
        have : u ∈ placed ++ rem := List.mem_append.mpr hu
        exact List.mem_append.mp (hpermAll.symm.subset this)

/-- Validating and sorting a `UnitGraph` produces a complete topological ordering
of the input units with pairwise distinct `UnitId`s. -/
theorem UnitGraph.build_sound {units : List FirUnit} {g : UnitGraph}
    (h : UnitGraph.build units = .ok g) :
    TopoOrdered g.order ∧
    (g.order.map (·.id)).Nodup ∧
    (∀ u, u ∈ g.order ↔ u ∈ units) := by
  unfold UnitGraph.build at h
  split at h
  · cases h
  · simp only [bind, Except.bind] at h
    cases huniq : checkUniqueUnits units with
    | error e => rw [huniq] at h; cases h
    | ok _ =>
      rw [huniq] at h
      cases htg : checkImportTargetsExist units with
      | error e => rw [htg] at h; cases h
      | ok _ =>
        rw [htg] at h
        cases hts : topoSortAux [] [] units.length units with
        | error e => rw [hts] at h; cases h
        | ok sorted =>
          rw [hts] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hnodup : (units.map (·.id)).Nodup := by
            unfold checkUniqueUnits at huniq
            cases hd : firstDup (units.map (·.id)) with
            | some id => rw [hd] at huniq; cases huniq
            | none => exact (firstDup_eq_none_iff _).mp hd
          have htopo0 : TopoOrdered [] := fun i hi => absurd hi (Nat.not_lt_zero i)
          obtain ⟨h1, h2, h3⟩ := topoSortAux_inv units.length [] units sorted htopo0
            (by simpa using hnodup) (by simpa using hts)
          exact ⟨h1, h2, fun u => by simpa using h3 u⟩

/-- Acyclicity certificate: every validated `UnitGraph` admits a strict rank
function `UnitId → Nat` strictly decreasing along every import edge. -/
theorem UnitGraph.acyclic_rank {units : List FirUnit} {g : UnitGraph}
    (h : UnitGraph.build units = .ok g) :
    ∃ rank : UnitId → Nat,
      ∀ u ∈ g.order, ∀ imp ∈ u.imports, rank imp.fromUnit < rank u.id := by
  obtain ⟨htopo, hnodup, _⟩ := UnitGraph.build_sound h
  refine ⟨fun uid => (g.order.map (·.id)).idxOf uid, ?_⟩
  intro u hu imp himp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, hjd⟩ := htopo i hi imp himp
  have hjlen : j < g.order.length := Nat.lt_trans hj hi
  have hidxI : (g.order.map (·.id)).idxOf g.order[i].id = i := by
    have hget : (g.order.map (·.id))[i]'(by simp [hi]) = g.order[i].id := by simp
    rw [← hget]
    exact List.Nodup.idxOf_getElem hnodup i (by simp [hi])
  have hidxJ : (g.order.map (·.id)).idxOf g.order[j].id = j := by
    have hget : (g.order.map (·.id))[j]'(by simp [hjlen]) = g.order[j].id := by simp
    rw [← hget]
    exact List.Nodup.idxOf_getElem hnodup j (by simp [hjlen])
  dsimp only
  rw [← hjd, hidxJ, hidxI]
  exact hj

/-! ### Helper invariants for unit checks, `insertUnitFuns`, and `placeUnitsAux` -/

private theorem checkUnitLocalFuns_inv {u : FirUnit} (h : checkUnitLocalFuns u = .ok ()) :
    ∀ f, f < u.prog.size → ∃ fd, u.prog.fun? f = some fd ∧ codeCallsValid u fd.body = true := by
  unfold checkUnitLocalFuns at h
  have hgo : ∀ (fs : List FunId),
      checkUnitLocalFuns.go u fs = .ok () →
      ∀ f ∈ fs, ∃ fd, u.prog.fun? f = some fd ∧ codeCallsValid u fd.body = true := by
    intro fs
    induction fs with
    | nil => intro _ _ hf; cases hf
    | cons x xs ih =>
      intro hok f hf
      unfold checkUnitLocalFuns.go at hok
      cases hfun : u.prog.fun? x with
      | none => rw [hfun] at hok; cases hok
      | some fd =>
        rw [hfun] at hok; dsimp only at hok
        split at hok
        · next hcv =>
          rcases List.mem_cons.mp hf with rfl | hmem
          · exact ⟨fd, hfun, hcv⟩
          · exact ih hok f hmem
        · cases hok
  intro f hf
  exact hgo (List.range u.prog.size) h f (List.mem_range.mpr hf)

private theorem checkUnitExports_inv {u : FirUnit} (h : checkUnitExports u = .ok ()) :
    ∀ exp ∈ u.exports, exp.localId < u.prog.size := by
  unfold checkUnitExports at h
  have hgo : ∀ (exps : List ExportSig),
      checkUnitExports.go u exps = .ok () →
      ∀ exp ∈ exps, exp.localId < u.prog.size := by
    intro exps
    induction exps with
    | nil => intro _ _ he; cases he
    | cons e es ih =>
      intro hok exp hexp
      unfold checkUnitExports.go at hok
      split at hok
      · cases hok
      · next hlt =>
        have hlt' : e.localId < u.prog.size := by simpa using hlt
        cases hfun : u.prog.fun? e.localId with
        | none => rw [hfun] at hok; cases hok
        | some fd =>
          rw [hfun] at hok; dsimp only at hok
          split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · split at hok
                · cases hok
                · rcases List.mem_cons.mp hexp with rfl | hmem
                  · exact hlt'
                  · exact ih hok exp hmem
  exact hgo u.exports h

private theorem checkUnitImports_inv {u : FirUnit} (h : checkUnitImports u = .ok ()) :
    (u.imports.map (·.localId)).Nodup ∧ ∀ imp ∈ u.imports, ¬ imp.localId < u.prog.size := by
  unfold checkUnitImports at h
  cases hd : firstDup (u.imports.map (·.localId)) with
  | some fid => rw [hd] at h; cases h
  | none =>
    rw [hd] at h; dsimp only at h
    refine ⟨(firstDup_eq_none_iff _).mp hd, ?_⟩
    have hgo : ∀ (imps : List ImportSpec),
        checkUnitImports.go u imps = .ok () →
        ∀ imp ∈ imps, ¬ imp.localId < u.prog.size := by
      intro imps
      induction imps with
      | nil => intro _ _ hi; cases hi
      | cons x xs ih =>
        intro hok imp himp
        unfold checkUnitImports.go at hok
        split at hok
        · cases hok
        · next hge =>
          rcases List.mem_cons.mp himp with rfl | hmem
          · exact hge
          · exact ih hok imp hmem
    exact hgo u.imports h

private theorem checkAllUnitsInternals_inv :
    ∀ {us : List FirUnit}, checkAllUnitsInternals us = .ok () →
      ∀ u ∈ us,
        (∀ f, f < u.prog.size → ∃ fd, u.prog.fun? f = some fd ∧ codeCallsValid u fd.body = true) ∧
        (∀ exp ∈ u.exports, exp.localId < u.prog.size) ∧
        (u.imports.map (·.localId)).Nodup ∧
        (∀ imp ∈ u.imports, ¬ imp.localId < u.prog.size)
  | [], _, _, h => by cases h
  | u :: rest, h, u', hu' => by
    unfold checkAllUnitsInternals at h
    simp only [bind, Except.bind] at h
    cases hu : checkUnitInternals u with
    | error e => rw [hu] at h; cases h
    | ok _ =>
      rw [hu] at h; dsimp only at h
      rcases List.mem_cons.mp hu' with rfl | hmem
      · unfold checkUnitInternals at hu
        simp only [bind, Except.bind] at hu
        cases h1 : checkUnitImports u' with
        | error e => rw [h1] at hu; cases hu
        | ok _ =>
          rw [h1] at hu; dsimp only at hu
          cases h2 : checkUnitLocalFuns u' with
          | error e => rw [h2] at hu; cases hu
          | ok _ =>
            rw [h2] at hu; dsimp only at hu
            obtain ⟨hn, hge⟩ := checkUnitImports_inv h1
            exact ⟨checkUnitLocalFuns_inv h2, checkUnitExports_inv hu, hn, hge⟩
      · exact checkAllUnitsInternals_inv h u' hmem

private theorem checkAllKnown_inv {base : Lam.Known} :
    ∀ {us : List FirUnit}, checkAllKnown base us = .ok () →
      ∀ u ∈ us, u.prog.known = base
  | [], _, _, h => by cases h
  | u :: rest, h, u', hu' => by
    unfold checkAllKnown at h
    split at h
    · next heq =>
      rcases List.mem_cons.mp hu' with rfl | hmem
      · exact knownBeq_eq_true.mp heq
      · exact checkAllKnown_inv h u' hmem
    · cases h

private theorem checkAllPinnedCtors_inv {ctors : List Lam.CtorInfo} {known : Lam.Known} :
    ∀ {us : List FirUnit}, checkAllPinnedCtors ctors known us = .ok () →
      ∀ u ∈ us, pinnedCtorsAgree ctors known u = true
  | [], _, _, h => by cases h
  | u :: rest, h, u', hu' => by
    unfold checkAllPinnedCtors at h
    split at h
    · next hag =>
      rcases List.mem_cons.mp hu' with rfl | hmem
      · exact hag
      · exact checkAllPinnedCtors_inv h u' hmem
    · cases h

private theorem pinnedCtorsAgree_boolVal {P : Fir.Program} {u : FirUnit}
    (hkn : P.known = u.prog.known)
    (hpin : pinnedCtorsAgree P.ctors P.known u = true) (b : Bool) :
    boolVal P b = boolVal u.prog b := by
  unfold pinnedCtorsAgree at hpin
  simp only [Bool.and_eq_true] at hpin
  obtain ⟨⟨⟨hbf, hbt⟩, _⟩, _⟩ := hpin
  unfold boolVal Program.ctorInfo?
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hkn]
    cases hk : u.prog.known.boolFalse with
    | none => rfl
    | some k =>
      dsimp only
      rw [hkn, hk] at hbf
      simp only [beq_iff_eq] at hbf
      rw [hbf]
  | true =>
    simp only [↓reduceIte, hkn]
    cases hk : u.prog.known.boolTrue with
    | none => rfl
    | some k =>
      dsimp only
      rw [hkn, hk] at hbt
      simp only [beq_iff_eq] at hbt
      rw [hbt]

private theorem pinnedCtorsAgree_listCtors {P : Fir.Program} {u : FirUnit}
    (hkn : P.known = u.prog.known)
    (hpin : pinnedCtorsAgree P.ctors P.known u = true) :
    listCtors P.ctors P.known = listCtors u.prog.ctors u.prog.known := by
  unfold pinnedCtorsAgree at hpin
  simp only [Bool.and_eq_true] at hpin
  obtain ⟨⟨_, hln⟩, hlc⟩ := hpin
  unfold listCtors
  rw [hkn]
  cases hn : u.prog.known.listNil with
  | none => rfl
  | some nilK =>
    cases hc : u.prog.known.listCons with
    | none => rfl
    | some consK =>
      rw [hkn, hn] at hln
      rw [hkn, hc] at hlc
      simp only [beq_iff_eq] at hln hlc
      simp only [hln, hlc]

/-! ### `insertUnitFuns` lookup lemmas -/

private theorem insertUnitFunsAux_get?_not_mem (p : PlacedUnit) :
    ∀ (fs : List FunId) (m : Src.NatMap Fun) (k : FunId),
      (∀ f ∈ fs, p.base + f ≠ k) →
      (insertUnitFunsAux p fs m).get? k = m.get? k
  | [], m, _, _ => rfl
  | f :: fs, m, k, hne => by
    unfold insertUnitFunsAux
    have hneTail : ∀ f' ∈ fs, p.base + f' ≠ k := fun f' hf' => hne f' (List.mem_cons_of_mem _ hf')
    rw [insertUnitFunsAux_get?_not_mem p fs _ k hneTail]
    cases p.unit.prog.fun? f with
    | none => rfl
    | some fd =>
      exact Src.NatMap.get?_insert_ne m (renameFun p.reloc fd)
        (Ne.symm (hne f (List.mem_cons_self ..)))

private theorem insertUnitFunsAux_get?_mem (p : PlacedUnit) :
    ∀ (fs : List FunId) (m : Src.NatMap Fun) (f : FunId) (fd : Fun),
      fs.Nodup → f ∈ fs → p.unit.prog.fun? f = some fd →
      (insertUnitFunsAux p fs m).get? (p.base + f) = some (renameFun p.reloc fd)
  | [], _, _, _, _, hf, _ => by cases hf
  | x :: xs, m, f, fd, hnd, hf, hfd => by
    rw [List.nodup_cons] at hnd
    unfold insertUnitFunsAux
    rcases List.mem_cons.mp hf with rfl | hmem
    · rw [hfd]
      rw [insertUnitFunsAux_get?_not_mem p xs _ (p.base + f)]
      · exact Src.NatMap.get?_insert_self m (p.base + f) (renameFun p.reloc fd)
      · intro f' hf' heq
        have : f' = f := Nat.add_left_cancel heq
        subst this
        exact hnd.1 hf'
    · exact insertUnitFunsAux_get?_mem p xs _ f fd hnd.2 hmem hfd

private theorem insertUnitFuns_get?_in (p : PlacedUnit) (m : Src.NatMap Fun)
    {f : FunId} {fd : Fun} (hf : f < p.unit.prog.size) (hfd : p.unit.prog.fun? f = some fd) :
    (insertUnitFuns p m).get? (p.base + f) = some (renameFun p.reloc fd) :=
  insertUnitFunsAux_get?_mem p (List.range p.unit.prog.size) m f fd
    List.nodup_range (List.mem_range.mpr hf) hfd

private theorem insertUnitFuns_get?_lt (p : PlacedUnit) (m : Src.NatMap Fun)
    {k : FunId} (hk : k < p.base) :
    (insertUnitFuns p m).get? k = m.get? k :=
  insertUnitFunsAux_get?_not_mem p (List.range p.unit.prog.size) m k
    (fun f _ heq => Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right p.base f)) heq)

/-! ### `resolveUnitImports` & `placeUnitsAux` invariants -/

private theorem resolveUnitImports_inv {u : FirUnit} {table : List SymEntry} :
    ∀ {imps : List ImportSpec} {impMap : List (FunId × FunId)},
      (imps.map (·.localId)).Nodup →
      resolveUnitImports u table imps = .ok impMap →
      ∀ imp ∈ imps, ∃ entry ∈ table,
        entry.unitId = imp.fromUnit ∧
        entry.sig.symbol = imp.symbol ∧
        sigMatches imp entry.sig = true ∧
        impMap.lookup imp.localId = some entry.linkedId
  | [], _, _, _, _, h => by cases h
  | imp0 :: rest, impMap, hnd, h, imp, himp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold resolveUnitImports at h
    cases hlu : lookupSym table imp0.fromUnit imp0.symbol with
    | none => rw [hlu] at h; cases h
    | some entry =>
      rw [hlu] at h; dsimp only at h
      split at h
      · cases h
      · next hsig =>
        have hsig' : sigMatches imp0 entry.sig = true := by simpa using hsig
        simp only [bind, Except.bind] at h
        cases htail : resolveUnitImports u table rest with
        | error e => rw [htail] at h; cases h
        | ok tail =>
          rw [htail] at h; dsimp only at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hentMem : entry ∈ table := List.mem_of_find?_eq_some hlu
          have hentPred := List.find?_some hlu
          simp only [Bool.and_eq_true, beq_iff_eq] at hentPred
          rcases List.mem_cons.mp himp with rfl | hmem
          · exact ⟨entry, hentMem, hentPred.1, hentPred.2, hsig', by simp [List.lookup]⟩
          · obtain ⟨e', he'Mem, he'U, he'S, he'Sig, he'Lu⟩ :=
              resolveUnitImports_inv hnd.2 htail imp hmem
            have hne : (imp.localId == imp0.localId) = false := by
              cases hbeq : (imp.localId == imp0.localId) with
              | false => rfl
              | true =>
                have heq : imp.localId = imp0.localId := beq_iff_eq.mp hbeq
                exact absurd (heq ▸ List.mem_map_of_mem (f := (·.localId)) hmem) hnd.1
            exact ⟨e', he'Mem, he'U, he'S, he'Sig, by simp [List.lookup, hne, he'Lu]⟩

private structure PlaceInv (placed : List PlacedUnit) (syms : List SymEntry)
    (funs : Src.NatMap Fun) (nextId : FunId) : Prop where
  bases_le : ∀ (i : Nat) (hi : i < placed.length),
    placed[i].base + placed[i].unit.prog.size ≤ nextId
  funs_ok : ∀ (i : Nat) (hi : i < placed.length),
    ∀ f, f < placed[i].unit.prog.size →
      ∃ fd, placed[i].unit.prog.fun? f = some fd ∧
        funs.get? (placed[i].base + f) = some (renameFun placed[i].reloc fd) ∧
        codeCallsValid placed[i].unit fd.body = true
  syms_mem : ∀ e ∈ syms, ∃ (j : Nat) (hj : j < placed.length),
    placed[j].unit.id = e.unitId ∧
    e.sig ∈ placed[j].unit.exports ∧
    e.linkedId = placed[j].base + e.sig.localId
  syms_complete : ∀ (j : Nat) (hj : j < placed.length),
    ∀ exp ∈ placed[j].unit.exports,
      { unitId := placed[j].unit.id, sig := exp, linkedId := placed[j].base + exp.localId } ∈ syms
  imports_resolved : ∀ (i : Nat) (hi : i < placed.length),
    ∀ imp ∈ placed[i].unit.imports,
      ∃ (j : Nat) (_ : j < i) (_ : j < placed.length),
        ∃ exp ∈ placed[j].unit.exports,
          placed[j].unit.id = imp.fromUnit ∧
          exp.symbol = imp.symbol ∧
          sigMatches imp exp = true ∧
          placed[i].reloc imp.localId = placed[j].base + exp.localId

private theorem placeUnitsAux_inv :
    ∀ (rest : List FirUnit) (nextId : FunId) (placed : List PlacedUnit) (syms : List SymEntry)
      (funs : Src.NatMap Fun) (totalSize : FunId) (placed' : List PlacedUnit)
      (syms' : List SymEntry) (funs' : Src.NatMap Fun),
      PlaceInv placed syms funs nextId →
      (∀ u ∈ rest,
        (∀ f, f < u.prog.size → ∃ fd, u.prog.fun? f = some fd ∧ codeCallsValid u fd.body = true) ∧
        (∀ exp ∈ u.exports, exp.localId < u.prog.size) ∧
        (u.imports.map (·.localId)).Nodup ∧
        (∀ imp ∈ u.imports, ¬ imp.localId < u.prog.size)) →
      placeUnitsAux rest nextId placed syms funs = .ok (totalSize, placed', syms', funs') →
      PlaceInv placed' syms' funs' totalSize ∧
      placed'.map (·.unit) = placed.map (·.unit) ++ rest
  | [], nextId, placed, syms, funs, totalSize, placed', syms', funs', hinv, _, h => by
    simp only [placeUnitsAux, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hinv, by simp⟩
  | u :: rest, nextId, placed, syms, funs, totalSize, placed', syms', funs', hinv, hint, h => by
    unfold placeUnitsAux at h
    simp only [bind, Except.bind] at h
    cases himp : resolveUnitImports u syms u.imports with
    | error e => rw [himp] at h; cases h
    | ok impMap =>
      rw [himp] at h
      obtain ⟨huFuns, huExps, huImpNd, huImpGe⟩ := hint u (List.mem_cons_self ..)
      have hintRest : ∀ u' ∈ rest,
          (∀ f, f < u'.prog.size → ∃ fd, u'.prog.fun? f = some fd ∧ codeCallsValid u' fd.body = true) ∧
          (∀ exp ∈ u'.exports, exp.localId < u'.prog.size) ∧
          (u'.imports.map (·.localId)).Nodup ∧
          (∀ imp ∈ u'.imports, ¬ imp.localId < u'.prog.size) :=
        fun u' hu' => hint u' (List.mem_cons_of_mem _ hu')
      let p : PlacedUnit := { unit := u, base := nextId, importMap := impMap }
      let newSyms := u.exports.map fun exp =>
        { unitId := u.id, sig := exp, linkedId := nextId + exp.localId : SymEntry }
      have hinv' : PlaceInv (placed ++ [p]) (syms ++ newSyms) (insertUnitFuns p funs)
          (nextId + u.prog.size) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hlt : i < placed.length
          · simp only [List.getElem_append_left hlt]
            exact Nat.le_trans (hinv.bases_le i hlt) (Nat.le_add_right nextId u.prog.size)
          · have heq : i = placed.length := by simp only [List.length_append, List.length_singleton] at hi; omega
            subst heq
            simp [p]
        · intro i hi f hf
          by_cases hlt : i < placed.length
          · simp only [List.getElem_append_left hlt] at hf ⊢
            obtain ⟨fd, hufd, hget, hcv⟩ := hinv.funs_ok i hlt f hf
            have hbound : placed[i].base + f < p.base :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf placed[i].base) (hinv.bases_le i hlt)
            exact ⟨fd, hufd, by rw [insertUnitFuns_get?_lt p funs hbound]; exact hget, hcv⟩
          · have heq : i = placed.length := by simp only [List.length_append, List.length_singleton] at hi; omega
            subst heq
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton] at hf ⊢
            obtain ⟨fd, hufd, hcv⟩ := huFuns f hf
            exact ⟨fd, hufd, insertUnitFuns_get?_in p funs hf hufd, hcv⟩
        · intro e he
          rcases List.mem_append.mp he with hOld | hNew
          · obtain ⟨j, hj, hju, hje, hjl⟩ := hinv.syms_mem e hOld
            exact ⟨j, by simp only [List.length_append, List.length_singleton]; omega,
              by rw [List.getElem_append_left hj]; exact hju,
              by rw [List.getElem_append_left hj]; exact hje,
              by rw [List.getElem_append_left hj]; exact hjl⟩
          · obtain ⟨exp, hexp, rfl⟩ := List.mem_map.mp hNew
            refine ⟨placed.length, by simp, ?_, ?_, ?_⟩
            · simp [p]
            · simp [p, hexp]
            · simp [p]
        · intro j hj exp hexp
          by_cases hlt : j < placed.length
          · simp only [List.getElem_append_left hlt] at hexp ⊢
            exact List.mem_append_left _ (hinv.syms_complete j hlt exp hexp)
          · have heq : j = placed.length := by simp only [List.length_append, List.length_singleton] at hj; omega
            subst heq
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton] at hexp ⊢
            exact List.mem_append_right _ (List.mem_map.mpr ⟨exp, hexp, rfl⟩)
        · intro i hi imp himp'
          by_cases hlt : i < placed.length
          · simp only [List.getElem_append_left hlt] at himp' ⊢
            obtain ⟨j, hj, hj', exp, hexp, hju, hsym, hsig, hrel⟩ :=
              hinv.imports_resolved i hlt imp himp'
            exact ⟨j, hj, by simp only [List.length_append, List.length_singleton]; omega,
              exp, by rw [List.getElem_append_left hj']; exact hexp,
              by rw [List.getElem_append_left hj']; exact hju,
              hsym, hsig,
              by rw [List.getElem_append_left hj']; exact hrel⟩
          · have heq : i = placed.length := by simp only [List.length_append, List.length_singleton] at hi; omega
            subst heq
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton] at himp' ⊢
            obtain ⟨entry, hentMem, hentU, hentS, hentSig, hentLu⟩ :=
              resolveUnitImports_inv huImpNd himp imp himp'
            obtain ⟨j, hj, hju, hje, hjl⟩ := hinv.syms_mem entry hentMem
            have hreloc : p.reloc imp.localId = placed[j].base + entry.sig.localId := by
              unfold PlacedUnit.reloc
              simp only [p, huImpGe imp himp', ↓reduceIte, hentLu, Option.getD_some, hjl]
            exact ⟨j, hj, by simp only [List.length_append, List.length_singleton]; omega,
              entry.sig, by rw [List.getElem_append_left hj]; exact hje,
              by rw [List.getElem_append_left hj]; exact hju.trans hentU,
              hentS, hentSig,
              by rw [List.getElem_append_left hj]; exact hreloc⟩
      obtain ⟨hInvFinal, hMapFinal⟩ :=
        placeUnitsAux_inv rest (nextId + u.prog.size) (placed ++ [p]) (syms ++ newSyms)
          (insertUnitFuns p funs) totalSize placed' syms' funs' hinv' hintRest h
      refine ⟨hInvFinal, ?_⟩
      rw [hMapFinal]
      simp [p, List.append_assoc]

/-! ### Complete invariants extracted from `linkUnitsDetailed units = .ok L` -/

private structure LinkInv (units : List FirUnit) (L : LinkedProgram) : Prop where
  units_eq : ∀ u, u ∈ L.placed.map (·.unit) ↔ u ∈ units
  ids_nodup : (L.placed.map (·.unit.id)).Nodup
  syms_nodup : (L.symbols.map (·.sig.symbol)).Nodup
  known_eq : ∀ (i : Nat) (hi : i < L.placed.length), L.prog.known = L.placed[i].unit.prog.known
  boolVal_eq : ∀ (i : Nat) (hi : i < L.placed.length) (b : Bool),
    boolVal L.prog b = boolVal L.placed[i].unit.prog b
  listCtors_eq : ∀ (i : Nat) (hi : i < L.placed.length),
    listCtors L.prog.ctors L.prog.known =
      listCtors L.placed[i].unit.prog.ctors L.placed[i].unit.prog.known
  exports_lt : ∀ (i : Nat) (hi : i < L.placed.length),
    ∀ exp ∈ L.placed[i].unit.exports, exp.localId < L.placed[i].unit.prog.size
  funs_ok : ∀ (i : Nat) (hi : i < L.placed.length),
    ∀ f, f < L.placed[i].unit.prog.size →
      ∃ fd, L.placed[i].unit.prog.fun? f = some fd ∧
        L.prog.fun? (L.placed[i].reloc f) = some (renameFun L.placed[i].reloc fd) ∧
        codeCallsValid L.placed[i].unit fd.body = true
  imports_resolved : ∀ (i : Nat) (hi : i < L.placed.length),
    ∀ imp ∈ L.placed[i].unit.imports,
      ∃ (j : Nat) (_ : j < i) (_ : j < L.placed.length),
        ∃ exp ∈ L.placed[j].unit.exports,
          L.placed[j].unit.id = imp.fromUnit ∧
          exp.symbol = imp.symbol ∧
          sigMatches imp exp = true ∧
          L.placed[i].reloc imp.localId = L.placed[j].base + exp.localId
  exportId_of : ∀ (i : Nat) (hi : i < L.placed.length),
    ∀ exp ∈ L.placed[i].unit.exports,
      L.exportId L.placed[i].unit.id exp.symbol = some (L.placed[i].base + exp.localId)

private theorem syms_map_symbol_eq :
    ∀ (rest : List FirUnit) (nextId : FunId) (placed : List PlacedUnit) (syms : List SymEntry)
      (funs : Src.NatMap Fun) (totalSize : FunId) (placed' : List PlacedUnit)
      (syms' : List SymEntry) (funs' : Src.NatMap Fun),
      placeUnitsAux rest nextId placed syms funs = .ok (totalSize, placed', syms', funs') →
      syms'.map (·.sig.symbol) = syms.map (·.sig.symbol) ++ rest.flatMap fun u => u.exports.map (·.symbol)
  | [], _, _, syms, _, _, _, syms', _, h => by
    simp only [placeUnitsAux, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    simp
  | u :: rest, nextId, placed, syms, funs, totalSize, placed', syms', funs', h => by
    unfold placeUnitsAux at h
    simp only [bind, Except.bind] at h
    cases himp : resolveUnitImports u syms u.imports with
    | error e => rw [himp] at h; cases h
    | ok impMap =>
      rw [himp] at h; dsimp only at h
      have ih := syms_map_symbol_eq rest (nextId + u.prog.size) _ _ _ totalSize placed' syms' funs' h
      rw [ih]
      simp [List.map_append, List.map_map, Function.comp_def, List.flatMap_cons, List.append_assoc]

private theorem linkUnitsDetailed_inv {units : List FirUnit} {L : LinkedProgram}
    (h : linkUnitsDetailed units = .ok L) : LinkInv units L := by
  unfold linkUnitsDetailed at h
  simp only [bind, Except.bind] at h
  cases hg : UnitGraph.build units with
  | error e => rw [hg] at h; cases h
  | ok graph =>
    rw [hg] at h; dsimp only at h
    cases hint : checkAllUnitsInternals graph.order with
    | error e => rw [hint] at h; cases h
    | ok _ =>
      rw [hint] at h; dsimp only at h
      cases hexp : checkUniqueExportSymbols graph.order with
      | error e => rw [hexp] at h; cases h
      | ok _ =>
        rw [hexp] at h; dsimp only at h
        cases hgkey : checkUniqueGlobalKeys graph.order with
        | error e => rw [hgkey] at h; cases h
        | ok _ =>
          rw [hgkey] at h; dsimp only at h
          split at h
          · cases h
          · next hkn =>
            split at h
            · cases h
            · next ctors hct =>
              split at h
              · cases h
              · next hpin =>
                split at h
                · cases h
                · next res hpl =>
                  obtain ⟨totalSize, placed, syms, funs⟩ := res
                  simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  obtain ⟨_, hidsNd, hmemGraph⟩ := UnitGraph.build_sound hg
                  have hintAll := checkAllUnitsInternals_inv hint
                  have hknAll := checkAllKnown_inv hkn
                  have hpinAll := checkAllPinnedCtors_inv hpin
                  have hplace0 : PlaceInv [] [] .leaf 0 :=
                    ⟨(fun _ hi => absurd hi (Nat.not_lt_zero _)),
                     (fun _ hi => absurd hi (Nat.not_lt_zero _)),
                     (fun _ he => by cases he),
                     (fun _ hj => absurd hj (Nat.not_lt_zero _)),
                     (fun _ hi => absurd hi (Nat.not_lt_zero _))⟩
                  obtain ⟨hpinv, hmapUnits⟩ :=
                    placeUnitsAux_inv graph.order 0 [] [] .leaf totalSize placed syms funs
                      hplace0 hintAll hpl
                  simp only [List.map_nil, List.nil_append] at hmapUnits
                  have hsymsNd : (syms.map (·.sig.symbol)).Nodup := by
                    have hsymEq := syms_map_symbol_eq graph.order 0 [] [] .leaf totalSize placed syms funs hpl
                    simp only [List.map_nil, List.nil_append] at hsymEq
                    rw [hsymEq]
                    unfold checkUniqueExportSymbols at hexp
                    dsimp only at hexp
                    cases hd : firstDup (graph.order.flatMap fun u => u.exports.map (·.symbol)) with
                    | some s => rw [hd] at hexp; cases hexp
                    | none => exact (firstDup_eq_none_iff _).mp hd
                  have hmemPlaced : ∀ (i : Nat) (hi : i < placed.length), placed[i].unit ∈ graph.order := by
                    intro i hi
                    rw [← hmapUnits]
                    exact List.mem_map_of_mem (List.getElem_mem hi)
                  refine ⟨?_, ?_, hsymsNd, ?_, ?_, ?_, ?_, ?_, hpinv.imports_resolved, ?_⟩
                  · intro u; rw [hmapUnits]; exact hmemGraph u
                  · have h1 : placed.map (·.unit.id) = (placed.map (·.unit)).map (·.id) := by
                      rw [List.map_map]; rfl
                    rw [h1, hmapUnits]; exact hidsNd
                  · intro i hi
                    exact (hknAll _ (hmemPlaced i hi)).symm
                  · intro i hi b
                    exact pinnedCtorsAgree_boolVal (hknAll _ (hmemPlaced i hi)).symm
                      (hpinAll _ (hmemPlaced i hi)) b
                  · intro i hi
                    exact pinnedCtorsAgree_listCtors (hknAll _ (hmemPlaced i hi)).symm
                      (hpinAll _ (hmemPlaced i hi))
                  · intro i hi exp hexp'
                    exact (hintAll _ (hmemPlaced i hi)).2.1 exp hexp'
                  · intro i hi f hf
                    obtain ⟨fd, hufd, hget, hcv⟩ := hpinv.funs_ok i hi f hf
                    have hrel : placed[i].reloc f = placed[i].base + f := by
                      simp [PlacedUnit.reloc, hf]
                    exact ⟨fd, hufd, by rw [hrel]; exact hget, hcv⟩
                  · intro i hi exp hexp'
                    let target : SymEntry :=
                      { unitId := placed[i].unit.id, sig := exp, linkedId := placed[i].base + exp.localId }
                    have htargetMem : target ∈ syms := hpinv.syms_complete i hi exp hexp'
                    unfold LinkedProgram.exportId lookupSym
                    have hfind : syms.find? (fun e => e.unitId == target.unitId && e.sig.symbol == target.sig.symbol) = some target := by
                      have hpred : (fun e : SymEntry => e.unitId == target.unitId && e.sig.symbol == target.sig.symbol) target = true := by
                        simp
                      cases hf : syms.find? (fun e => e.unitId == target.unitId && e.sig.symbol == target.sig.symbol) with
                      | none =>
                        exact absurd hpred (by
                          have := List.find?_eq_none.mp hf target htargetMem
                          simp at this)
                      | some e =>
                        have heMem := List.mem_of_find?_eq_some hf
                        have hePred := List.find?_some hf
                        simp only [Bool.and_eq_true, beq_iff_eq] at hePred
                        -- Since `syms.map (·.sig.symbol)` is `Nodup`, `e.sig.symbol = target.sig.symbol` forces `e = target`.
                        have heq : e = target := by
                          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp heMem
                          obtain ⟨b, hb, hbt⟩ := List.mem_iff_getElem.mp htargetMem
                          have hab : a = b := by
                            have ha' : a < (syms.map (·.sig.symbol)).length := by simp [ha]
                            have hb' : b < (syms.map (·.sig.symbol)).length := by simp [hb]
                            have hgetEq : (syms.map (·.sig.symbol))[a]'ha' = (syms.map (·.sig.symbol))[b]'hb' := by
                              simpa [hbt] using hePred.2
                            have hpw := List.pairwise_iff_getElem.mp hsymsNd
                            by_cases hlt : a < b
                            · exact absurd hgetEq (hpw a b ha' hb' hlt)
                            · by_cases hgt : b < a
                              · exact absurd hgetEq.symm (hpw b a hb' ha' hgt)
                              · omega
                          subst hab; exact hbt
                        rw [heq]
                    simpa [target] using congrArg (Option.map (·.linkedId)) hfind

/-! ## 4. Compositional `UnitSound`, DAG induction (`linkUnits_sound`), & incremental relinking -/

/-- Whole-program interface specification mapping `(unitId, symbol)` to its
clocked semantic meaning `Nat → List Val → Result Val`. -/
abbrev SymbolSpec := UnitId → String → Nat → List Val → Result Val

/-- An `ImportEnv` satisfies `spec` for unit `u` if every declared import
refines `spec imp.fromUnit imp.symbol` at every clock and argument list. -/
def ImportEnvSound (u : FirUnit) (spec : SymbolSpec) (impEnv : ImportEnv) : Prop :=
  ∀ imp ∈ u.imports, ∀ k vs,
    Result.Refines Eq (spec imp.fromUnit imp.symbol k vs) (impEnv imp.localId k vs)

/-- Compositional per-unit semantic soundness (`UnitSound`): for **any** sound
import environment `impEnv` matching `u`'s declared imports against `spec`,
every exported function of `u` refines `spec u.id exp.symbol` under open-world
`evalUnitCall`. -/
def UnitSound (spec : SymbolSpec) (u : FirUnit) : Prop :=
  ∀ (impEnv : ImportEnv),
    ImportEnvSound u spec impEnv →
    ∀ exp ∈ u.exports, ∀ k vs,
      Result.Refines Eq (spec u.id exp.symbol k vs) (evalUnitCall u impEnv k exp.localId vs)

/-- Concrete import environment induced by a linked whole-program `P` and a
placed unit's relocation map `reloc`. -/
def linkedImpEnv (P : Fir.Program) (reloc : FunId → FunId) : ImportEnv :=
  fun f k vs => Fir.evalCall P k (reloc f) vs

/-- **Certified DAG Linking (`linkUnits_sound`)**: if every compilation unit in
`units` satisfies `UnitSound spec` locally and `linkUnitsDetailed units = .ok L`,
then by strong induction over the acyclic import DAG, every exported function
of every placed unit refines `spec` under whole-program `Fir.evalCall L.prog`. -/
theorem linkUnits_sound {units : List FirUnit} {L : LinkedProgram} {spec : SymbolSpec}
    (hlink : linkUnitsDetailed units = .ok L)
    (hsound : ∀ u ∈ units, UnitSound spec u) :
    ∀ (i : Nat) (hi : i < L.placed.length),
      ∀ exp ∈ L.placed[i].unit.exports, ∀ k vs,
        Result.Refines Eq
          (spec L.placed[i].unit.id exp.symbol k vs)
          (Fir.evalCall L.prog k (L.placed[i].base + exp.localId) vs) := by
  have inv := linkUnitsDetailed_inv hlink
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi exp hexp k vs
    let p := L.placed[i]
    let impEnv := linkedImpEnv L.prog p.reloc
    have himpSound : ImportEnvSound p.unit spec impEnv := by
      intro imp himp k' vs'
      obtain ⟨j, hj, hj', expDep, hexpDep, hju, hsym, _, hrel⟩ :=
        inv.imports_resolved i hi imp himp
      have hdep := ih j hj hj' expDep hexpDep k' vs'
      dsimp only [impEnv, linkedImpEnv, p]
      rw [hrel, ← hju, ← hsym]
      exact hdep
    have huMem : p.unit ∈ units :=
      (inv.units_eq p.unit).mp (List.mem_map_of_mem (List.getElem_mem hi))
    have hunitRes := hsound p.unit huMem impEnv himpSound exp hexp k vs
    have hctx : RelocContext p.unit L.prog p.reloc impEnv :=
      { known_eq := inv.known_eq i hi
        boolVal_eq := inv.boolVal_eq i hi
        listCtors_eq := inv.listCtors_eq i hi
        local_funs := inv.funs_ok i hi
        imp_agree := fun _ _ _ _ => rfl }
    have hexpLt : exp.localId < p.unit.prog.size := inv.exports_lt i hi exp hexp
    have heq := evalUnitCall_eq_linked hctx k hexpLt vs
    have hrelExp : p.reloc exp.localId = p.base + exp.localId := by
      simp [PlacedUnit.reloc, hexpLt]
    rw [heq, hrelExp] at hunitRes
    exact hunitRes

/-- Symbol-table form of `linkUnits_sound`: every exported symbol of every unit
in `units` resolves in `L.exportId` to a `FunId` whose whole-program `Fir.run`
refines `spec`. -/
theorem linkUnits_sound_export {units : List FirUnit} {L : LinkedProgram} {spec : SymbolSpec}
    (hlink : linkUnitsDetailed units = .ok L)
    (hsound : ∀ u ∈ units, UnitSound spec u) :
    ∀ u ∈ units, ∀ exp ∈ u.exports,
      ∃ fid, L.exportId u.id exp.symbol = some fid ∧
        ∀ k vs, Result.Refines Eq (spec u.id exp.symbol k vs) (Fir.run L.prog k fid vs) := by
  have inv := linkUnitsDetailed_inv hlink
  intro u hu exp hexp
  have huPlaced : u ∈ L.placed.map (·.unit) := (inv.units_eq u).mpr hu
  obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp huPlaced
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpMem
  refine ⟨L.placed[i].base + exp.localId, inv.exportId_of i hi exp hexp, ?_⟩
  intro k vs
  exact linkUnits_sound hlink hsound i hi exp hexp k vs

/-- Whole-program **behavioural** soundness corollary (via `Sem.Sim.refines` and
`Fir.run_mono`): for every exported symbol whose specification is clock-monotone,
the linked `Fir.Program`'s full `Sem.behaviour` (termination with identical
`Val`, safety, and divergence) refines `spec`. -/
theorem linkUnits_behaviour_sound {units : List FirUnit} {L : LinkedProgram} {spec : SymbolSpec}
    (hlink : linkUnitsDetailed units = .ok L)
    (hsound : ∀ u ∈ units, UnitSound spec u)
    {u : FirUnit} (hu : u ∈ units) {exp : ExportSig} (hexp : exp ∈ u.exports)
    {vs : List Val} (hmono : ClockMono (fun k => spec u.id exp.symbol k vs)) :
    ∃ fid, L.exportId u.id exp.symbol = some fid ∧
      Behaviour.Refines Eq
        (Sem.behaviour (fun k => spec u.id exp.symbol k vs))
        (Sem.behaviour (fun k => Fir.run L.prog k fid vs)) := by
  obtain ⟨fid, hfid, href⟩ := linkUnits_sound_export hlink hsound u hu exp hexp
  have hsim : Sim Eq id (fun k => spec u.id exp.symbol k vs) (fun k => Fir.run L.prog k fid vs) :=
    { forward := fun k _ => ⟨k, href k vs⟩
      timeout := fun k hk => Result.Refines.timeout_iff.mp (hk ▸ href k vs) }
  exact ⟨fid, hfid, hsim.refines hmono (Fir.run_mono L.prog fid vs)⟩

/-! ### Exact clock-for-clock equivalence specialization (`UnitExactEq`) -/

/-- Exact clocked import agreement. -/
def ImportEnvExact (u : FirUnit) (spec : SymbolSpec) (impEnv : ImportEnv) : Prop :=
  ∀ imp ∈ u.imports, ∀ k vs, impEnv imp.localId k vs = spec imp.fromUnit imp.symbol k vs

/-- Exact compositional per-unit equivalence (stronger than `UnitSound`, used
for differential equivalence against a monolithic reference `Fir.Program`). -/
def UnitExactEq (spec : SymbolSpec) (u : FirUnit) : Prop :=
  ∀ (impEnv : ImportEnv),
    ImportEnvExact u spec impEnv →
    ∀ exp ∈ u.exports, ∀ k vs,
      evalUnitCall u impEnv k exp.localId vs = spec u.id exp.symbol k vs

/-- Exact clock-for-clock equivalence of linked whole-program `Fir.run` against
`spec` by induction over the acyclic import DAG. -/
theorem linkUnits_exact_eq {units : List FirUnit} {L : LinkedProgram} {spec : SymbolSpec}
    (hlink : linkUnitsDetailed units = .ok L)
    (hexact : ∀ u ∈ units, UnitExactEq spec u) :
    ∀ u ∈ units, ∀ exp ∈ u.exports,
      ∃ fid, L.exportId u.id exp.symbol = some fid ∧
        ∀ k vs, Fir.run L.prog k fid vs = spec u.id exp.symbol k vs := by
  have inv := linkUnitsDetailed_inv hlink
  have hstep : ∀ (i : Nat) (hi : i < L.placed.length),
      ∀ exp ∈ L.placed[i].unit.exports, ∀ k vs,
        Fir.evalCall L.prog k (L.placed[i].base + exp.localId) vs =
          spec L.placed[i].unit.id exp.symbol k vs := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi exp hexp k vs
      let p := L.placed[i]
      let impEnv := linkedImpEnv L.prog p.reloc
      have himpEx : ImportEnvExact p.unit spec impEnv := by
        intro imp himp k' vs'
        obtain ⟨j, hj, hj', expDep, hexpDep, hju, hsym, _, hrel⟩ :=
          inv.imports_resolved i hi imp himp
        dsimp only [impEnv, linkedImpEnv, p]
        rw [hrel, ← hju, ← hsym]
        exact ih j hj hj' expDep hexpDep k' vs'
      have huMem : p.unit ∈ units :=
        (inv.units_eq p.unit).mp (List.mem_map_of_mem (List.getElem_mem hi))
      have hunitRes := hexact p.unit huMem impEnv himpEx exp hexp k vs
      have hctx : RelocContext p.unit L.prog p.reloc impEnv :=
        { known_eq := inv.known_eq i hi
          boolVal_eq := inv.boolVal_eq i hi
          listCtors_eq := inv.listCtors_eq i hi
          local_funs := inv.funs_ok i hi
          imp_agree := fun _ _ _ _ => rfl }
      have hexpLt : exp.localId < p.unit.prog.size := inv.exports_lt i hi exp hexp
      have heq := evalUnitCall_eq_linked hctx k hexpLt vs
      have hrelExp : p.reloc exp.localId = p.base + exp.localId := by
        simp [PlacedUnit.reloc, hexpLt]
      rw [← hrelExp, ← heq]
      exact hunitRes
  intro u hu exp hexp
  have huPlaced : u ∈ L.placed.map (·.unit) := (inv.units_eq u).mpr hu
  obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp huPlaced
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpMem
  exact ⟨L.placed[i].base + exp.localId, inv.exportId_of i hi exp hexp,
    hstep i hi exp hexp⟩

/-! ### Incremental relinking & unchanged-unit preservation (`relink_unchanged_unit`) -/

/-- `UnitSound` is invariant under replacing a unit by any unit with the same
shallow `UnitKey` and replacing `spec` by any `spec'` that agrees on the unit's
exports and declared imports. -/
theorem UnitSound.of_unitKey_eq {u u' : FirUnit} {spec spec' : SymbolSpec}
    (hkey : u'.unitKey = u.unitKey)
    (hexpEq : ∀ exp ∈ u.exports, ∀ k vs, spec' u.id exp.symbol k vs = spec u.id exp.symbol k vs)
    (himpEq : ∀ imp ∈ u.imports, ∀ k vs,
      spec' imp.fromUnit imp.symbol k vs = spec imp.fromUnit imp.symbol k vs)
    (hs : UnitSound spec u) :
    UnitSound spec' u' := by
  have hid : u'.id = u.id := congrArg UnitKey.id hkey
  have himps : u'.imports = u.imports := congrArg UnitKey.imports hkey
  have hexps : u'.exports = u.exports := congrArg UnitKey.exports hkey
  intro impEnv himpSound exp hexp k vs
  have himpSoundOld : ImportEnvSound u spec impEnv := by
    intro imp himp k' vs'
    rw [← himpEq imp himp k' vs']
    exact himpSound imp (himps.symm ▸ himp) k' vs'
  have hexpOld : exp ∈ u.exports := hexps ▸ hexp
  rw [hid, hexpEq exp hexpOld k vs, evalUnitCall_congr_unitKey hkey]
  exact hs impEnv himpSoundOld exp hexpOld k vs

/-- **Incremental Unchanged-Unit Preservation (`relink_unchanged_unit`)**:
editing a single unit `targetId → uNew` in `units` (with updated specification
`spec'`) preserves `UnitSound spec' u` for EVERY unaffected unit
`u ∈ replaceUnit units uNew` (any unit with `u.id ≠ uNew.id` whose exports and
direct imports keep their specification in `spec'`), with ZERO re-verification
of `u`. -/
theorem relink_unchanged_unit {units : List FirUnit} {uNew : FirUnit}
    {spec spec' : SymbolSpec}
    (hsound : ∀ u ∈ units, UnitSound spec u)
    {u : FirUnit} (hu : u ∈ replaceUnit units uNew) (hne : u.id ≠ uNew.id)
    (hexpEq : ∀ exp ∈ u.exports, ∀ k vs, spec' u.id exp.symbol k vs = spec u.id exp.symbol k vs)
    (himpEq : ∀ imp ∈ u.imports, ∀ k vs,
      spec' imp.fromUnit imp.symbol k vs = spec imp.fromUnit imp.symbol k vs) :
    UnitSound spec' u := by
  unfold replaceUnit at hu
  obtain ⟨u0, hu0Mem, hu0Eq⟩ := List.mem_map.mp hu
  split at hu0Eq
  · exact absurd (hu0Eq ▸ rfl) hne
  · subst hu0Eq
    exact (hsound u0 hu0Mem).of_unitKey_eq rfl hexpEq himpEq

/-- **Downstream / Leaf Edit Theorem (`relink_leaf_edit`)**: when editing a
downstream/leaf unit `uNew` that no other unit in `units` imports, and `spec'`
only changes for `uNew.id`, EVERY other unit automatically retains
`UnitSound spec'`, so re-verifying ONLY `uNew` suffices to certify the entire
relinked program! -/
theorem relink_leaf_edit {units : List FirUnit} {uNew : FirUnit} {L' : LinkedProgram}
    {spec spec' : SymbolSpec}
    (hsound : ∀ u ∈ units, UnitSound spec u)
    (hleaf : ∀ u ∈ units, u.id ≠ uNew.id → u.importsUnit uNew.id = false)
    (hspecEq : ∀ uid sym k vs, uid ≠ uNew.id → spec' uid sym k vs = spec uid sym k vs)
    (hnewSound : UnitSound spec' uNew)
    (hlink' : linkUnitsDetailed (replaceUnit units uNew) = .ok L') :
    ∀ u ∈ replaceUnit units uNew, ∀ exp ∈ u.exports,
      ∃ fid, L'.exportId u.id exp.symbol = some fid ∧
        ∀ k vs, Result.Refines Eq (spec' u.id exp.symbol k vs) (Fir.run L'.prog k fid vs) := by
  refine linkUnits_sound_export hlink' ?_
  intro u hu
  by_cases heq : u.id = uNew.id
  · unfold replaceUnit at hu
    obtain ⟨u0, _, hu0Eq⟩ := List.mem_map.mp hu
    split at hu0Eq
    · subst hu0Eq; exact hnewSound
    · next hne =>
      have hne' : u0.id ≠ uNew.id := by simpa using hne
      subst hu0Eq
      exact absurd heq hne'
  · have huOrig : u ∈ units := by
      unfold replaceUnit at hu
      obtain ⟨u0, hu0Mem, hu0Eq⟩ := List.mem_map.mp hu
      split at hu0Eq
      · exact absurd (hu0Eq ▸ rfl) heq
      · subst hu0Eq; exact hu0Mem
    have hnotImp : ∀ imp ∈ u.imports, imp.fromUnit ≠ uNew.id := by
      intro imp himp hcontra
      have hfalse := hleaf u huOrig heq
      unfold FirUnit.importsUnit at hfalse
      have htrue : u.imports.any (·.fromUnit == uNew.id) = true :=
        List.any_eq_true.mpr ⟨imp, himp, beq_iff_eq.mpr hcontra⟩
      rw [htrue] at hfalse
      cases hfalse
    exact relink_unchanged_unit hsound hu heq
      (fun exp _ k vs => hspecEq u.id exp.symbol k vs heq)
      (fun imp himp k vs => hspecEq imp.fromUnit imp.symbol k vs (hnotImp imp himp))

/-- **Implementation-Only Edit Theorem (`relink_preserve_export_spec`)**: when
editing ANY unit `uNew` (even an upstream root like `base` in a diamond DAG!)
while preserving its specification `spec`, EVERY other unit in the DAG retains
`UnitSound spec` unchanged, and re-verifying ONLY `uNew` certifies the entire
relinked program! -/
theorem relink_preserve_export_spec {units : List FirUnit} {uNew : FirUnit} {L' : LinkedProgram}
    {spec : SymbolSpec}
    (hsound : ∀ u ∈ units, UnitSound spec u)
    (hnewSound : UnitSound spec uNew)
    (hlink' : linkUnitsDetailed (replaceUnit units uNew) = .ok L') :
    ∀ u ∈ replaceUnit units uNew, ∀ exp ∈ u.exports,
      ∃ fid, L'.exportId u.id exp.symbol = some fid ∧
        ∀ k vs, Result.Refines Eq (spec u.id exp.symbol k vs) (Fir.run L'.prog k fid vs) := by
  refine linkUnits_sound_export hlink' ?_
  intro u hu
  by_cases heq : u.id = uNew.id
  · unfold replaceUnit at hu
    obtain ⟨u0, _, hu0Eq⟩ := List.mem_map.mp hu
    split at hu0Eq
    · subst hu0Eq; exact hnewSound
    · next hne =>
      have hne' : u0.id ≠ uNew.id := by simpa using hne
      subst hu0Eq
      exact absurd heq hne'
  · exact relink_unchanged_unit hsound hu heq
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

end IxCC.Fir.Unit
