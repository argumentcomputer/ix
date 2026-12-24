import IxCC.Own.Plain.Proof.Candidate
import IxCC.Own.Plain.Proof.OwnedAccepts
import IxCC.Own.Plain.Proof.Mono
import IxCC.Fir.Proof.Lang
import IxCC.Recheck.Run
import IxCC.Lam.Erase.Proof.Correct
import IxCC.Anf.Proof.Pass.Pipeline
import IxCC.Recheck.Proof.Middle

/-! The checked plain-RC program as the existing Nat-input language. This
companion keeps the current source entry convention, observes complete values,
and derives its simulation from the actual checked map. Export bounds are an
explicit source-admission fact, to be discharged by successful Fir.lower. -/

set_option autoImplicit false

namespace IxCC.Own.Plain
open IxCC.Sem (Result ClockMono Obs Lang Sim Forall2)

def litArgs (ns : List Nat) : List RVal := ns.map fun n => .lit (.nat n)

def obsV (p : RVal × Heap) : Option Obs := (p.2.value? p.1).bind Fir.obsV

def plainRun (P : Program) (i : Nat × List Nat) (k : Nat) : Result (RVal × Heap) :=
  match P.source.exports[i.1]? with
  | some f =>
    match P.source.fun? f with
    | some fd => Sem.entryRun fd.params.length (.erased, {})
        (fun ns k => run P k f (litArgs ns) {}) i.2 k
    | none => .stuck
  | none => .stuck

instance : Lang (Nat × List Nat) Program where
  Val := RVal × Heap
  run := plainRun
  mono P i := by
    unfold plainRun
    split
    · split
      · exact Sem.entryRun_mono (fun ns => run_mono P _ _ _) _
      · exact ClockMono.const _
    · exact ClockMono.const _
  obs := obsV

theorem lang_run (P : Program) (i : Nat × List Nat) : Lang.run P i = plainRun P i := rfl

theorem obsV_den {H : Heap} {v : RVal} {w : Fir.Val} (h : Proof.Den H v w) :
    obsV (v, H) = Fir.obsV w := by
  simp only [obsV, show H.value? v = some w from h, Option.bind_some]

theorem obsV_erased (H : Heap) : obsV (.erased, H) = none := by
  rw [obsV_den (Proof.den_erased H)]
  rfl

theorem dens_lits (H : Heap) (ns : List Nat) :
    Forall2 (Proof.Den H) (litArgs ns) (Fir.litArgs ns) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .cons (Proof.den_lit H _) ih

theorem refsIn_lits (l : Nat) (ns : List Nat) : Rc.refsIn l (litArgs ns) = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simpa [litArgs, Rc.refsIn] using ih

theorem balance_lits_empty (ns : List Nat) : Rc.Balance ({} : Heap) (fun _ => 0) (litArgs ns) := by
  intro l
  simp [Rc.dynCount, Heap.cell?, refsIn_lits, Rc.edgeCount, Rc.total]

theorem refsIn_selectOwnedVals_lits (l : Nat) : ∀ (bs : List Bool) (ns : List Nat),
    Rc.refsIn l (selectOwnedVals bs (litArgs ns)) = 0
  | [], ns => by rw [selectOwnedVals_nil_left]; exact refsIn_lits l ns
  | _ :: _, [] => rfl
  | false :: bs, _ :: ns => by
    simpa [selectOwnedVals, litArgs, Rc.refsIn] using refsIn_selectOwnedVals_lits l bs ns
  | true :: bs, _ :: ns => by
    simpa [selectOwnedVals, litArgs] using refsIn_selectOwnedVals_lits l bs ns

theorem balance_selectOwnedVals_lits_empty (bs : List Bool) (ns : List Nat) :
    Rc.Balance ({} : Heap) (fun _ => 0) (selectOwnedVals bs (litArgs ns)) := by
  intro l
  simp [Rc.dynCount, Heap.cell?, refsIn_selectOwnedVals_lits, Rc.edgeCount, Rc.total]

theorem reachable_selectBorrowedVals_lits (H : Heap) (external : Nat → Nat) :
    ∀ (bs : List Bool) (ns : List Nat) (v : RVal),
    v ∈ selectBorrowedVals bs (litArgs ns) → ReachableFrom H external v
  | [], [], _, hv => by simp [litArgs] at hv
  | [], _ :: _, _, hv => by simp [litArgs] at hv
  | _ :: _, [], _, hv => by simp [litArgs] at hv
  | false :: bs, _ :: ns, v, hv =>
    reachable_selectBorrowedVals_lits H external bs ns v (by simpa [selectBorrowedVals, litArgs] using hv)
  | true :: bs, n :: ns, v, hv => by
    simp only [selectBorrowedVals, litArgs, List.map_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact .imm (fun _ h => by cases h)
    · exact reachable_selectBorrowedVals_lits H external bs ns v hv

theorem uniqVal_selectUniqueVals_lits {ctors : List Lam.CtorInfo} {H : Heap}
    {external : Nat → Nat} {owned : List RVal} :
    ∀ (bs us : List Bool) (ns : List Nat) (v : RVal),
    v ∈ selectUniqueVals bs us (litArgs ns) → UniqVal ctors H external owned v
  | [], [], _, _, hv => by rw [selectUniqueVals_all_false _ [] _ rfl] at hv; cases hv
  | _ :: _, _, [], _, hv => by simp [litArgs] at hv
  | [], _ :: _, [], _, hv => by simp [litArgs] at hv
  | true :: bs, _ :: us, _ :: ns, v, hv =>
    uniqVal_selectUniqueVals_lits bs us ns v (by simpa [selectUniqueVals, litArgs] using hv)
  | true :: bs, [], _ :: ns, v, hv =>
    uniqVal_selectUniqueVals_lits bs [] ns v (by simpa [selectUniqueVals, litArgs] using hv)
  | false :: bs, false :: us, _ :: ns, v, hv =>
    uniqVal_selectUniqueVals_lits bs us ns v (by simpa [selectUniqueVals, litArgs] using hv)
  | false :: bs, [], _ :: ns, v, hv =>
    uniqVal_selectUniqueVals_lits bs [] ns v (by simpa [selectUniqueVals, litArgs] using hv)
  | false :: bs, true :: us, n :: ns, v, hv => by
    simp only [selectUniqueVals, litArgs, List.map_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · trivial
    · exact uniqVal_selectUniqueVals_lits bs us ns v hv
  | [], false :: us, _ :: ns, v, hv =>
    uniqVal_selectUniqueVals_lits [] us ns v (by simpa [selectUniqueVals, litArgs] using hv)
  | [], true :: us, n :: ns, v, hv => by
    simp only [selectUniqueVals, litArgs, List.map_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · trivial
    · exact uniqVal_selectUniqueVals_lits [] us ns v hv

theorem ResultRel.refines {before : Heap} {external : Nat → Nat}
    {source : Result Fir.Val} {target : Result (RVal × Heap)}
    (h : ResultRel before external source target) :
    Result.Refines (fun w p => Proof.Den p.2 p.1 w) source target := by
  cases h with
  | ok hd _ _ _ => exact .ok hd
  | timeout => exact .timeout
  | trap => exact .trap
  | resource r => exact .resource r
  | stuck => exact .stuck

mutual
theorem eval_sigs_irrel {F : Fir.Program} {bodies : Src.NatMap Code}
    {b₁ b₂ : BorrowSigs} {u₁ u₂ : UniqSigs} {k : Nat} {ρ : Env} {J : List JEntry} {H : Heap}
    {slots : Src.NatMap RVal} (c : Code) :
    eval { source := F, bodies, borrows := b₁, uniqs := u₁ } k ρ J H c slots =
      eval { source := F, bodies, borrows := b₂, uniqs := u₂ } k ρ J H c slots := by
  cases c with
  | act a c' =>
    rw [eval_act, eval_act]
    cases evalAction ρ H a with
    | ok H' => exact eval_sigs_irrel c'
    | timeout | resource _ | trap | stuck => rfl
  | reset s x ctor fields uniq c' =>
    rw [eval_reset, eval_reset]
    cases evalResetMask ρ H x ctor (fieldsMask fields) uniq with
    | ok p => exact eval_sigs_irrel c'
    | timeout | resource _ | trap | stuck => rfl
  | reuse x s ctor args uniq c' =>
    rw [eval_reuse, eval_reuse]
    cases slots.get? s with
    | none => rfl
    | some sv =>
      simp only [Result.ofOption, Result.bind_ok]
      cases evalReuseVal ρ H sv ctor args uniq with
      | ok p => exact eval_sigs_irrel c'
      | timeout | resource _ | trap | stuck => rfl
  | dropSlot s c' =>
    rw [eval_dropSlot, eval_dropSlot]
    cases slots.get? s with
    | none => rfl
    | some sv =>
      simp only [Result.ofOption, Result.bind_ok]
      cases evalDropVal H sv with
      | ok H' => exact eval_sigs_irrel c'
      | timeout | resource _ | trap | stuck => rfl
  | ensureUnique dst src c' =>
    rw [eval_ensureUnique, eval_ensureUnique]
    cases evalEnsureUnique ρ H src with
    | ok p => exact eval_sigs_irrel c'
    | timeout | resource _ | trap | stuck => rfl
  | bind x r c' =>
    cases r with
    | call f args =>
      rw [eval_bindCall, eval_bindCall]
      cases Own.evalArgs ρ args with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        rw [evalCall_sigs_irrel (b₁ := b₁) (b₂ := b₂) (u₁ := u₁) (u₂ := u₂)]
        cases evalCall { source := F, bodies, borrows := b₂, uniqs := u₂ } k f vs H with
        | ok p => exact eval_sigs_irrel c'
        | timeout | resource _ | trap | stuck => rfl
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      rw [eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h),
          eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h)]
      simp only [Program.tables]
      cases evalRhs { ctors := F.ctors, known := F.known } ρ H _ with
      | ok p => exact eval_sigs_irrel c'
      | timeout | resource _ | trap | stuck => rfl
  | jp j ps cap rec body c' =>
    rw [eval_jp, eval_jp]
    exact eval_sigs_irrel c'
  | jmp j args =>
    rw [eval_jmp, eval_jmp]
    cases h : lookupJ j J with
    | none => rfl
    | some p =>
      cases Own.evalArgs ρ args with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo]
        by_cases hl : vs.length = p.1.params.length
        · simp only [hl, ↓reduceIte]
          cases hc : p.1.charged with
          | true =>
            simp only [↓reduceIte]
            cases k with
            | zero => rfl
            | succ k => exact eval_sigs_irrel p.1.body
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact eval_sigs_irrel p.1.body
        · simp [hl]
  | case x alts d =>
    rw [eval_case, eval_case]
    cases ρ.get? x with
    | none => rfl
    | some v =>
      simp only [Result.ofOption, Result.bind_ok]
      cases v.asCtor F.known H with
      | none => rfl
      | some p => exact evalAlts_sigs_irrel alts d
  | ret a => rw [eval_ret, eval_ret]
  | tcall f args =>
    rw [eval_tcall, eval_tcall]
    cases Own.evalArgs ρ args with
    | none => rfl
    | some vs => exact evalCall_sigs_irrel
  | trap => rw [eval_trap, eval_trap]
termination_by (k, c.size + jweight J)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       have hw := lookupJ_weight j h
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
       simp only [Code.size] at *
       omega)
    | (apply Prod.Lex.right
       simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
       omega)
    | (apply Prod.Lex.right
       simp only [Code.size]
       omega)

theorem evalAlts_sigs_irrel {F : Fir.Program} {bodies : Src.NatMap Code}
    {b₁ b₂ : BorrowSigs} {u₁ u₂ : UniqSigs} {k : Nat} {ρ : Env} {J : List JEntry} {H : Heap}
    {slots : Src.NatMap RVal} {key : Key.CtorKey}
    (alts : List Alt) (d : Option Code) :
    evalAlts { source := F, bodies, borrows := b₁, uniqs := u₁ } k ρ J H key alts d slots =
      evalAlts { source := F, bodies, borrows := b₂, uniqs := u₂ } k ρ J H key alts d slots := by
  cases alts with
  | nil =>
    rw [evalAlts_nil, evalAlts_nil]
    cases d with
    | none => rfl
    | some c => exact eval_sigs_irrel c
  | cons a rest =>
    cases a with
    | mk key' body =>
      rw [evalAlts_cons, evalAlts_cons]
      by_cases hk : key' = key
      · simp only [hk, ↓reduceIte]; exact eval_sigs_irrel body
      · simp only [hk, ↓reduceIte]; exact evalAlts_sigs_irrel rest d
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

theorem evalCall_sigs_irrel {F : Fir.Program} {bodies : Src.NatMap Code}
    {b₁ b₂ : BorrowSigs} {u₁ u₂ : UniqSigs} {k : Nat} {f : Fir.FunId} {vs : List RVal} {H : Heap} :
    evalCall { source := F, bodies, borrows := b₁, uniqs := u₁ } k f vs H =
      evalCall { source := F, bodies, borrows := b₂, uniqs := u₂ } k f vs H := by
  rw [evalCall_eq, evalCall_eq]
  cases F.fun? f with
  | none => rfl
  | some fd =>
    cases bodies.get? f with
    | none => rfl
    | some body =>
      simp only [Result.ofOption, Result.bind_ok, callFun]
      by_cases hl : vs.length = fd.params.length
      · simp only [hl, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k => exact eval_sigs_irrel body
      · simp [hl]
termination_by (k, 0)
end

theorem eval_borrows_irrel {F : Fir.Program} {bodies : Src.NatMap Code}
    {b₁ b₂ : BorrowSigs} {k : Nat} {ρ : Env} {J : List JEntry} {H : Heap} (c : Code) :
    eval { source := F, bodies, borrows := b₁ } k ρ J H c =
      eval { source := F, bodies, borrows := b₂ } k ρ J H c :=
  eval_sigs_irrel c

theorem evalCall_borrows_irrel {F : Fir.Program} {bodies : Src.NatMap Code}
    {b₁ b₂ : BorrowSigs} {k : Nat} {f : Fir.FunId} {vs : List RVal} {H : Heap} :
    evalCall { source := F, bodies, borrows := b₁ } k f vs H =
      evalCall { source := F, bodies, borrows := b₂ } k f vs H :=
  evalCall_sigs_irrel

/-- An accepted map simulates the source on a numbered function called with natural-number
arguments (the ownership checker's refinement, `checkOwnedFull_refines`). -/
theorem owned_call_sim {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwned F candidate borrows uniqs = true) {f : Fir.FunId} (hf : f < F.size)
    (ns : List Nat) :
    Sim (fun w p => Proof.Den p.2 p.1 w) id
      (fun k => Fir.run F k f (Fir.litArgs ns))
      (fun k => run { source := F, bodies := candidate } k f (litArgs ns) {}) where
  forward k _ := ⟨k, by
    have h := (checkOwnedFull_refines checked k hf (dens_lits {} ns)
      (balance_selectOwnedVals_lits_empty _ ns)
      (fun v hv => reachable_selectBorrowedVals_lits {} _ _ ns v hv)
      (fun v hv => uniqVal_selectUniqueVals_lits _ _ ns v hv)).refines
    rw [evalCall_sigs_irrel (b₂ := .leaf) (u₂ := .leaf)] at h
    exact h⟩
  timeout k h := by
    have related := (checkOwnedFull_refines checked k hf (dens_lits {} ns)
      (balance_selectOwnedVals_lits_empty _ ns)
      (fun v hv => reachable_selectBorrowedVals_lits {} _ _ ns v hv)
      (fun v hv => uniqVal_selectUniqueVals_lits _ _ ns v hv)).refines
    rw [evalCall_sigs_irrel (b₂ := .leaf) (u₂ := .leaf)] at related
    change Fir.evalCall F k f (Fir.litArgs ns) = .timeout at h
    rw [h] at related
    exact Result.Refines.timeout_iff.mp related

theorem owned_refines_lang {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwned F candidate borrows uniqs = true)
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    Sem.Refines F ({ source := F, bodies := candidate } : Program) := by
  refine Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i => ⟨id, ?_⟩
  obtain ⟨r, ns⟩ := i
  show Sim _ _ (Fir.firRun F (r, ns))
    (plainRun { source := F, bodies := candidate } (r, ns))
  unfold Fir.firRun plainRun
  simp only
  cases hr : F.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only
    have hf := exports f (List.mem_of_getElem? hr)
    cases hfd : F.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact (owned_call_sim checked hf ns).mono fun w p hd => by
          show Fir.obsV w = obsV p
          rw [obsV_den hd]
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]
            exact Sim.okConst (R := Lang.ObsEq (S := Fir.Program) (T := Program))
              (show Fir.obsV .erased = obsV (.erased, {}) by rw [obsV_erased]; rfl)
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst (R := Lang.ObsEq (S := Fir.Program) (T := Program))
              (show Fir.obsV .erased = obsV (.erased, {}) by rw [obsV_erased]; rfl) (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (owned_call_sim checked hf (ns.take fd.params.length))
            fun _ _ _ => rfl




theorem checked_call_sim {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkPlainMap F candidate = true) {f : Fir.FunId} (hf : f < F.size)
    (ns : List Nat) :
    Sim (fun w p => Proof.Den p.2 p.1 w) id
      (fun k => Fir.run F k f (Fir.litArgs ns))
      (fun k => run { source := F, bodies := candidate } k f (litArgs ns) {}) :=
  owned_call_sim (checkPlainMap_checkOwned checked) hf ns

theorem checked_refines_lang {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkPlainMap F candidate = true)
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    Sem.Refines F ({ source := F, bodies := candidate } : Program) :=
  owned_refines_lang (checkPlainMap_checkOwned checked) exports

/-- The caller need not assume export well-formedness for an admitted Fir
program: the actual lowering checks it and preserves the admitted roots. -/
theorem exports_of_lower {A : Anf.Program} {F : Fir.Program}
    (lowered : Fir.lower A = .ok F) : ∀ f, f ∈ F.exports → f < F.size := by
  have fields := Fir.Proof.lower_fields lowered
  simpa only [fields.1, fields.2.1] using (Fir.Proof.lower_ok lowered).2.2.1

/-- The first composed heap stage: both passes execute their real admitted
programs; all source metadata facts come from successful Fir.lower. -/
theorem checked_lower_refines {A : Anf.Program} {F : Fir.Program}
    {candidate : Src.NatMap Code} (lowered : Fir.lower A = .ok F)
    (checked : checkPlainMap F candidate = true) :
    Sem.Refines A ({ source := F, bodies := candidate } : Program) :=
  (Fir.Proof.lower_refines lowered).trans
    (checked_refines_lang checked (exports_of_lower lowered))

/-- The same stage for any map the ownership checker accepts. -/
theorem owned_lower_refines {A : Anf.Program} {F : Fir.Program}
    {candidate : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (lowered : Fir.lower A = .ok F)
    (checked : checkOwned F candidate borrows uniqs = true) :
    Sem.Refines A ({ source := F, bodies := candidate } : Program) :=
  (Fir.Proof.lower_refines lowered).trans
    (owned_refines_lang checked (exports_of_lower lowered))

/-- An exported entry whose calls on natural-number arguments are related to the source by
`ResultRel` simulates it. -/
theorem export_call_sim {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {f : Fir.FunId} {ns : List Nat}
    (rel : ∀ k, ResultRel ({} : Heap) (fun _ => 0) (Fir.evalCall F k f (Fir.litArgs ns))
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f (litArgs ns) {})) :
    Sim (fun w p => Proof.Den p.2 p.1 w) id
      (fun k => Fir.run F k f (Fir.litArgs ns))
      (fun k => run { source := F, bodies := candidate } k f (litArgs ns) {}) where
  forward k _ := ⟨k, by
    have h := (rel k).refines
    rw [evalCall_sigs_irrel (b₂ := .leaf) (u₂ := .leaf)] at h
    exact h⟩
  timeout k h := by
    have related := (rel k).refines
    rw [evalCall_sigs_irrel (b₂ := .leaf) (u₂ := .leaf)] at related
    change Fir.evalCall F k f (Fir.litArgs ns) = .timeout at h
    rw [h] at related
    exact Result.Refines.timeout_iff.mp related

/-- Retained observations from `ResultRel` at every exported entry. -/
theorem export_retained {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (rel : ∀ k {f : Fir.FunId}, f < F.size → f ∈ F.exports → ∀ ns : List Nat,
      ResultRel ({} : Heap) (fun _ => 0) (Fir.evalCall F k f (Fir.litArgs ns))
        (evalCall { source := F, bodies := candidate, borrows, uniqs } k f (litArgs ns) {}))
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    ∀ i, Sim (fun w p => Proof.Den p.2 p.1 w) id
      (Fir.firRun F i) (plainRun { source := F, bodies := candidate } i) := by
  intro i
  obtain ⟨r, ns⟩ := i
  show Sim _ _ (Fir.firRun F (r, ns)) (plainRun { source := F, bodies := candidate } (r, ns))
  unfold Fir.firRun plainRun
  simp only
  cases hr : F.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only
    have hexp : f ∈ F.exports := List.mem_of_getElem? hr
    have hf := exports f hexp
    cases hfd : F.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact export_call_sim (rel · hf hexp ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]
            exact Sim.okConst (R := fun w (p : Own.RVal × Own.Heap) => Proof.Den p.2 p.1 w)
              (Proof.den_erased {})
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst (R := fun w (p : Own.RVal × Own.Heap) => Proof.Den p.2 p.1 w)
              (Proof.den_erased {}) (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (export_call_sim (rel · hf hexp (ns.take fd.params.length)))
            fun _ _ _ => rfl

/-- Language refinement from `ResultRel` at every exported entry. -/
theorem export_refines_lang {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (rel : ∀ k {f : Fir.FunId}, f < F.size → f ∈ F.exports → ∀ ns : List Nat,
      ResultRel ({} : Heap) (fun _ => 0) (Fir.evalCall F k f (Fir.litArgs ns))
        (evalCall { source := F, bodies := candidate, borrows, uniqs } k f (litArgs ns) {}))
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    Sem.Refines F ({ source := F, bodies := candidate } : Program) :=
  Sem.Refines.of_sim (R := fun w p => Proof.Den p.2 p.1 w)
    (fun _ _ h => (obsV_den h).symm)
    fun i => ⟨id, export_retained rel exports i⟩

/-- Language refinement for any map the ownership checker accepts at a signature triple. -/
theorem ownedJ_refines_lang {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (checked : checkOwnedJ F candidate borrows uniqs false sigs = true)
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    Sem.Refines F ({ source := F, bodies := candidate } : Program) :=
  export_refines_lang (fun k _ hf hexp ns =>
    checkOwnedJ_export_refines checked k hf hexp (dens_lits {} ns) (balance_lits_empty ns))
    exports

/-- The first composed heap stage for any map the ownership checker accepts at a signature
triple. -/
theorem ownedJ_lower_refines {A : Anf.Program} {F : Fir.Program}
    {candidate : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (lowered : Fir.lower A = .ok F)
    (checked : checkOwnedJ F candidate borrows uniqs false sigs = true) :
    Sem.Refines A ({ source := F, bodies := candidate } : Program) :=
  (Fir.Proof.lower_refines lowered).trans
    (ownedJ_refines_lang checked (exports_of_lower lowered))

/-- Executable certificate-taking stage. Unsupported or malformed ownership
proposals are rejected; its certificate is the actual map evaluated by run. -/
def checkedPass : Sem.Transform Fir.Program Program where
  name := "Own.Plain.check"
  Cert := Src.NatMap Code
  pre F := ∃ A, Fir.lower A = .ok F
  run F candidate := if checkPlainMap F candidate then
    .ok { source := F, bodies := candidate }
    else .error "own.plain: unsupported source or invalid ownership proposal"
  post P := (∃ A, Fir.lower A = .ok P.source) ∧
    checkPlainMap P.source P.bodies = true
  correct F candidate P admitted accepted := by
    obtain ⟨A, lowered⟩ := admitted
    split at accepted
    · next checked =>
      cases accepted
      exact ⟨⟨⟨A, lowered⟩, checked⟩,
        checked_refines_lang checked (exports_of_lower lowered)⟩
    · cases accepted

def lowerCheckedPass : Sem.Transform Anf.Program Program :=
  Fir.Proof.lowerPass.comp checkedPass (fun _ h => h)






end IxCC.Own.Plain

namespace IxCC.Recheck.Rc

/-! Executable scratch front-end companion. The ownership proposal is still
an explicit argument until certificate/native integration; all earlier passes
are the existing production functions on their actual certificate fields. -/

structure Front where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  fir : Fir.Program
  own : Own.Plain.Program

def runFront (cfg : Config) (P : Src.Program) (c : Cert)
    (candidate : Src.NatMap Own.Plain.Code) : Except Err Front := do
  let (src, checked) ← Recheck.front cfg P c
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c src lam
  let fir ← (Fir.lower anf).mapError Err.ofFir
  if Own.Plain.checkPlainMap fir candidate then
    pure { src, checked, lam, anf, fir, own := { source := fir, bodies := candidate } }
  else
    throw { stage := .cert, code := "own.plain", message := "unsupported source or invalid ownership proposal" }

theorem runFront_spec {cfg : Config} {P : Src.Program} {c : Cert}
    {candidate : Src.NatMap Own.Plain.Code} {f : Front}
    (accepted : runFront cfg P c candidate = .ok f) :
    Recheck.front cfg P c = .ok (f.src, f.checked) ∧
    (∃ st, Lam.erase f.src f.checked = .ok (f.lam, st)) ∧
    Recheck.anfOf c f.src f.lam = .ok f.anf ∧
    Fir.lower f.anf = .ok f.fir ∧
    f.own = ({ source := f.fir, bodies := candidate } : Own.Plain.Program) ∧
    Own.Plain.checkPlainMap f.fir candidate = true := by
  unfold runFront at accepted
  cases hfront : Recheck.front cfg P c with
  | error e => rw [hfront] at accepted; cases accepted
  | ok sc =>
    obtain ⟨src, checked⟩ := sc
    rw [hfront] at accepted
    simp only [bind, Except.bind] at accepted
    cases herase : Lam.erase src checked with
    | error e => rw [herase] at accepted; cases accepted
    | ok ls =>
      obtain ⟨lam, st⟩ := ls
      simp only [herase, Except.mapError] at accepted
      cases hanf : Recheck.anfOf c src lam with
      | error e => rw [hanf] at accepted; cases accepted
      | ok anf =>
        simp only [hanf] at accepted
        cases hfir : Fir.lower anf with
        | error e => rw [hfir] at accepted; cases accepted
        | ok fir =>
          simp only [hfir] at accepted
          split at accepted
          · next hcheck =>
            simp only [pure, Except.pure, Except.ok.injEq] at accepted
            subst accepted
            exact ⟨rfl, ⟨st, herase⟩, hanf, hfir, rfl, hcheck⟩
          · cases accepted

/-- SrcEval relative composition through actual front/erase/middle/Fir and
the checked RC proposal, on every covered input (`Recheck.Covered`). No premise
assumes source-target execution agreement. This ends at the abstract heap;
Cfg/runtime/backend remain separate steps. -/
theorem source_refines {cfg : Config} {P : Src.Program} {c : Cert}
    {candidate : Src.NatMap Own.Plain.Code} {f : Front}
    (accepted : runFront cfg P c candidate = .ok f) :
    Sem.RefinesOn (Recheck.Covered c.mid f.src f.lam f.anf) (⟨f.src, f.checked⟩ : Lam.Erase.Proof.CheckedProgram)
      f.own := by
  obtain ⟨_, ⟨st, herase⟩, hanf, hfir, hown, hcheck⟩ := runFront_spec accepted
  rw [hown]
  exact Sem.RefinesOn.refines_trans (Lam.Erase.Proof.erase_refines herase)
    ((Recheck.anfOf_refines hanf).trans_refines
      (Own.Plain.checked_lower_refines hfir hcheck))




end IxCC.Recheck.Rc
