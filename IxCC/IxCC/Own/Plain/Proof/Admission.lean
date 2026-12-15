import IxCC.Own.Plain.Proof.Program
import IxCC.Own.Plain.Proof.ScopeSet

/-! Derive the callee's actual numbered source body and checked scope from
the canonical checker. A call arity lookup cannot authorize an unchecked
out-of-range map entry. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

theorem programDomain_function {P : Fir.Program} (h : programDomain P = true)
    {f : Fir.FunId} {fd : Fir.Fun} (hf : f < P.size) (hd : P.fun? f = some fd) :
    funDomain fd = true ∧ fresh [] (fd.params.map (·.1)) = true ∧
      scopeOk (signatures P) (fd.params.map (·.1)) [] fd.body = true := by
  rw [programDomain_eq_list] at h
  have he := List.all_eq_true.mp h f (List.mem_range.mpr hf)
  simpa only [hd, Bool.and_eq_true, and_assoc] using he

theorem contractProgramDomain_function {P : Fir.Program} (h : contractProgramDomain P = true)
    {f : Fir.FunId} {fd : Fir.Fun} (hf : f < P.size) (hd : P.fun? f = some fd) :
    contractFunDomain fd = true ∧ fresh [] (fd.params.map (·.1)) = true ∧
      scopeOk (signatures P) (fd.params.map (·.1)) [] fd.body = true := by
  rw [contractProgramDomain_eq_list] at h
  have he := List.all_eq_true.mp h f (List.mem_range.mpr hf)
  simpa only [hd, Bool.and_eq_true, and_assoc] using he

theorem signatures_lookup {P : Fir.Program} {f : Fir.FunId} {n : Nat}
    (h : (signatures P).lookup f = some n) :
    ∃ fd, f < P.size ∧ P.fun? f = some fd ∧ fd.arity = n := by
  obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (f, n) ∈ signatures P := by rw [he]; simp
  unfold signatures at hm
  obtain ⟨⟨g, fd⟩, hg, hpair⟩ := List.mem_map.mp hm
  have hp : g = f ∧ fd.arity = n := by simpa using hpair
  rcases hp with ⟨rfl, hn⟩
  unfold Fir.Program.funList at hg
  obtain ⟨i, hi, hlookup⟩ := List.mem_filterMap.mp hg
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hlookup
  obtain ⟨fd', hfd, hif, hff⟩ := hlookup
  subst i
  subst fd'
  exact ⟨fd, List.mem_range.mp hi, hfd, hn⟩

theorem checkPlainMap_function {P : Fir.Program} {bodies : Src.NatMap Code}
    (checked : checkPlainMap P bodies = true)
    {f : Fir.FunId} {fd : Fir.Fun} (hf : f < P.size) (hd : P.fun? f = some fd) :
    funDomain fd = true ∧ fresh [] (fd.params.map (·.1)) = true ∧
      scopeOk (signatures P) (fd.params.map (·.1)) [] fd.body = true ∧
      bodies.get? f = some (lowerCode (fd.params.map (·.1)) [] fd.body) := by
  obtain ⟨domain, _, canonical⟩ := checkPlainMap_parts checked
  obtain ⟨hdom, hfresh, hscope⟩ := programDomain_function domain hf hd
  have hbody : bodies = (Program.canonical P).bodies :=
    congrArg Program.bodies canonical
  rw [hbody]
  exact ⟨hdom, hfresh, hscope, canonical_body_of hd⟩

theorem checkContractPlainMap_function {P : Fir.Program} {bodies : Src.NatMap Code}
    (checked : checkContractPlainMap P bodies = true)
    {f : Fir.FunId} {fd : Fir.Fun} (hf : f < P.size) (hd : P.fun? f = some fd) :
    contractFunDomain fd = true ∧ fresh [] (fd.params.map (·.1)) = true ∧
      scopeOk (signatures P) (fd.params.map (·.1)) [] fd.body = true ∧
      bodies.get? f = some (lowerCode (fd.params.map (·.1)) [] fd.body) := by
  obtain ⟨domain, _, canonical⟩ := checkContractPlainMap_parts checked
  obtain ⟨hdom, hfresh, hscope⟩ := contractProgramDomain_function domain hf hd
  have hbody : bodies = (Program.canonical P).bodies :=
    congrArg Program.bodies canonical
  rw [hbody]
  exact ⟨hdom, hfresh, hscope, canonical_body_of hd⟩

theorem checkContractPlainMap_pins {P : Fir.Program} {bodies : Src.NatMap Code}
    (checked : checkContractPlainMap P bodies = true) :
    BoolPinsOk P :=
  checkBoolPins_sound (checkContractPlainMap_parts checked).2.1

theorem funDomain_normalizeFunContracts (fd : Fir.Fun) :
    funDomain (normalizeFunContracts fd) = contractFunDomain fd := by
  simp [funDomain, normalizeFunContracts, contractFunDomain]

theorem normalizeProgramContracts_fun? (P : Fir.Program) (f : Fir.FunId) :
    (normalizeProgramContracts P).fun? f = (P.fun? f).map normalizeFunContracts :=
  Proof.get?_map normalizeFunContracts P.funs f

theorem signatures_normalizeProgramContracts (P : Fir.Program) :
    signatures (normalizeProgramContracts P) = signatures P := by
  unfold signatures Fir.Program.funList
  have hsz : (normalizeProgramContracts P).size = P.size := rfl
  rw [hsz, List.map_filterMap, List.map_filterMap]
  refine congrArg (List.filterMap · (List.range P.size)) (funext fun f => ?_)
  rw [normalizeProgramContracts_fun?]
  cases P.fun? f <;> rfl

theorem programDomain_normalizeProgramContracts (P : Fir.Program) :
    programDomain (normalizeProgramContracts P) = contractProgramDomain P := by
  rw [programDomain_eq_list, contractProgramDomain_eq_list]
  have hsz : (normalizeProgramContracts P).size = P.size := rfl
  rw [hsz, signatures_normalizeProgramContracts]
  refine congrArg ((List.range P.size).all ·) (funext fun f => ?_)
  rw [normalizeProgramContracts_fun?]
  cases P.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, funDomain_normalizeFunContracts]
    rfl

private theorem natMap_map_map {α β γ : Type} (f : α → β) (g : β → γ)
    (m : Src.NatMap α) : (m.map f).map g = m.map (fun x => g (f x)) := by
  induction m with
  | leaf => rfl
  | node v z o iz io =>
    cases v <;> simp [Src.NatMap.map, iz, io]

theorem canonical_normalizeProgramContracts (P : Fir.Program) :
    (Program.canonical (normalizeProgramContracts P)).bodies = (Program.canonical P).bodies := by
  unfold Program.canonical normalizeProgramContracts
  dsimp only
  rw [natMap_map_map]
  rfl

theorem checkBoolPins_normalizeProgramContracts (P : Fir.Program) :
    checkBoolPins (normalizeProgramContracts P) = checkBoolPins P := rfl

theorem programArrFree_normalizeProgramContracts (P : Fir.Program) :
    programArrFree (normalizeProgramContracts P) = programArrFree P := by
  unfold programArrFree
  have hsz : (normalizeProgramContracts P).size = P.size := rfl
  rw [hsz]
  refine congrArg ((List.range P.size).all ·) (funext fun f => ?_)
  rw [normalizeProgramContracts_fun?]
  cases P.fun? f <;> rfl

theorem checkPlainMap_normalizeProgramContracts (P : Fir.Program) (candidate : Src.NatMap Code) :
    checkPlainMap (normalizeProgramContracts P) candidate = checkContractPlainMap P candidate := by
  unfold checkPlainMap checkContractPlainMap
  rw [programDomain_normalizeProgramContracts, checkBoolPins_normalizeProgramContracts,
    programArrFree_normalizeProgramContracts, canonical_normalizeProgramContracts]

private theorem jump_measure_norm {j : Fir.JoinId} {J : List JEntry} {e : JEntry} {rest : List JEntry}
    (h : lookupJ j J = some (e, rest)) (hc : e.charged = false) :
    e.body.size + jweight (e.after rest) < (Code.jmp j []).size + jweight J := by
  have hw := lookupJ_weight j h
  rw [JEntry.jweight_after]
  simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
  simp only [Code.size]
  omega

section
set_option linter.unusedSectionVars false
variable (F : Fir.Program) (bodies : Src.NatMap Code) {k : Nat}
  (ih : ∀ j < k, ∀ ρ J (H : Heap nc) c slots,
    eval { source := normalizeProgramContracts F, bodies } j ρ J H c slots =
      eval { source := F, bodies } j ρ J H c slots)
include ih

theorem callFun_normalizeProgramContracts_of (fd : Fir.Fun) (body : Code)
    (vs : List RVal) (H : Heap nc) :
    callFun { source := normalizeProgramContracts F, bodies } k (normalizeFunContracts fd) body vs H =
      callFun { source := F, bodies } k fd body vs H := by
  unfold callFun normalizeFunContracts
  dsimp only
  split
  · cases k with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_succ_self j) _ [] H body .leaf
  · rfl

theorem evalCall_normalizeProgramContracts_of (f : Fir.FunId) (vs : List RVal) (H : Heap nc) :
    evalCall { source := normalizeProgramContracts F, bodies } k f vs H =
      evalCall { source := F, bodies } k f vs H := by
  rw [evalCall_eq, evalCall_eq]
  dsimp only
  rw [normalizeProgramContracts_fun?]
  cases F.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.bind_ok]
    cases bodies.get? f with
    | none => rfl
    | some body =>
      simp only [Sem.Result.bind_ok]
      exact callFun_normalizeProgramContracts_of F bodies ih fd body vs H

mutual
theorem eval_normalizeProgramContracts_of (ρ : Own.Env) (J : List JEntry) (H : Heap nc)
    (c : Code) (slots : Src.NatMap Own.RVal) :
    eval { source := normalizeProgramContracts F, bodies } k ρ J H c slots =
      eval { source := F, bodies } k ρ J H c slots := by
  match c with
  | .act a c' =>
    rw [eval_act, eval_act]
    cases evalAction ρ H a with
    | ok H' => exact eval_normalizeProgramContracts_of ρ J H' c' slots
    | timeout | resource _ | trap | stuck => rfl
  | .bind x r c' =>
    by_cases hr : ∃ f args, r = .call f args
    · obtain ⟨f, args, rfl⟩ := hr
      rw [eval_bindCall, eval_bindCall]
      cases Own.evalArgs ρ args with
      | none => rfl
      | some vs =>
        simp only [Sem.Result.ofOption, Sem.Result.bind_ok,
          evalCall_normalizeProgramContracts_of F bodies ih f vs H]
        cases evalCall { source := F, bodies } k f vs H with
        | ok p => exact eval_normalizeProgramContracts_of (ρ.insert x p.1) J p.2 c' slots
        | timeout | resource _ | trap | stuck => rfl
    · have hr' : ∀ f args, r ≠ .call f args := fun f args h => hr ⟨f, args, h⟩
      rw [eval_bindRhs _ _ _ _ _ _ _ _ hr', eval_bindRhs _ _ _ _ _ _ _ _ hr']
      have htables : ({ source := normalizeProgramContracts F, bodies } : Program).tables =
          ({ source := F, bodies } : Program).tables := rfl
      rw [htables]
      cases evalRhs ({ source := F, bodies } : Program).tables ρ H r with
      | ok p => exact eval_normalizeProgramContracts_of (ρ.insert x p.1) J p.2 c' slots
      | timeout | resource _ | trap | stuck => rfl
  | .reset s x ctor fields uniq c' =>
    rw [eval_reset, eval_reset]
    cases evalResetMask ρ H x ctor (fieldsMask fields) uniq with
    | ok p => exact eval_normalizeProgramContracts_of ρ J p.2 c' (slots.insert s p.1)
    | timeout | resource _ | trap | stuck => rfl
  | .reuse x s ctor args uniq c' =>
    rw [eval_reuse, eval_reuse]
    cases slots.get? s with
    | none => rfl
    | some sv =>
      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
      cases evalReuseVal ρ H sv ctor args uniq with
      | ok p => exact eval_normalizeProgramContracts_of (ρ.insert x p.1) J p.2 c' (slots.erase s)
      | timeout | resource _ | trap | stuck => rfl
  | .dropSlot s c' =>
    rw [eval_dropSlot, eval_dropSlot]
    cases slots.get? s with
    | none => rfl
    | some sv =>
      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
      cases evalDropVal H sv with
      | ok H' => exact eval_normalizeProgramContracts_of ρ J H' c' (slots.erase s)
      | timeout | resource _ | trap | stuck => rfl
  | .ensureUnique dst src c' =>
    rw [eval_ensureUnique, eval_ensureUnique]
    cases evalEnsureUnique ρ H src with
    | ok p => exact eval_normalizeProgramContracts_of (ρ.insert dst p.1) J p.2 c' slots
    | timeout | resource _ | trap | stuck => rfl
  | .jp j ps captured rec body c' =>
    rw [eval_jp, eval_jp]
    exact eval_normalizeProgramContracts_of ρ _ H c' slots
  | .jmp j args =>
    rw [eval_jmp, eval_jmp]
    cases hp : lookupJ j J with
    | none => rfl
    | some p =>
      obtain ⟨e, rest⟩ := p
      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
      cases Own.evalArgs ρ args with
      | none => rfl
      | some vs =>
        simp only [Sem.Result.bind_ok, jumpTo]
        split
        · split
          · cases k with
            | zero => rfl
            | succ i => exact ih i (Nat.lt_succ_self i) _ _ H e.body .leaf
          · next hc =>
            have := jump_measure_norm hp (by simpa using hc)
            exact eval_normalizeProgramContracts_of _ (e.after rest) H e.body .leaf
        · rfl
  | .case x alts d =>
    rw [eval_case, eval_case]
    cases ρ.get? x with
    | none => rfl
    | some v =>
      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
      have hknown : (normalizeProgramContracts F).known = F.known := rfl
      rw [hknown]
      cases v.asCtor F.known H with
      | some kf => exact evalAlts_normalizeProgramContracts_of ρ J H kf.1 alts d slots
      | none => rfl
  | .ret a => rw [eval_ret, eval_ret]
  | .tcall f args =>
    rw [eval_tcall, eval_tcall]
    cases Own.evalArgs ρ args with
    | none => rfl
    | some vs => exact evalCall_normalizeProgramContracts_of F bodies ih f vs H
  | .trap => rw [eval_trap, eval_trap]
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Code.size] at this ⊢; omega)

theorem evalAlts_normalizeProgramContracts_of (ρ : Own.Env) (J : List JEntry) (H : Heap nc)
    (key : Key.CtorKey) (alts : List Alt) (d : Option Code) (slots : Src.NatMap Own.RVal) :
    evalAlts { source := normalizeProgramContracts F, bodies } k ρ J H key alts d slots =
      evalAlts { source := F, bodies } k ρ J H key alts d slots := by
  match alts, d with
  | [], some c =>
    rw [evalAlts_nil, evalAlts_nil]
    exact eval_normalizeProgramContracts_of ρ J H c slots
  | [], none => rw [evalAlts_nil, evalAlts_nil]
  | .mk key' body :: rest, d =>
    rw [evalAlts_cons, evalAlts_cons]
    split
    · exact eval_normalizeProgramContracts_of ρ J H body slots
    · exact evalAlts_normalizeProgramContracts_of ρ J H key rest d slots
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)
end
end

theorem eval_normalizeProgramContracts_slots (F : Fir.Program) (bodies : Src.NatMap Code) :
    ∀ k ρ J (H : Heap nc) c slots,
      eval { source := normalizeProgramContracts F, bodies } k ρ J H c slots =
        eval { source := F, bodies } k ρ J H c slots := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => intro ρ J H c slots; exact eval_normalizeProgramContracts_of F bodies ih ρ J H c slots

theorem eval_normalizeProgramContracts (F : Fir.Program) (bodies : Src.NatMap Code) :
    ∀ k ρ J (H : Heap nc) c,
      eval { source := normalizeProgramContracts F, bodies } k ρ J H c =
        eval { source := F, bodies } k ρ J H c :=
  fun k ρ J H c => eval_normalizeProgramContracts_slots F bodies k ρ J H c .leaf

theorem evalCall_normalizeProgramContracts (F : Fir.Program) (bodies : Src.NatMap Code)
    (k : Nat) (f : Fir.FunId) (vs : List RVal) (H : Heap nc) :
    evalCall { source := normalizeProgramContracts F, bodies } k f vs H =
      evalCall { source := F, bodies } k f vs H :=
  evalCall_normalizeProgramContracts_of F bodies
    (fun j _ => eval_normalizeProgramContracts_slots F bodies j) f vs H

theorem run_normalizeProgramContracts (F : Fir.Program) (bodies : Src.NatMap Code)
    (k : Nat) (f : Fir.FunId) (args : List RVal) (H : Heap := {}) :
    run { source := normalizeProgramContracts F, bodies } k f args H =
      run { source := F, bodies } k f args H :=
  evalCall_normalizeProgramContracts F bodies k f args H

theorem plainLowerFir_eq_self {P : Fir.Program} (h : programDomain P = true) :
    plainLowerFir P = P := by
  cases P; simp [plainLowerFir, h]

theorem plainLowerFir_eq_norm {P : Fir.Program} (h : programDomain P = false) :
    plainLowerFir P = normalizeProgramContracts P := by
  cases P; simp [plainLowerFir, normalizeProgramContracts, h]

theorem plainLowerFir_size (P : Fir.Program) : (plainLowerFir P).size = P.size := rfl

theorem plainLowerFir_exports (P : Fir.Program) : (plainLowerFir P).exports = P.exports := rfl

theorem plainLowerFir_ctors (P : Fir.Program) : (plainLowerFir P).ctors = P.ctors := rfl

theorem plainLowerFir_known (P : Fir.Program) : (plainLowerFir P).known = P.known := rfl

theorem programDomain_plainLowerFir (P : Fir.Program) :
    programDomain (plainLowerFir P) = contractProgramDomain P := by
  cases h : programDomain P with
  | true =>
    rw [plainLowerFir_eq_self h]
    exact h.trans (programDomain_implies_contractProgramDomain h).symm
  | false =>
    rw [plainLowerFir_eq_norm h]
    exact programDomain_normalizeProgramContracts P

private theorem firEvalRhs_normalizeProgramContracts (F : Fir.Program) (ρ : Fir.Env) (r : Fir.Rhs) :
    Fir.evalRhs (normalizeProgramContracts F) ρ r = Fir.evalRhs F ρ r := by
  cases r <;> rfl

private theorem firJump_measure_norm {j : Fir.JoinId} {J : List Fir.JEntry}
    {e : Fir.JEntry} {rest : List Fir.JEntry}
    (h : Fir.lookupJ j J = some (e, rest)) (hc : e.charged = false) :
    e.body.size + Fir.jweight (e.after rest) < (Fir.Code.jmp j []).size + Fir.jweight J := by
  have hw := Fir.lookupJ_weight j h
  rw [Fir.JEntry.jweight_after]
  simp only [Fir.JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
  simp only [Fir.Code.size]
  omega

section
set_option linter.unusedSectionVars false
variable (F : Fir.Program) {k : Nat}
  (ih : ∀ j < k, ∀ ρ J c,
    Fir.eval (normalizeProgramContracts F) j ρ J c = Fir.eval F j ρ J c)
include ih

private theorem firEvalCall_normalizeProgramContracts_of (f : Fir.FunId) (vs : List Fir.Val) :
    Fir.evalCall (normalizeProgramContracts F) k f vs = Fir.evalCall F k f vs := by
  unfold Fir.evalCall
  rw [normalizeProgramContracts_fun?]
  cases F.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, normalizeFunContracts]
    split
    · cases k with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_succ_self j) _ [] fd.body
    · rfl

mutual
private theorem firEval_normalizeProgramContracts_of (ρ : Fir.Env) (J : List Fir.JEntry)
    (c : Fir.Code) :
    Fir.eval (normalizeProgramContracts F) k ρ J c = Fir.eval F k ρ J c := by
  match c with
  | .bind x (.call f as) c' =>
    unfold Fir.eval
    cases Fir.evalArgs ρ as with
    | none => rfl
    | some vs =>
      dsimp only
      rw [firEvalCall_normalizeProgramContracts_of F ih f vs]
      cases Fir.evalCall F k f vs with
      | ok v => exact firEval_normalizeProgramContracts_of (ρ.insert x v) J c'
      | timeout | resource _ | trap | stuck => rfl
  | .bind x (.arg a) c' | .bind x (.ctor ci as) c' | .bind x (.proj y ck i) c'
  | .bind x (.prim op as) c' =>
    unfold Fir.eval
    rw [firEvalRhs_normalizeProgramContracts]
    cases Fir.evalRhs F ρ _ with
    | ok v => exact firEval_normalizeProgramContracts_of (ρ.insert x v) J c'
    | timeout | resource _ | trap | stuck => rfl
  | .jp j ps r b c' =>
    unfold Fir.eval
    exact firEval_normalizeProgramContracts_of ρ _ c'
  | .jmp j as =>
    unfold Fir.eval
    cases hp : Fir.lookupJ j J with
    | none => rfl
    | some p =>
      obtain ⟨e, rest⟩ := p
      cases Fir.evalArgs ρ as with
      | none => rfl
      | some vs =>
        dsimp only
        split
        · split
          · cases k with
            | zero => rfl
            | succ i => exact ih i (Nat.lt_succ_self i) _ _ e.body
          · next hc =>
            have := firJump_measure_norm hp (by simpa using hc)
            exact firEval_normalizeProgramContracts_of _ (e.after rest) e.body
        · rfl
  | .case x alts d =>
    unfold Fir.eval
    cases ρ.get? x with
    | none => rfl
    | some v =>
      have hknown : (normalizeProgramContracts F).known = F.known := rfl
      dsimp only
      rw [hknown]
      cases v.asCtor F.known with
      | some kf => exact firEvalAlts_normalizeProgramContracts_of ρ J kf.1 alts d
      | none => rfl
  | .ret a => unfold Fir.eval; rfl
  | .tcall f as =>
    unfold Fir.eval
    cases Fir.evalArgs ρ as with
    | none => rfl
    | some vs => exact firEvalCall_normalizeProgramContracts_of F ih f vs
  | .trap => unfold Fir.eval; rfl
termination_by c.size + Fir.jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Fir.Code.size]; omega)
    | (simp only [Fir.Code.size, Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Fir.Code.size] at this ⊢; omega)

private theorem firEvalAlts_normalizeProgramContracts_of (ρ : Fir.Env) (J : List Fir.JEntry)
    (key : Key.CtorKey) (alts : List Fir.Alt) (d : Option Fir.Code) :
    Fir.evalAlts (normalizeProgramContracts F) k ρ J key alts d =
      Fir.evalAlts F k ρ J key alts d := by
  match alts, d with
  | [], some c =>
    unfold Fir.evalAlts
    exact firEval_normalizeProgramContracts_of ρ J c
  | [], none => unfold Fir.evalAlts; rfl
  | .mk key' body :: rest, d =>
    unfold Fir.evalAlts
    split
    · exact firEval_normalizeProgramContracts_of ρ J body
    · exact firEvalAlts_normalizeProgramContracts_of ρ J key rest d
termination_by Fir.Code.altsSize alts + Fir.Code.optSize d + Fir.jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Fir.Code.altsSize, Fir.Code.optSize]
  all_goals first
    | omega
    | (have := Fir.Code.size_pos body; omega)
end
end

theorem firEval_normalizeProgramContracts (F : Fir.Program) :
    ∀ k ρ J c, Fir.eval (normalizeProgramContracts F) k ρ J c = Fir.eval F k ρ J c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => intro ρ J c; exact firEval_normalizeProgramContracts_of F ih ρ J c

theorem firEvalCall_normalizeProgramContracts (F : Fir.Program) (k : Nat) (f : Fir.FunId)
    (vs : List Fir.Val) :
    Fir.evalCall (normalizeProgramContracts F) k f vs = Fir.evalCall F k f vs :=
  firEvalCall_normalizeProgramContracts_of F (fun j _ => firEval_normalizeProgramContracts F j) f vs

theorem firRun_normalizeProgramContracts (F : Fir.Program) (k : Nat) (f : Fir.FunId)
    (args : List Fir.Val) :
    Fir.run (normalizeProgramContracts F) k f args = Fir.run F k f args :=
  firEvalCall_normalizeProgramContracts F k f args

end IxCC.Own.Plain
