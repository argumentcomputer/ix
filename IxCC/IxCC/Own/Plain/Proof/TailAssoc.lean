import IxCC.Own.Plain.TailAssoc
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist
import IxCC.Fir.Proof.Mono
import IxCC.Fir.Proof.Lang
import IxCC.Sem.ValModel

/-! # Soundness of Certified Tail-Modulo-Associative Conversion (`IxCC.Own.Plain.Proof.TailAssoc`)

Proves semantic soundness of `IxCC.Own.Plain.TailAssoc.run`:
* Algebraic laws (`AssocOp.idNat_inDomain`, `apply_inDomain`, `apply_id_left`,
  `apply_id_right`, `apply_assoc`, `apply_comm`, `natAdd_overflow_monotone`);
* Metadata preservation (`run_size_le`, `run_exports`, `run_ctors`, `run_known`);
* Per-call accumulator identity (`tailAssoc_eval_eq`): for every validated
  `(orig, worker, op)` specification and accumulator `a` in `op`'s domain,
  `Fir.run (applySpec Q spec) (2 * k) worker (vs ++ [.lit (.nat a)])` evaluates
  to `op.apply a n` whenever `Fir.run Q k orig vs = .ok (.lit (.nat n))`;
* End-to-end behavioural refinement (`run_retained`, `run_refines`) and clocked
  simulation (`tailAssoc_sim`) with zero `sorry` and standard axioms only. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.TailAssoc

open IxCC.Fir
open IxCC.Sem (Result Sim Behaviour ClockMono Forall2 Lang)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt)
open IxCC.Own.Plain.CafHoist (freshBase maxArgVar maxArgsVar maxRhsVar maxCodeVar maxAltsVar maxOptVar)

/-! ## Basic `NatMap`, `List`, and `Nat` helpers -/

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (k : Nat) (x : α) :
    (m.insert k x).get? k = some x :=
  Src.NatMap.get?_insert_self m k x

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {k k' : Nat} {x : α}
    (h : k' ≠ k) : (m.insert k x).get? k' = m.get? k' :=
  Src.NatMap.get?_insert_ne m x h

private theorem foldl_max_ge : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl max acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge xs (max acc x))

private theorem foldl_max_mem : ∀ {xs : List Nat} {acc x : Nat},
    x ∈ xs → x ≤ xs.foldl max acc
  | [], _, _, h => nomatch h
  | y :: ys, acc, x, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge ys _)
    · exact foldl_max_mem (xs := ys) hm

private theorem foldl_max_params_mem : ∀ {ps : List (Var × Rep)} {acc x : Nat} {r : Rep},
    (x, r) ∈ ps → x ≤ ps.foldl (fun m (y, _) => max m y) acc
  | [], _, _, _, h => nomatch h
  | (y, ry) :: ys, acc, x, r, h => by
    have hge : ∀ (zs : List (Var × Rep)) (a : Nat), a ≤ zs.foldl (fun m (z, _) => max m z) a := by
      intro zs; induction zs with
      | nil => intro a; exact Nat.le_refl a
      | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    rcases List.mem_cons.mp h with heq | hm
    · cases heq; exact Nat.le_trans (Nat.le_max_right _ _) (hge ys _)
    · exact foldl_max_params_mem (ps := ys) hm

private theorem workerBase_gt_body (fd : Fun) : maxCodeVar fd.body < workerBase fd := by
  have h1 : maxCodeVar fd.body < freshBase fd := by unfold freshBase; dsimp only; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.le_max_right _ _)

private theorem workerBase_gt_param (fd : Fun) {p : Nat} {r : Rep} (hp : (p, r) ∈ fd.params) :
    p < workerBase fd := by
  have h1 : p < freshBase fd := by
    unfold freshBase; dsimp only
    have hm := foldl_max_params_mem (acc := 0) hp
    exact Nat.lt_of_le_of_lt (Nat.le_trans hm (Nat.le_max_left _ _))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
  exact Nat.lt_of_lt_of_le h1 (Nat.le_max_right _ _)

private theorem bindAll_preserve_ge {ρ : Env} {B : Nat} :
    ∀ {ps : List Nat} {vs : List Val},
      (∀ p ∈ ps, p < B) → ∀ x, B ≤ x → (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, hlt, x, hx => by
    have hp : p < B := hlt p (List.mem_cons_self ..)
    rw [bindAll, bindAll_preserve_ge (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) x hx,
      nm_get?_insert_ne (by omega)]

private theorem bindAll_preserve_not_mem {ρ : Env} {y : Nat} :
    ∀ {ps : List Nat} {vs : List Val},
      y ∉ ps → (bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, hnm => by
    simp only [bindAll]
    rw [bindAll_preserve_not_mem (fun hm => hnm (List.mem_cons_of_mem p hm)),
      nm_get?_insert_ne (fun heq => hnm (by subst heq; exact List.mem_cons_self ..))]

private theorem bindAll_append_one (ρ : Env) :
    ∀ (ps : List Var) (vs : List Val) (acc : Var) (va : Val),
      ps.length = vs.length →
      bindAll ρ (ps ++ [acc]) (vs ++ [va]) = (bindAll ρ ps vs).insert acc va
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | p :: ps, v :: vs, acc, va, h => by
    simp only [List.cons_append, bindAll]
    exact bindAll_append_one (ρ.insert p v) ps vs acc va (by simp at h; omega)

private theorem contains_true_iff_mem :
    ∀ {xs : List Nat} {x : Nat}, xs.contains x = true ↔ x ∈ xs
  | [], _ => by simp
  | y :: ys, x => by
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (contains_true_iff_mem.mp h')),
           fun h => h.elim Or.inl (fun h' => Or.inr (contains_true_iff_mem.mpr h'))⟩

private theorem contains_false_iff_not_mem {xs : List Nat} {x : Nat} :
    xs.contains x = false ↔ x ∉ xs := by
  constructor
  · intro hf hm; have := contains_true_iff_mem.mpr hm; rw [hf] at this; cases this
  · intro hnm; cases hc : xs.contains x with
    | false => rfl
    | true => exact absurd (contains_true_iff_mem.mp hc) hnm

private theorem contains_false_not_mem {xs : List Nat} {x : Nat} (h : xs.contains x = false) :
    x ∉ xs :=
  contains_false_iff_not_mem.mp h

private theorem bindAll_get?_distinct :
    ∀ {ps : List Nat} {vs : List Val} {ρ : Env} {i p : Nat},
      allDistinct ps = true →
      vs.length = ps.length →
      ps[i]? = some p →
      (bindAll ρ ps vs).get? p = vs[i]?
  | [], _, _, _, _, _, _, hpi => by simp at hpi
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | q :: qs, v :: vs, ρ, i, p, hdist, hlen, hpi => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hpi
      subst hpi
      simp only [bindAll, List.getElem?_cons_zero]
      rw [bindAll_preserve_not_mem (contains_false_not_mem hdist.1), nm_get?_insert_self]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hpi ⊢
      exact bindAll_get?_distinct hdist.2 hlen hpi

private theorem evalArgs_map_var_bindAll :
    ∀ {ps : List (Var × Rep)} {vs : List Val} {ρ : Env},
      allDistinct (ps.map (·.1)) = true →
      vs.length = ps.length →
      evalArgs (bindAll ρ (ps.map (·.1)) vs) (ps.map fun (x, _) => .var x) = some vs := by
  intro ps vs ρ hdist hlen
  have hgo : ∀ (i : Nat), i ≤ ps.length →
      evalArgs (bindAll ρ (ps.map (·.1)) vs) ((ps.drop i).map fun (x, _) => .var x) =
        some (vs.drop i) := by
    intro i hi
    induction hrem : ps.length - i generalizing i with
    | zero =>
      have heq : ps.length ≤ i := by omega
      rw [List.drop_eq_nil_iff.mpr heq, List.drop_eq_nil_iff.mpr (by omega)]; rfl
    | succ n ih =>
      have hlt : i < ps.length := by omega
      have hltv : i < vs.length := by omega
      have hpi : ps[i]? = some ps[i] := List.getElem?_eq_getElem hlt
      have hvi : vs[i]? = some vs[i] := List.getElem?_eq_getElem hltv
      rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hltv, List.map_cons, evalArgs]
      have hget : (bindAll ρ (ps.map (·.1)) vs).get? (ps[i]).1 = some vs[i] := by
        have hmi : (ps.map (·.1))[i]? = some (ps[i]).1 := by simp [List.getElem?_map, hpi]
        rw [bindAll_get?_distinct hdist (by simp [hlen]) hmi, hvi]
      simp only [Arg.eval, hget]
      rw [ih (i + 1) (by omega) (by omega)]
  simpa using hgo 0 (Nat.zero_le _)

private theorem evalArgs_append {ρ : Env} {as bs : List Arg} {vs ws : List Val}
    (ha : evalArgs ρ as = some vs) (hb : evalArgs ρ bs = some ws) :
    evalArgs ρ (as ++ bs) = some (vs ++ ws) := by
  induction as generalizing vs with
  | nil => simp only [evalArgs, Option.some.injEq] at ha; subst ha; simpa using hb
  | cons a rest ih =>
    simp only [List.cons_append, evalArgs] at ha ⊢
    cases hae : a.eval ρ with
    | none => simp [hae] at ha
    | some v =>
      cases hre : evalArgs ρ rest with
      | none => simp [hae, hre] at ha
      | some vr =>
        simp only [hae, hre, Option.some.injEq] at ha; subst ha
        rw [ih hre]; rfl

private theorem evalArgs_append_some {ρ : Env} {as bs : List Arg} {us : List Val}
    (h : evalArgs ρ (as ++ bs) = some us) :
    ∃ vs ws, evalArgs ρ as = some vs ∧ evalArgs ρ bs = some ws ∧ us = vs ++ ws := by
  induction as generalizing us with
  | nil => exact ⟨[], us, rfl, h, rfl⟩
  | cons a rest ih =>
    simp only [List.cons_append, evalArgs] at h
    cases hae : a.eval ρ with
    | none => simp [hae] at h
    | some v =>
      cases hre : evalArgs ρ (rest ++ bs) with
      | none => simp [hae, hre] at h
      | some ur =>
        simp only [hae, hre, Option.some.injEq] at h; subst h
        obtain ⟨vs, ws, hvs, hws, rfl⟩ := ih hre
        exact ⟨v :: vs, ws, by simp [evalArgs, hae, hvs], hws, rfl⟩

private theorem evalArgs_length {ρ : Env} {as : List Arg} {vs : List Val}
    (h : evalArgs ρ as = some vs) : vs.length = as.length := by
  induction as generalizing vs with
  | nil => simp only [evalArgs, Option.some.injEq] at h; subst h; rfl
  | cons a rest ih =>
    simp only [evalArgs] at h
    cases hae : a.eval ρ with
    | none => simp [hae] at h
    | some v =>
      cases hre : evalArgs ρ rest with
      | none => simp [hae, hre] at h
      | some vr =>
        simp only [hae, hre, Option.some.injEq] at h; subst h
        simp [ih hre]

private theorem evalArg_insert_of_not_has {ρ : Env} {x : Var} {v : Val} {a : Arg}
    (h : argHas x a = false) : a.eval (ρ.insert x v) = a.eval ρ := by
  cases a with
  | var y =>
    simp only [argHas, beq_eq_false_iff_ne] at h
    exact nm_get?_insert_ne h
  | lit _ | erased => rfl

private theorem evalArgs_insert_of_not_has {ρ : Env} {x : Var} {v : Val} {as : List Arg}
    (h : argsHas x as = false) : evalArgs (ρ.insert x v) as = evalArgs ρ as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [argsHas, Bool.or_eq_false_iff] at h
    simp only [evalArgs, evalArg_insert_of_not_has h.1, ih h.2]

private theorem evalRhs_insert_of_not_has {P : Program} {ρ : Env} {x : Var} {v : Val} {r : Rhs}
    (h : rhsHas x r = false) : evalRhs P (ρ.insert x v) r = evalRhs P ρ r := by
  cases r with
  | arg a => simp only [evalRhs, evalArg_insert_of_not_has h]
  | ctor c as => simp only [evalRhs, evalArgs_insert_of_not_has h]
  | proj y c i =>
    simp only [rhsHas, beq_eq_false_iff_ne] at h
    simp only [evalRhs, nm_get?_insert_ne h]
  | prim p as => simp only [evalRhs, evalArgs_insert_of_not_has h]
  | call _ _ => rfl

private theorem lookupJ_mem {j : JoinId} {J : List JEntry} {e : JEntry} {rest : List JEntry}
    (hl : lookupJ j J = some (e, rest)) :
    e ∈ J ∧ ∀ e' ∈ rest, e' ∈ J := by
  induction J with
  | nil => simp [lookupJ] at hl
  | cons e0 J0 ih =>
    simp only [lookupJ] at hl
    split at hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨List.mem_cons_self .., fun _ h => List.mem_cons_of_mem _ h⟩
    · obtain ⟨h1, h2⟩ := ih hl
      exact ⟨List.mem_cons_of_mem _ h1, fun _ h => List.mem_cons_of_mem _ (h2 _ h)⟩

private theorem forall2_lookupJ {R : JEntry → JEntry → Prop}
    (hid : ∀ e₁ e₂, R e₁ e₂ → e₂.id = e₁.id) :
    ∀ {J₁ J₂ : List JEntry} {j : JoinId},
      Forall2 R J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        R e₁ e₂ ∧ Forall2 R r₁ r₂
  | [], [], _, .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, j, .cons hR hRest => by
    have heq := hid e₁ e₂ hR
    by_cases hj : e₁.id = j
    · exact .inr ⟨e₁, J₁, e₂, J₂, by simp [lookupJ, hj], by simp [lookupJ, heq, hj], hR, hRest⟩
    · have hj2 : e₂.id ≠ j := by rw [heq]; exact hj
      rcases forall2_lookupJ hid (j := j) hRest with ⟨h1, h2⟩ | ⟨a1, b1, a2, b2, h1, h2, hRa, hRb⟩
      · exact .inl ⟨by simp [lookupJ, hj, h1], by simp [lookupJ, hj2, h2]⟩
      · exact .inr ⟨a1, b1, a2, b2, by simp [lookupJ, hj, h1], by simp [lookupJ, hj2, h2], hRa, hRb⟩

/-! ## Metadata preservation -/

theorem applySpec_size (Q : Program) (spec : Spec) :
    Q.size ≤ (applySpec Q spec).size := by
  unfold applySpec
  cases Q.fun? spec.orig <;> simp

theorem applySpec_exports (Q : Program) (spec : Spec) :
    (applySpec Q spec).exports = Q.exports := by
  unfold applySpec; cases Q.fun? spec.orig <;> rfl

theorem applySpec_ctors (Q : Program) (spec : Spec) :
    (applySpec Q spec).ctors = Q.ctors := by
  unfold applySpec; cases Q.fun? spec.orig <;> rfl

theorem applySpec_known (Q : Program) (spec : Spec) :
    (applySpec Q spec).known = Q.known := by
  unfold applySpec; cases Q.fun? spec.orig <;> rfl

theorem stepOne_size_le (Q : Program) (f : FunId) : Q.size ≤ (stepOne Q f).size := by
  unfold stepOne
  cases findSpec Q f with
  | none => exact Nat.le_refl _
  | some spec =>
    dsimp only; split
    · exact applySpec_size Q spec
    · exact Nat.le_refl _

theorem stepOne_exports (Q : Program) (f : FunId) : (stepOne Q f).exports = Q.exports := by
  unfold stepOne
  cases findSpec Q f with
  | none => rfl
  | some spec =>
    dsimp only; split
    · exact applySpec_exports Q spec
    · rfl

theorem stepOne_ctors (Q : Program) (f : FunId) : (stepOne Q f).ctors = Q.ctors := by
  unfold stepOne
  cases findSpec Q f with
  | none => rfl
  | some spec =>
    dsimp only; split
    · exact applySpec_ctors Q spec
    · rfl

theorem stepOne_known (Q : Program) (f : FunId) : (stepOne Q f).known = Q.known := by
  unfold stepOne
  cases findSpec Q f with
  | none => rfl
  | some spec =>
    dsimp only; split
    · exact applySpec_known Q spec
    · rfl

private theorem foldl_stepOne_size_le (fs : List FunId) :
    ∀ Q : Program, Q.size ≤ (fs.foldl stepOne Q).size := by
  induction fs with
  | nil => intro Q; exact Nat.le_refl _
  | cons f rest ih => intro Q; exact Nat.le_trans (stepOne_size_le Q f) (ih (stepOne Q f))

private theorem foldl_stepOne_exports (fs : List FunId) :
    ∀ Q : Program, (fs.foldl stepOne Q).exports = Q.exports := by
  induction fs with
  | nil => intro Q; rfl
  | cons f rest ih => intro Q; rw [List.foldl_cons, ih, stepOne_exports]

private theorem foldl_stepOne_ctors (fs : List FunId) :
    ∀ Q : Program, (fs.foldl stepOne Q).ctors = Q.ctors := by
  induction fs with
  | nil => intro Q; rfl
  | cons f rest ih => intro Q; rw [List.foldl_cons, ih, stepOne_ctors]

private theorem foldl_stepOne_known (fs : List FunId) :
    ∀ Q : Program, (fs.foldl stepOne Q).known = Q.known := by
  induction fs with
  | nil => intro Q; rfl
  | cons f rest ih => intro Q; rw [List.foldl_cons, ih, stepOne_known]

theorem run_size_le (P : Program) : P.size ≤ (run P).size :=
  foldl_stepOne_size_le (List.range P.size) P

theorem run_exports (P : Program) : (run P).exports = P.exports :=
  foldl_stepOne_exports (List.range P.size) P

theorem run_ctors (P : Program) : (run P).ctors = P.ctors :=
  foldl_stepOne_ctors (List.range P.size) P

theorem run_known (P : Program) : (run P).known = P.known :=
  foldl_stepOne_known (List.range P.size) P

private theorem applySpec_fun?_orig {Q : Program} {spec : Spec} {fd : Fun}
    (hok : specOk Q spec = true) (hfd : Q.fun? spec.orig = some fd) :
    (applySpec Q spec).fun? spec.orig = some (makeWrapper spec fd) := by
  have hne : spec.orig ≠ spec.worker := by
    unfold specOk at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    have hlt : spec.orig < Q.size := hok.1.1.1.1
    have hwk : spec.worker = Q.size := hok.1.1.1.2
    exact Nat.ne_of_lt (hwk ▸ hlt)
  unfold applySpec Program.fun?
  rw [show Q.funs.get? spec.orig = some fd from hfd]
  exact (nm_get?_insert_ne hne).trans (nm_get?_insert_self _ _ _)

private theorem applySpec_fun?_worker {Q : Program} {spec : Spec} {fd : Fun}
    (hfd : Q.fun? spec.orig = some fd) :
    (applySpec Q spec).fun? spec.worker = some (makeWorker spec fd) := by
  unfold applySpec Program.fun?
  rw [show Q.funs.get? spec.orig = some fd from hfd]
  exact nm_get?_insert_self _ _ _

private theorem applySpec_fun?_other {Q : Program} {spec : Spec} {g : FunId}
    (h1 : g ≠ spec.orig) (h2 : g ≠ spec.worker) :
    (applySpec Q spec).fun? g = Q.fun? g := by
  unfold applySpec Program.fun?
  cases Q.funs.get? spec.orig with
  | none => rfl
  | some fd => rw [nm_get?_insert_ne h2, nm_get?_insert_ne h1]

private theorem applySpec_evalRhs {Q : Program} {spec : Spec} {ρ : Env} {r : Rhs} :
    evalRhs (applySpec Q spec) ρ r = evalRhs Q ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj x c i => simp only [evalRhs, applySpec_known]
  | prim p as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => rfl
    | some vs =>
      simp only [primResult, boolVal, Program.ctorInfo?, applySpec_ctors, applySpec_known]

/-! ## Algebraic properties of `AssocOp` and `primResult` -/

theorem AssocOp.inDomainB_iff (op : AssocOp) (n : Nat) :
    op.inDomainB n = true ↔ op.inDomain n := by
  cases op <;> simp [AssocOp.inDomainB, AssocOp.inDomain]

theorem AssocOp.idNat_inDomain (op : AssocOp) : op.inDomain op.idNat := by
  cases op with
  | natAdd => trivial
  | wordAdd w | wordXor w | wordOr w => exact w.size_pos
  | wordMul w =>
    simp only [AssocOp.inDomain, AssocOp.idNat, Src.Width.size]
    cases w <;> simp [Src.Width.bits]
  | wordAnd w => have := w.size_pos; simp [AssocOp.inDomain, AssocOp.idNat]; omega

theorem AssocOp.apply_inDomain {op : AssocOp} {a b : Nat}
    (ha : op.inDomain a) (hb : op.inDomain b) : op.inDomain (op.apply a b) := by
  cases op with
  | natAdd => trivial
  | wordAdd w => exact Nat.mod_lt _ w.size_pos
  | wordMul w => exact Nat.mod_lt _ w.size_pos
  | wordXor w => exact Nat.xor_lt_two_pow ha hb
  | wordOr w => exact Nat.or_lt_two_pow ha hb
  | wordAnd w => exact Nat.and_lt_two_pow a hb

theorem AssocOp.apply_id_left {op : AssocOp} {b : Nat} (hb : op.inDomain b) :
    op.apply op.idNat b = b := by
  cases op with
  | natAdd => exact Nat.zero_add b
  | wordAdd w =>
    simp only [AssocOp.apply, AssocOp.idNat, Nat.zero_add]
    exact Nat.mod_eq_of_lt hb
  | wordMul w =>
    simp only [AssocOp.apply, AssocOp.idNat, Nat.one_mul]
    exact Nat.mod_eq_of_lt hb
  | wordXor w => exact Nat.zero_xor b
  | wordOr w => exact Nat.zero_or b
  | wordAnd w =>
    simp only [AssocOp.apply, AssocOp.idNat, AssocOp.inDomain, Src.Width.size] at hb ⊢
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]

theorem AssocOp.apply_comm (op : AssocOp) (a b : Nat) : op.apply a b = op.apply b a := by
  cases op with
  | natAdd => exact Nat.add_comm a b
  | wordAdd w => simp [AssocOp.apply, Nat.add_comm]
  | wordMul w => simp [AssocOp.apply, Nat.mul_comm]
  | wordXor w => exact Nat.xor_comm a b
  | wordOr w => exact Nat.or_comm a b
  | wordAnd w => exact Nat.and_comm a b

theorem AssocOp.apply_id_right {op : AssocOp} {a : Nat} (ha : op.inDomain a) :
    op.apply a op.idNat = a := by
  rw [op.apply_comm, op.apply_id_left ha]

theorem AssocOp.apply_assoc {op : AssocOp} {a b c : Nat} :
    op.apply (op.apply a b) c = op.apply a (op.apply b c) := by
  cases op with
  | natAdd => exact Nat.add_assoc a b c
  | wordAdd w =>
    simp only [AssocOp.apply]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  | wordMul w =>
    simp only [AssocOp.apply]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  | wordXor w => exact Nat.xor_assoc a b c
  | wordOr w => exact Nat.or_assoc a b c
  | wordAnd w => exact Nat.and_assoc a b c

/-- Monotonicity of `Nat.add` with respect to any upper bound `B` (e.g. `2^63`):
re-associating `a + (b + c)` to `(a + b) + c` never introduces an intermediate
overflow when the overall sum fits below `B`. -/
theorem natAdd_overflow_monotone {a b c B : Nat} (h : a + (b + c) < B) :
    a + b < B ∧ (a + b) + c < B := by
  omega

/-- Exact characterization of `Fir.primResult` on `op.toPrim`. -/
theorem primResult_assoc_ok {P : Program} {op : AssocOp} {v₁ v₂ v : Val} :
    primResult P op.toPrim [v₁, v₂] = .ok v ↔
      ∃ a b, v₁ = .lit (.nat a) ∧ v₂ = .lit (.nat b) ∧
        op.inDomain a ∧ op.inDomain b ∧ v = .lit (.nat (op.apply a b)) := by
  have hnotArr : op.toPrim.isArr = false := by cases op <;> rfl
  constructor
  · intro h
    unfold primResult at h
    cases hn : natArgs [v₁, v₂] with
    | none => rw [hn, arrResult_of_not_arr hnotArr] at h; cases h
    | some ns =>
      rw [hn] at h
      cases v₁ with
      | lit l₁ =>
        cases l₁ with
        | nat a =>
          cases v₂ with
          | lit l₂ =>
            cases l₂ with
            | nat b =>
              simp only [natArgs, Option.map_some, Option.some.injEq] at hn
              subst hn
              cases op with
              | natAdd =>
                simp only [AssocOp.toPrim, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2,
                  Result.ok.injEq] at h
                exact ⟨a, b, rfl, rfl, trivial, trivial, h.symm⟩
              | wordAdd w | wordMul w | wordXor w | wordOr w | wordAnd w =>
                all_goals
                  simp only [AssocOp.toPrim, Lam.Prim.sem, Lam.wordSem, Src.WordOp.arity,
                    Src.WordOp.isDecision, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
                    ↓reduceIte] at h
                  by_cases hdom : a < w.size ∧ b < w.size
                  · simp only [hdom.1, hdom.2, decide_true, Bool.and_true, ↓reduceIte,
                      Src.WordOp.eval, Src.WordResult.val, Result.ok.injEq] at h
                    exact ⟨a, b, rfl, rfl, hdom.1, hdom.2, h.symm⟩
                  · have hf : (decide (a < w.size) && decide (b < w.size)) = false := by
                      by_cases h1 : a < w.size
                      · by_cases h2 : b < w.size
                        · exact absurd ⟨h1, h2⟩ hdom
                        · simp [h1, h2]
                      · simp [h1]
                    simp only [hf, Bool.false_eq_true, ↓reduceIte, arrResult] at h
                    cases h
            | str _ => simp [natArgs] at hn
          | ctor _ _ | erased => simp [natArgs] at hn
        | str _ => simp [natArgs] at hn
      | ctor _ _ | erased => simp [natArgs] at hn
  · rintro ⟨a, b, rfl, rfl, ha, hb, rfl⟩
    unfold primResult
    simp only [natArgs, Option.map_some]
    cases op with
    | natAdd => rfl
    | wordAdd w | wordMul w | wordXor w | wordOr w | wordAnd w =>
      all_goals
        simp only [AssocOp.toPrim, Lam.Prim.sem, Lam.wordSem, Src.WordOp.arity,
          Src.WordOp.isDecision, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, AssocOp.inDomain] at ha hb ⊢
        simp [ha, hb, Src.WordOp.eval, Src.WordResult.val, AssocOp.apply]

theorem primResult_assoc_apply {P : Program} {op : AssocOp} {a b : Nat}
    (ha : op.inDomain a) (hb : op.inDomain b) :
    primResult P op.toPrim [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (op.apply a b))) :=
  primResult_assoc_ok.mpr ⟨a, b, rfl, rfl, ha, hb, rfl⟩

private theorem wordSem_ne_bool (w : Src.Width) (wop : Src.WordOp) (ns : List Nat) (b : Bool) :
    Lam.wordSem w wop ns ≠ some (.bool b) := by
  intro hs
  match ns with
  | [a] =>
    simp only [Lam.wordSem] at hs
    split at hs; · cases hs
    split at hs <;> cases hs
  | [a, b'] =>
    simp only [Lam.wordSem] at hs
    split at hs; · cases hs
    split at hs <;> cases hs
  | [a, b', c] =>
    simp only [Lam.wordSem] at hs
    split at hs; · cases hs
    split at hs
    · cases h3 : wop.eval3 w a b' c <;> simp [h3] at hs
    · cases hs
  | [] | _ :: _ :: _ :: _ :: _ => simp [Lam.wordSem] at hs

private theorem wordOp_closed_eval_lt (w : Src.Width) (wop : Src.WordOp) (a b : Nat)
    (hwop : (match wop with
      | .add | .sub | .mul | .div | .mod | .land | .lor | .xor
      | .shiftLeft | .shiftRight | .complement | .neg | .ofNat => true
      | _ => false) = true)
    (ha : wop = .ofNat ∨ a < w.size) (hb : b < w.size) :
    (wop.eval w a b).val < w.size := by
  have hword : wop.eval w a b = .word w (wop.eval w a b).val := by
    cases wop <;> simp at hwop <;> rfl
  exact Src.WordOp.eval_word_lt w wop a b ha hb w (wop.eval w a b).val hword

private theorem wordSem_closed_lt (w : Src.Width) (wop : Src.WordOp) (ns : List Nat) (pr : Src.PrimResult)
    (hwop : (match wop with
      | .add | .sub | .mul | .div | .mod | .land | .lor | .xor
      | .shiftLeft | .shiftRight | .complement | .neg | .ofNat => true
      | _ => false) = true)
    (hs : Lam.wordSem w wop ns = some pr) :
    ∃ n, pr = .nat n ∧ n < w.size := by
  have harity : wop.arity ≠ 3 := by cases wop <;> simp at hwop <;> decide
  match ns with
  | [a] =>
    simp only [Lam.wordSem] at hs
    split at hs; · cases hs
    split at hs
    · rename_i _ hdom
      simp only [Option.some.injEq] at hs; subst hs
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdom
      exact ⟨_, rfl, wordOp_closed_eval_lt w wop a 0 hwop hdom w.size_pos⟩
    · cases hs
  | [a, b] =>
    simp only [Lam.wordSem] at hs
    split at hs; · cases hs
    split at hs
    · rename_i _ hdom
      simp only [Option.some.injEq] at hs; subst hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
      exact ⟨_, rfl, wordOp_closed_eval_lt w wop a b hwop (.inr hdom.1) hdom.2⟩
    · cases hs
  | [a, b, c] =>
    simp only [Lam.wordSem] at hs
    have hne3 : (wop.arity != 3) = true := by
      simp only [bne_iff_ne]; exact harity
    simp [hne3] at hs
  | [] | _ :: _ :: _ :: _ :: _ => simp [Lam.wordSem] at hs

theorem primReturnsInDomain_ok {P : Program} {op : AssocOp} {p : Lam.Prim}
    {vs : List Val} {v : Val}
    (hret : op.primReturnsInDomain p = true) (h : primResult P p vs = .ok v) :
    ∃ n, v = .lit (.nat n) ∧ op.inDomain n := by
  have hnotArr : p.isArr = false := by
    cases op <;> cases p <;> simp [AssocOp.primReturnsInDomain] at hret <;> rfl
  unfold primResult at h
  cases hn : natArgs vs with
  | none => rw [hn, arrResult_of_not_arr hnotArr] at h; cases h
  | some ns =>
    rw [hn] at h
    cases op with
    | natAdd =>
      cases p with
      | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
      | natLand | natLor | natXor | natShl | natShr =>
        all_goals
          cases ns with
          | nil => simp only [Lam.Prim.sem, arrResult_of_not_arr hnotArr] at h; cases h
          | cons a rest =>
            cases rest with
            | nil => simp only [Lam.Prim.sem, arrResult_of_not_arr hnotArr] at h; cases h
            | cons b rest2 =>
              cases rest2 with
              | nil =>
                simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Result.ok.injEq] at h
                exact ⟨_, h.symm, trivial⟩
              | cons _ _ => simp only [Lam.Prim.sem, arrResult_of_not_arr hnotArr] at h; cases h
      | natPred =>
        cases ns with
        | nil => simp only [Lam.Prim.sem, arrResult_of_not_arr hnotArr] at h; cases h
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [Lam.Prim.sem, Src.PrimOp.eval2, Result.ok.injEq] at h
            exact ⟨_, h.symm, trivial⟩
          | cons _ _ => simp only [Lam.Prim.sem, arrResult_of_not_arr hnotArr] at h; cases h
      | word w wop =>
        cases hs : Lam.wordSem w wop ns with
        | none => simp only [Lam.Prim.sem, hs, arrResult_of_not_arr hnotArr] at h; cases h
        | some pr =>
          cases pr with
          | nat n =>
            simp only [Lam.Prim.sem, hs, Result.ok.injEq] at h
            exact ⟨n, h.symm, trivial⟩
          | bool b => exact absurd hs (wordSem_ne_bool w wop ns b)
      | natBeq | natBle | natBlt | arr _ => simp [AssocOp.primReturnsInDomain] at hret
    | wordAdd w | wordMul w | wordXor w | wordOr w | wordAnd w =>
      all_goals
        cases p with
        | word w' wop =>
          simp only [AssocOp.primReturnsInDomain, Bool.and_eq_true, beq_iff_eq] at hret
          obtain ⟨hw, hwop⟩ := hret
          subst w'
          simp only [Lam.Prim.sem] at h
          cases hs : Lam.wordSem w wop ns with
          | none => rw [hs, arrResult_of_not_arr hnotArr] at h; cases h
          | some pr =>
            obtain ⟨n, rfl, hlt⟩ := wordSem_closed_lt w wop ns pr hwop hs
            simp only [hs, Result.ok.injEq] at h
            exact ⟨n, h.symm, hlt⟩
        | _ => simp [AssocOp.primReturnsInDomain] at hret

private theorem rhsPureNoTrap_evalRhs {P : Program} {ρ : Env} {r : Rhs}
    (hp : rhsPureNoTrap r = true) :
    evalRhs P ρ r = .stuck ∨ ∃ v, evalRhs P ρ r = .ok v := by
  cases r with
  | arg a =>
    simp only [evalRhs]; cases a.eval ρ
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  | ctor c as =>
    simp only [evalRhs]; cases evalArgs ρ as with
    | none => exact .inl rfl
    | some vs => by_cases h : vs.length = c.arity <;> simp [h]
  | proj x c i =>
    simp only [evalRhs]
    cases hg : ρ.get? x with
    | none => exact .inl rfl
    | some v =>
      dsimp only
      cases hc : v.asCtor P.known with
      | none => exact .inl rfl
      | some p =>
        dsimp only
        by_cases h : p.1 = c
        · simp only [h, ↓reduceIte]; cases p.2[i]?
          · exact .inl rfl
          · exact .inr ⟨_, rfl⟩
        · simp [h]
  | prim p as =>
    simp only [rhsPureNoTrap, Bool.not_eq_true'] at hp
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => exact .inl rfl
    | some vs =>
      dsimp only
      simp only [primResult]
      cases natArgs vs with
      | none => exact .inl (arrResult_of_not_arr hp vs)
      | some ns =>
        dsimp only
        cases p.sem ns with
        | none => exact .inl (arrResult_of_not_arr hp vs)
        | some pr =>
          cases pr with
          | nat n => exact .inr ⟨_, rfl⟩
          | bool b =>
            dsimp only
            cases boolVal P b
            · exact .inl rfl
            · exact .inr ⟨_, rfl⟩
  | call _ _ => cases hp

/-! ## `foldApply` and `extractSingleVar` algebraic lemmas -/

private def foldApply (op : AssocOp) (init : Nat) (ns : List Nat) : Nat :=
  ns.foldl op.apply init

private theorem foldApply_inDomain {op : AssocOp} {init : Nat} {ns : List Nat}
    (hi : op.inDomain init) (hns : ∀ n ∈ ns, op.inDomain n) :
    op.inDomain (foldApply op init ns) := by
  induction ns generalizing init with
  | nil => exact hi
  | cons n rest ih =>
    exact ih (op.apply_inDomain hi (hns n (List.mem_cons_self ..)))
      (fun m hm => hns m (List.mem_cons_of_mem _ hm))

private theorem foldApply_assoc (op : AssocOp) (a b : Nat) (ns : List Nat) :
    op.apply a (foldApply op b ns) = foldApply op (op.apply a b) ns := by
  induction ns generalizing b with
  | nil => rfl
  | cons n rest ih =>
    simp only [foldApply, List.foldl_cons] at ih ⊢
    rw [ih, op.apply_assoc]

private theorem foldApply_append (op : AssocOp) (a : Nat) (xs ys : List Nat) :
    foldApply op a (xs ++ ys) = foldApply op (foldApply op a xs) ys :=
  List.foldl_append

private theorem foldApply_extract (op : AssocOp) (a n1 n2 : Nat) (xs ys : List Nat) :
    op.apply a (foldApply op n2 (xs ++ n1 :: ys)) =
      op.apply (op.apply (foldApply op a (xs ++ ys)) n1) n2 := by
  rw [foldApply_assoc, foldApply_append, foldApply_append]
  simp only [foldApply, List.foldl_cons]
  have h1 : foldApply op (op.apply a n2) xs = op.apply (foldApply op a xs) n2 := by
    rw [op.apply_comm a n2, ← foldApply_assoc, op.apply_comm]
  change List.foldl op.apply (op.apply (foldApply op (op.apply a n2) xs) n1) ys =
    op.apply (op.apply (List.foldl op.apply (foldApply op a xs) ys) n1) n2
  rw [h1]
  have h2 : op.apply (op.apply (foldApply op a xs) n2) n1 =
      op.apply (op.apply n1 n2) (foldApply op a xs) := by
    rw [op.apply_assoc, op.apply_comm n2 n1, op.apply_comm]
  rw [h2]
  change foldApply op (op.apply (op.apply n1 n2) (foldApply op a xs)) ys = _
  rw [← foldApply_assoc, op.apply_comm (op.apply n1 n2), ← op.apply_assoc]
  rfl

private theorem extractSingleVar_spec {r : Var} {es rest : List Arg}
    (h : extractSingleVar r es = some rest) :
    ∃ xs ys, es = xs ++ .var r :: ys ∧ rest = xs ++ ys ∧ !argsHas r rest = true := by
  induction es generalizing rest with
  | nil => simp [extractSingleVar] at h
  | cons a tl ih =>
    simp only [extractSingleVar] at h
    split at h
    · next ha =>
      simp only [beq_iff_eq] at ha; subst ha
      split at h
      · next hnot =>
        simp only [Option.some.injEq] at h; subst h
        exact ⟨[], tl, rfl, rfl, by simpa using hnot⟩
      · cases h
    · split at h
      · cases h
      · next hnotA =>
        cases hrec : extractSingleVar r tl with
        | none => rw [hrec] at h; cases h
        | some rest' =>
          rw [hrec] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨xs, ys, htl, hrest', hnotR⟩ := ih hrec
          refine ⟨a :: xs, ys, by simp [htl], by simp [hrest'], ?_⟩
          simp only [argsHas, Bool.not_eq_true'] at hnotR ⊢
          simp [hnotA, hnotR]

/-! ## Environment agreement and `DomEnvOk` -/

private def EnvAgreesLt (B : Nat) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x, x < B → ρ₁.get? x = ρ₂.get? x

private theorem envAgreesLt_arg {B : Nat} {ρ₁ ρ₂ : Env} {a : Arg}
    (hag : EnvAgreesLt B ρ₁ ρ₂) (hm : maxArgVar a < B) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var x => exact hag x hm
  | lit _ | erased => rfl

private theorem envAgreesLt_args {B : Nat} {ρ₁ ρ₂ : Env} {as : List Arg}
    (hag : EnvAgreesLt B ρ₁ ρ₂) (hm : maxArgsVar as < B) :
    evalArgs ρ₁ as = evalArgs ρ₂ as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [maxArgsVar] at hm
    have h1 : maxArgVar a < B := by omega
    have h2 : maxArgsVar rest < B := by omega
    simp only [evalArgs, envAgreesLt_arg hag h1, ih h2]

private theorem envAgreesLt_rhs {P : Program} {B : Nat} {ρ₁ ρ₂ : Env} {r : Rhs}
    (hag : EnvAgreesLt B ρ₁ ρ₂) (hm : maxRhsVar r < B) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, envAgreesLt_arg hag hm]
  | ctor c as => simp only [evalRhs, envAgreesLt_args hag hm]
  | proj x c i => simp only [evalRhs, hag x hm]
  | prim p as => simp only [evalRhs, envAgreesLt_args hag hm]
  | call _ _ => rfl

private theorem envAgreesLt_insert {B : Nat} {ρ₁ ρ₂ : Env} {x : Var} {v : Val}
    (hag : EnvAgreesLt B ρ₁ ρ₂) :
    EnvAgreesLt B (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro y hy
  by_cases hxy : y = x
  · subst hxy; simp [nm_get?_insert_self]
  · rw [nm_get?_insert_ne hxy, nm_get?_insert_ne hxy, hag y hy]

private theorem envAgreesLt_insert_ge {B : Nat} {ρ₁ ρ₂ : Env} {x : Var} {v : Val}
    (hag : EnvAgreesLt B ρ₁ ρ₂) (hx : B ≤ x) :
    EnvAgreesLt B ρ₁ (ρ₂.insert x v) := by
  intro y hy
  rw [nm_get?_insert_ne (by omega)]
  exact hag y hy

private theorem envAgreesLt_bindAll {B : Nat} {ρ₁ ρ₂ : Env} {ps : List Var} {vs : List Val}
    (hag : EnvAgreesLt B ρ₁ ρ₂) :
    EnvAgreesLt B (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs) := by
  induction ps generalizing vs ρ₁ ρ₂ with
  | nil => cases vs <;> exact hag
  | cons p ps ih =>
    cases vs with
    | nil => exact hag
    | cons v vs => exact ih (envAgreesLt_insert hag)

/-- Strong domain-environment invariant: every variable in `domVars` is bound in `ρ`
to a `.lit (.nat n)` satisfying `op.inDomain n`. -/
private def DomEnvOk (op : AssocOp) (domVars : List Var) (ρ : Env) : Prop :=
  ∀ x ∈ domVars, ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ op.inDomain n

private theorem domEnvOk_nil (op : AssocOp) (ρ : Env) : DomEnvOk op [] ρ := by
  intro _ h; cases h

private theorem domEnvOk_removeVar {op : AssocOp} {domVars : List Var} {ρ : Env} {x : Var} {v : Val}
    (hd : DomEnvOk op domVars ρ) :
    DomEnvOk op (removeVar x domVars) (ρ.insert x v) := by
  intro y hy
  simp only [removeVar, List.mem_filter, bne_iff_ne] at hy
  obtain ⟨n, hget, hdom⟩ := hd y hy.1
  exact ⟨n, by rw [nm_get?_insert_ne hy.2, hget], hdom⟩

private theorem domEnvOk_removeVars {op : AssocOp} {domVars ps : List Var} {ρ : Env} {vs : List Val}
    (hd : DomEnvOk op domVars ρ) :
    DomEnvOk op (removeVars ps domVars) (bindAll ρ ps vs) := by
  intro y hy
  simp only [removeVars, List.mem_filter, Bool.not_eq_true',
    contains_false_iff_not_mem] at hy
  obtain ⟨n, hget, hdom⟩ := hd y hy.1
  exact ⟨n, by rw [bindAll_preserve_not_mem hy.2, hget], hdom⟩

private theorem argInDomain_eval_exists {op : AssocOp} {domVars : List Var} {ρ : Env} {a : Arg}
    (hd : DomEnvOk op domVars ρ) (ha : op.argInDomain domVars a = true) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ op.inDomain n := by
  cases a with
  | lit l =>
    cases l with
    | nat n => exact ⟨n, rfl, (op.inDomainB_iff n).mp ha⟩
    | str _ => simp [AssocOp.argInDomain] at ha
  | var x =>
    simp only [AssocOp.argInDomain, contains_true_iff_mem] at ha
    exact hd x ha
  | erased => simp [AssocOp.argInDomain] at ha

private theorem argsInDomain_eval_exists {op : AssocOp} {domVars : List Var} {ρ : Env} {as : List Arg}
    (hd : DomEnvOk op domVars ρ) (ha : as.all (op.argInDomain domVars) = true) :
    ∃ ns : List Nat, evalArgs ρ as = some (ns.map fun n => Val.lit (.nat n)) ∧ ∀ n ∈ ns, op.inDomain n := by
  induction as with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨n, hna, hdn⟩ := argInDomain_eval_exists hd ha.1
    obtain ⟨ns, hns, hdns⟩ := ih ha.2
    refine ⟨n :: ns, by simp [evalArgs, hna, hns], ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hdn
    · exact hdns m hm'

private theorem nextDomVars_evalRhs {P : Program} {f : FunId} {op : AssocOp}
    {domVars : List Var} {ρ : Env} {x : Var} {r : Rhs} {v : Val}
    (hd : DomEnvOk op domVars ρ) (hnc : ∀ g as, r ≠ .call g as)
    (he : evalRhs P ρ r = .ok v) :
    DomEnvOk op (nextDomVars f op domVars x r) (ρ.insert x v) := by
  cases r with
  | call g as => exact absurd rfl (hnc g as)
  | ctor _ _ | proj _ _ _ =>
    simpa [nextDomVars] using domEnvOk_removeVar (v := v) hd
  | arg a =>
    simp only [nextDomVars]
    split
    · next ha =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · obtain ⟨n, hae, hdom⟩ := argInDomain_eval_exists hd ha
        simp only [evalRhs, hae, Result.ofOption, Result.ok.injEq] at he
        subst he
        exact ⟨n, nm_get?_insert_self _ _ _, hdom⟩
      · exact domEnvOk_removeVar hd y hm
    · exact domEnvOk_removeVar hd
  | prim p as =>
    simp only [nextDomVars]
    split
    · next hp =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · simp only [evalRhs] at he
        cases hae : evalArgs ρ as with
        | none => rw [hae] at he; cases he
        | some vs =>
          rw [hae] at he
          obtain ⟨n, rfl, hdom⟩ := primReturnsInDomain_ok hp he
          exact ⟨n, nm_get?_insert_self _ _ _, hdom⟩
      · exact domEnvOk_removeVar hd y hm
    · exact domEnvOk_removeVar hd

private theorem nextDomVars_call_ok {f g : FunId} {op : AssocOp}
    {domVars : List Var} {ρ : Env} {x : Var} {as : List Arg} {v : Val}
    (hd : DomEnvOk op domVars ρ)
    (hf : g = f → ∃ n, v = .lit (.nat n) ∧ op.inDomain n) :
    DomEnvOk op (nextDomVars f op domVars x (.call g as)) (ρ.insert x v) := by
  simp only [nextDomVars]
  split
  · next hgf =>
    have heq : g = f := beq_iff_eq.mp hgf
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · obtain ⟨n, rfl, hdom⟩ := hf heq
      exact ⟨n, nm_get?_insert_self _ _ _, hdom⟩
    · exact domEnvOk_removeVar hd y hm
  · exact domEnvOk_removeVar hd

/-! ## Domain return invariant (`checkReturnsInDomain_ok`) -/

private theorem checkReturnsInDomain_ind (P : Program) (f : FunId) (fd : Fun) (op : AssocOp)
    (hfd : P.fun? f = some fd)
    (hchk : checkReturnsInDomain f fd.params.length op [] fd.body = true) :
    ∀ (k : Nat),
      (∀ vs v, evalCall P k f vs = .ok v → ∃ n, v = .lit (.nat n) ∧ op.inDomain n) ∧
      (∀ domVars ρ J c v,
        checkReturnsInDomain f fd.params.length op domVars c = true →
        DomEnvOk op domVars ρ →
        (∀ e ∈ J, ∃ dv, checkReturnsInDomain f fd.params.length op (removeVars e.params dv) e.body = true ∧
          DomEnvOk op dv e.env) →
        eval P k ρ J c = .ok v →
        ∃ n, v = .lit (.nat n) ∧ op.inDomain n) := by
  have hStep : ∀ (k : Nat)
      (hCall : ∀ vs v, evalCall P k f vs = .ok v → ∃ n, v = .lit (.nat n) ∧ op.inDomain n)
      (hSmall : ∀ k' < k, ∀ domVars ρ J c v,
        checkReturnsInDomain f fd.params.length op domVars c = true →
        DomEnvOk op domVars ρ →
        (∀ e ∈ J, ∃ dv, checkReturnsInDomain f fd.params.length op (removeVars e.params dv) e.body = true ∧
          DomEnvOk op dv e.env) →
        eval P k' ρ J c = .ok v →
        ∃ n, v = .lit (.nat n) ∧ op.inDomain n)
      (m : Nat) (c : Code) (domVars : List Var) (ρ : Env) (J : List JEntry) (v : Val),
      c.size + jweight J ≤ m →
      checkReturnsInDomain f fd.params.length op domVars c = true →
      DomEnvOk op domVars ρ →
      (∀ e ∈ J, ∃ dv, checkReturnsInDomain f fd.params.length op (removeVars e.params dv) e.body = true ∧
        DomEnvOk op dv e.env) →
      eval P k ρ J c = .ok v →
      ∃ n, v = .lit (.nat n) ∧ op.inDomain n := by
    intro k hCall hSmall m
    induction m with
    | zero => intro c _ _ _ _ hm; have := Code.size_pos c; omega
    | succ m ih =>
      intro c domVars ρ J v hm hc hdom hJ hev
      cases c with
      | bind x r k' =>
        cases r with
        | call g as =>
          simp only [eval] at hev
          cases hae : evalArgs ρ as with
          | none => simp [hae] at hev
          | some vs =>
            simp only [hae] at hev
            cases hce : evalCall P k g vs with
            | ok vr =>
              simp only [hce] at hev
              have hdom' := nextDomVars_call_ok (f := f) (g := g) (x := x) (as := as) hdom
                (fun hgf => hCall vs vr (hgf ▸ hce))
              exact ih k' _ (ρ.insert x vr) J v (by simp [Code.size] at hm; omega) hc hdom' hJ hev
            | timeout | resource _ | trap | stuck => simp [hce] at hev
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          all_goals
            simp only [eval] at hev
            cases hre : evalRhs P ρ _ with
            | ok vr =>
              rw [hre] at hev; dsimp only at hev
              have hdom' := nextDomVars_evalRhs (f := f) (x := x) hdom (fun _ _ h => by cases h) hre
              exact ih k' _ (ρ.insert x vr) J v (by simp [Code.size] at hm; omega) hc hdom' hJ hev
            | timeout | resource _ | trap | stuck => rw [hre] at hev; cases hev
      | jp j ps rec b k' =>
        simp only [checkReturnsInDomain, Bool.and_eq_true] at hc
        simp only [eval] at hev
        have hJ' : ∀ e ∈ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J),
            ∃ dv, checkReturnsInDomain f fd.params.length op (removeVars e.params dv) e.body = true ∧
              DomEnvOk op dv e.env := by
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ⟨domVars, hc.1, hdom⟩
          · exact hJ e hmem
        exact ih k' domVars ρ _ v (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
          hc.2 hdom hJ' hev
      | jmp j as =>
        simp only [eval] at hev
        cases hl : lookupJ j J with
        | none => rw [hl] at hev; cases hev
        | some pair =>
          rw [hl] at hev
          obtain ⟨e, rest⟩ := pair
          cases hae : evalArgs ρ as with
          | none => rw [hae] at hev; cases hev
          | some vs =>
            rw [hae] at hev; dsimp only at hev
            split at hev
            · obtain ⟨heMem, hrestMem⟩ := lookupJ_mem hl
              obtain ⟨dv, hdvC, hdvE⟩ := hJ e heMem
              have hdomB : DomEnvOk op (removeVars e.params dv) (bindAll e.env e.params vs) :=
                domEnvOk_removeVars hdvE
              have hJafter : ∀ e' ∈ e.after rest,
                  ∃ dv', checkReturnsInDomain f fd.params.length op (removeVars e'.params dv') e'.body = true ∧
                    DomEnvOk op dv' e'.env := by
                intro e' he'
                unfold JEntry.after at he'
                split at he'
                · rcases List.mem_cons.mp he' with rfl | hm'
                  · exact ⟨dv, hdvC, hdvE⟩
                  · exact hJ e' (hrestMem e' hm')
                · exact hJ e' (hrestMem e' he')
              cases hch : e.charged with
              | true =>
                simp only [hch, ↓reduceDIte] at hev
                cases k with
                | zero => cases hev
                | succ k0 => exact hSmall k0 (Nat.lt_succ_self _) _ _ _ _ v hdvC hdomB hJafter hev
              | false =>
                simp only [hch, Bool.false_eq_true, ↓reduceDIte] at hev
                have hw := lookupJ_weight j hl
                exact ih e.body _ _ (e.after rest) v
                  (by simp [Code.size, JEntry.weight, hch, JEntry.jweight_after] at hm hw ⊢; omega)
                  hdvC hdomB hJafter hev
            · cases hev
      | case x alts d =>
        simp only [checkReturnsInDomain, Bool.and_eq_true] at hc
        simp only [eval] at hev
        cases hx : ρ.get? x with
        | none => simp [hx] at hev
        | some vx =>
          simp only [hx] at hev
          cases hct : vx.asCtor P.known with
          | none => simp [hct] at hev
          | some kv =>
            obtain ⟨key, _⟩ := kv
            simp only [hct] at hev
            have hAlts : ∀ (as' : List Alt),
                Code.altsSize as' + Code.optSize d + jweight J ≤ m →
                checkReturnsInDomainAlts f fd.params.length op domVars as' = true →
                evalAlts P k ρ J key as' d = .ok v →
                ∃ n, v = .lit (.nat n) ∧ op.inDomain n := by
              intro as'; induction as' with
              | nil =>
                intro hsz _ hea
                cases d with
                | none => simp [evalAlts] at hea
                | some dc =>
                  simp only [evalAlts] at hea
                  exact ih dc domVars ρ J v (by simp [Code.optSize] at hsz; omega) hc.2 hdom hJ hea
              | cons alt rest ihA =>
                cases alt with
                | mk ak ab =>
                  intro hsz hca hea
                  simp only [checkReturnsInDomainAlts, Bool.and_eq_true] at hca
                  simp only [evalAlts] at hea
                  by_cases hkeq : ak = key
                  · simp only [hkeq, ↓reduceIte] at hea
                    exact ih ab domVars ρ J v (by simp [Code.altsSize] at hsz; omega) hca.1 hdom hJ hea
                  · simp only [hkeq, ↓reduceIte] at hea
                    exact ihA (by simp [Code.altsSize] at hsz; omega) hca.2 hea
            exact hAlts alts (by simp [Code.size] at hm; omega) hc.1 hev
      | ret a =>
        simp only [eval] at hev
        obtain ⟨n, hae, hdomN⟩ := argInDomain_eval_exists hdom hc
        rw [hae] at hev
        simp only [Result.ofOption, Result.ok.injEq] at hev
        exact ⟨n, hev.symm, hdomN⟩
      | tcall g as =>
        simp only [checkReturnsInDomain, Bool.and_eq_true, beq_iff_eq] at hc
        simp only [eval] at hev
        cases hae : evalArgs ρ as with
        | none => rw [hae] at hev; cases hev
        | some vs => rw [hae] at hev; exact hCall vs v (hc.1 ▸ hev)
      | trap => simp [eval] at hev
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    have hCall : ∀ vs v, evalCall P k f vs = .ok v → ∃ n, v = .lit (.nat n) ∧ op.inDomain n := by
      intro vs v hec
      simp only [evalCall, hfd] at hec
      split at hec
      · cases k with
        | zero => cases hec
        | succ k0 =>
          exact (ihK k0 (Nat.lt_succ_self _)).2 [] _ [] fd.body v hchk (domEnvOk_nil op _)
            (fun _ h => nomatch h) hec
      · cases hec
    exact ⟨hCall, fun domVars ρ J c v hc hd hJ hev =>
      hStep k hCall (fun k' hk => (ihK k' hk).2) (c.size + jweight J) c domVars ρ J v
        (Nat.le_refl _) hc hd hJ hev⟩

private theorem checkReturnsInDomain_ok {P : Program} {f : FunId} {fd : Fun} {op : AssocOp}
    (hfd : P.fun? f = some fd)
    (hchk : checkReturnsInDomain f fd.params.length op [] fd.body = true)
    {k : Nat} {vs : List Val} {v : Val} (hev : evalCall P k f vs = .ok v) :
    ∃ n, v = .lit (.nat n) ∧ op.inDomain n :=
  (checkReturnsInDomain_ind P f fd op hfd hchk k).1 vs v hev

/-! ## Structural decrease termination (`SafetyMode.decSafe`) -/

mutual
private def valDepth : Val → Nat
  | .lit (.nat n) => n
  | .lit (.str _) => 0
  | .ctor _ fs => 1 + valDepthList fs
  | .erased => 0

private def valDepthList : List Val → Nat
  | [] => 0
  | v :: vs => max (valDepth v) (valDepthList vs)
end

private theorem valDepth_mem_le : ∀ {fs : List Val} {u : Val}, u ∈ fs → valDepth u ≤ valDepthList fs
  | [], _, h => nomatch h
  | v :: vs, u, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (valDepth_mem_le hm) (Nat.le_max_right _ _)

private theorem proj_valDepth_lt {P : Program} {ρ : Env} {x : Var} {ck : Key.CtorKey} {i : Nat}
    {v u : Val} (hx : ρ.get? x = some v) (hp : evalRhs P ρ (.proj x ck i) = .ok u) :
    valDepth u < valDepth v := by
  simp only [evalRhs, hx] at hp
  cases v with
  | ctor c fs =>
    simp only [Val.asCtor] at hp
    split at hp
    · cases hfi : fs[i]? with
      | none => rw [hfi] at hp; cases hp
      | some w =>
        rw [hfi] at hp; simp only [Result.ofOption, Result.ok.injEq] at hp; subst hp
        have hle := valDepth_mem_le (List.mem_of_getElem? hfi)
        simp only [valDepth]; omega
    · cases hp
  | lit l =>
    cases l with
    | nat n =>
      cases n with
      | zero =>
        simp only [Val.asCtor] at hp
        cases hk : P.known.natZero with
        | none => rw [hk] at hp; cases hp
        | some k0 =>
          rw [hk] at hp; simp only [Option.map_some] at hp
          split at hp <;> simp [Result.ofOption] at hp
      | succ m =>
        simp only [Val.asCtor] at hp
        cases hk : P.known.natSucc with
        | none => rw [hk] at hp; cases hp
        | some k1 =>
          rw [hk] at hp; simp only [Option.map_some] at hp
          split at hp
          · cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Result.ofOption, Result.ok.injEq] at hp
              subst hp; simp only [valDepth]; omega
            | succ i' => simp [Result.ofOption] at hp
          · cases hp
    | str _ => simp [Val.asCtor] at hp
  | erased => simp [Val.asCtor] at hp

private def DecEnvOk (d : Nat) (eqVars subVars : List Var) (ρ : Env) : Prop :=
  (∀ x ∈ eqVars, ∀ v, ρ.get? x = some v → valDepth v ≤ d) ∧
  (∀ x ∈ subVars, ∀ v, ρ.get? x = some v → valDepth v < d)

private theorem decEnvOk_removeVar {d : Nat} {eqVars subVars : List Var} {ρ : Env}
    {x : Var} {v : Val} (hd : DecEnvOk d eqVars subVars ρ) :
    DecEnvOk d (removeVar x eqVars) (removeVar x subVars) (ρ.insert x v) := by
  constructor
  · intro y hy w hget
    simp only [removeVar, List.mem_filter, bne_iff_ne] at hy
    rw [nm_get?_insert_ne hy.2] at hget
    exact hd.1 y hy.1 w hget
  · intro y hy w hget
    simp only [removeVar, List.mem_filter, bne_iff_ne] at hy
    rw [nm_get?_insert_ne hy.2] at hget
    exact hd.2 y hy.1 w hget

private theorem decEnvOk_removeVars {d : Nat} {eqVars subVars ps : List Var} {ρ : Env} {vs : List Val}
    (hd : DecEnvOk d eqVars subVars ρ) :
    DecEnvOk d (removeVars ps eqVars) (removeVars ps subVars) (bindAll ρ ps vs) := by
  constructor
  · intro y hy w hget
    simp only [removeVars, List.mem_filter, Bool.not_eq_true',
      contains_false_iff_not_mem] at hy
    rw [bindAll_preserve_not_mem hy.2] at hget
    exact hd.1 y hy.1 w hget
  · intro y hy w hget
    simp only [removeVars, List.mem_filter, Bool.not_eq_true',
      contains_false_iff_not_mem] at hy
    rw [bindAll_preserve_not_mem hy.2] at hget
    exact hd.2 y hy.1 w hget

private theorem evalArgs_getElem? {ρ : Env} {as : List Arg} {vs : List Val} {i : Nat} {y : Var}
    (he : evalArgs ρ as = some vs) (hi : as[i]? = some (.var y)) :
    ∃ v, vs[i]? = some v ∧ ρ.get? y = some v := by
  induction as generalizing vs i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [evalArgs] at he
    cases hae : a.eval ρ with
    | none => simp [hae] at he
    | some v =>
      cases hre : evalArgs ρ rest with
      | none => simp [hae, hre] at he
      | some vr =>
        simp only [hae, hre, Option.some.injEq] at he; subst he
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ⟨v, rfl, hae⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact ih hre hi

private theorem decSafe_terminates (P : Program) (f : FunId) (fd : Fun) (decIdx : Nat) (p : Var)
    (hfd : P.fun? f = some fd)
    (hdist : allDistinct (fd.params.map (·.1)) = true)
    (hpi : fd.params[decIdx]? = some (p, .tobj))
    (hdec : checkDecSafe f fd.params.length decIdx [p] [] fd.body = true) :
    ∀ (d : Nat) (vs : List Val) (v₀ : Val),
      vs.length = fd.params.length →
      vs[decIdx]? = some v₀ →
      valDepth v₀ ≤ d →
      evalCall P (d + 1) f vs = .stuck ∨ ∃ v, evalCall P (d + 1) f vs = .ok v := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihD =>
    intro vs v₀ hlen hv0 hvd
    simp only [evalCall, hfd, hlen, ↓reduceIte]
    have hCode : ∀ (m : Nat) (c : Code) (eqVars subVars : List Var) (ρ : Env) (J : List JEntry),
        c.size + jweight J ≤ m →
        checkDecSafe f fd.params.length decIdx eqVars subVars c = true →
        DecEnvOk d eqVars subVars ρ →
        (∀ e ∈ J, e.charged = false ∧ e.isRec = false ∧
          ∃ eqV subV, checkDecSafe f fd.params.length decIdx
              (removeVars e.params eqV) (removeVars e.params subV) e.body = true ∧
            DecEnvOk d eqV subV e.env) →
        eval P d ρ J c = .stuck ∨ ∃ v, eval P d ρ J c = .ok v := by
      intro m
      induction m with
      | zero => intro c _ _ _ _ hm; have := Code.size_pos c; omega
      | succ m ih =>
        intro c eqVars subVars ρ J hm hc hd hJ
        cases c with
        | bind x r k =>
          cases r with
          | call g as =>
            simp only [checkDecSafe, Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨⟨hgf, hlenA⟩, hslot⟩, hck⟩ := hc
            subst g
            simp only [eval]
            cases hae : evalArgs ρ as with
            | none => exact .inl rfl
            | some ws =>
              cases hasi : as[decIdx]? with
              | none => rw [hasi] at hslot; cases hslot
              | some a =>
                cases a with
                | lit _ | erased => rw [hasi] at hslot; cases hslot
                | var y =>
                  rw [hasi] at hslot
                  simp only [contains_true_iff_mem] at hslot
                  obtain ⟨u, hwu, hyu⟩ := evalArgs_getElem? hae hasi
                  have hlt : valDepth u < d := hd.2 y hslot u hyu
                  have hwsLen : ws.length = fd.params.length := (evalArgs_length hae).trans hlenA
                  have hrec := ihD (valDepth u) hlt ws u hwsLen hwu (Nat.le_refl _)
                  have hmono : evalCall P d f ws = evalCall P (valDepth u + 1) f ws := by
                    apply evalCall_mono P f ws (by omega)
                    rcases hrec with hs | ⟨v, hok⟩
                    · simp [hs]
                    · simp [hok]
                  dsimp only
                  rw [hmono]
                  rcases hrec with hs | ⟨v, hok⟩
                  · rw [hs]; exact .inl rfl
                  · rw [hok]
                    exact ih k _ _ (ρ.insert x v) J (by simp [Code.size] at hm; omega) hck
                      (decEnvOk_removeVar hd) hJ
          | proj y ck i =>
            simp only [checkDecSafe] at hc
            simp only [eval]
            rcases rhsPureNoTrap_evalRhs (P := P) (ρ := ρ) (r := .proj y ck i) rfl with hs | ⟨v, hok⟩
            · rw [hs]; exact .inl rfl
            · rw [hok]
              have hd' : DecEnvOk d (removeVar x eqVars)
                  (if eqVars.contains y || subVars.contains y then x :: removeVar x subVars else removeVar x subVars)
                  (ρ.insert x v) := by
                split
                · next hyIn =>
                  have hbase := decEnvOk_removeVar (x := x) (v := v) hd
                  refine ⟨hbase.1, ?_⟩
                  intro z hz w hget
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · rw [nm_get?_insert_self] at hget
                    simp only [Option.some.injEq] at hget; subst hget
                    cases hyget : ρ.get? y with
                    | none => simp [evalRhs, hyget] at hok
                    | some vy =>
                      have hlt := proj_valDepth_lt hyget hok
                      simp only [Bool.or_eq_true, contains_true_iff_mem] at hyIn
                      rcases hyIn with hyE | hyS
                      · exact Nat.lt_of_lt_of_le hlt (hd.1 y hyE vy hyget)
                      · exact Nat.lt_trans hlt (hd.2 y hyS vy hyget)
                  · exact hbase.2 z hz' w hget
                · exact decEnvOk_removeVar hd
              exact ih k _ _ (ρ.insert x v) J (by simp [Code.size] at hm; omega) hc hd' hJ
          | arg a =>
            cases a with
            | var y =>
              simp only [checkDecSafe] at hc
              simp only [eval]
              rcases rhsPureNoTrap_evalRhs (P := P) (ρ := ρ) (r := .arg (.var y)) rfl with hs | ⟨v, hok⟩
              · rw [hs]; exact .inl rfl
              · rw [hok]
                have hyget : ρ.get? y = some v := by
                  simp only [evalRhs, Arg.eval] at hok
                  cases hg : ρ.get? y with
                  | none => rw [hg] at hok; cases hok
                  | some w => rw [hg] at hok; simp only [Result.ofOption, Result.ok.injEq] at hok; subst hok; rfl
                have hbase := decEnvOk_removeVar (x := x) (v := v) hd
                have hd' : DecEnvOk d
                    (if eqVars.contains y then x :: removeVar x eqVars else removeVar x eqVars)
                    (if subVars.contains y then x :: removeVar x subVars else removeVar x subVars)
                    (ρ.insert x v) := by
                  constructor
                  · split
                    · next hyE =>
                      simp only [contains_true_iff_mem] at hyE
                      intro z hz w hget
                      rcases List.mem_cons.mp hz with rfl | hz'
                      · rw [nm_get?_insert_self] at hget; simp only [Option.some.injEq] at hget; subst hget
                        exact hd.1 y hyE v hyget
                      · exact hbase.1 z hz' w hget
                    · exact hbase.1
                  · split
                    · next hyS =>
                      simp only [contains_true_iff_mem] at hyS
                      intro z hz w hget
                      rcases List.mem_cons.mp hz with rfl | hz'
                      · rw [nm_get?_insert_self] at hget; simp only [Option.some.injEq] at hget; subst hget
                        exact hd.2 y hyS v hyget
                      · exact hbase.2 z hz' w hget
                    · exact hbase.2
                exact ih k _ _ (ρ.insert x v) J (by simp [Code.size] at hm; omega) hc hd' hJ
            | lit _ | erased =>
              simp only [checkDecSafe, Bool.and_eq_true] at hc
              simp only [eval]
              rcases rhsPureNoTrap_evalRhs (P := P) (ρ := ρ) hc.1 with hs | ⟨v, hok⟩
              · rw [hs]; exact .inl rfl
              · rw [hok]; exact ih k _ _ (ρ.insert x v) J (by simp [Code.size] at hm; omega) hc.2
                  (decEnvOk_removeVar hd) hJ
          | ctor _ _ | prim _ _ =>
            simp only [checkDecSafe, Bool.and_eq_true] at hc
            simp only [eval]
            rcases rhsPureNoTrap_evalRhs (P := P) (ρ := ρ) hc.1 with hs | ⟨v, hok⟩
            · rw [hs]; exact .inl rfl
            · rw [hok]; exact ih k _ _ (ρ.insert x v) J (by simp [Code.size] at hm; omega) hc.2
                (decEnvOk_removeVar hd) hJ
        | jp j ps rec b k =>
          simp only [checkDecSafe, Bool.and_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨⟨hrec, hcb⟩, hck⟩ := hc
          simp only [eval]
          have hJ' : ∀ e ∈ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J),
              e.charged = false ∧ e.isRec = false ∧
              ∃ eqV subV, checkDecSafe f fd.params.length decIdx
                  (removeVars e.params eqV) (removeVars e.params subV) e.body = true ∧
                DecEnvOk d eqV subV e.env := by
            intro e he
            rcases List.mem_cons.mp he with rfl | hm'
            · exact ⟨rfl, hrec, eqVars, subVars, hcb, hd⟩
            · exact hJ e hm'
          exact ih k eqVars subVars ρ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
            hck hd hJ'
        | jmp j as =>
          simp only [eval]
          cases hl : lookupJ j J with
          | none => exact .inl rfl
          | some pair =>
            obtain ⟨e, rest⟩ := pair
            cases hae : evalArgs ρ as with
            | none => exact .inl rfl
            | some ws =>
              dsimp only
              by_cases hlenW : ws.length = e.params.length
              · simp only [hlenW, ↓reduceIte]
                obtain ⟨heMem, hrestMem⟩ := lookupJ_mem hl
                obtain ⟨hch, hrec, eqV, subV, hce, hde⟩ := hJ e heMem
                simp only [hch, Bool.false_eq_true]
                have hafter : e.after rest = rest := by simp [JEntry.after, hrec]
                rw [hafter]
                have hw := lookupJ_weight j hl
                exact ih e.body _ _ (bindAll e.env e.params ws) rest
                  (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
                  hce (decEnvOk_removeVars hde) (fun e' he' => hJ e' (hrestMem e' he'))
              · simp [hlenW]
        | case x alts df =>
          simp only [checkDecSafe, Bool.and_eq_true] at hc
          simp only [eval]
          cases hx : ρ.get? x with
          | none => exact .inl rfl
          | some vx =>
            dsimp only
            cases hct : vx.asCtor P.known with
            | none => exact .inl rfl
            | some kv =>
              dsimp only
              obtain ⟨key, _⟩ := kv
              have hAlts : ∀ (as' : List Alt),
                  Code.altsSize as' + Code.optSize df + jweight J ≤ m →
                  checkDecSafeAlts f fd.params.length decIdx eqVars subVars as' = true →
                  evalAlts P d ρ J key as' df = .stuck ∨ ∃ v, evalAlts P d ρ J key as' df = .ok v := by
                intro as'; induction as' with
                | nil =>
                  intro hsz _
                  cases df with
                  | none => simp [evalAlts]
                  | some dc =>
                    simp only [evalAlts]
                    exact ih dc eqVars subVars ρ J (by simp [Code.optSize] at hsz; omega) hc.2 hd hJ
                | cons alt rest ihA =>
                  cases alt with
                  | mk ak ab =>
                    intro hsz hca
                    simp only [checkDecSafeAlts, Bool.and_eq_true] at hca
                    simp only [evalAlts]
                    by_cases hkeq : ak = key
                    · simp only [hkeq, ↓reduceIte]
                      exact ih ab eqVars subVars ρ J (by simp [Code.altsSize] at hsz; omega) hca.1 hd hJ
                    · simp only [hkeq, ↓reduceIte]
                      exact ihA (by simp [Code.altsSize] at hsz; omega) hca.2
              exact hAlts alts (by simp [Code.size] at hm; omega) hc.1
        | ret a =>
          simp only [eval]
          cases a.eval ρ
          · exact .inl rfl
          · exact .inr ⟨_, rfl⟩
        | tcall g as =>
          simp only [checkDecSafe, Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨hgf, hlenA⟩, hslot⟩ := hc
          subst g
          simp only [eval]
          cases hae : evalArgs ρ as with
          | none => exact .inl rfl
          | some ws =>
            cases hasi : as[decIdx]? with
            | none => rw [hasi] at hslot; cases hslot
            | some a =>
              cases a with
              | lit _ | erased => rw [hasi] at hslot; cases hslot
              | var y =>
                rw [hasi] at hslot
                simp only [contains_true_iff_mem] at hslot
                obtain ⟨u, hwu, hyu⟩ := evalArgs_getElem? hae hasi
                have hlt : valDepth u < d := hd.2 y hslot u hyu
                have hwsLen : ws.length = fd.params.length := (evalArgs_length hae).trans hlenA
                have hrec := ihD (valDepth u) hlt ws u hwsLen hwu (Nat.le_refl _)
                have hmono : evalCall P d f ws = evalCall P (valDepth u + 1) f ws := by
                  apply evalCall_mono P f ws (by omega)
                  rcases hrec with hs | ⟨v, hok⟩
                  · simp [hs]
                  · simp [hok]
                dsimp only
                rw [hmono]; exact hrec
        | trap => simp [checkDecSafe] at hc
    have hInit : DecEnvOk d [p] [] (bindAll .leaf (fd.params.map (·.1)) vs) := by
      refine ⟨?_, fun _ h => nomatch h⟩
      intro y hy w hget
      rcases List.mem_cons.mp hy with hyp | hm
      · subst y
        have hmi : (fd.params.map (·.1))[decIdx]? = some p := by simp [List.getElem?_map, hpi]
        rw [bindAll_get?_distinct hdist (by simp [hlen]) hmi, hv0] at hget
        simp only [Option.some.injEq] at hget; subst hget
        exact hvd
      · cases hm
    exact hCode (fd.body.size + jweight []) fd.body [p] [] _ [] (Nat.le_refl _) hdec hInit
      (fun _ h => nomatch h)

private theorem decSafe_terminates_any (P : Program) (f : FunId) (fd : Fun) (decIdx : Nat) (p : Var)
    (hfd : P.fun? f = some fd)
    (hdist : allDistinct (fd.params.map (·.1)) = true)
    (hpi : fd.params[decIdx]? = some (p, .tobj))
    (hdec : checkDecSafe f fd.params.length decIdx [p] [] fd.body = true)
    (vs : List Val) :
    ∃ K, evalCall P K f vs = .stuck ∨ ∃ v, evalCall P K f vs = .ok v := by
  by_cases hlen : vs.length = fd.params.length
  · have hlt : decIdx < vs.length := by
      have := (List.getElem?_eq_some_iff.mp hpi).1; omega
    exact ⟨valDepth vs[decIdx] + 1,
      decSafe_terminates P f fd decIdx p hfd hdist hpi hdec (valDepth vs[decIdx]) vs vs[decIdx]
        hlen (List.getElem?_eq_getElem hlt) (Nat.le_refl _)⟩
  · exact ⟨0, .inl (by simp [evalCall, hfd, hlen])⟩

private theorem decSafe_no_trap (P : Program) (f : FunId) (fd : Fun) (decIdx : Nat) (p : Var)
    (hfd : P.fun? f = some fd)
    (hdist : allDistinct (fd.params.map (·.1)) = true)
    (hpi : fd.params[decIdx]? = some (p, .tobj))
    (hdec : checkDecSafe f fd.params.length decIdx [p] [] fd.body = true)
    (k : Nat) (vs : List Val) : evalCall P k f vs ≠ .trap := by
  obtain ⟨K, hterm⟩ := decSafe_terminates_any P f fd decIdx p hfd hdist hpi hdec vs
  intro htrap
  have hm1 : evalCall P (max k K) f vs = evalCall P k f vs :=
    evalCall_mono P f vs (Nat.le_max_left k K) (by simp [htrap])
  have hm2 : evalCall P (max k K) f vs = evalCall P K f vs := by
    apply evalCall_mono P f vs (Nat.le_max_right _ _)
    rcases hterm with hs | ⟨v, hok⟩
    · simp [hs]
    · simp [hok]
  rw [hm1, htrap] at hm2
  rcases hterm with hs | ⟨v, hok⟩
  · rw [hs] at hm2; cases hm2
  · rw [hok] at hm2; cases hm2

/-! ## `peelCombineOnly`, `peelAssocChain`, `wrapBinds`, and `foldAcc` evaluation lemmas -/

private theorem peelCombineOnly_maxArgsVar {op : AssocOp} {B : Nat} :
    ∀ {c : Code} {cur : Var} {es : List Arg},
      peelCombineOnly op cur c = some es → maxCodeVar c < B → maxArgsVar es < B
  | .ret a, cur, es, hp, hmax => by
    cases a with
    | var x =>
      simp only [peelCombineOnly] at hp
      split at hp
      · simp only [Option.some.injEq] at hp; subst hp; simp [maxArgsVar]
        simp only [maxCodeVar, maxArgVar] at hmax; omega
      · cases hp
    | lit _ | erased => simp [peelCombineOnly] at hp
  | .bind z r k, cur, es, hp, hmax => by
    cases r with
    | prim p as =>
      cases as with
      | nil => simp [peelCombineOnly] at hp
      | cons a₁ rest =>
        cases rest with
        | nil => simp [peelCombineOnly] at hp
        | cons a₂ rest2 =>
          cases rest2 with
          | cons _ _ => simp [peelCombineOnly] at hp
          | nil =>
            simp only [maxCodeVar, maxRhsVar, maxArgsVar] at hmax
            simp only [peelCombineOnly] at hp
            split at hp
            · split at hp
              · cases hrec : peelCombineOnly op z k with
                | none => rw [hrec] at hp; cases hp
                | some es' =>
                  rw [hrec] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                  have hih := peelCombineOnly_maxArgsVar (B := B) hrec (by omega)
                  simp only [maxArgsVar]; omega
              · split at hp
                · cases hrec : peelCombineOnly op z k with
                  | none => rw [hrec] at hp; cases hp
                  | some es' =>
                    rw [hrec] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                    have hih := peelCombineOnly_maxArgsVar (B := B) hrec (by omega)
                    simp only [maxArgsVar]; omega
                · cases hp
            · cases hp
    | _ => simp [peelCombineOnly] at hp
  | .jp _ _ _ _ _, _, _, hp, _ => by simp [peelCombineOnly] at hp
  | .jmp _ _, _, _, hp, _ => by simp [peelCombineOnly] at hp
  | .case _ _ _, _, _, hp, _ => by simp [peelCombineOnly] at hp
  | .tcall _ _, _, _, hp, _ => by simp [peelCombineOnly] at hp
  | .trap, _, _, hp, _ => by simp [peelCombineOnly] at hp

private theorem peelAssocChain_max {op : AssocOp} {B : Nat} :
    ∀ {c : Code} {cur : Var} {pre : List (Var × Rhs)} {es : List Arg},
      peelAssocChain op cur c = some (pre, es) →
      maxCodeVar c < B →
      (∀ p ∈ pre, p.1 < B ∧ maxRhsVar p.2 < B ∧ rhsPureNoTrap p.2 = true ∧
        rhsHas cur p.2 = false ∧ p.1 ≠ cur) ∧
      maxArgsVar es < B
  | .bind z r k, cur, pre, es, hp, hmax => by
    unfold peelAssocChain at hp
    cases hco : peelCombineOnly op cur (.bind z r k) with
    | some es0 =>
      rw [hco] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨(fun _ h => nomatch h), peelCombineOnly_maxArgsVar (B := B) hco hmax⟩
    | none =>
      rw [hco] at hp
      dsimp only at hp
      split at hp
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
        cases hrec : peelAssocChain op cur k with
        | none => rw [hrec] at hp; cases hp
        | some pair =>
          obtain ⟨pre', es'⟩ := pair
          rw [hrec] at hp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [maxCodeVar] at hmax
          obtain ⟨hpre', hes'⟩ := peelAssocChain_max (B := B) hrec (by omega)
          refine ⟨?_, hes'⟩
          intro p hmem
          rcases List.mem_cons.mp hmem with rfl | hm
          · have hmax1 := (Nat.max_lt.mp hmax).1
            exact ⟨(Nat.max_lt.mp hmax1).1, (Nat.max_lt.mp hmax1).2, hcond.1.1, hcond.1.2, hcond.2⟩
          · exact hpre' p hm
      · cases hp
  | .ret a, cur, pre, es, hp, hmax => by
    unfold peelAssocChain at hp
    cases hco : peelCombineOnly op cur (.ret a) with
    | some es0 =>
      rw [hco] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨(fun _ h => nomatch h), peelCombineOnly_maxArgsVar (B := B) hco hmax⟩
    | none => rw [hco] at hp; cases hp
  | .jp _ _ _ _ _, _, _, _, hp, _ => by simp [peelAssocChain, peelCombineOnly] at hp
  | .jmp _ _, _, _, _, hp, _ => by simp [peelAssocChain, peelCombineOnly] at hp
  | .case _ _ _, _, _, _, hp, _ => by simp [peelAssocChain, peelCombineOnly] at hp
  | .tcall _ _, _, _, _, hp, _ => by simp [peelAssocChain, peelCombineOnly] at hp
  | .trap, _, _, _, hp, _ => by simp [peelAssocChain, peelCombineOnly] at hp

private theorem peelCombineOnly_eval_ok (P : Program) (k : Nat) (op : AssocOp) (J : List JEntry) :
    ∀ (c : Code) (cur : Var) (ρ₀ ρ : Env) (es : List Arg) (n : Nat) (v : Val),
      peelCombineOnly op cur c = some es →
      (∀ y, y ≠ cur → freeInCode y c = true → ρ.get? y = ρ₀.get? y) →
      ρ.get? cur = some (.lit (.nat n)) →
      op.inDomain n →
      eval P k ρ J c = .ok v →
      ∃ ns : List Nat, evalArgs ρ₀ es = some (ns.map fun m => Val.lit (.nat m)) ∧
        (∀ m ∈ ns, op.inDomain m) ∧ v = .lit (.nat (foldApply op n ns))
  | .ret a, cur, ρ₀, ρ, es, n, v, hp, _, hcur, _, hev => by
    cases a with
    | var x =>
      simp only [peelCombineOnly] at hp
      split at hp
      · next hx =>
        have hx' : x = cur := beq_iff_eq.mp hx; subst hx'
        simp only [Option.some.injEq] at hp; subst hp
        simp only [eval, Arg.eval, hcur, Result.ofOption, Result.ok.injEq] at hev
        refine ⟨[], rfl, (fun _ h => nomatch h), hev.symm⟩
      · cases hp
    | lit _ | erased => simp [peelCombineOnly] at hp
  | .bind z r k', cur, ρ₀, ρ, es, n, v, hp, hag, hcur, hn, hev => by
    cases r with
    | prim p as =>
      cases as with
      | nil => simp [peelCombineOnly] at hp
      | cons a₁ rest =>
        cases rest with
        | nil => simp [peelCombineOnly] at hp
        | cons a₂ rest2 =>
          cases rest2 with
          | cons _ _ => simp [peelCombineOnly] at hp
          | nil =>
            simp only [peelCombineOnly] at hp
            split at hp
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
              obtain ⟨rfl, hzNe⟩ := hcond
              split at hp
              · next hc1 =>
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc1
                obtain ⟨⟨rfl, hnotA2⟩, hnotK⟩ := hc1
                cases hrec : peelCombineOnly op z k' with
                | none => rw [hrec] at hp; cases hp
                | some es' =>
                  rw [hrec] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                  have ha2Eq : a₂.eval ρ = a₂.eval ρ₀ := by
                    cases a₂ with
                    | lit _ | erased => rfl
                    | var y =>
                      have hne : y ≠ cur := by simpa [argHas] using hnotA2
                      have hfree : freeInCode y (.bind z (.prim op.toPrim [.var cur, .var y]) k') = true := by
                        simp [freeInCode, rhsHas, argsHas, argHas]
                      exact hag y hne hfree
                  simp only [eval, evalRhs, evalArgs] at hev
                  rw [Arg.eval, hcur, ha2Eq] at hev
                  cases ha2 : a₂.eval ρ₀ with
                  | none => simp [ha2] at hev
                  | some v₂ =>
                    simp only [ha2] at hev
                    cases hpr : primResult P op.toPrim [.lit (.nat n), v₂] with
                    | ok v12 =>
                      simp only [hpr] at hev
                      obtain ⟨a', b, ha', hv2, _, hbDom, rfl⟩ := primResult_assoc_ok.mp hpr
                      cases ha'; subst hv2
                      have hag' : ∀ y, y ≠ z → freeInCode y k' = true →
                          (ρ.insert z (.lit (.nat (op.apply n b)))).get? y = ρ₀.get? y := by
                        intro y hyz hyk
                        rw [nm_get?_insert_ne hyz]
                        have hyc : y ≠ cur := fun h => by subst h; simp [hnotK] at hyk
                        have hfree : freeInCode y (.bind z (.prim op.toPrim [.var cur, a₂]) k') = true := by
                          simp [freeInCode, hyk, hyz.symm]
                        exact hag y hyc hfree
                      obtain ⟨ns, hns, hdomNs, hvEq⟩ :=
                        peelCombineOnly_eval_ok P k op J k' z ρ₀ (ρ.insert z (.lit (.nat (op.apply n b))))
                          es' (op.apply n b) v hrec hag' (nm_get?_insert_self _ _ _)
                          (op.apply_inDomain hn hbDom) hev
                      refine ⟨b :: ns, by simp [evalArgs, ha2, hns], ?_, ?_⟩
                      · intro m hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact hbDom
                        · exact hdomNs m hm'
                      · simpa [foldApply] using hvEq
                    | timeout | resource _ | trap | stuck => simp [hpr] at hev
              · split at hp
                · next hc2 =>
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc2
                  obtain ⟨⟨rfl, hnotA1⟩, hnotK⟩ := hc2
                  cases hrec : peelCombineOnly op z k' with
                  | none => rw [hrec] at hp; cases hp
                  | some es' =>
                    rw [hrec] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                    have ha1Eq : a₁.eval ρ = a₁.eval ρ₀ := by
                      cases a₁ with
                      | lit _ | erased => rfl
                      | var y =>
                        have hne : y ≠ cur := by simpa [argHas] using hnotA1
                        have hfree : freeInCode y (.bind z (.prim op.toPrim [.var y, .var cur]) k') = true := by
                          simp [freeInCode, rhsHas, argsHas, argHas]
                        exact hag y hne hfree
                    simp only [eval, evalRhs, evalArgs] at hev
                    rw [Arg.eval, hcur, ha1Eq] at hev
                    cases ha1 : a₁.eval ρ₀ with
                    | none => simp [ha1] at hev
                    | some v₁ =>
                      simp only [ha1] at hev
                      cases hpr : primResult P op.toPrim [v₁, .lit (.nat n)] with
                      | ok v12 =>
                        simp only [hpr] at hev
                        obtain ⟨b, a', hv1, ha', hbDom, _, rfl⟩ := primResult_assoc_ok.mp hpr
                        cases ha'; subst hv1
                        rw [op.apply_comm b n] at hev
                        have hag' : ∀ y, y ≠ z → freeInCode y k' = true →
                            (ρ.insert z (.lit (.nat (op.apply n b)))).get? y = ρ₀.get? y := by
                          intro y hyz hyk
                          rw [nm_get?_insert_ne hyz]
                          have hyc : y ≠ cur := fun h => by subst h; simp [hnotK] at hyk
                          have hfree : freeInCode y (.bind z (.prim op.toPrim [a₁, .var cur]) k') = true := by
                            simp [freeInCode, hyk, hyz.symm]
                          exact hag y hyc hfree
                        obtain ⟨ns, hns, hdomNs, hvEq⟩ :=
                          peelCombineOnly_eval_ok P k op J k' z ρ₀ (ρ.insert z (.lit (.nat (op.apply n b))))
                            es' (op.apply n b) v hrec hag' (nm_get?_insert_self _ _ _)
                            (op.apply_inDomain hn hbDom) hev
                        refine ⟨b :: ns, by simp [evalArgs, ha1, hns], ?_, ?_⟩
                        · intro m hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact hbDom
                          · exact hdomNs m hm'
                        · simpa [foldApply] using hvEq
                      | timeout | resource _ | trap | stuck => simp [hpr] at hev
                · cases hp
            · cases hp
    | _ => simp [peelCombineOnly] at hp
  | .jp _ _ _ _ _, _, _, _, _, _, _, hp, _, _, _, _ => by simp [peelCombineOnly] at hp
  | .jmp _ _, _, _, _, _, _, _, hp, _, _, _, _ => by simp [peelCombineOnly] at hp
  | .case _ _ _, _, _, _, _, _, _, hp, _, _, _, _ => by simp [peelCombineOnly] at hp
  | .tcall _ _, _, _, _, _, _, _, hp, _, _, _, _ => by simp [peelCombineOnly] at hp
  | .trap, _, _, _, _, _, _, hp, _, _, _, _ => by simp [peelCombineOnly] at hp

private theorem peelCombineOnly_eval_ok_or_stuck (P : Program) (k : Nat) (op : AssocOp) (J : List JEntry) :
    ∀ (c : Code) (cur : Var) (ρ : Env) (es : List Arg),
      peelCombineOnly op cur c = some es →
      eval P k ρ J c = .stuck ∨ ∃ v, eval P k ρ J c = .ok v
  | .ret a, _, ρ, _, _ => by
    simp only [eval]; cases a.eval ρ
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  | .bind z r k', cur, ρ, es, hp => by
    cases r with
    | prim p as =>
      cases as with
      | nil => simp [peelCombineOnly] at hp
      | cons a₁ rest =>
        cases rest with
        | nil => simp [peelCombineOnly] at hp
        | cons a₂ rest2 =>
          cases rest2 with
          | cons _ _ => simp [peelCombineOnly] at hp
          | nil =>
            simp only [peelCombineOnly] at hp
            split at hp
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
              obtain ⟨rfl, _⟩ := hcond
              have hpure : rhsPureNoTrap (.prim op.toPrim [a₁, a₂]) = true := by
                cases op <;> rfl
              simp only [eval]
              rcases rhsPureNoTrap_evalRhs (P := P) (ρ := ρ) hpure with hs | ⟨v, hok⟩
              · rw [hs]; exact .inl rfl
              · rw [hok]
                split at hp
                · cases hrec : peelCombineOnly op z k' with
                  | none => rw [hrec] at hp; cases hp
                  | some es' => exact peelCombineOnly_eval_ok_or_stuck P k op J k' z (ρ.insert z v) es' hrec
                · split at hp
                  · cases hrec : peelCombineOnly op z k' with
                    | none => rw [hrec] at hp; cases hp
                    | some es' => exact peelCombineOnly_eval_ok_or_stuck P k op J k' z (ρ.insert z v) es' hrec
                  · cases hp
            · cases hp
    | _ => simp [peelCombineOnly] at hp
  | .jp _ _ _ _ _, _, _, _, hp => by simp [peelCombineOnly] at hp
  | .jmp _ _, _, _, _, hp => by simp [peelCombineOnly] at hp
  | .case _ _ _, _, _, _, hp => by simp [peelCombineOnly] at hp
  | .tcall _ _, _, _, _, hp => by simp [peelCombineOnly] at hp
  | .trap, _, _, _, hp => by simp [peelCombineOnly] at hp

private theorem peelAssocChain_eval_ok_or_stuck (P : Program) (k : Nat) (op : AssocOp) (J : List JEntry) :
    ∀ (c : Code) (cur : Var) (ρ : Env) (pre : List (Var × Rhs)) (es : List Arg),
      peelAssocChain op cur c = some (pre, es) →
      eval P k ρ J c = .stuck ∨ ∃ v, eval P k ρ J c = .ok v
  | .bind z r k', cur, ρ, pre, es, hp => by
    unfold peelAssocChain at hp
    cases hco : peelCombineOnly op cur (.bind z r k') with
    | some es0 => exact peelCombineOnly_eval_ok_or_stuck P k op J _ cur ρ es0 hco
    | none =>
      rw [hco] at hp; dsimp only at hp
      split at hp
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
        cases hrec : peelAssocChain op cur k' with
        | none => rw [hrec] at hp; cases hp
        | some pair =>
          obtain ⟨pre', es'⟩ := pair
          cases r with
          | call _ _ => simp [rhsPureNoTrap] at hcond
          | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
            all_goals
              simp only [eval]
              rcases rhsPureNoTrap_evalRhs (P := P) (ρ := ρ) hcond.1.1 with hs | ⟨v, hok⟩
              · rw [hs]; exact .inl rfl
              · rw [hok]; exact peelAssocChain_eval_ok_or_stuck P k op J k' cur (ρ.insert z v) pre' es' hrec
      · cases hp
  | .ret a, cur, ρ, pre, es, hp => by
    unfold peelAssocChain at hp
    cases hco : peelCombineOnly op cur (.ret a) with
    | some es0 => exact peelCombineOnly_eval_ok_or_stuck P k op J _ cur ρ es0 hco
    | none => rw [hco] at hp; cases hp
  | .jp _ _ _ _ _, _, _, _, _, hp => by simp [peelAssocChain, peelCombineOnly] at hp
  | .jmp _ _, _, _, _, _, hp => by simp [peelAssocChain, peelCombineOnly] at hp
  | .case _ _ _, _, _, _, _, hp => by simp [peelAssocChain, peelCombineOnly] at hp
  | .tcall _ _, _, _, _, _, hp => by simp [peelAssocChain, peelCombineOnly] at hp
  | .trap, _, _, _, _, hp => by simp [peelAssocChain, peelCombineOnly] at hp

private theorem eval_peelAssocChain_pre (Q : Program) (spec : Spec) (k k' : Nat)
    (op : AssocOp) (base acc : Nat) (J₁ J₂ : List JEntry) :
    ∀ (c : Code) (cur : Var) (pre : List (Var × Rhs)) (es : List Arg) (args1 : List Arg)
      (ρ₁ ρ₁c ρ₂ : Env) (n : Nat) (v : Val) (tail : Code),
      peelAssocChain op cur c = some (pre, es) →
      pre.all (fun (z, _) => !argsHas z args1) = true →
      maxCodeVar c < base →
      acc = base →
      (∀ y, y ≠ cur → ρ₁c.get? y = ρ₁.get? y) →
      ρ₁c.get? cur = some (.lit (.nat n)) →
      EnvAgreesLt base ρ₁ ρ₂ →
      op.inDomain n →
      eval Q k ρ₁c J₁ c = .ok v →
      ∃ (ρ₁' ρ₂' : Env) (ns : List Nat),
        EnvAgreesLt base ρ₁' ρ₂' ∧
        evalArgs ρ₁' args1 = evalArgs ρ₁ args1 ∧
        ρ₂'.get? acc = ρ₂.get? acc ∧
        evalArgs ρ₁' es = some (ns.map fun m => Val.lit (.nat m)) ∧
        (∀ m ∈ ns, op.inDomain m) ∧
        v = .lit (.nat (foldApply op n ns)) ∧
        eval (applySpec Q spec) k' ρ₂ J₂ (wrapBinds pre tail) =
          eval (applySpec Q spec) k' ρ₂' J₂ tail
  | .bind z r kC, cur, pre, es, args1, ρ₁, ρ₁c, ρ₂, n, v, tail,
      hp, hnoSh, hmax, hacc, hagC, hcur, hag, hn, hev => by
    unfold peelAssocChain at hp
    cases hco : peelCombineOnly op cur (.bind z r kC) with
    | some es0 =>
      rw [hco] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨ns, hns, hdomNs, hvEq⟩ :=
        peelCombineOnly_eval_ok Q k op J₁ (.bind z r kC) cur ρ₁ ρ₁c
          es0 n v hco (fun y hy _ => hagC y hy) hcur hn hev
      exact ⟨ρ₁, ρ₂, ns, hag, rfl, rfl, hns, hdomNs, hvEq, rfl⟩
    | none =>
      rw [hco] at hp; dsimp only at hp
      split at hp
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
        cases hrec : peelAssocChain op cur kC with
        | none => rw [hrec] at hp; cases hp
        | some pair =>
          obtain ⟨pre', es'⟩ := pair
          rw [hrec] at hp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnoSh
          simp only [maxCodeVar] at hmax
          have hrEq : evalRhs Q ρ₁c r = evalRhs Q ρ₁ r := by
            have hArg : ∀ a, argHas cur a = false → a.eval ρ₁c = a.eval ρ₁ := by
              intro a ha; cases a with
              | var y => exact hagC y (by simpa [argHas] using ha)
              | lit _ | erased => rfl
            have hArgs : ∀ as, argsHas cur as = false → evalArgs ρ₁c as = evalArgs ρ₁ as := by
              intro as; induction as with
              | nil => intro _; rfl
              | cons a tl ihA =>
                intro has; simp only [argsHas, Bool.or_eq_false_iff] at has
                simp only [evalArgs, hArg a has.1, ihA has.2]
            cases r with
            | arg a => simp only [evalRhs, hArg a hcond.1.2]
            | ctor c as => simp only [evalRhs, hArgs as hcond.1.2]
            | proj y c i => simp only [evalRhs, hagC y (by simpa [rhsHas] using hcond.1.2)]
            | prim p as => simp only [evalRhs, hArgs as hcond.1.2]
            | call _ _ => rfl
          have hbindEq : ∀ (P : Program) (kp : Nat) (ρ : Env) (J : List JEntry) (kB : Code),
              eval P kp ρ J (.bind z r kB) =
                match evalRhs P ρ r with
                | .ok v => eval P kp (ρ.insert z v) J kB
                | .timeout => .timeout
                | .resource e => .resource e
                | .trap => .trap
                | .stuck => .stuck := by
            intro P kp ρ J kB
            cases r with
            | call _ _ => simp [rhsPureNoTrap] at hcond
            | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => simp only [eval]; rfl
          rw [hbindEq] at hev
          rw [hrEq] at hev
          cases hre : evalRhs Q ρ₁ r with
          | ok vr =>
            rw [hre] at hev; dsimp only at hev
            have hre2 : evalRhs (applySpec Q spec) ρ₂ r = .ok vr := by
              rw [applySpec_evalRhs, ← envAgreesLt_rhs hag (by omega), hre]
            have hagC' : ∀ y, y ≠ cur → (ρ₁c.insert z vr).get? y = (ρ₁.insert z vr).get? y := by
              intro y hy
              by_cases hyz : y = z
              · subst hyz; simp [nm_get?_insert_self]
              · rw [nm_get?_insert_ne hyz, nm_get?_insert_ne hyz, hagC y hy]
            have hcur' : (ρ₁c.insert z vr).get? cur = some (.lit (.nat n)) := by
              rw [nm_get?_insert_ne hcond.2.symm, hcur]
            obtain ⟨ρ₁', ρ₂', ns, hag', hargsEq, hacc', hns, hdomNs, hvEq, hwrap⟩ :=
              eval_peelAssocChain_pre Q spec k k' op base acc J₁ J₂
                kC cur pre' es' args1 (ρ₁.insert z vr) (ρ₁c.insert z vr) (ρ₂.insert z vr) n v tail
                hrec hnoSh.2 (by omega) hacc hagC' hcur' (envAgreesLt_insert hag) hn hev
            refine ⟨ρ₁', ρ₂', ns, hag', ?_, ?_, hns, hdomNs, hvEq, ?_⟩
            · rw [hargsEq, evalArgs_insert_of_not_has hnoSh.1]
            · rw [hacc', nm_get?_insert_ne (by omega)]
            · simp only [wrapBinds]; rw [hbindEq, hre2]; exact hwrap
          | timeout | resource _ | trap | stuck => rw [hre] at hev; cases hev
      · cases hp
  | .ret a, cur, pre, es, args1, ρ₁, ρ₁c, ρ₂, n, v, tail,
      hp, _, _, _, hagC, hcur, hag, hn, hev => by
    unfold peelAssocChain at hp
    cases hco : peelCombineOnly op cur (.ret a) with
    | some es0 =>
      rw [hco] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨ns, hns, hdomNs, hvEq⟩ :=
        peelCombineOnly_eval_ok Q k op J₁ (.ret a) cur ρ₁ ρ₁c
          es0 n v hco (fun y hy _ => hagC y hy) hcur hn hev
      exact ⟨ρ₁, ρ₂, ns, hag, rfl, rfl, hns, hdomNs, hvEq, rfl⟩
    | none => rw [hco] at hp; cases hp
  | .jp _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _, _ => by
    simp [peelAssocChain, peelCombineOnly] at hp
  | .jmp _ _, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _, _ => by
    simp [peelAssocChain, peelCombineOnly] at hp
  | .case _ _ _, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _, _ => by
    simp [peelAssocChain, peelCombineOnly] at hp
  | .tcall _ _, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _, _ => by
    simp [peelAssocChain, peelCombineOnly] at hp
  | .trap, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _, _ => by
    simp [peelAssocChain, peelCombineOnly] at hp

private theorem eval_foldAcc (P : Program) (k : Nat) (op : AssocOp) (base : Nat) (J : List JEntry) :
    ∀ (es : List Arg) (ns : List Nat) (acc nv : Nat) (a : Nat) (ρ : Env) (cont : Var → Nat → Code),
      acc < nv →
      base < nv →
      maxArgsVar es < base →
      op.inDomain a →
      ρ.get? acc = some (.lit (.nat a)) →
      evalArgs ρ es = some (ns.map fun m => .lit (.nat m)) →
      (∀ m ∈ ns, op.inDomain m) →
      ∃ ρ' acc' nv',
        nv ≤ nv' ∧
        acc' < nv' ∧
        EnvAgreesLt base ρ ρ' ∧
        ρ'.get? acc' = some (.lit (.nat (foldApply op a ns))) ∧
        (foldAcc op acc nv es cont).2 = nv' ∧
        eval P k ρ J (foldAcc op acc nv es cont).1 = eval P k ρ' J (cont acc' nv') := by
  intro es
  induction es with
  | nil =>
    intro ns acc nv a ρ cont hacc hbase _ _ hget hargs _
    cases ns with
    | nil =>
      exact ⟨ρ, acc, nv, Nat.le_refl _, hacc, fun _ _ => rfl, hget, rfl, rfl⟩
    | cons _ _ => simp [evalArgs] at hargs
  | cons e rest ih =>
    intro ns acc nv a ρ cont hacc hbase hmax ha hget hargs hdom
    cases ns with
    | nil =>
      simp only [evalArgs] at hargs
      cases he : e.eval ρ <;> cases hr : evalArgs ρ rest <;> simp [he, hr] at hargs
    | cons m ms =>
      simp only [List.map_cons, evalArgs] at hargs
      cases he : e.eval ρ with
      | none => simp [he] at hargs
      | some ve =>
        cases hr : evalArgs ρ rest with
        | none => simp [he, hr] at hargs
        | some vr =>
          simp only [he, hr, Option.some.injEq, List.cons.injEq] at hargs
          obtain ⟨rfl, rfl⟩ := hargs
          simp only [maxArgsVar] at hmax
          have hmDom : op.inDomain m := hdom m (List.mem_cons_self ..)
          have hstep : eval P k ρ J (foldAcc op acc nv (e :: rest) cont).1 =
              eval P k (ρ.insert nv (.lit (.nat (op.apply a m)))) J
                (foldAcc op nv (nv + 1) rest cont).1 := by
            dsimp only [foldAcc]
            simp only [eval, evalRhs, evalArgs]
            rw [Arg.eval, hget, he]
            dsimp only
            rw [primResult_assoc_apply ha hmDom]
          have hagStep : EnvAgreesLt base ρ (ρ.insert nv (.lit (.nat (op.apply a m)))) :=
            envAgreesLt_insert_ge (fun _ _ => rfl) (by omega)
          have hr' : evalArgs (ρ.insert nv (.lit (.nat (op.apply a m)))) rest =
              some (ms.map fun x => .lit (.nat x)) := by
            rw [← envAgreesLt_args hagStep (by omega), hr]
          obtain ⟨ρ', acc', nv', hnvLe, hacc', hag', hget', hnvEq, hev'⟩ :=
            ih ms nv (nv + 1) (op.apply a m) (ρ.insert nv (.lit (.nat (op.apply a m)))) cont
              (Nat.lt_succ_self nv) (by omega) (by omega) (op.apply_inDomain ha hmDom)
              (nm_get?_insert_self _ _ _) hr' (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
          refine ⟨ρ', acc', nv', by omega, hacc', fun y hy => (hagStep y hy).trans (hag' y hy),
            hget', hnvEq, ?_⟩
          rw [hstep, hev']

private theorem foldAcc_nv_le (op : AssocOp) :
    ∀ (es : List Arg) (a nv : Nat) (cont : Var → Nat → Code),
      nv ≤ (foldAcc op a nv es cont).2
  | [], _, nv, _ => Nat.le_refl nv
  | _ :: rest, _, nv, cont =>
    Nat.le_trans (Nat.le_succ nv) (foldAcc_nv_le op rest nv (nv + 1) cont)

mutual
private theorem rewriteTail_nv_le (f worker : FunId) (arity : Nat) (op : AssocOp) (acc : Var)
    (requireDom : Bool) (domVars : List Var) (nv : Nat) (c : Code) :
    nv ≤ (rewriteTail f worker arity op acc requireDom domVars nv c).2.1 := by
  cases c with
  | ret a =>
    dsimp only [rewriteTail]; split <;> dsimp only <;> omega
  | tcall g as =>
    dsimp only [rewriteTail]; split <;> dsimp only <;> omega
  | trap => exact Nat.le_refl _
  | jmp _ _ => exact Nat.le_refl _
  | case x alts d =>
    simp only [rewriteTail]
    exact Nat.le_trans
      (rewriteTailAlts_nv_le f worker arity op acc requireDom domVars nv alts)
      (rewriteTailOpt_nv_le f worker arity op acc requireDom domVars _ d)
  | jp j ps rec b k =>
    simp only [rewriteTail]
    exact Nat.le_trans
      (rewriteTail_nv_le f worker arity op acc requireDom (removeVars ps domVars) nv b)
      (rewriteTail_nv_le f worker arity op acc requireDom domVars _ k)
  | bind x r k =>
    cases r with
    | call g as =>
      dsimp only [rewriteTail]
      split
      · split
        · rename_i res hdm
          cases k with
          | bind r2 r2' k2 =>
            cases r2' with
            | call g2 args2 =>
              dsimp only at hdm
              split at hdm
              · cases hp : peelAssocChain op r2 k2 with
                | none => rw [hp] at hdm; cases hdm
                | some pr =>
                  obtain ⟨pre, es⟩ := pr
                  rw [hp] at hdm
                  cases pre with
                  | cons _ _ => cases hdm
                  | nil =>
                    dsimp only at hdm
                    cases he : extractSingleVar x es with
                    | none => rw [he] at hdm; cases hdm
                    | some rest =>
                      rw [he] at hdm; dsimp only at hdm
                      split at hdm
                      · simp only [Option.some.injEq] at hdm; subst hdm
                        exact Nat.le_trans (foldAcc_nv_le op rest acc nv _) (Nat.le_succ _)
                      · cases hdm
              · cases hdm
            | _ => cases hdm
          | _ => cases hdm
        · split
          · rename_i _ res hsm
            cases hp : peelAssocChain op x k with
            | none => rw [hp] at hsm; cases hsm
            | some pr =>
              rw [hp] at hsm; dsimp only at hsm
              split at hsm
              · simp only [Option.some.injEq] at hsm; subst hsm
                exact foldAcc_nv_le op pr.2 acc nv _
              · cases hsm
          · exact rewriteTail_nv_le f worker arity op acc requireDom _ nv k
      · exact rewriteTail_nv_le f worker arity op acc requireDom _ nv k
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      exact rewriteTail_nv_le f worker arity op acc requireDom _ nv k

private theorem rewriteTailAlts_nv_le (f worker : FunId) (arity : Nat) (op : AssocOp) (acc : Var)
    (requireDom : Bool) (domVars : List Var) (nv : Nat) (as : List Alt) :
    nv ≤ (rewriteTailAlts f worker arity op acc requireDom domVars nv as).2.1 := by
  cases as with
  | nil => exact Nat.le_refl _
  | cons alt rest =>
    cases alt with
    | mk _ b =>
      simp only [rewriteTailAlts]
      exact Nat.le_trans
        (rewriteTail_nv_le f worker arity op acc requireDom domVars nv b)
        (rewriteTailAlts_nv_le f worker arity op acc requireDom domVars _ rest)

private theorem rewriteTailOpt_nv_le (f worker : FunId) (arity : Nat) (op : AssocOp) (acc : Var)
    (requireDom : Bool) (domVars : List Var) (nv : Nat) (o : Option Code) :
    nv ≤ (rewriteTailOpt f worker arity op acc requireDom domVars nv o).2.1 := by
  cases o with
  | none => exact Nat.le_refl _
  | some c => exact rewriteTail_nv_le f worker arity op acc requireDom domVars nv c
end

/-! ## Forward simulation (`applySpec_forward`) and `tailAssoc_eval_eq` -/

/-- Accumulator result relation for `worker(vs ++ [a])` vs `orig(vs)`:
* `.ok (.lit (.nat n))` (in `op`'s domain) matches `.ok (.lit (.nat (op.apply a n)))`;
* `.trap` matches `.trap`;
* `.stuck` matches any target outcome;
* target `.resource` matches any source outcome. -/
private inductive AccRel (op : AssocOp) (a : Nat) : Result Val → Result Val → Prop
  | ok {n : Nat} : op.inDomain n →
      AccRel op a (.ok (.lit (.nat n))) (.ok (.lit (.nat (op.apply a n))))
  | trap : AccRel op a .trap .trap
  | stuck {r : Result Val} : AccRel op a .stuck r
  | resource {s : Result Val} (e : Sem.Resource) : AccRel op a s (.resource e)

private theorem accRel_id_refines {op : AssocOp} {r₁ r₂ : Result Val}
    (h : AccRel op op.idNat r₁ r₂) : Result.Refines Eq r₁ r₂ := by
  cases h with
  | ok hn => rw [op.apply_id_left hn]; exact .ok rfl
  | trap => exact .trap
  | stuck => exact .stuck
  | resource e => exact .resource e

private theorem accRel_mono_call {P : Program} {op : AssocOp} {a : Nat}
    {r₁ : Result Val} {k₁ k₂ : Nat} {g : FunId} {vs : List Val}
    (hle : k₁ ≤ k₂) (h : AccRel op a r₁ (evalCall P k₁ g vs)) :
    AccRel op a r₁ (evalCall P k₂ g vs) := by
  generalize hr : evalCall P k₁ g vs = r₂ at h
  cases h with
  | ok hn =>
    have hm : evalCall P k₂ g vs = evalCall P k₁ g vs := evalCall_mono P g vs hle (by simp [hr])
    rw [hm, hr]; exact .ok hn
  | trap =>
    have hm : evalCall P k₂ g vs = evalCall P k₁ g vs := evalCall_mono P g vs hle (by simp [hr])
    rw [hm, hr]; exact .trap
  | stuck => exact .stuck
  | resource e =>
    have hm : evalCall P k₂ g vs = evalCall P k₁ g vs := evalCall_mono P g vs hle (by simp [hr])
    rw [hm, hr]; exact .resource e

private theorem evalRhs_ne_resource {P : Program} {ρ : Env} {r : Rhs} {e : Sem.Resource} :
    evalRhs P ρ r ≠ .resource e := by
  cases r with
  | arg a => simp only [evalRhs]; cases a.eval ρ <;> simp [Result.ofOption]
  | ctor c as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => simp
    | some vs => dsimp only; split <;> simp
  | proj x c i =>
    simp only [evalRhs]
    cases ρ.get? x with
    | none => simp
    | some v =>
      dsimp only
      cases v.asCtor P.known with
      | none => simp
      | some p =>
        dsimp only
        split
        · cases p.2[i]? <;> simp [Result.ofOption]
        · simp
  | prim p as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => simp
    | some vs =>
      dsimp only; simp only [primResult]
      have harr : ∀ (lc : Option (CtorInfo × CtorInfo)), arrResult lc p vs ≠ .resource e := by
        intro lc; cases p with
        | arr aop => exact Src.ArrOp.eval_ne_resource _ aop vs e
        | _ => simp [arrResult]
      cases natArgs vs with
      | none => exact harr _
      | some ns =>
        dsimp only
        cases p.sem ns with
        | none => exact harr _
        | some pr =>
          cases pr with
          | nat _ => simp
          | bool b => dsimp only; cases boolVal P b <;> simp [Result.ofOption]
  | call _ _ => simp [evalRhs]

private theorem eval_ne_resource_ind (P : Program) (e : Sem.Resource) :
    ∀ k : Nat,
      (∀ g vs, evalCall P k g vs ≠ .resource e) ∧
      (∀ ρ J c, eval P k ρ J c ≠ .resource e) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    have hCall : ∀ g vs, evalCall P k g vs ≠ .resource e := by
      intro g vs
      simp only [evalCall]
      cases P.fun? g with
      | none => simp
      | some fd =>
        dsimp only; split
        · cases k with
          | zero => simp
          | succ k0 => exact (ihK k0 (Nat.lt_succ_self _)).2 _ [] fd.body
        · simp
    have hEval : ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry),
        c.size + jweight J ≤ m → eval P k ρ J c ≠ .resource e := by
      intro m; induction m with
      | zero => intro c _ _ hm; have := Code.size_pos c; omega
      | succ m ih =>
        intro c ρ J hm
        cases c with
        | bind x r k' =>
          cases r with
          | call g as =>
            simp only [eval]
            cases evalArgs ρ as with
            | none => simp
            | some vs =>
              dsimp only
              cases hce : evalCall P k g vs with
              | ok v => exact ih k' (ρ.insert x v) J (by simp [Code.size] at hm; omega)
              | resource e' =>
                intro heq; cases heq; exact hCall g vs hce
              | timeout | trap | stuck => simp
          | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
            all_goals
              simp only [eval]
              cases hre : evalRhs P ρ _ with
              | ok v => exact ih k' (ρ.insert x v) J (by simp [Code.size] at hm; omega)
              | resource e' =>
                intro heq; cases heq; exact evalRhs_ne_resource hre
              | timeout | trap | stuck => simp
        | jp j ps rec b k' =>
          simp only [eval]
          exact ih k' ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
            (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        | jmp j as =>
          simp only [eval]
          cases hl : lookupJ j J with
          | none => simp
          | some pair =>
            obtain ⟨en, rest⟩ := pair
            cases evalArgs ρ as with
            | none => simp
            | some vs =>
              dsimp only
              split
              · cases hch : en.charged with
                | true =>
                  simp only [↓reduceDIte]
                  cases k with
                  | zero => simp
                  | succ k0 => exact (ihK k0 (Nat.lt_succ_self _)).2 _ _ en.body
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceDIte]
                  have hw := lookupJ_weight j hl
                  exact ih en.body _ (en.after rest)
                    (by simp [Code.size, JEntry.weight, hch, JEntry.jweight_after] at hm hw ⊢; omega)
              · simp
        | case x alts d =>
          simp only [eval]
          cases ρ.get? x with
          | none => simp
          | some vx =>
            dsimp only
            cases vx.asCtor P.known with
            | none => simp
            | some kv =>
              dsimp only
              obtain ⟨key, _⟩ := kv
              have hAlts : ∀ (as' : List Alt), Code.altsSize as' + Code.optSize d + jweight J ≤ m →
                  evalAlts P k ρ J key as' d ≠ .resource e := by
                intro as'; induction as' with
                | nil =>
                  intro hsz; cases d with
                  | none => simp [evalAlts]
                  | some dc => simp only [evalAlts]; exact ih dc ρ J (by simp [Code.optSize] at hsz; omega)
                | cons alt rest ihA =>
                  cases alt with
                  | mk ak ab =>
                    intro hsz; simp only [evalAlts]; split
                    · exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega)
                    · exact ihA (by simp [Code.altsSize] at hsz; omega)
              exact hAlts alts (by simp [Code.size] at hm; omega)
        | ret a => simp only [eval]; cases a.eval ρ <;> simp [Result.ofOption]
        | tcall g as =>
          simp only [eval]; cases evalArgs ρ as with
          | none => simp
          | some vs => exact hCall g vs
        | trap => simp [eval]
    exact ⟨hCall, fun ρ J c => hEval (c.size + jweight J) c ρ J (Nat.le_refl _)⟩

private theorem evalCall_ne_resource {P : Program} {k : Nat} {g : FunId} {vs : List Val}
    {e : Sem.Resource} : evalCall P k g vs ≠ .resource e :=
  (eval_ne_resource_ind P e k).1 g vs

private theorem refines_mono_call {P : Program} {r₁ : Result Val}
    {k₁ k₂ : Nat} {g : FunId} {vs : List Val}
    (hle : k₁ ≤ k₂) (hr : r₁ ≠ .timeout) (h : Result.Refines Eq r₁ (evalCall P k₁ g vs)) :
    Result.Refines Eq r₁ (evalCall P k₂ g vs) := by
  generalize heq : evalCall P k₁ g vs = r₂ at h
  cases h with
  | ok hv =>
    have hm : evalCall P k₂ g vs = evalCall P k₁ g vs := evalCall_mono P g vs hle (by simp [heq])
    rw [hm, heq]; exact .ok hv
  | timeout => exact absurd rfl hr
  | trap =>
    have hm : evalCall P k₂ g vs = evalCall P k₁ g vs := evalCall_mono P g vs hle (by simp [heq])
    rw [hm, heq]; exact .trap
  | stuck => exact .stuck
  | resource e =>
    have hm : evalCall P k₂ g vs = evalCall P k₁ g vs := evalCall_mono P g vs hle (by simp [heq])
    rw [hm, heq]; exact .resource e

/-- Join-stack relation for identical code (non-transformed functions `g ≠ orig`). -/
private def IdJRel (e₁ e₂ : JEntry) : Prop :=
  e₂ = e₁

/-- Join-stack relation for `worker` (connecting original `J₁` with `rewriteTail`-transformed `J₂`). -/
private def AccJRel (f worker arity : Nat) (op : AssocOp) (base acc : Nat) (requireDom : Bool)
    (a : Nat) (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧
  e₂.charged = e₁.charged ∧
  e₂.params = e₁.params ∧
  e₂.isRec = e₁.isRec ∧
  maxCodeVar e₁.body < base ∧
  (∀ p ∈ e₁.params, p < base) ∧
  ∃ dv nv,
    checkReturnsInDomain f arity op (removeVars e₁.params dv) e₁.body = true ∧
    DomEnvOk op dv e₁.env ∧
    EnvAgreesLt base e₁.env e₂.env ∧
    e₂.env.get? acc = some (.lit (.nat a)) ∧
    base < nv ∧
    e₂.body = (rewriteTail f worker arity op acc requireDom (removeVars e₁.params dv) nv e₁.body).1

private theorem eval_id_forward (Q : Program) (spec : Spec) (k : Nat)
    (hCall : ∀ g vs, evalCall Q k g vs ≠ .timeout →
      Result.Refines Eq (evalCall Q k g vs) (evalCall (applySpec Q spec) (2 * k) g vs))
    (hSmall : ∀ k' < k, ∀ ρ J c, eval Q k' ρ J c ≠ .timeout →
      Result.Refines Eq (eval Q k' ρ J c) (eval (applySpec Q spec) (2 * k') ρ J c)) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      eval Q k ρ J c ≠ .timeout →
      Result.Refines Eq (eval Q k ρ J c) (eval (applySpec Q spec) (2 * k) ρ J c) := by
  intro m
  induction m with
  | zero => intro c _ _ hm; have := Code.size_pos c; omega
  | succ m ih =>
    intro c ρ J hm hne
    cases c with
    | bind x r k' =>
      cases r with
      | call g as =>
        simp only [eval] at hne ⊢
        cases hae : evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          simp only [hae] at hne ⊢
          have hcgNe : evalCall Q k g vs ≠ .timeout := by
            intro ht; rw [ht] at hne; exact hne rfl
          have hcg := hCall g vs hcgNe
          generalize hr1 : evalCall Q k g vs = r1 at hcg hne hcgNe ⊢
          generalize hr2 : evalCall (applySpec Q spec) (2 * k) g vs = r2 at hcg ⊢
          cases hcg with
          | ok heq =>
            subst heq
            exact ih k' (ρ.insert x _) J (by simp [Code.size] at hm; omega) hne
          | timeout => exact absurd rfl hcgNe
          | trap => exact .trap
          | stuck => exact .stuck
          | resource e => exact .resource e
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        all_goals
          simp only [eval, applySpec_evalRhs] at hne ⊢
          cases hre : evalRhs Q ρ _ with
          | ok v =>
            rw [hre] at hne; dsimp only at hne
            exact ih k' (ρ.insert x v) J (by simp [Code.size] at hm; omega) hne
          | timeout => rw [hre] at hne; exact absurd rfl hne
          | resource e => exact .resource e
          | trap => exact .trap
          | stuck => exact .stuck
    | jp j ps rec b k' =>
      simp only [eval] at hne ⊢
      exact ih k' ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hne
    | jmp j as =>
      simp only [eval] at hne ⊢
      cases hl : lookupJ j J with
      | none => exact .stuck
      | some pair =>
        obtain ⟨e, rest⟩ := pair
        rw [hl] at hne
        cases hae : evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          rw [hae] at hne; dsimp only at hne ⊢
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte] at hne ⊢
            cases hch : e.charged with
            | true =>
              simp only [hch, ↓reduceDIte] at hne ⊢
              cases k with
              | zero => exact absurd rfl hne
              | succ k0 =>
                have hsm := hSmall k0 (Nat.lt_succ_self _) (bindAll e.env e.params vs) (e.after rest) e.body hne
                have h2 : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
                rw [h2]
                dsimp only
                generalize h1 : eval Q k0 (bindAll e.env e.params vs) (e.after rest) e.body = r1 at hsm hne ⊢
                generalize h2' : eval (applySpec Q spec) (2 * k0) (bindAll e.env e.params vs) (e.after rest) e.body = r2 at hsm
                have hmono : r2 ≠ .timeout →
                    eval (applySpec Q spec) (2 * k0 + 1) (bindAll e.env e.params vs) (e.after rest) e.body = r2 := by
                  intro hnt
                  have hm' : eval (applySpec Q spec) (2 * k0 + 1) (bindAll e.env e.params vs) (e.after rest) e.body =
                      eval (applySpec Q spec) (2 * k0) (bindAll e.env e.params vs) (e.after rest) e.body :=
                    eval_mono (applySpec Q spec) (bindAll e.env e.params vs) (e.after rest) e.body
                      (Nat.le_succ (2 * k0)) (by dsimp only; rw [h2']; exact hnt)
                  rw [hm', h2']
                cases hsm with
                | ok heq =>
                  rw [hmono (by simp)]
                  exact .ok heq
                | timeout => simp [h1] at hne
                | trap =>
                  rw [hmono (by simp)]
                  exact .trap
                | stuck => exact .stuck
                | resource e' =>
                  rw [hmono (by simp)]
                  exact .resource e'
            | false =>
              simp only [hch, Bool.false_eq_true, ↓reduceDIte] at hne ⊢
              have hw := lookupJ_weight j hl
              exact ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hch, JEntry.jweight_after] at hm hw ⊢; omega) hne
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case x alts d =>
      simp only [eval, applySpec_known] at hne ⊢
      cases hx : ρ.get? x with
      | none => exact .stuck
      | some vx =>
        simp only [hx] at hne ⊢
        cases hct : vx.asCtor Q.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          simp only [hct] at hne ⊢
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              evalAlts Q k ρ J key as' d ≠ .timeout →
              Result.Refines Eq (evalAlts Q k ρ J key as' d)
                (evalAlts (applySpec Q spec) (2 * k) ρ J key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz hnea
              cases d with
              | none => simp only [evalAlts]; exact .stuck
              | some dc =>
                simp only [evalAlts] at hnea ⊢
                exact ih dc ρ J (by simp [Code.optSize] at hsz; omega) hnea
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz hnea
                simp only [evalAlts] at hnea ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnea ⊢
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega) hnea
                · simp only [hkeq, ↓reduceIte] at hnea ⊢
                  exact ihA (by simp [Code.altsSize] at hsz; omega) hnea
          exact hAlts alts (by simp [Code.size] at hm; omega) hne
    | ret a => simp only [eval]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [eval] at hne ⊢
      cases hae : evalArgs ρ as with
      | none => exact .stuck
      | some vs => simp only [hae] at hne ⊢; exact hCall g vs hne
    | trap => simp only [eval]; exact .trap

private theorem eval_worker_forward (Q : Program) (spec : Spec) (fd : Fun)
    (_hok : specOk Q spec = true)
    (_hfd : Q.fun? spec.orig = some fd)
    (k : Nat)
    (hOrigNoTrap : spec.mode ≠ .domSafe → ∀ k' vs, evalCall Q k' spec.orig vs ≠ .trap)
    (hOrigDom : ∀ k' vs v, evalCall Q k' spec.orig vs = .ok v →
      ∃ n, v = .lit (.nat n) ∧ spec.op.inDomain n)
    (hCallG : ∀ g vs, evalCall Q k g vs ≠ .timeout →
      Result.Refines Eq (evalCall Q k g vs) (evalCall (applySpec Q spec) (2 * k) g vs))
    (hCallW : ∀ vs a, spec.op.inDomain a → evalCall Q k spec.orig vs ≠ .timeout →
      AccRel spec.op a (evalCall Q k spec.orig vs)
        (evalCall (applySpec Q spec) (2 * k) spec.worker (vs ++ [.lit (.nat a)])))
    (hSmallW : ∀ k' < k, ∀ domVars nv a ρ₁ ρ₂ J₁ J₂ c,
      maxCodeVar c < workerBase fd →
      workerBase fd < nv →
      spec.op.inDomain a →
      checkReturnsInDomain spec.orig fd.params.length spec.op domVars c = true →
      DomEnvOk spec.op domVars ρ₁ →
      EnvAgreesLt (workerBase fd) ρ₁ ρ₂ →
      ρ₂.get? (workerBase fd) = some (.lit (.nat a)) →
      Forall2 (AccJRel spec.orig spec.worker fd.params.length spec.op (workerBase fd) (workerBase fd)
        (match spec.mode with | .domSafe => true | .decSafe _ => false) a) J₁ J₂ →
      eval Q k' ρ₁ J₁ c ≠ .timeout →
      AccRel spec.op a (eval Q k' ρ₁ J₁ c)
        (eval (applySpec Q spec) (2 * k') ρ₂ J₂
          (rewriteTail spec.orig spec.worker fd.params.length spec.op (workerBase fd)
            (match spec.mode with | .domSafe => true | .decSafe _ => false) domVars nv c).1)) :
    ∀ (m : Nat) (c : Code) (domVars : List Var) (nv a : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      maxCodeVar c < workerBase fd →
      workerBase fd < nv →
      spec.op.inDomain a →
      checkReturnsInDomain spec.orig fd.params.length spec.op domVars c = true →
      DomEnvOk spec.op domVars ρ₁ →
      EnvAgreesLt (workerBase fd) ρ₁ ρ₂ →
      ρ₂.get? (workerBase fd) = some (.lit (.nat a)) →
      Forall2 (AccJRel spec.orig spec.worker fd.params.length spec.op (workerBase fd) (workerBase fd)
        (match spec.mode with | .domSafe => true | .decSafe _ => false) a) J₁ J₂ →
      eval Q k ρ₁ J₁ c ≠ .timeout →
      AccRel spec.op a (eval Q k ρ₁ J₁ c)
        (eval (applySpec Q spec) (2 * k) ρ₂ J₂
          (rewriteTail spec.orig spec.worker fd.params.length spec.op (workerBase fd)
            (match spec.mode with | .domSafe => true | .decSafe _ => false) domVars nv c).1) := by
  let f := spec.orig
  let w := spec.worker
  let op := spec.op
  let arity := fd.params.length
  let base := workerBase fd
  let reqDom : Bool := match spec.mode with | .domSafe => true | .decSafe _ => false
  let Q' := applySpec Q spec
  intro m
  induction m with
  | zero => intro c _ _ _ _ _ _ _ hm; have := Code.size_pos c; omega
  | succ m ih =>
    intro c domVars nv a ρ₁ ρ₂ J₁ J₂ hm hmax hnv ha hchk hdom hag hacc hJ hne
    cases c with
    | ret arg =>
      simp only [checkReturnsInDomain] at hchk
      obtain ⟨n, harg1, hnDom⟩ := argInDomain_eval_exists hdom hchk
      have harg2 : arg.eval ρ₂ = some (.lit (.nat n)) := by
        rw [← envAgreesLt_arg hag hmax, harg1]
      simp only [eval, harg1, Result.ofOption]
      simp only [rewriteTail]
      split
      · next hid =>
        have hEq : arg = .lit (.nat op.idNat) := beq_iff_eq.mp hid
        subst hEq
        simp only [Arg.eval, Option.some.injEq, Val.lit.injEq, Lam.Lit.nat.injEq] at harg1
        subst harg1
        simp only [eval, Arg.eval, hacc, Result.ofOption]
        have hidR : op.apply a op.idNat = a := op.apply_id_right ha
        have hok : AccRel op a (.ok (.lit (.nat op.idNat))) (.ok (.lit (.nat (op.apply a op.idNat)))) :=
          .ok hnDom
        simpa [hidR] using hok
      · simp only [eval, evalRhs, evalArgs]
        rw [Arg.eval, hacc, harg2]
        dsimp only
        rw [primResult_assoc_apply ha hnDom]
        simp only [Arg.eval, nm_get?_insert_self, Result.ofOption]
        exact .ok hnDom
    | tcall g as =>
      simp only [checkReturnsInDomain, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨rfl, hlenA⟩ := hchk
      simp only [rewriteTail, beq_self_eq_true, hlenA, Bool.and_self, ↓reduceIte]
      simp only [eval] at hne ⊢
      cases hae : evalArgs ρ₁ as with
      | none => exact .stuck
      | some vs =>
        simp only [hae] at hne ⊢
        rw [evalArgs_append (by rw [← envAgreesLt_args hag hmax]; exact hae)
          (ws := [Val.lit (.nat a)]) (by simp [evalArgs, Arg.eval, hacc])]
        exact hCallW vs a ha hne
    | trap => simp only [rewriteTail, eval]; exact .trap
    | jmp j as =>
      simp only [rewriteTail, eval] at hne ⊢
      rcases forall2_lookupJ (fun _ _ h => h.1) (j := j) hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, heR, hrR⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        rw [← envAgreesLt_args hag hmax]
        cases hae : evalArgs ρ₁ as with
        | none => exact .stuck
        | some vs =>
          rw [h1, hae] at hne
          dsimp only at hne ⊢
          obtain ⟨hid, hch, hps, hrec, hmaxB, hpsLt, dv, nvJ, hdvC, hdvE, hagE, haccE, hnvJ, hbodyE⟩ := heR
          rw [hps]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte] at hne ⊢
            have hagB : EnvAgreesLt base (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs) :=
              envAgreesLt_bindAll hagE
            have haccB : (bindAll e₂.env e₁.params vs).get? base = some (.lit (.nat a)) := by
              rw [bindAll_preserve_ge hpsLt base (Nat.le_refl _), haccE]
            have hdomB : DomEnvOk op (removeVars e₁.params dv) (bindAll e₁.env e₁.params vs) :=
              domEnvOk_removeVars hdvE
            have hJafter : Forall2 (AccJRel f w arity op base base reqDom a)
                (e₁.after r₁) (e₂.after r₂) := by
              unfold JEntry.after; rw [hrec]
              split
              · exact .cons ⟨hid, rfl, hps, rfl, hmaxB, hpsLt, dv, nvJ, hdvC, hdvE, hagE, haccE, hnvJ, hbodyE⟩ hrR
              · exact hrR
            rw [hch]
            cases hch1 : e₁.charged with
            | true =>
              simp only [hch1, ↓reduceDIte] at hne ⊢
              cases k with
              | zero => exact absurd rfl hne
              | succ k0 =>
                have hsm := hSmallW k0 (Nat.lt_succ_self _) (removeVars e₁.params dv) nvJ a
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) e₁.body hmaxB hnvJ ha hdvC hdomB hagB haccB hJafter hne
                rw [hbodyE]
                have h2k : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
                rw [h2k]
                dsimp only
                generalize hr1 : eval Q k0 (bindAll e₁.env e₁.params vs) (e₁.after r₁) e₁.body = rv1 at hsm ⊢
                generalize hr2 : eval Q' (2 * k0) (bindAll e₂.env e₁.params vs) (e₂.after r₂)
                    (rewriteTail f w arity op base reqDom (removeVars e₁.params dv) nvJ e₁.body).1 = rv2 at hsm
                have hmono : rv2 ≠ .timeout →
                    eval Q' (2 * k0 + 1) (bindAll e₂.env e₁.params vs) (e₂.after r₂)
                      (rewriteTail f w arity op base reqDom (removeVars e₁.params dv) nvJ e₁.body).1 = rv2 := by
                  intro hnt
                  have hm' := eval_mono Q' (bindAll e₂.env e₁.params vs) (e₂.after r₂)
                    (rewriteTail f w arity op base reqDom (removeVars e₁.params dv) nvJ e₁.body).1
                    (Nat.le_succ (2 * k0)) (by dsimp only; rw [hr2]; exact hnt)
                  exact hm'.trans hr2
                cases hsm with
                | ok hn => rw [hmono (by simp)]; exact .ok hn
                | trap => rw [hmono (by simp)]; exact .trap
                | stuck => exact .stuck
                | resource e => rw [hmono (by simp)]; exact .resource e
            | false =>
              simp only [hch1, Bool.false_eq_true, ↓reduceDIte] at hne ⊢
              rw [hbodyE]
              have hw := lookupJ_weight j h1
              exact ih e₁.body (removeVars e₁.params dv) nvJ a
                (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                (e₁.after r₁) (e₂.after r₂)
                (by simp [Code.size, JEntry.weight, hch1, JEntry.jweight_after] at hm hw ⊢; omega)
                hmaxB hnvJ ha hdvC hdomB hagB haccB hJafter hne
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | jp j ps rec b k' =>
      simp only [checkReturnsInDomain, Bool.and_eq_true] at hchk
      simp only [maxCodeVar] at hmax
      have hpsLt : ∀ p ∈ ps, p < base := fun p hp =>
        Nat.lt_of_le_of_lt (foldl_max_mem (acc := 0) hp) (by omega)
      have hmaxB : maxCodeVar b < base := by dsimp only [base]; omega
      simp only [rewriteTail, eval] at hne ⊢
      let resB := rewriteTail f w arity op base reqDom (removeVars ps domVars) nv b
      have hnv1 : base < resB.2.1 :=
        Nat.lt_of_lt_of_le hnv (rewriteTail_nv_le f w arity op base reqDom (removeVars ps domVars) nv b)
      have hJ' : Forall2 (AccJRel f w arity op base base reqDom a)
          ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁)
          ({ id := j, charged := false, env := ρ₂, params := ps, body := resB.1, isRec := rec } :: J₂) :=
        .cons ⟨rfl, rfl, rfl, rfl, hmaxB, hpsLt, domVars, nv, hchk.1, hdom, hag, hacc, hnv, rfl⟩ hJ
      exact ih k' domVars resB.2.1 a ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        (by omega) hnv1 ha hchk.2 hdom hag hacc hJ' hne
    | case x alts d =>
      simp only [checkReturnsInDomain, Bool.and_eq_true] at hchk
      simp only [maxCodeVar] at hmax
      simp only [rewriteTail, eval, applySpec_known] at hne ⊢
      rw [← hag x (by omega)]
      cases hx : ρ₁.get? x with
      | none => exact .stuck
      | some vx =>
        simp only [hx] at hne ⊢
        cases hct : vx.asCtor Q.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          simp only [hct] at hne ⊢
          have hAlts : ∀ (as' : List Alt) (nvA : Nat),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              maxAltsVar as' < base →
              base < nvA →
              checkReturnsInDomainAlts f arity op domVars as' = true →
              evalAlts Q k ρ₁ J₁ key as' d ≠ .timeout →
              AccRel op a (evalAlts Q k ρ₁ J₁ key as' d)
                (evalAlts Q' (2 * k) ρ₂ J₂ key
                  (rewriteTailAlts f w arity op base reqDom domVars nvA as').1
                  (rewriteTailOpt f w arity op base reqDom domVars
                    (rewriteTailAlts f w arity op base reqDom domVars nvA as').2.1 d).1) := by
            intro as'; induction as' with
            | nil =>
              intro nvA hsz _ hnvA _ hnea
              cases d with
              | none => simp only [rewriteTailAlts, rewriteTailOpt, evalAlts]; exact .stuck
              | some dc =>
                simp only [maxOptVar] at hmax
                simp only [rewriteTailAlts, rewriteTailOpt, evalAlts] at hnea ⊢
                exact ih dc domVars nvA a ρ₁ ρ₂ J₁ J₂
                  (by simp [Code.optSize] at hsz; omega) (by omega) hnvA ha hchk.2 hdom hag hacc hJ hnea
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro nvA hsz hmaxA hnvA hca hnea
                simp only [maxAltsVar] at hmaxA
                simp only [checkReturnsInDomainAlts, Bool.and_eq_true] at hca
                simp only [rewriteTailAlts, evalAlts] at hnea ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnea ⊢
                  exact ih ab domVars nvA a ρ₁ ρ₂ J₁ J₂
                    (by simp [Code.altsSize] at hsz; omega) (by omega) hnvA ha hca.1 hdom hag hacc hJ hnea
                · simp only [hkeq, ↓reduceIte] at hnea ⊢
                  have hnvNext : base < (rewriteTail f w arity op base reqDom domVars nvA ab).2.1 :=
                    Nat.lt_of_lt_of_le hnvA (rewriteTail_nv_le f w arity op base reqDom domVars nvA ab)
                  exact ihA _ (by simp [Code.altsSize] at hsz; omega) (by omega) hnvNext hca.2 hnea
          exact hAlts alts nv (by simp [Code.size] at hm; omega) (by omega) hnv hchk.1 hne
    | bind r1 rhs k' =>
      simp only [maxCodeVar] at hmax
      cases rhs with
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        all_goals
          simp only [rewriteTail, eval, applySpec_evalRhs] at hne ⊢
          rw [← envAgreesLt_rhs hag (by omega)]
          cases hre : evalRhs Q ρ₁ _ with
          | ok vr =>
            rw [hre] at hne
            have hdom' := nextDomVars_evalRhs (f := f) (x := r1) hdom (fun _ _ h => by cases h) hre
            have hacc' : (ρ₂.insert r1 vr).get? base = some (.lit (.nat a)) := by
              rw [nm_get?_insert_ne (by omega), hacc]
            exact ih k' _ nv a (ρ₁.insert r1 vr) (ρ₂.insert r1 vr) J₁ J₂
              (by simp [Code.size] at hm; omega) (by omega) hnv ha hchk hdom'
              (envAgreesLt_insert hag) hacc' hJ hne
          | timeout => rw [hre] at hne; exact absurd rfl hne
          | resource e => exact absurd hre evalRhs_ne_resource
          | trap => exact .trap
          | stuck => exact .stuck
      | call g1 args1 =>
        simp only [maxRhsVar] at hmax
        dsimp only [rewriteTail]
        split
        · rename_i hself1
          have ⟨hg1, hlen1⟩ : g1 = f ∧ args1.length = arity := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hself1; exact hself1
          subst hg1
          split
          · rename_i resD hdm
            -- Pattern B: double self-call!
            cases k' with
            | bind r2 rhs2 k2 =>
              cases rhs2 with
              | call g2 args2 =>
                dsimp only at hdm
                split at hdm
                · next hcond2 =>
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond2
                  obtain ⟨⟨⟨hg2, hlen2⟩, hr12⟩, hnotA2⟩ := hcond2
                  subst g2
                  cases hp : peelAssocChain op r2 k2 with
                  | none => rw [hp] at hdm; cases hdm
                  | some pr =>
                    obtain ⟨pre2, es2⟩ := pr
                    rw [hp] at hdm
                    cases pre2 with
                    | cons _ _ => cases hdm
                    | nil =>
                      dsimp only at hdm
                      cases hex : extractSingleVar r1 es2 with
                      | none => rw [hex] at hdm; cases hdm
                      | some rest =>
                        rw [hex] at hdm; dsimp only at hdm
                        by_cases hokD : (!reqDom || rest.all (op.argInDomain domVars)) = true
                        · dsimp only [reqDom, op] at hokD
                          simp only [hokD, ↓reduceIte, Option.some.injEq] at hdm
                          subst hdm
                          simp only [maxCodeVar, maxRhsVar] at hmax
                          obtain ⟨xs, ys, hesEq, hrestEq, hnotRest⟩ := extractSingleVar_spec hex
                          have hmaxEs : maxArgsVar es2 < base :=
                            (peelAssocChain_max (B := base) hp (by omega)).2
                          have hmaxRest : maxArgsVar rest < base := by
                            have hmemMax : ∀ {x : Arg} {ys : List Arg}, x ∈ ys → maxArgVar x ≤ maxArgsVar ys := by
                              intro x ys; induction ys with
                              | nil => intro h; cases h
                              | cons b btl ihB =>
                                intro hm; simp only [maxArgsVar]
                                rcases List.mem_cons.mp hm with rfl | hm2
                                · exact Nat.le_max_left _ _
                                · exact Nat.le_trans (ihB hm2) (Nat.le_max_right _ _)
                            have hsub : ∀ {as bs : List Arg}, (∀ a ∈ as, a ∈ bs) → maxArgsVar as ≤ maxArgsVar bs := by
                              intro as bs hmem; induction as with
                              | nil => exact Nat.zero_le _
                              | cons a tl ihS =>
                                simp only [maxArgsVar]
                                exact Nat.max_le.mpr ⟨hmemMax (hmem a (List.mem_cons_self ..)),
                                  ihS fun z hz => hmem z (List.mem_cons_of_mem _ hz)⟩
                            exact Nat.lt_of_le_of_lt (hsub (by
                              intro z hz; rw [hesEq]; rw [hrestEq] at hz
                              rcases List.mem_append.mp hz with h1 | h2
                              · exact List.mem_append_left _ h1
                              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))) hmaxEs
                          simp only [eval] at hne ⊢
                          cases ha1 : evalArgs ρ₁ args1 with
                          | none => exact .stuck
                          | some vs1 =>
                            simp only [ha1] at hne ⊢
                            cases hc1 : evalCall Q k f vs1 with
                            | timeout => rw [hc1] at hne; exact absurd rfl hne
                            | stuck => exact .stuck
                            | resource e => exact absurd hc1 evalCall_ne_resource
                            | trap =>
                              cases hmode : spec.mode with
                              | decSafe decIdx => exact absurd hc1 (hOrigNoTrap (by simp [hmode]) k vs1)
                              | domSafe =>
                                simp only [hmode, Bool.not_true, Bool.false_or] at hokD
                                obtain ⟨nsR, hnsR, hdomR⟩ := argsInDomain_eval_exists hdom hokD
                                have hnsR2 : evalArgs ρ₂ rest = some (nsR.map fun m => Val.lit (.nat m)) := by
                                  rw [← envAgreesLt_args hag hmaxRest, hnsR]
                                obtain ⟨ρ₂', acc0, nv0, hnv0, hacc0, hag', hget0, _, hfold⟩ :=
                                  eval_foldAcc Q' (2 * k) op base J₂ rest nsR base nv a ρ₂ _
                                    hnv hnv hmaxRest ha hacc hnsR2 hdomR
                                rw [hfold]
                                simp only [eval]
                                rw [evalArgs_append (by rw [← envAgreesLt_args (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)]; exact ha1)
                                  (ws := [Val.lit (.nat (foldApply op a nsR))]) (by simp [evalArgs, Arg.eval, hget0])]
                                dsimp only
                                have hw1 := hCallW vs1 (foldApply op a nsR) (foldApply_inDomain ha hdomR)
                                  (by change evalCall Q k f vs1 ≠ _; simp [hc1])
                                rw [hc1] at hw1
                                generalize hcw1 : evalCall Q' (2 * k) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) = rw1 at hw1 ⊢
                                cases hw1 with
                                | trap => exact .trap
                                | resource e => exact .resource e
                            | ok v1 =>
                              rw [hc1] at hne; dsimp only at hne ⊢
                              obtain ⟨n1, rfl, hn1Dom⟩ := hOrigDom k vs1 v1 hc1
                              rw [evalArgs_insert_of_not_has hnotA2] at hne ⊢
                              cases ha2 : evalArgs ρ₁ args2 with
                              | none => exact .stuck
                              | some vs2 =>
                                simp only [ha2] at hne ⊢
                                cases hc2 : evalCall Q k f vs2 with
                                | timeout => rw [hc2] at hne; exact absurd rfl hne
                                | stuck => exact .stuck
                                | resource e => exact absurd hc2 evalCall_ne_resource
                                | trap =>
                                  cases hmode : spec.mode with
                                  | decSafe decIdx => exact absurd hc2 (hOrigNoTrap (by simp [hmode]) k vs2)
                                  | domSafe =>
                                    simp only [hmode, Bool.not_true, Bool.false_or] at hokD
                                    obtain ⟨nsR, hnsR, hdomR⟩ := argsInDomain_eval_exists hdom hokD
                                    have hnsR2 : evalArgs ρ₂ rest = some (nsR.map fun m => Val.lit (.nat m)) := by
                                      rw [← envAgreesLt_args hag hmaxRest, hnsR]
                                    obtain ⟨ρ₂', acc0, nv0, hnv0, hacc0, hag', hget0, _, hfold⟩ :=
                                      eval_foldAcc Q' (2 * k) op base J₂ rest nsR base nv a ρ₂ _
                                        hnv hnv hmaxRest ha hacc hnsR2 hdomR
                                    rw [hfold]
                                    simp only [eval]
                                    rw [evalArgs_append (by rw [← envAgreesLt_args (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)]; exact ha1)
                                      (ws := [Val.lit (.nat (foldApply op a nsR))]) (by simp [evalArgs, Arg.eval, hget0])]
                                    dsimp only
                                    have hw1 := hCallW vs1 (foldApply op a nsR) (foldApply_inDomain ha hdomR)
                                      (by change evalCall Q k f vs1 ≠ _; simp [hc1])
                                    rw [hc1] at hw1
                                    generalize hcw1 : evalCall Q' (2 * k) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) = rw1 at hw1 ⊢
                                    cases hw1 with
                                    | resource e => exact .resource e
                                    | ok _ =>
                                      dsimp only
                                      have hag'' : EnvAgreesLt base ρ₁ (ρ₂'.insert nv0 (.lit (.nat (op.apply (foldApply op a nsR) n1)))) :=
                                        envAgreesLt_insert_ge (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)
                                      rw [evalArgs_append (by rw [← envAgreesLt_args hag'' (by omega)]; exact ha2)
                                        (ws := [Val.lit (.nat (op.apply (foldApply op a nsR) n1))])
                                        (by simp [evalArgs, Arg.eval, nm_get?_insert_self, op])]
                                      dsimp only
                                      have hw2 := hCallW vs2 (op.apply (foldApply op a nsR) n1)
                                        (op.apply_inDomain (foldApply_inDomain ha hdomR) hn1Dom)
                                        (by change evalCall Q k f vs2 ≠ _; simp [hc2])
                                      rw [hc2] at hw2
                                      generalize hcw2 : evalCall Q' (2 * k) w (vs2 ++ [.lit (.nat (op.apply (foldApply op a nsR) n1))]) = rw2 at hw2 ⊢
                                      cases hw2 with
                                      | trap => exact .trap
                                      | resource e => exact .resource e
                                | ok v2 =>
                                  rw [hc2] at hne; dsimp only at hne ⊢
                                  obtain ⟨n2, rfl, hn2Dom⟩ := hOrigDom k vs2 v2 hc2
                                  rcases peelAssocChain_eval_ok_or_stuck Q k op J₁ k2 r2
                                    ((ρ₁.insert r1 (.lit (.nat n1))).insert r2 (.lit (.nat n2))) [] es2
                                    hp with hs | ⟨vres, hokV⟩
                                  · rw [hs]; exact .stuck
                                  · rw [hokV]
                                    have hco2 : peelCombineOnly op r2 k2 = some es2 := by
                                      unfold peelAssocChain at hp
                                      cases hco' : peelCombineOnly op r2 k2 with
                                      | some es0 =>
                                        rw [hco'] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
                                        rw [hp.2]
                                      | none =>
                                        rw [hco'] at hp
                                        cases k2 with
                                        | bind z r kC =>
                                          dsimp only at hp
                                          split at hp
                                          · cases hrr : peelAssocChain op r2 kC with
                                            | none => rw [hrr] at hp; cases hp
                                            | some p' => rw [hrr] at hp; simp at hp
                                          · cases hp
                                        | _ => cases hp
                                    obtain ⟨nsE, hnsE', hdomNsE, hvEq'⟩ :=
                                      peelCombineOnly_eval_ok Q k op J₁ k2 r2
                                        (ρ₁.insert r1 (.lit (.nat n1)))
                                        ((ρ₁.insert r1 (.lit (.nat n1))).insert r2 (.lit (.nat n2)))
                                        es2 n2 vres hco2
                                        (fun y hy _ => nm_get?_insert_ne hy)
                                        (nm_get?_insert_self _ _ _) hn2Dom hokV
                                    rw [hesEq] at hnsE'
                                    obtain ⟨vsX, vsY, hvsX, hvsY, hmapEq⟩ := evalArgs_append_some hnsE'
                                    simp only [evalArgs, Arg.eval, nm_get?_insert_self] at hvsY
                                    cases hvsY' : evalArgs (ρ₁.insert r1 (.lit (.nat n1))) ys with
                                    | none => simp [hvsY'] at hvsY
                                    | some vsYt =>
                                      simp only [hvsY', Option.some.injEq] at hvsY
                                      subst hvsY
                                      have hsplit : ∃ nsX nsY, nsE = nsX ++ n1 :: nsY ∧
                                          vsX = nsX.map (fun m => .lit (.nat m)) ∧
                                          vsYt = nsY.map (fun m => .lit (.nat m)) := by
                                        have hmap : ∀ {l : List Nat} {a1 a2 : List Val},
                                            l.map (fun m => Val.lit (.nat m)) = a1 ++ Val.lit (.nat n1) :: a2 →
                                            ∃ l1 l2, l = l1 ++ n1 :: l2 ∧
                                              a1 = l1.map (fun m => .lit (.nat m)) ∧
                                              a2 = l2.map (fun m => .lit (.nat m)) := by
                                          intro l; induction l with
                                          | nil => intro a1 a2 he; cases a1 <;> simp at he
                                          | cons m ms ihM =>
                                            intro a1 a2 he
                                            cases a1 with
                                            | nil =>
                                              simp only [List.nil_append, List.map_cons, List.cons.injEq,
                                                Val.lit.injEq, Lam.Lit.nat.injEq] at he
                                              exact ⟨[], ms, by simp [he.1], rfl, he.2.symm⟩
                                            | cons u us =>
                                              simp only [List.cons_append, List.map_cons, List.cons.injEq] at he
                                              obtain ⟨l1, l2, hl, h1, h2⟩ := ihM he.2
                                              exact ⟨m :: l1, l2, by simp [hl], by simp [he.1, h1], h2⟩
                                        exact hmap hmapEq
                                      obtain ⟨nsX, nsY, hnsSplit, hvsXEq, hvsYtEq⟩ := hsplit
                                      have hnotRestB : argsHas r1 rest = false := by
                                        simpa using hnotRest
                                      have hrestEval1 : evalArgs ρ₁ rest =
                                          some ((nsX ++ nsY).map fun m => .lit (.nat m)) := by
                                        rw [← evalArgs_insert_of_not_has (v := .lit (.nat n1)) hnotRestB, hrestEq]
                                        rw [evalArgs_append hvsX hvsY', hvsXEq, hvsYtEq, List.map_append]
                                      have hrestEval2 : evalArgs ρ₂ rest =
                                          some ((nsX ++ nsY).map fun m => .lit (.nat m)) := by
                                        rw [← envAgreesLt_args hag hmaxRest, hrestEval1]
                                      have hdomRest : ∀ m ∈ nsX ++ nsY, op.inDomain m := by
                                        intro m hm; apply hdomNsE; rw [hnsSplit]
                                        rcases List.mem_append.mp hm with h1 | h2
                                        · exact List.mem_append_left _ h1
                                        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
                                      obtain ⟨ρ₂', acc0, nv0, hnv0, hacc0, hag', hget0, _, hfold⟩ :=
                                        eval_foldAcc Q' (2 * k) op base J₂ rest (nsX ++ nsY) base nv a ρ₂ _
                                          hnv hnv hmaxRest ha hacc hrestEval2 hdomRest
                                      rw [hfold]
                                      simp only [eval]
                                      rw [evalArgs_append (by rw [← envAgreesLt_args (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)]; exact ha1)
                                        (ws := [Val.lit (.nat (foldApply op a (nsX ++ nsY)))]) (by simp [evalArgs, Arg.eval, hget0])]
                                      dsimp only
                                      have hw1 := hCallW vs1 (foldApply op a (nsX ++ nsY)) (foldApply_inDomain ha hdomRest)
                                        (by change evalCall Q k f vs1 ≠ _; simp [hc1])
                                      rw [hc1] at hw1
                                      generalize hcw1 : evalCall Q' (2 * k) w (vs1 ++ [.lit (.nat (foldApply op a (nsX ++ nsY)))]) = rw1 at hw1 ⊢
                                      cases hw1 with
                                      | resource e => exact .resource e
                                      | ok _ =>
                                        dsimp only
                                        have hag'' : EnvAgreesLt base ρ₁ (ρ₂'.insert nv0 (.lit (.nat (op.apply (foldApply op a (nsX ++ nsY)) n1)))) :=
                                          envAgreesLt_insert_ge (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)
                                        rw [evalArgs_append (by rw [← envAgreesLt_args hag'' (by omega)]; exact ha2)
                                          (ws := [Val.lit (.nat (op.apply (foldApply op a (nsX ++ nsY)) n1))])
                                          (by simp [evalArgs, Arg.eval, nm_get?_insert_self, op])]
                                        dsimp only
                                        have hw2 := hCallW vs2 (op.apply (foldApply op a (nsX ++ nsY)) n1)
                                          (op.apply_inDomain (foldApply_inDomain ha hdomRest) hn1Dom)
                                          (by change evalCall Q k f vs2 ≠ _; simp [hc2])
                                        rw [hc2] at hw2
                                        generalize hcw2 : evalCall Q' (2 * k) w (vs2 ++ [.lit (.nat (op.apply (foldApply op a (nsX ++ nsY)) n1))]) = rw2 at hw2 ⊢
                                        cases hw2 with
                                        | resource e => exact .resource e
                                        | ok _ =>
                                          rw [hvEq', hnsSplit]
                                          rw [← foldApply_extract op a n1 n2 nsX nsY]
                                          exact .ok (foldApply_inDomain hn2Dom (by rw [← hnsSplit]; exact hdomNsE))
                        · dsimp only [reqDom, op] at hokD; simp [hokD] at hdm
                · cases hdm
              | _ => cases hdm
            | _ => cases hdm
          · split
            · rename_i _ resS hsm
              -- Pattern A: single tail-modulo-assoc self-call!
              cases hp : peelAssocChain op r1 k' with
              | none => rw [hp] at hsm; cases hsm
              | some pr =>
                obtain ⟨pre, es⟩ := pr
                rw [hp] at hsm; dsimp only at hsm
                by_cases hokS : (!es.isEmpty && pre.all (fun (z, _) => !argsHas z args1) &&
                    (!reqDom || (pre.isEmpty && es.all (op.argInDomain domVars)))) = true
                · dsimp only [reqDom, op] at hokS
                  simp only [hokS, ↓reduceIte, Option.some.injEq] at hsm; subst hsm
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hokS
                  obtain ⟨⟨_, hnoSh⟩, hdomCond⟩ := hokS
                  have hmaxEs : maxArgsVar es < base := (peelAssocChain_max (B := base) hp (by omega)).2
                  simp only [eval] at hne ⊢
                  cases ha1 : evalArgs ρ₁ args1 with
                  | none => exact .stuck
                  | some vs1 =>
                    simp only [ha1] at hne ⊢
                    cases hc1 : evalCall Q k f vs1 with
                    | timeout => rw [hc1] at hne; exact absurd rfl hne
                    | stuck => exact .stuck
                    | resource e => exact absurd hc1 evalCall_ne_resource
                    | trap =>
                      cases hmode : spec.mode with
                      | decSafe decIdx => exact absurd hc1 (hOrigNoTrap (by simp [hmode]) k vs1)
                      | domSafe =>
                        simp only [hmode, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                          List.isEmpty_iff] at hdomCond
                        obtain ⟨hpreNil, hdomEs⟩ := hdomCond
                        subst hpreNil
                        obtain ⟨nsE, hnsE, hdomNsE⟩ := argsInDomain_eval_exists hdom hdomEs
                        have hnsE2 : evalArgs ρ₂ es = some (nsE.map fun m => Val.lit (.nat m)) := by
                          rw [← envAgreesLt_args hag hmaxEs, hnsE]
                        obtain ⟨ρ₂', acc', nv', _, _, hag', hget', _, hfold⟩ :=
                          eval_foldAcc Q' (2 * k) op base J₂ es nsE base nv a ρ₂ _
                            hnv hnv hmaxEs ha hacc hnsE2 hdomNsE
                        simp only [wrapBinds]
                        rw [hfold]
                        simp only [eval]
                        rw [evalArgs_append (by rw [← envAgreesLt_args (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)]; exact ha1)
                          (ws := [Val.lit (.nat (foldApply op a nsE))]) (by simp [evalArgs, Arg.eval, hget'])]
                        dsimp only
                        have hw1 := hCallW vs1 (foldApply op a nsE) (foldApply_inDomain ha hdomNsE)
                          (by change evalCall Q k f vs1 ≠ _; simp [hc1])
                        rw [hc1] at hw1
                        generalize hcw1 : evalCall Q' (2 * k) w (vs1 ++ [.lit (.nat (foldApply op a nsE))]) = rw1 at hw1 ⊢
                        cases hw1 with
                        | trap => exact .trap
                        | resource e => exact .resource e
                    | ok v1 =>
                      rw [hc1] at hne; dsimp only at hne ⊢
                      obtain ⟨n1, rfl, hn1Dom⟩ := hOrigDom k vs1 v1 hc1
                      rcases peelAssocChain_eval_ok_or_stuck Q k op J₁ k' r1
                        (ρ₁.insert r1 (.lit (.nat n1))) pre es hp with hs | ⟨vres, hokV⟩
                      · rw [hs]; exact .stuck
                      · rw [hokV]
                        obtain ⟨ρ₁', ρ₂', ns, hag', hargsEq, hacc', hnsE, hdomNs, hvEq, hwrap⟩ :=
                          eval_peelAssocChain_pre Q spec k (2 * k) op base base J₁ J₂ k' r1 pre es args1
                            ρ₁ (ρ₁.insert r1 (.lit (.nat n1))) ρ₂ n1 vres _
                            hp hnoSh (by omega) rfl (fun y hy => nm_get?_insert_ne hy) (nm_get?_insert_self _ _ _)
                            hag hn1Dom hokV
                        have hnsE2 : evalArgs ρ₂' es = some (ns.map fun m => Val.lit (.nat m)) := by
                          rw [← envAgreesLt_args hag' hmaxEs, hnsE]
                        obtain ⟨ρ₂'', acc', nv', _, _, hag'', hget', _, hfold⟩ :=
                          eval_foldAcc Q' (2 * k) op base J₂ es ns base nv a ρ₂' _
                            hnv hnv hmaxEs ha (hacc'.trans hacc) hnsE2 hdomNs
                        rw [hwrap, hfold]
                        simp only [eval]
                        have hargs2 : evalArgs ρ₂'' args1 = some vs1 := by
                          rw [← envAgreesLt_args (fun y hy => (hag' y hy).trans (hag'' y hy)) (by omega),
                            hargsEq, ha1]
                        rw [evalArgs_append hargs2 (ws := [Val.lit (.nat (foldApply op a ns))])
                          (by simp [evalArgs, Arg.eval, hget'])]
                        dsimp only
                        have hw1 := hCallW vs1 (foldApply op a ns) (foldApply_inDomain ha hdomNs)
                          (by change evalCall Q k f vs1 ≠ _; simp [hc1])
                        rw [hc1] at hw1
                        generalize hcw1 : evalCall Q' (2 * k) w (vs1 ++ [.lit (.nat (foldApply op a ns))]) = rw1 at hw1 ⊢
                        cases hw1 with
                        | resource e => exact .resource e
                        | ok _ =>
                          rw [hvEq]
                          have halg : op.apply (foldApply op a ns) n1 = op.apply a (foldApply op n1 ns) := by
                            rw [foldApply_assoc, op.apply_comm a n1, ← foldApply_assoc, op.apply_comm]
                          rw [halg]
                          exact .ok (foldApply_inDomain hn1Dom hdomNs)
                · dsimp only [reqDom, op] at hokS; simp [hokS] at hsm
            · -- Remaining non-tail self-call: calls `worker (args1 ++ [.lit (.nat op.idNat)])` directly
              simp only [eval] at hne ⊢
              cases ha1 : evalArgs ρ₁ args1 with
              | none => exact .stuck
              | some vs1 =>
                simp only [ha1] at hne ⊢
                rw [evalArgs_append (by rw [← envAgreesLt_args hag (by omega)]; exact ha1)
                  (ws := [Val.lit (.nat op.idNat)]) rfl]
                dsimp only
                have hc1Ne : evalCall Q k f vs1 ≠ .timeout := by
                  intro ht; rw [ht] at hne; exact hne rfl
                have hw1 := hCallW vs1 op.idNat op.idNat_inDomain hc1Ne
                generalize hcw1 : evalCall Q k f vs1 = rv1 at hw1 hne hc1Ne ⊢
                generalize hcw2 : evalCall Q' (2 * k) w (vs1 ++ [.lit (.nat op.idNat)]) = rv2 at hw1 ⊢
                cases hw1 with
                | ok hn1 =>
                  rename_i n1
                  dsimp only at hne ⊢
                  rw [op.apply_id_left hn1]
                  have hdom' := nextDomVars_call_ok (f := f) (g := f) (x := r1) (as := args1) hdom
                    (fun _ => ⟨n1, rfl, hn1⟩)
                  have hacc' : (ρ₂.insert r1 (.lit (.nat n1))).get? base = some (.lit (.nat a)) := by
                    rw [nm_get?_insert_ne (by omega), hacc]
                  exact ih k' _ nv a (ρ₁.insert r1 _) (ρ₂.insert r1 _) J₁ J₂
                    (by simp [Code.size] at hm; omega) (by omega) hnv ha hchk hdom'
                    (envAgreesLt_insert hag) hacc' hJ hne
                | trap => exact .trap
                | stuck => exact .stuck
                | resource e => exact .resource e
        · -- Non-self call (or wrong arity)
          simp only [eval] at hne ⊢
          rw [← envAgreesLt_args hag (by omega)]
          cases ha1 : evalArgs ρ₁ args1 with
          | none => exact .stuck
          | some vs1 =>
            simp only [ha1] at hne ⊢
            have hc1Ne : evalCall Q k g1 vs1 ≠ .timeout := by
              intro ht; rw [ht] at hne; exact hne rfl
            have hcg := hCallG g1 vs1 hc1Ne
            generalize hcg1 : evalCall Q k g1 vs1 = rv1 at hcg hne hc1Ne ⊢
            generalize hcg2 : evalCall Q' (2 * k) g1 vs1 = rv2 at hcg ⊢
            cases hcg with
            | ok heq =>
              subst heq
              rename_i v1
              dsimp only at hne ⊢
              have hdom' := nextDomVars_call_ok (f := f) (g := g1) (x := r1) (as := args1) hdom
                (fun hgf => hOrigDom k vs1 v1 (by have : evalCall Q k f vs1 = .ok v1 := by rw [← hgf]; exact hcg1
                                                  exact this))
              have hacc' : (ρ₂.insert r1 v1).get? base = some (.lit (.nat a)) := by
                rw [nm_get?_insert_ne (by omega), hacc]
              exact ih k' _ nv a (ρ₁.insert r1 v1) (ρ₂.insert r1 v1) J₁ J₂
                (by simp [Code.size] at hm; omega) (by omega) hnv ha hchk hdom'
                (envAgreesLt_insert hag) hacc' hJ hne
            | timeout => exact absurd rfl hc1Ne
            | trap => exact .trap
            | stuck => exact .stuck
            | resource e => exact .resource e

/-! ## Extracting invariants from `specOk` and proving `applySpec_forward` -/

private theorem specOk_parts {Q : Program} {spec : Spec} (hok : specOk Q spec = true) :
    spec.orig < Q.size ∧
    spec.worker = Q.size ∧
    Q.fun? spec.worker = none ∧
    ∃ fd, Q.fun? spec.orig = some fd ∧
      fd.params.all (·.2 == .tobj) = true ∧
      allDistinct (fd.params.map (·.1)) = true ∧
      checkReturnsInDomain spec.orig fd.params.length spec.op [] fd.body = true ∧
      (∀ decIdx, spec.mode = .decSafe decIdx →
        ∃ p, fd.params[decIdx]? = some (p, .tobj) ∧
          checkDecSafe spec.orig fd.params.length decIdx [p] [] fd.body = true) := by
  unfold specOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨⟨horig, hwork⟩, hnone⟩, _⟩, hrest⟩ := hok
  cases hfd : Q.fun? spec.orig with
  | none => rw [hfd] at hrest; cases hrest
  | some fd =>
    rw [hfd] at hrest
    simp only [Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨⟨⟨_, htobj⟩, hdist⟩, _⟩, hdom⟩, hmode⟩ := hrest
    refine ⟨horig, hwork, hnone, fd, rfl, htobj, hdist, hdom, ?_⟩
    intro decIdx hmd
    rw [hmd] at hmode; dsimp only at hmode
    cases hpi : fd.params[decIdx]? with
    | none => rw [hpi] at hmode; cases hmode
    | some pr =>
      obtain ⟨p, rp⟩ := pr
      rw [hpi] at hmode; dsimp only at hmode
      simp only [Bool.and_eq_true] at hmode
      have hrp : rp = .tobj := by
        have hmem := List.mem_of_getElem? hpi
        exact beq_iff_eq.mp (List.all_eq_true.mp htobj (p, rp) hmem)
      subst hrp
      exact ⟨p, rfl, hmode.1⟩

private theorem applySpec_forward_ind (Q : Program) (spec : Spec) (hok : specOk Q spec = true) :
    ∀ k : Nat,
      (∀ g vs, evalCall Q k g vs ≠ .timeout →
        Result.Refines Eq (evalCall Q k g vs) (evalCall (applySpec Q spec) (2 * k) g vs)) ∧
      (∀ vs a, spec.op.inDomain a → evalCall Q k spec.orig vs ≠ .timeout →
        AccRel spec.op a (evalCall Q k spec.orig vs)
          (evalCall (applySpec Q spec) (2 * k) spec.worker (vs ++ [.lit (.nat a)]))) ∧
      (∀ ρ J c, eval Q k ρ J c ≠ .timeout →
        Result.Refines Eq (eval Q k ρ J c) (eval (applySpec Q spec) (2 * k) ρ J c)) ∧
      (∀ fd, Q.fun? spec.orig = some fd →
        ∀ domVars nv a ρ₁ ρ₂ J₁ J₂ c,
          maxCodeVar c < workerBase fd →
          workerBase fd < nv →
          spec.op.inDomain a →
          checkReturnsInDomain spec.orig fd.params.length spec.op domVars c = true →
          DomEnvOk spec.op domVars ρ₁ →
          EnvAgreesLt (workerBase fd) ρ₁ ρ₂ →
          ρ₂.get? (workerBase fd) = some (.lit (.nat a)) →
          Forall2 (AccJRel spec.orig spec.worker fd.params.length spec.op (workerBase fd) (workerBase fd)
            (match spec.mode with | .domSafe => true | .decSafe _ => false) a) J₁ J₂ →
          eval Q k ρ₁ J₁ c ≠ .timeout →
          AccRel spec.op a (eval Q k ρ₁ J₁ c)
            (eval (applySpec Q spec) (2 * k) ρ₂ J₂
              (rewriteTail spec.orig spec.worker fd.params.length spec.op (workerBase fd)
                (match spec.mode with | .domSafe => true | .decSafe _ => false) domVars nv c).1)) := by
  obtain ⟨horig, hwork, hnone, fd, hfd, htobj, hdist, hdom, hdecSpec⟩ := specOk_parts hok
  have hOrigDom : ∀ k' vs v, evalCall Q k' spec.orig vs = .ok v →
      ∃ n, v = .lit (.nat n) ∧ spec.op.inDomain n :=
    fun k' vs v hev => checkReturnsInDomain_ok hfd hdom hev
  have hOrigNoTrap : spec.mode ≠ .domSafe → ∀ k' vs, evalCall Q k' spec.orig vs ≠ .trap := by
    intro hne k' vs
    cases hmd : spec.mode with
    | domSafe => exact absurd hmd hne
    | decSafe decIdx =>
      obtain ⟨p, hpi, hdec⟩ := hdecSpec decIdx hmd
      exact decSafe_no_trap Q spec.orig fd decIdx p hfd hdist hpi hdec k' vs
  have hfdOrig := applySpec_fun?_orig hok hfd
  have hfdWork := applySpec_fun?_worker hfd
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    have hCallW : ∀ vs a, spec.op.inDomain a → evalCall Q k spec.orig vs ≠ .timeout →
        AccRel spec.op a (evalCall Q k spec.orig vs)
          (evalCall (applySpec Q spec) (2 * k) spec.worker (vs ++ [.lit (.nat a)])) := by
      intro vs a ha hne
      cases k with
      | zero =>
        simp only [evalCall, hfd] at hne ⊢
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte] at hne; exact absurd rfl hne
        · simp only [hlen, ↓reduceIte]; exact .stuck
      | succ k0 =>
        have hstep1 : AccRel spec.op a (evalCall Q (k0 + 1) spec.orig vs)
            (evalCall (applySpec Q spec) (2 * k0 + 1) spec.worker (vs ++ [.lit (.nat a)])) := by
          simp only [evalCall, hfd, hfdWork] at hne ⊢
          by_cases hlen : vs.length = fd.params.length
          · have hlenW : (vs ++ [Val.lit (.nat a)]).length = (makeWorker spec fd).params.length := by
              simp [makeWorker, hlen]
            simp only [hlen, hlenW, ↓reduceIte] at hne ⊢
            have hbindW : bindAll .leaf ((makeWorker spec fd).params.map (·.1)) (vs ++ [Val.lit (.nat a)]) =
                (bindAll .leaf (fd.params.map (·.1)) vs).insert (workerBase fd) (.lit (.nat a)) := by
              simp only [makeWorker, List.map_append, List.map_cons, List.map_nil]
              exact bindAll_append_one .leaf (fd.params.map (·.1)) vs (workerBase fd) (.lit (.nat a))
                (by simp [hlen])
            rw [hbindW]
            simp only [makeWorker]
            exact (ihK k0 (Nat.lt_succ_self _)).2.2.2 fd hfd [] (workerBase fd + 1) a
              (bindAll .leaf (fd.params.map (·.1)) vs)
              ((bindAll .leaf (fd.params.map (·.1)) vs).insert (workerBase fd) (.lit (.nat a)))
              [] [] fd.body (workerBase_gt_body fd) (Nat.lt_succ_self _) ha hdom (domEnvOk_nil _ _)
              (envAgreesLt_insert_ge (fun _ _ => rfl) (Nat.le_refl _)) (nm_get?_insert_self _ _ _) .nil hne
          · simp only [hlen, ↓reduceIte]; exact .stuck
        exact accRel_mono_call (by omega) hstep1
    have hCallG : ∀ g vs, evalCall Q k g vs ≠ .timeout →
        Result.Refines Eq (evalCall Q k g vs) (evalCall (applySpec Q spec) (2 * k) g vs) := by
      intro g vs hne
      by_cases hgf : g = spec.orig
      · subst hgf
        cases k with
        | zero =>
          simp only [evalCall, hfd] at hne ⊢
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte] at hne; exact absurd rfl hne
          · simp only [hlen, ↓reduceIte]; exact .stuck
        | succ k0 =>
          have hstep : Result.Refines Eq (evalCall Q (k0 + 1) spec.orig vs)
              (evalCall (applySpec Q spec) (2 * k0 + 2) spec.orig vs) := by
            have hwrap : evalCall (applySpec Q spec) (2 * k0 + 2) spec.orig vs =
                if vs.length = fd.params.length then
                  evalCall (applySpec Q spec) (2 * k0 + 1) spec.worker (vs ++ [.lit (.nat spec.op.idNat)])
                else .stuck := by
              conv => lhs; unfold evalCall
              rw [hfdOrig]; dsimp only [makeWrapper]
              by_cases hlen : vs.length = fd.params.length
              · simp only [hlen, ↓reduceIte, eval]
                rw [evalArgs_append (evalArgs_map_var_bindAll hdist hlen)
                  (ws := [Val.lit (.nat spec.op.idNat)]) rfl]
              · simp [hlen]
            rw [hwrap]
            by_cases hlen : vs.length = fd.params.length
            · simp only [hlen, ↓reduceIte]
              have hacc : AccRel spec.op spec.op.idNat (evalCall Q (k0 + 1) spec.orig vs)
                  (evalCall (applySpec Q spec) (2 * k0 + 1) spec.worker (vs ++ [.lit (.nat spec.op.idNat)])) := by
                simp only [evalCall, hfd, hfdWork] at hne ⊢
                have hlenW : (vs ++ [Val.lit (.nat spec.op.idNat)]).length = (makeWorker spec fd).params.length := by
                  simp [makeWorker, hlen]
                simp only [hlen, hlenW, ↓reduceIte] at hne ⊢
                have hbindW : bindAll .leaf ((makeWorker spec fd).params.map (·.1)) (vs ++ [Val.lit (.nat spec.op.idNat)]) =
                    (bindAll .leaf (fd.params.map (·.1)) vs).insert (workerBase fd) (.lit (.nat spec.op.idNat)) := by
                  simp only [makeWorker, List.map_append, List.map_cons, List.map_nil]
                  exact bindAll_append_one .leaf (fd.params.map (·.1)) vs (workerBase fd) (.lit (.nat spec.op.idNat))
                    (by simp [hlen])
                rw [hbindW]
                simp only [makeWorker]
                exact (ihK k0 (Nat.lt_succ_self _)).2.2.2 fd hfd [] (workerBase fd + 1) spec.op.idNat
                  (bindAll .leaf (fd.params.map (·.1)) vs)
                  ((bindAll .leaf (fd.params.map (·.1)) vs).insert (workerBase fd) (.lit (.nat spec.op.idNat)))
                  [] [] fd.body (workerBase_gt_body fd) (Nat.lt_succ_self _) spec.op.idNat_inDomain
                  hdom (domEnvOk_nil _ _)
                  (envAgreesLt_insert_ge (fun _ _ => rfl) (Nat.le_refl _)) (nm_get?_insert_self _ _ _) .nil hne
              exact accRel_id_refines hacc
            · simp only [evalCall, hfd, hlen, ↓reduceIte]; exact .stuck
          exact refines_mono_call (by omega) hne hstep
      · by_cases hgw : g = spec.worker
        · subst hgw; simp only [evalCall, hnone]; exact .stuck
        · have hoth := applySpec_fun?_other (Q := Q) hgf hgw
          cases k with
          | zero =>
            simp only [evalCall, hoth] at hne ⊢
            cases hgd : Q.fun? g with
            | none => exact .stuck
            | some gd =>
              rw [hgd] at hne; dsimp only at hne ⊢
              by_cases hlen : vs.length = gd.params.length
              · simp only [hlen, ↓reduceIte] at hne; exact absurd rfl hne
              · simp only [hlen, ↓reduceIte]; exact .stuck
          | succ k0 =>
            simp only [evalCall, hoth] at hne ⊢
            cases hgd : Q.fun? g with
            | none => exact .stuck
            | some gd =>
              simp only [hgd] at hne ⊢
              by_cases hlen : vs.length = gd.params.length
              · simp only [hlen, ↓reduceIte] at hne ⊢
                have h2 : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
                rw [h2]; dsimp only
                have hsm := (ihK k0 (Nat.lt_succ_self _)).2.2.1
                  (bindAll .leaf (gd.params.map (·.1)) vs) [] gd.body hne
                generalize h1 : eval Q k0 (bindAll .leaf (gd.params.map (·.1)) vs) [] gd.body = r1 at hsm hne ⊢
                generalize h2' : eval (applySpec Q spec) (2 * k0) (bindAll .leaf (gd.params.map (·.1)) vs) [] gd.body = r2 at hsm
                have hmono : r2 ≠ .timeout →
                    eval (applySpec Q spec) (2 * k0 + 1) (bindAll .leaf (gd.params.map (·.1)) vs) [] gd.body = r2 := by
                  intro hnt
                  have hm' := eval_mono (applySpec Q spec) (bindAll .leaf (gd.params.map (·.1)) vs) [] gd.body
                    (Nat.le_succ (2 * k0)) (by dsimp only; rw [h2']; exact hnt)
                  exact hm'.trans h2'
                cases hsm with
                | ok heq => rw [hmono (by simp)]; exact .ok heq
                | timeout => simp at hne
                | trap => rw [hmono (by simp)]; exact .trap
                | stuck => exact .stuck
                | resource e => rw [hmono (by simp)]; exact .resource e
              · simp only [hlen, ↓reduceIte]; exact .stuck
    refine ⟨hCallG, hCallW, ?_, ?_⟩
    · intro ρ J c hne
      exact eval_id_forward Q spec k hCallG (fun k' hk => (ihK k' hk).2.2.1)
        (c.size + jweight J) c ρ J (Nat.le_refl _) hne
    · intro fd' hfd' domVars nv a ρ₁ ρ₂ J₁ J₂ c hmax hnv ha hchk hdom hag hacc hJ hne
      rw [hfd] at hfd'; cases hfd'
      exact eval_worker_forward Q spec fd hok hfd k hOrigNoTrap hOrigDom hCallG hCallW
        (fun k' hk => (ihK k' hk).2.2.2 fd hfd)
        (c.size + jweight J₁) c domVars nv a ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _)
        hmax hnv ha hchk hdom hag hacc hJ hne

/-- **Per-call accumulator identity (`tailAssoc_eval_eq`)**:
For any validated `spec` (`specOk Q spec = true`), clock `k`, arguments `vs`, and
accumulator `a` in `spec.op`'s domain:
whenever `Fir.run Q k spec.orig vs = .ok v`, `v` is a scalar `.lit (.nat n)` in
`spec.op`'s domain, `Fir.run (applySpec Q spec) (2 * k) spec.worker (vs ++ [.lit (.nat a)])`
equals `.ok (.lit (.nat (spec.op.apply a n)))`, and the wrapper `spec.orig`
produces `.ok v`. -/
theorem tailAssoc_eval_eq {Q : Program} {spec : Spec} (hok : specOk Q spec = true)
    {k : Nat} {vs : List Val} {v : Val} (a : Nat) (ha : spec.op.inDomain a)
    (hev : Fir.run Q k spec.orig vs = .ok v) :
    ∃ n, v = .lit (.nat n) ∧ spec.op.inDomain n ∧
      Fir.run (applySpec Q spec) (2 * k) spec.worker (vs ++ [.lit (.nat a)]) =
        .ok (.lit (.nat (spec.op.apply a n))) ∧
      Fir.run (applySpec Q spec) (2 * k) spec.orig vs = .ok v := by
  have hne : evalCall Q k spec.orig vs ≠ .timeout := by simp [Fir.run] at hev; simp [hev]
  have hacc := (applySpec_forward_ind Q spec hok k).2.1 vs a ha hne
  have href := (applySpec_forward_ind Q spec hok k).1 spec.orig vs hne
  change evalCall Q k spec.orig vs = .ok v at hev
  rw [hev] at hacc href
  generalize hwEq : evalCall (applySpec Q spec) (2 * k) spec.worker (vs ++ [.lit (.nat a)]) = rw at hacc
  generalize hoEq : evalCall (applySpec Q spec) (2 * k) spec.orig vs = ro at href
  cases hacc with
  | ok hn =>
    cases href with
    | ok hveq =>
      subst hveq
      exact ⟨_, rfl, hn, hwEq, hoEq⟩
    | resource e => exact absurd hoEq evalCall_ne_resource
  | resource e => exact absurd hwEq evalCall_ne_resource

/-! ## Backward termination / divergence preservation (`applySpec_backward`) -/

private theorem eval_id_backward (Q : Program) (spec : Spec) (hok : specOk Q spec = true) (k : Nat)
    (hCallB : ∀ g vs, g ≠ spec.worker → evalCall (applySpec Q spec) k g vs ≠ .timeout →
      ∃ k₁, evalCall Q k₁ g vs ≠ .timeout)
    (hSmallB : ∀ k' < k, ∀ ρ J c, eval (applySpec Q spec) k' ρ J c ≠ .timeout →
      ∃ k₁, eval Q k₁ ρ J c ≠ .timeout) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      eval (applySpec Q spec) k ρ J c ≠ .timeout →
      ∃ k₁, eval Q k₁ ρ J c ≠ .timeout := by
  obtain ⟨_, _, hnone, _, _, _, _, _, _⟩ := specOk_parts hok
  intro m
  induction m with
  | zero => intro c _ _ hm; have := Code.size_pos c; omega
  | succ m ih =>
    intro c ρ J hm hne
    cases c with
    | bind x r k' =>
      cases r with
      | call g as =>
        simp only [eval] at hne
        cases hae : evalArgs ρ as with
        | none => exact ⟨0, by simp [eval, hae]⟩
        | some vs =>
          simp only [hae] at hne
          by_cases hgw : g = spec.worker
          · subst hgw; exact ⟨0, by simp [eval, hae, evalCall, hnone]⟩
          · cases hce : evalCall (applySpec Q spec) k g vs with
            | timeout => rw [hce] at hne; exact absurd rfl hne
            | stuck | trap | resource _ =>
              obtain ⟨k₁, hk₁⟩ := hCallB g vs hgw (by simp [hce])
              have hfwd := (applySpec_forward_ind Q spec hok k₁).1 g vs hk₁
              cases hq : evalCall Q k₁ g vs with
              | timeout => exact absurd hq hk₁
              | stuck => exact ⟨k₁, by simp [eval, hae, hq]⟩
              | trap => exact ⟨k₁, by simp [eval, hae, hq]⟩
              | resource _ => exact ⟨k₁, by simp [eval, hae, hq]⟩
              | ok v =>
                rw [hq] at hfwd
                generalize hok2 : evalCall (applySpec Q spec) (2 * k₁) g vs = r2 at hfwd
                cases hfwd with
                | ok heq =>
                  have hm1 : evalCall (applySpec Q spec) (max k (2 * k₁)) g vs = evalCall (applySpec Q spec) k g vs :=
                    evalCall_mono (applySpec Q spec) g vs (Nat.le_max_left k (2 * k₁)) (by simp [hce])
                  have hm2 : evalCall (applySpec Q spec) (max k (2 * k₁)) g vs = evalCall (applySpec Q spec) (2 * k₁) g vs :=
                    evalCall_mono (applySpec Q spec) g vs (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                  rw [hce] at hm1; rw [hm1, hok2] at hm2; cases hm2
                | resource e => exact absurd hok2 evalCall_ne_resource
            | ok v =>
              rw [hce] at hne; dsimp only at hne
              obtain ⟨k₁, hk₁⟩ := hCallB g vs hgw (by simp [hce])
              have hfwd := (applySpec_forward_ind Q spec hok k₁).1 g vs hk₁
              cases hq : evalCall Q k₁ g vs with
              | timeout => exact absurd hq hk₁
              | stuck => exact ⟨k₁, by simp [eval, hae, hq]⟩
              | trap => exact ⟨k₁, by simp [eval, hae, hq]⟩
              | resource _ => exact ⟨k₁, by simp [eval, hae, hq]⟩
              | ok v1 =>
                rw [hq] at hfwd
                generalize hok2 : evalCall (applySpec Q spec) (2 * k₁) g vs = r2 at hfwd
                cases hfwd with
                | ok heq =>
                  have hm1 : evalCall (applySpec Q spec) (max k (2 * k₁)) g vs = evalCall (applySpec Q spec) k g vs :=
                    evalCall_mono (applySpec Q spec) g vs (Nat.le_max_left k (2 * k₁)) (by simp [hce])
                  have hm2 : evalCall (applySpec Q spec) (max k (2 * k₁)) g vs = evalCall (applySpec Q spec) (2 * k₁) g vs :=
                    evalCall_mono (applySpec Q spec) g vs (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                  rw [hce] at hm1; rw [hm1, hok2] at hm2
                  simp only [Result.ok.injEq] at hm2
                  have hvEq : v1 = v := heq.trans hm2.symm
                  subst hvEq
                  obtain ⟨k₂, hk₂⟩ := ih k' (ρ.insert x v1) J (by simp [Code.size] at hm; omega) hne
                  refine ⟨max k₁ k₂, ?_⟩
                  simp only [eval, hae]
                  have hmc : evalCall Q (max k₁ k₂) g vs = evalCall Q k₁ g vs :=
                    evalCall_mono Q g vs (Nat.le_max_left k₁ k₂) (by simp [hq])
                  have hme : eval Q (max k₁ k₂) (ρ.insert x v1) J k' = eval Q k₂ (ρ.insert x v1) J k' :=
                    eval_mono Q (ρ.insert x v1) J k' (Nat.le_max_right k₁ k₂) hk₂
                  rw [hmc, hq]; dsimp only; rw [hme]; exact hk₂
                | resource e => exact absurd hok2 evalCall_ne_resource
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        all_goals
          simp only [eval, applySpec_evalRhs] at hne
          cases hre : evalRhs Q ρ _ with
          | ok v =>
            rw [hre] at hne; dsimp only at hne
            obtain ⟨k₁, hk₁⟩ := ih k' (ρ.insert x v) J (by simp [Code.size] at hm; omega) hne
            exact ⟨k₁, by simp [eval, hre, hk₁]⟩
          | timeout => rw [hre] at hne; exact absurd rfl hne
          | resource _ | trap | stuck => exact ⟨0, by simp [eval, hre]⟩
    | jp j ps rec b k' =>
      simp only [eval] at hne
      obtain ⟨k₁, hk₁⟩ := ih k' ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hne
      exact ⟨k₁, by simpa [eval] using hk₁⟩
    | jmp j as =>
      simp only [eval] at hne
      cases hl : lookupJ j J with
      | none => exact ⟨0, by simp [eval, hl]⟩
      | some pair =>
        obtain ⟨e, rest⟩ := pair
        rw [hl] at hne
        cases hae : evalArgs ρ as with
        | none => exact ⟨0, by simp [eval, hl, hae]⟩
        | some vs =>
          rw [hae] at hne; dsimp only at hne
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte] at hne
            cases hch : e.charged with
            | true =>
              simp only [hch, ↓reduceDIte] at hne
              cases k with
              | zero => exact absurd rfl hne
              | succ k0 =>
                obtain ⟨k₁, hk₁⟩ := hSmallB k0 (Nat.lt_succ_self _) (bindAll e.env e.params vs) (e.after rest) e.body hne
                exact ⟨k₁ + 1, by simp only [eval]; rw [hl, hae]; dsimp only; simp only [hlen, ↓reduceIte, hch, ↓reduceDIte]; exact hk₁⟩
            | false =>
              simp only [hch, Bool.false_eq_true, ↓reduceDIte] at hne
              have hw := lookupJ_weight j hl
              obtain ⟨k₁, hk₁⟩ := ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hch, JEntry.jweight_after] at hm hw ⊢; omega) hne
              exact ⟨k₁, by simp only [eval]; rw [hl, hae]; dsimp only; simp only [hlen, ↓reduceIte, hch, Bool.false_eq_true, ↓reduceDIte]; exact hk₁⟩
          · exact ⟨0, by simp only [eval]; rw [hl, hae]; dsimp only; simp [hlen]⟩
    | case x alts d =>
      simp only [eval, applySpec_known] at hne
      cases hx : ρ.get? x with
      | none => exact ⟨0, by simp [eval, hx]⟩
      | some vx =>
        simp only [hx] at hne
        cases hct : vx.asCtor Q.known with
        | none => exact ⟨0, by simp [eval, hx, hct]⟩
        | some kv =>
          obtain ⟨key, _⟩ := kv
          simp only [hct] at hne
          have hAlts : ∀ (as' : List Alt), Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              evalAlts (applySpec Q spec) k ρ J key as' d ≠ .timeout →
              ∃ k₁, evalAlts Q k₁ ρ J key as' d ≠ .timeout := by
            intro as'; induction as' with
            | nil =>
              intro hsz hnea
              cases d with
              | none => exact ⟨0, by simp [evalAlts]⟩
              | some dc =>
                simp only [evalAlts] at hnea
                obtain ⟨k₁, hk₁⟩ := ih dc ρ J (by simp [Code.optSize] at hsz; omega) hnea
                exact ⟨k₁, by simpa [evalAlts] using hk₁⟩
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz hnea
                simp only [evalAlts] at hnea
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnea
                  obtain ⟨k₁, hk₁⟩ := ih ab ρ J (by simp [Code.altsSize] at hsz; omega) hnea
                  exact ⟨k₁, by simp [evalAlts, hkeq, hk₁]⟩
                · simp only [hkeq, ↓reduceIte] at hnea
                  obtain ⟨k₁, hk₁⟩ := ihA (by simp [Code.altsSize] at hsz; omega) hnea
                  exact ⟨k₁, by simp [evalAlts, hkeq, hk₁]⟩
          obtain ⟨k₁, hk₁⟩ := hAlts alts (by simp [Code.size] at hm; omega) hne
          exact ⟨k₁, by simp [eval, hx, hct, hk₁]⟩
    | ret a => exact ⟨0, by simp [eval]; cases a.eval ρ <;> simp [Result.ofOption]⟩
    | tcall g as =>
      simp only [eval] at hne
      cases hae : evalArgs ρ as with
      | none => exact ⟨0, by simp [eval, hae]⟩
      | some vs =>
        simp only [hae] at hne
        by_cases hgw : g = spec.worker
        · subst hgw; exact ⟨0, by simp [eval, hae, evalCall, hnone]⟩
        · obtain ⟨k₁, hk₁⟩ := hCallB g vs hgw hne
          exact ⟨k₁, by simp [eval, hae, hk₁]⟩
    | trap => exact ⟨0, by simp [eval]⟩

private theorem eval_worker_domSafe_backward (Q : Program) (spec : Spec) (fd : Fun)
    (hok : specOk Q spec = true)
    (hfd : Q.fun? spec.orig = some fd)
    (_hmode : spec.mode = .domSafe)
    (k : Nat)
    (hCallG : ∀ g vs, g ≠ spec.worker → evalCall (applySpec Q spec) k g vs ≠ .timeout →
      ∃ k₁, evalCall Q k₁ g vs ≠ .timeout)
    (hCallW : ∀ vs a, spec.op.inDomain a →
      evalCall (applySpec Q spec) k spec.worker (vs ++ [.lit (.nat a)]) ≠ .timeout →
      ∃ k₁, evalCall Q k₁ spec.orig vs ≠ .timeout)
    (hSmallW : ∀ k' < k, ∀ domVars nv a ρ₁ ρ₂ J₁ J₂ c,
      maxCodeVar c < workerBase fd →
      workerBase fd < nv →
      spec.op.inDomain a →
      checkReturnsInDomain spec.orig fd.params.length spec.op domVars c = true →
      DomEnvOk spec.op domVars ρ₁ →
      EnvAgreesLt (workerBase fd) ρ₁ ρ₂ →
      ρ₂.get? (workerBase fd) = some (.lit (.nat a)) →
      Forall2 (AccJRel spec.orig spec.worker fd.params.length spec.op (workerBase fd) (workerBase fd) true a) J₁ J₂ →
      eval (applySpec Q spec) k' ρ₂ J₂
        (rewriteTail spec.orig spec.worker fd.params.length spec.op (workerBase fd) true domVars nv c).1 ≠ .timeout →
      ∃ k₁, eval Q k₁ ρ₁ J₁ c ≠ .timeout) :
    ∀ (m : Nat) (c : Code) (domVars : List Var) (nv a : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      maxCodeVar c < workerBase fd →
      workerBase fd < nv →
      spec.op.inDomain a →
      checkReturnsInDomain spec.orig fd.params.length spec.op domVars c = true →
      DomEnvOk spec.op domVars ρ₁ →
      EnvAgreesLt (workerBase fd) ρ₁ ρ₂ →
      ρ₂.get? (workerBase fd) = some (.lit (.nat a)) →
      Forall2 (AccJRel spec.orig spec.worker fd.params.length spec.op (workerBase fd) (workerBase fd) true a) J₁ J₂ →
      eval (applySpec Q spec) k ρ₂ J₂
        (rewriteTail spec.orig spec.worker fd.params.length spec.op (workerBase fd) true domVars nv c).1 ≠ .timeout →
      ∃ k₁, eval Q k₁ ρ₁ J₁ c ≠ .timeout := by
  obtain ⟨_, _, hnone, fd', hfd', _, _, hdomF, _⟩ := specOk_parts hok
  rw [hfd] at hfd'; cases hfd'
  have hOrigDom : ∀ k' vs v, evalCall Q k' spec.orig vs = .ok v →
      ∃ n, v = .lit (.nat n) ∧ spec.op.inDomain n :=
    fun k' vs v hev => checkReturnsInDomain_ok hfd hdomF hev
  let f := spec.orig
  let w := spec.worker
  let op := spec.op
  let arity := fd.params.length
  let base := workerBase fd
  let Q' := applySpec Q spec
  intro m
  induction m with
  | zero => intro c _ _ _ _ _ _ _ hm; have := Code.size_pos c; omega
  | succ m ih =>
    intro c domVars nv a ρ₁ ρ₂ J₁ J₂ hm hmax hnv ha hchk hdom hag hacc hJ hne
    cases c with
    | ret arg => exact ⟨0, by simp [eval]; cases arg.eval ρ₁ <;> simp [Result.ofOption]⟩
    | trap => exact ⟨0, by simp [eval]⟩
    | tcall g as =>
      simp only [checkReturnsInDomain, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨rfl, hlenA⟩ := hchk
      simp only [rewriteTail, beq_self_eq_true, hlenA, Bool.and_self, ↓reduceIte, eval] at hne
      cases ha1 : evalArgs ρ₁ as with
      | none => exact ⟨0, by simp [eval, ha1]⟩
      | some vs =>
        have ha2 : evalArgs ρ₂ (as ++ [.var base]) = some (vs ++ [.lit (.nat a)]) :=
          evalArgs_append (by rw [← envAgreesLt_args hag hmax]; exact ha1)
            (ws := [Val.lit (.nat a)]) (by simp [evalArgs, Arg.eval, base, hacc])
        rw [ha2] at hne; dsimp only at hne
        obtain ⟨k₁, hk₁⟩ := hCallW vs a ha hne
        exact ⟨k₁, by simp [eval, ha1, hk₁]⟩
    | jmp j as =>
      simp only [rewriteTail, eval] at hne
      rcases forall2_lookupJ (fun _ _ h => h.1) (j := j) hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, heR, hrR⟩
      · exact ⟨0, by simp [eval, h1]⟩
      · rw [h2] at hne
        cases ha1 : evalArgs ρ₁ as with
        | none => exact ⟨0, by simp [eval, h1, ha1]⟩
        | some vs =>
          rw [← envAgreesLt_args hag hmax, ha1] at hne; dsimp only at hne
          obtain ⟨hid, hch, hps, hrec, hmaxB, hpsLt, dv, nvJ, hdvC, hdvE, hagE, haccE, hnvJ, hbodyE⟩ := heR
          rw [hps] at hne
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte, hch] at hne
            have hagB := envAgreesLt_bindAll hagE (ps := e₁.params) (vs := vs)
            have haccB : (bindAll e₂.env e₁.params vs).get? base = some (.lit (.nat a)) := by
              rw [bindAll_preserve_ge hpsLt base (Nat.le_refl _), haccE]
            have hdomB := domEnvOk_removeVars (ps := e₁.params) (vs := vs) hdvE
            have hJafter : Forall2 (AccJRel f w arity op base base true a) (e₁.after r₁) (e₂.after r₂) := by
              unfold JEntry.after; rw [hrec]; split
              · exact .cons ⟨hid, rfl, hps, rfl, hmaxB, hpsLt, dv, nvJ, hdvC, hdvE, hagE, haccE, hnvJ, hbodyE⟩ hrR
              · exact hrR
            rw [hbodyE] at hne
            cases hch1 : e₁.charged with
            | true =>
              simp only [hch1, ↓reduceDIte] at hne
              cases k with
              | zero => exact absurd rfl hne
              | succ k0 =>
                obtain ⟨k₁, hk₁⟩ := hSmallW k0 (Nat.lt_succ_self _) _ nvJ a _ _ _ _ e₁.body
                  hmaxB hnvJ ha hdvC hdomB hagB haccB hJafter hne
                exact ⟨k₁ + 1, by simp only [eval]; rw [h1, ha1]; dsimp only; simp only [hlen, ↓reduceIte, hch1, ↓reduceDIte]; exact hk₁⟩
            | false =>
              simp only [hch1, Bool.false_eq_true, ↓reduceDIte] at hne
              have hw := lookupJ_weight j h1
              obtain ⟨k₁, hk₁⟩ := ih e₁.body _ nvJ a _ _ _ _
                (by simp [Code.size, JEntry.weight, hch1, JEntry.jweight_after] at hm hw ⊢; omega)
                hmaxB hnvJ ha hdvC hdomB hagB haccB hJafter hne
              exact ⟨k₁, by simp only [eval]; rw [h1, ha1]; dsimp only; simp only [hlen, ↓reduceIte, hch1, Bool.false_eq_true, ↓reduceDIte]; exact hk₁⟩
          · exact ⟨0, by simp only [eval]; rw [h1, ha1]; dsimp only; simp [hlen]⟩
    | jp j ps rec b k' =>
      simp only [checkReturnsInDomain, Bool.and_eq_true] at hchk
      simp only [maxCodeVar] at hmax
      have hpsLt : ∀ p ∈ ps, p < base := fun p hp =>
        Nat.lt_of_le_of_lt (foldl_max_mem (acc := 0) hp) (by omega)
      have hmaxB : maxCodeVar b < base := by dsimp only [base]; omega
      simp only [rewriteTail, eval] at hne
      let resB := rewriteTail f w arity op base true (removeVars ps domVars) nv b
      have hnv1 : base < resB.2.1 :=
        Nat.lt_of_lt_of_le hnv (rewriteTail_nv_le f w arity op base true (removeVars ps domVars) nv b)
      have hJ' : Forall2 (AccJRel f w arity op base base true a)
          ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁)
          ({ id := j, charged := false, env := ρ₂, params := ps, body := resB.1, isRec := rec } :: J₂) :=
        .cons ⟨rfl, rfl, rfl, rfl, hmaxB, hpsLt, domVars, nv, hchk.1, hdom, hag, hacc, hnv, rfl⟩ hJ
      obtain ⟨k₁, hk₁⟩ := ih k' domVars resB.2.1 a ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        (by omega) hnv1 ha hchk.2 hdom hag hacc hJ' hne
      exact ⟨k₁, by simpa [eval] using hk₁⟩
    | case x alts d =>
      simp only [checkReturnsInDomain, Bool.and_eq_true] at hchk
      simp only [maxCodeVar] at hmax
      simp only [rewriteTail, eval, applySpec_known] at hne
      rw [← hag x (by omega)] at hne
      cases hx : ρ₁.get? x with
      | none => exact ⟨0, by simp [eval, hx]⟩
      | some vx =>
        simp only [hx] at hne
        cases hct : vx.asCtor Q.known with
        | none => exact ⟨0, by simp [eval, hx, hct]⟩
        | some kv =>
          obtain ⟨key, _⟩ := kv
          simp only [hct] at hne
          have hAlts : ∀ (as' : List Alt) (nvA : Nat),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              maxAltsVar as' < base →
              base < nvA →
              checkReturnsInDomainAlts f arity op domVars as' = true →
              evalAlts Q' k ρ₂ J₂ key
                (rewriteTailAlts f w arity op base true domVars nvA as').1
                (rewriteTailOpt f w arity op base true domVars
                  (rewriteTailAlts f w arity op base true domVars nvA as').2.1 d).1 ≠ .timeout →
              ∃ k₁, evalAlts Q k₁ ρ₁ J₁ key as' d ≠ .timeout := by
            intro as'; induction as' with
            | nil =>
              intro nvA hsz _ hnvA _ hnea
              cases d with
              | none => exact ⟨0, by simp [evalAlts]⟩
              | some dc =>
                simp only [maxOptVar] at hmax
                simp only [rewriteTailAlts, rewriteTailOpt, evalAlts] at hnea
                obtain ⟨k₁, hk₁⟩ := ih dc domVars nvA a ρ₁ ρ₂ J₁ J₂
                  (by simp [Code.optSize] at hsz; omega) (by omega) hnvA ha hchk.2 hdom hag hacc hJ hnea
                exact ⟨k₁, by simpa [evalAlts] using hk₁⟩
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro nvA hsz hmaxA hnvA hca hnea
                simp only [maxAltsVar] at hmaxA
                simp only [checkReturnsInDomainAlts, Bool.and_eq_true] at hca
                simp only [rewriteTailAlts, evalAlts] at hnea
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnea
                  obtain ⟨k₁, hk₁⟩ := ih ab domVars nvA a ρ₁ ρ₂ J₁ J₂
                    (by simp [Code.altsSize] at hsz; omega) (by omega) hnvA ha hca.1 hdom hag hacc hJ hnea
                  exact ⟨k₁, by simp [evalAlts, hkeq, hk₁]⟩
                · simp only [hkeq, ↓reduceIte] at hnea
                  have hnvNext : base < (rewriteTail f w arity op base true domVars nvA ab).2.1 :=
                    Nat.lt_of_lt_of_le hnvA (rewriteTail_nv_le f w arity op base true domVars nvA ab)
                  obtain ⟨k₁, hk₁⟩ := ihA _ (by simp [Code.altsSize] at hsz; omega) (by omega) hnvNext hca.2 hnea
                  exact ⟨k₁, by simp [evalAlts, hkeq, hk₁]⟩
          obtain ⟨k₁, hk₁⟩ := hAlts alts nv (by simp [Code.size] at hm; omega) (by omega) hnv hchk.1 hne
          exact ⟨k₁, by simp [eval, hx, hct, hk₁]⟩
    | bind r1 rhs k' =>
      simp only [maxCodeVar] at hmax
      cases rhs with
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        all_goals
          simp only [rewriteTail, eval, applySpec_evalRhs] at hne
          rw [← envAgreesLt_rhs hag (by omega)] at hne
          cases hre : evalRhs Q ρ₁ _ with
          | ok vr =>
            rw [hre] at hne
            have hdom' := nextDomVars_evalRhs (f := f) (x := r1) hdom (fun _ _ h => by cases h) hre
            have hacc' : (ρ₂.insert r1 vr).get? base = some (.lit (.nat a)) := by
              rw [nm_get?_insert_ne (by omega), hacc]
            obtain ⟨k₁, hk₁⟩ := ih k' _ nv a (ρ₁.insert r1 vr) (ρ₂.insert r1 vr) J₁ J₂
              (by simp [Code.size] at hm; omega) (by omega) hnv ha hchk hdom'
              (envAgreesLt_insert hag) hacc' hJ hne
            exact ⟨k₁, by simp [eval, hre, hk₁]⟩
          | timeout => rw [hre] at hne; exact absurd rfl hne
          | resource _ | trap | stuck => exact ⟨0, by simp [eval, hre]⟩
      | call g1 args1 =>
        simp only [maxRhsVar] at hmax
        dsimp only [rewriteTail] at hne
        split at hne
        · rename_i hself1
          have ⟨hg1, hlen1⟩ : g1 = f ∧ args1.length = arity := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hself1; exact hself1
          subst hg1
          split at hne
          · rename_i resD hdm
            cases k' with
            | bind r2 rhs2 k2 =>
              cases rhs2 with
              | call g2 args2 =>
                dsimp only at hdm
                split at hdm
                · next hcond2 =>
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond2
                  obtain ⟨⟨⟨hg2, hlen2⟩, hr12⟩, hnotA2⟩ := hcond2
                  subst g2
                  cases hp : peelAssocChain op r2 k2 with
                  | none => rw [hp] at hdm; cases hdm
                  | some pr =>
                    obtain ⟨pre2, es2⟩ := pr
                    rw [hp] at hdm
                    cases pre2 with
                    | cons _ _ => cases hdm
                    | nil =>
                      dsimp only at hdm
                      cases hex : extractSingleVar r1 es2 with
                      | none => rw [hex] at hdm; cases hdm
                      | some rest =>
                        rw [hex] at hdm; dsimp only at hdm
                        by_cases hokD : (!true || rest.all (op.argInDomain domVars)) = true
                        · dsimp only [op] at hokD
                          simp only [hokD, ↓reduceIte, Option.some.injEq] at hdm; subst hdm
                          simp only [Bool.not_true, Bool.false_or] at hokD
                          simp only [maxCodeVar, maxRhsVar] at hmax
                          obtain ⟨xs, ys, hesEq, hrestEq, _⟩ := extractSingleVar_spec hex
                          have hmaxEs : maxArgsVar es2 < base := (peelAssocChain_max (B := base) hp (by omega)).2
                          have hmaxRest : maxArgsVar rest < base := by
                            have hmemMax : ∀ {x : Arg} {ys : List Arg}, x ∈ ys → maxArgVar x ≤ maxArgsVar ys := by
                              intro x ys; induction ys with
                              | nil => intro h; cases h
                              | cons b btl ihB =>
                                intro hm; simp only [maxArgsVar]
                                rcases List.mem_cons.mp hm with rfl | hm2
                                · exact Nat.le_max_left _ _
                                · exact Nat.le_trans (ihB hm2) (Nat.le_max_right _ _)
                            have hsub : ∀ {as bs : List Arg}, (∀ z ∈ as, z ∈ bs) → maxArgsVar as ≤ maxArgsVar bs := by
                              intro as bs hmem; induction as with
                              | nil => exact Nat.zero_le _
                              | cons z tl ihS =>
                                simp only [maxArgsVar]
                                exact Nat.max_le.mpr ⟨hmemMax (hmem z (List.mem_cons_self ..)),
                                  ihS fun u hu => hmem u (List.mem_cons_of_mem _ hu)⟩
                            exact Nat.lt_of_le_of_lt (hsub (by
                              intro z hz; rw [hesEq]; rw [hrestEq] at hz
                              rcases List.mem_append.mp hz with h1 | h2
                              · exact List.mem_append_left _ h1
                              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))) hmaxEs
                          obtain ⟨nsR, hnsR, hdomR⟩ := argsInDomain_eval_exists hdom hokD
                          have hnsR2 : evalArgs ρ₂ rest = some (nsR.map fun u => Val.lit (.nat u)) := by
                            rw [← envAgreesLt_args hag hmaxRest, hnsR]
                          obtain ⟨ρ₂', acc0, nv0, hnv0, _, hag', hget0, _, hfold⟩ :=
                            eval_foldAcc Q' k op base J₂ rest nsR base nv a ρ₂ _
                              hnv hnv hmaxRest ha hacc hnsR2 hdomR
                          rw [hfold] at hne
                          simp only [eval] at hne
                          cases ha1 : evalArgs ρ₁ args1 with
                          | none => exact ⟨0, by simp [eval, ha1]⟩
                          | some vs1 =>
                            have ha1' : evalArgs ρ₂' (args1 ++ [.var acc0]) =
                                some (vs1 ++ [.lit (.nat (foldApply op a nsR))]) :=
                              evalArgs_append (by rw [← envAgreesLt_args (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)]; exact ha1)
                                (ws := [Val.lit (.nat (foldApply op a nsR))]) (by simp [evalArgs, Arg.eval, hget0])
                            rw [ha1'] at hne; dsimp only at hne
                            have ha0Dom := foldApply_inDomain ha hdomR
                            cases hc1 : evalCall Q' k w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) with
                            | timeout => rw [hc1] at hne; exact absurd rfl hne
                            | stuck | trap | resource _ =>
                              obtain ⟨k₁, hk₁⟩ := hCallW vs1 (foldApply op a nsR) ha0Dom
                                (by change evalCall Q' k w _ ≠ _; simp [hc1])
                              have hfwd := (applySpec_forward_ind Q spec hok k₁).2.1 vs1 (foldApply op a nsR) ha0Dom hk₁
                              cases hq1 : evalCall Q k₁ f vs1 with
                              | timeout => exact absurd hq1 hk₁
                              | stuck | trap | resource _ => exact ⟨k₁, by simp [eval, ha1, hq1]⟩
                              | ok v1 =>
                                rw [hq1] at hfwd
                                generalize hok2 : evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) = rw2 at hfwd
                                cases hfwd with
                                | ok _ =>
                                  have hm1 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) =
                                      evalCall Q' k w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) :=
                                    evalCall_mono Q' w _ (Nat.le_max_left k (2 * k₁)) (by simp [hc1])
                                  have hm2 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) =
                                      evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) :=
                                    evalCall_mono Q' w _ (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                                  rw [hc1] at hm1; rw [hm1, hok2] at hm2; cases hm2
                                | resource e => exact absurd hok2 evalCall_ne_resource
                            | ok v_acc1 =>
                              rw [hc1] at hne; dsimp only at hne
                              obtain ⟨k₁, hk₁⟩ := hCallW vs1 (foldApply op a nsR) ha0Dom
                                (by change evalCall Q' k w _ ≠ _; simp [hc1])
                              have hfwd := (applySpec_forward_ind Q spec hok k₁).2.1 vs1 (foldApply op a nsR) ha0Dom hk₁
                              cases hq1 : evalCall Q k₁ f vs1 with
                              | timeout => exact absurd hq1 hk₁
                              | stuck | trap | resource _ => exact ⟨k₁, by simp [eval, ha1, hq1]⟩
                              | ok v1 =>
                                rw [hq1] at hfwd
                                generalize hok2 : evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) = rw2 at hfwd
                                cases hfwd with
                                | ok hn1 =>
                                  rename_i n1
                                  have hm1 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) =
                                      evalCall Q' k w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) :=
                                    evalCall_mono Q' w _ (Nat.le_max_left k (2 * k₁)) (by simp [hc1])
                                  have hm2 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) =
                                      evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat (foldApply op a nsR))]) :=
                                    evalCall_mono Q' w _ (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                                  rw [hc1] at hm1; rw [hm1, hok2] at hm2
                                  simp only [Result.ok.injEq] at hm2; subst hm2
                                  cases ha2 : evalArgs ρ₁ args2 with
                                  | none =>
                                    exact ⟨k₁, by simp [eval, ha1, hq1, evalArgs_insert_of_not_has hnotA2, ha2]⟩
                                  | some vs2 =>
                                    have hag'' : EnvAgreesLt base ρ₁ (ρ₂'.insert nv0 (.lit (.nat (op.apply (foldApply op a nsR) n1)))) :=
                                      envAgreesLt_insert_ge (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)
                                    have ha2' : evalArgs (ρ₂'.insert nv0 (.lit (.nat (op.apply (foldApply op a nsR) n1))))
                                        (args2 ++ [.var nv0]) =
                                        some (vs2 ++ [.lit (.nat (op.apply (foldApply op a nsR) n1))]) :=
                                      evalArgs_append (by rw [← envAgreesLt_args hag'' (by omega)]; exact ha2)
                                        (ws := [Val.lit (.nat (op.apply (foldApply op a nsR) n1))])
                                        (by simp [evalArgs, Arg.eval, nm_get?_insert_self])
                                    rw [ha2'] at hne; dsimp only at hne
                                    obtain ⟨k₂, hk₂⟩ := hCallW vs2 _ (op.apply_inDomain ha0Dom hn1) hne
                                    refine ⟨max k₁ k₂, ?_⟩
                                    simp only [eval, ha1]
                                    have hmc1 : evalCall Q (max k₁ k₂) f vs1 = evalCall Q k₁ f vs1 :=
                                      evalCall_mono Q f vs1 (Nat.le_max_left k₁ k₂) (by simp [hq1])
                                    have hmc2 : evalCall Q (max k₁ k₂) f vs2 = evalCall Q k₂ f vs2 :=
                                      evalCall_mono Q f vs2 (Nat.le_max_right k₁ k₂) hk₂
                                    rw [hmc1, hq1]; dsimp only
                                    rw [evalArgs_insert_of_not_has hnotA2, ha2]; dsimp only
                                    rw [hmc2]
                                    cases hq2 : evalCall Q k₂ f vs2 with
                                    | timeout => exact absurd hq2 hk₂
                                    | stuck | trap | resource _ => simp
                                    | ok v2 =>
                                      dsimp only
                                      rcases peelAssocChain_eval_ok_or_stuck Q (max k₁ k₂) op J₁ k2 r2
                                        ((ρ₁.insert r1 (.lit (.nat n1))).insert r2 v2) [] es2 hp with hs | ⟨_, hokV⟩
                                      · simp [hs]
                                      · simp [hokV]
                                | resource e => exact absurd hok2 evalCall_ne_resource
                        · dsimp only [op] at hokD
                          simp only [Bool.not_true, Bool.false_or] at hdm hokD
                          simp only [List.all_eq_true] at hokD
                          split at hdm
                          · next hall => exact absurd (List.all_eq_true.mp hall) hokD
                          · cases hdm
                · cases hdm
              | _ => cases hdm
            | _ => cases hdm
          · split at hne
            · rename_i _ resS hsm
              cases hp : peelAssocChain op r1 k' with
              | none => rw [hp] at hsm; cases hsm
              | some pr =>
                obtain ⟨pre, es⟩ := pr
                rw [hp] at hsm; dsimp only at hsm
                by_cases hokS : (!es.isEmpty && pre.all (fun (z, _) => !argsHas z args1) &&
                    (!true || (pre.isEmpty && es.all (op.argInDomain domVars)))) = true
                · dsimp only [op] at hokS
                  simp only [hokS, ↓reduceIte, Option.some.injEq] at hsm; subst hsm
                  simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, List.isEmpty_iff] at hokS
                  obtain ⟨⟨_, _⟩, hpreNil, hdomEs⟩ := hokS
                  subst hpreNil
                  have hmaxEs : maxArgsVar es < base := (peelAssocChain_max (B := base) hp (by omega)).2
                  obtain ⟨nsE, hnsE, hdomNsE⟩ := argsInDomain_eval_exists hdom hdomEs
                  have hnsE2 : evalArgs ρ₂ es = some (nsE.map fun u => Val.lit (.nat u)) := by
                    rw [← envAgreesLt_args hag hmaxEs, hnsE]
                  obtain ⟨ρ₂', acc', nv', _, _, hag', hget', _, hfold⟩ :=
                    eval_foldAcc Q' k op base J₂ es nsE base nv a ρ₂ _
                      hnv hnv hmaxEs ha hacc hnsE2 hdomNsE
                  simp only [wrapBinds] at hne
                  rw [hfold] at hne
                  simp only [eval] at hne
                  cases ha1 : evalArgs ρ₁ args1 with
                  | none => exact ⟨0, by simp [eval, ha1]⟩
                  | some vs1 =>
                    have ha1' : evalArgs ρ₂' (args1 ++ [.var acc']) =
                        some (vs1 ++ [.lit (.nat (foldApply op a nsE))]) :=
                      evalArgs_append (by rw [← envAgreesLt_args (fun y hy => (hag y hy).trans (hag' y hy)) (by omega)]; exact ha1)
                        (ws := [Val.lit (.nat (foldApply op a nsE))]) (by simp [evalArgs, Arg.eval, hget'])
                    rw [ha1'] at hne; dsimp only at hne
                    obtain ⟨k₁, hk₁⟩ := hCallW vs1 (foldApply op a nsE) (foldApply_inDomain ha hdomNsE) hne
                    refine ⟨k₁, ?_⟩
                    simp only [eval, ha1]
                    cases hq1 : evalCall Q k₁ f vs1 with
                    | timeout => exact absurd hq1 hk₁
                    | stuck | trap | resource _ => simp
                    | ok v1 =>
                      dsimp only
                      rcases peelAssocChain_eval_ok_or_stuck Q k₁ op J₁ k' r1 (ρ₁.insert r1 v1) [] es hp with hs | ⟨_, hokV⟩
                      · simp [hs]
                      · simp [hokV]
                · dsimp only [op] at hokS
                  split at hsm
                  · next htr => exact absurd htr hokS
                  · cases hsm
            · simp only [eval] at hne
              cases ha1 : evalArgs ρ₁ args1 with
              | none => exact ⟨0, by simp [eval, ha1]⟩
              | some vs1 =>
                have ha1' : evalArgs ρ₂ (args1 ++ [.lit (.nat op.idNat)]) =
                    some (vs1 ++ [.lit (.nat op.idNat)]) :=
                  evalArgs_append (by rw [← envAgreesLt_args hag (by omega)]; exact ha1)
                    (ws := [Val.lit (.nat op.idNat)]) rfl
                rw [ha1'] at hne; dsimp only at hne
                cases hc1 : evalCall Q' k w (vs1 ++ [.lit (.nat op.idNat)]) with
                | timeout => rw [hc1] at hne; exact absurd rfl hne
                | stuck | trap | resource _ =>
                  obtain ⟨k₁, hk₁⟩ := hCallW vs1 op.idNat op.idNat_inDomain
                    (by change evalCall Q' k w _ ≠ _; simp [hc1])
                  have hfwd := (applySpec_forward_ind Q spec hok k₁).2.1 vs1 op.idNat op.idNat_inDomain hk₁
                  cases hq1 : evalCall Q k₁ f vs1 with
                  | timeout => exact absurd hq1 hk₁
                  | stuck | trap | resource _ => exact ⟨k₁, by simp [eval, ha1, hq1]⟩
                  | ok v1 =>
                    rw [hq1] at hfwd
                    generalize hok2 : evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat op.idNat)]) = rw2 at hfwd
                    cases hfwd with
                    | ok _ =>
                      have hm1 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat op.idNat)]) =
                          evalCall Q' k w (vs1 ++ [.lit (.nat op.idNat)]) :=
                        evalCall_mono Q' w _ (Nat.le_max_left k (2 * k₁)) (by simp [hc1])
                      have hm2 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat op.idNat)]) =
                          evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat op.idNat)]) :=
                        evalCall_mono Q' w _ (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                      rw [hc1] at hm1; rw [hm1, hok2] at hm2; cases hm2
                    | resource e => exact absurd hok2 evalCall_ne_resource
                | ok v_w =>
                  rw [hc1] at hne; dsimp only at hne
                  obtain ⟨k₁, hk₁⟩ := hCallW vs1 op.idNat op.idNat_inDomain
                    (by change evalCall Q' k w _ ≠ _; simp [hc1])
                  have hfwd := (applySpec_forward_ind Q spec hok k₁).2.1 vs1 op.idNat op.idNat_inDomain hk₁
                  cases hq1 : evalCall Q k₁ f vs1 with
                  | timeout => exact absurd hq1 hk₁
                  | stuck | trap | resource _ => exact ⟨k₁, by simp [eval, ha1, hq1]⟩
                  | ok v1 =>
                    rw [hq1] at hfwd
                    generalize hok2 : evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat op.idNat)]) = rw2 at hfwd
                    cases hfwd with
                    | ok hn1 =>
                      rename_i n1
                      rw [op.apply_id_left hn1] at hok2
                      have hm1 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat op.idNat)]) =
                          evalCall Q' k w (vs1 ++ [.lit (.nat op.idNat)]) :=
                        evalCall_mono Q' w _ (Nat.le_max_left k (2 * k₁)) (by simp [hc1])
                      have hm2 : evalCall Q' (max k (2 * k₁)) w (vs1 ++ [.lit (.nat op.idNat)]) =
                          evalCall Q' (2 * k₁) w (vs1 ++ [.lit (.nat op.idNat)]) :=
                        evalCall_mono Q' w _ (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                      rw [hc1] at hm1; rw [hm1, hok2] at hm2
                      simp only [Result.ok.injEq] at hm2; subst hm2
                      have hdom' := nextDomVars_call_ok (f := f) (g := f) (x := r1) (as := args1) hdom
                        (fun _ => ⟨n1, rfl, hn1⟩)
                      have hacc' : (ρ₂.insert r1 (.lit (.nat n1))).get? base = some (.lit (.nat a)) := by
                        rw [nm_get?_insert_ne (by omega), hacc]
                      obtain ⟨k₂, hk₂⟩ := ih k' _ nv a (ρ₁.insert r1 _) (ρ₂.insert r1 _) J₁ J₂
                        (by simp [Code.size] at hm; omega) (by omega) hnv ha hchk hdom'
                        (envAgreesLt_insert hag) hacc' hJ hne
                      refine ⟨max k₁ k₂, ?_⟩
                      simp only [eval, ha1]
                      have hmc : evalCall Q (max k₁ k₂) f vs1 = evalCall Q k₁ f vs1 :=
                        evalCall_mono Q f vs1 (Nat.le_max_left k₁ k₂) (by simp [hq1])
                      have hme : eval Q (max k₁ k₂) (ρ₁.insert r1 (.lit (.nat n1))) J₁ k' =
                          eval Q k₂ (ρ₁.insert r1 (.lit (.nat n1))) J₁ k' :=
                        eval_mono Q (ρ₁.insert r1 (.lit (.nat n1))) J₁ k' (Nat.le_max_right k₁ k₂) hk₂
                      rw [hmc, hq1]; dsimp only; rw [hme]; exact hk₂
                    | resource e => exact absurd hok2 evalCall_ne_resource
        · simp only [eval] at hne
          cases ha1 : evalArgs ρ₁ args1 with
          | none => exact ⟨0, by simp [eval, ha1]⟩
          | some vs1 =>
            rw [← envAgreesLt_args hag (by omega), ha1] at hne; dsimp only at hne
            by_cases hgw : g1 = w
            · subst hgw; exact ⟨0, by simp [eval, ha1, evalCall, w, hnone]⟩
            · cases hc1 : evalCall Q' k g1 vs1 with
              | timeout => rw [hc1] at hne; exact absurd rfl hne
              | stuck | trap | resource _ =>
                obtain ⟨k₁, hk₁⟩ := hCallG g1 vs1 hgw (by change evalCall Q' k g1 vs1 ≠ _; simp [hc1])
                have hfwd := (applySpec_forward_ind Q spec hok k₁).1 g1 vs1 hk₁
                cases hq1 : evalCall Q k₁ g1 vs1 with
                | timeout => exact absurd hq1 hk₁
                | stuck | trap | resource _ => exact ⟨k₁, by simp [eval, ha1, hq1]⟩
                | ok v1 =>
                  rw [hq1] at hfwd
                  generalize hok2 : evalCall Q' (2 * k₁) g1 vs1 = rg2 at hfwd
                  cases hfwd with
                  | ok _ =>
                    have hm1 : evalCall Q' (max k (2 * k₁)) g1 vs1 = evalCall Q' k g1 vs1 :=
                      evalCall_mono Q' g1 vs1 (Nat.le_max_left k (2 * k₁)) (by simp [hc1])
                    have hm2 : evalCall Q' (max k (2 * k₁)) g1 vs1 = evalCall Q' (2 * k₁) g1 vs1 :=
                      evalCall_mono Q' g1 vs1 (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                    rw [hc1] at hm1; rw [hm1, hok2] at hm2; cases hm2
                  | resource e => exact absurd hok2 evalCall_ne_resource
              | ok v_g =>
                rw [hc1] at hne; dsimp only at hne
                obtain ⟨k₁, hk₁⟩ := hCallG g1 vs1 hgw (by change evalCall Q' k g1 vs1 ≠ _; simp [hc1])
                have hfwd := (applySpec_forward_ind Q spec hok k₁).1 g1 vs1 hk₁
                cases hq1 : evalCall Q k₁ g1 vs1 with
                | timeout => exact absurd hq1 hk₁
                | stuck | trap | resource _ => exact ⟨k₁, by simp [eval, ha1, hq1]⟩
                | ok v1 =>
                  rw [hq1] at hfwd
                  generalize hok2 : evalCall Q' (2 * k₁) g1 vs1 = rg2 at hfwd
                  cases hfwd with
                  | ok heq =>
                    have hm1 : evalCall Q' (max k (2 * k₁)) g1 vs1 = evalCall Q' k g1 vs1 :=
                      evalCall_mono Q' g1 vs1 (Nat.le_max_left k (2 * k₁)) (by simp [hc1])
                    have hm2 : evalCall Q' (max k (2 * k₁)) g1 vs1 = evalCall Q' (2 * k₁) g1 vs1 :=
                      evalCall_mono Q' g1 vs1 (Nat.le_max_right k (2 * k₁)) (by simp [hok2])
                    rw [hc1] at hm1; rw [hm1, hok2] at hm2
                    simp only [Result.ok.injEq] at hm2
                    have hvEq : v1 = v_g := heq.trans hm2.symm
                    subst hvEq
                    have hdom' := nextDomVars_call_ok (f := f) (g := g1) (x := r1) (as := args1) hdom
                      (fun hgf => hOrigDom k₁ vs1 v1 (by have : evalCall Q k₁ f vs1 = .ok v1 := by rw [← hgf]; exact hq1
                                                         exact this))
                    have hacc' : (ρ₂.insert r1 v1).get? base = some (.lit (.nat a)) := by
                      rw [nm_get?_insert_ne (by omega), hacc]
                    obtain ⟨k₂, hk₂⟩ := ih k' _ nv a (ρ₁.insert r1 v1) (ρ₂.insert r1 v1) J₁ J₂
                      (by simp [Code.size] at hm; omega) (by omega) hnv ha hchk hdom'
                      (envAgreesLt_insert hag) hacc' hJ hne
                    refine ⟨max k₁ k₂, ?_⟩
                    simp only [eval, ha1]
                    have hmc : evalCall Q (max k₁ k₂) g1 vs1 = evalCall Q k₁ g1 vs1 :=
                      evalCall_mono Q g1 vs1 (Nat.le_max_left k₁ k₂) (by simp [hq1])
                    have hme : eval Q (max k₁ k₂) (ρ₁.insert r1 v1) J₁ k' =
                        eval Q k₂ (ρ₁.insert r1 v1) J₁ k' :=
                      eval_mono Q (ρ₁.insert r1 v1) J₁ k' (Nat.le_max_right k₁ k₂) hk₂
                    rw [hmc, hq1]; dsimp only; rw [hme]; exact hk₂
                  | resource e => exact absurd hok2 evalCall_ne_resource

private theorem applySpec_backward_ind (Q : Program) (spec : Spec) (hok : specOk Q spec = true) :
    ∀ k : Nat,
      (∀ g vs, g ≠ spec.worker → evalCall (applySpec Q spec) k g vs ≠ .timeout →
        ∃ k₁, evalCall Q k₁ g vs ≠ .timeout) ∧
      (∀ vs a, spec.op.inDomain a →
        evalCall (applySpec Q spec) k spec.worker (vs ++ [.lit (.nat a)]) ≠ .timeout →
        ∃ k₁, evalCall Q k₁ spec.orig vs ≠ .timeout) ∧
      (∀ ρ J c, eval (applySpec Q spec) k ρ J c ≠ .timeout →
        ∃ k₁, eval Q k₁ ρ J c ≠ .timeout) ∧
      (∀ fd, Q.fun? spec.orig = some fd → spec.mode = .domSafe →
        ∀ domVars nv a ρ₁ ρ₂ J₁ J₂ c,
          maxCodeVar c < workerBase fd →
          workerBase fd < nv →
          spec.op.inDomain a →
          checkReturnsInDomain spec.orig fd.params.length spec.op domVars c = true →
          DomEnvOk spec.op domVars ρ₁ →
          EnvAgreesLt (workerBase fd) ρ₁ ρ₂ →
          ρ₂.get? (workerBase fd) = some (.lit (.nat a)) →
          Forall2 (AccJRel spec.orig spec.worker fd.params.length spec.op (workerBase fd) (workerBase fd) true a) J₁ J₂ →
          eval (applySpec Q spec) k ρ₂ J₂
            (rewriteTail spec.orig spec.worker fd.params.length spec.op (workerBase fd) true domVars nv c).1 ≠ .timeout →
          ∃ k₁, eval Q k₁ ρ₁ J₁ c ≠ .timeout) := by
  obtain ⟨horig, hwork, hnone, fd, hfd, htobj, hdist, hdom, hdecSpec⟩ := specOk_parts hok
  have hfdOrig := applySpec_fun?_orig hok hfd
  have hfdWork := applySpec_fun?_worker hfd
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    have hCallW : ∀ vs a, spec.op.inDomain a →
        evalCall (applySpec Q spec) k spec.worker (vs ++ [.lit (.nat a)]) ≠ .timeout →
        ∃ k₁, evalCall Q k₁ spec.orig vs ≠ .timeout := by
      intro vs a ha hne
      cases hmd : spec.mode with
      | decSafe decIdx =>
        obtain ⟨p, hpi, hdec⟩ := hdecSpec decIdx hmd
        obtain ⟨K, hterm⟩ := decSafe_terminates_any Q spec.orig fd decIdx p hfd hdist hpi hdec vs
        refine ⟨K, ?_⟩
        rcases hterm with hs | ⟨v, hokV⟩
        · simp [hs]
        · simp [hokV]
      | domSafe =>
        by_cases hlen : vs.length = fd.params.length
        · cases k with
          | zero =>
            have hlenW : (vs ++ [Val.lit (.nat a)]).length = (makeWorker spec fd).params.length := by
              simp [makeWorker, hlen]
            simp only [evalCall, hfdWork] at hne
            rw [hlenW] at hne
            simp only [↓reduceIte] at hne
            exact absurd rfl hne
          | succ k0 =>
            have hlenW : (vs ++ [Val.lit (.nat a)]).length = (makeWorker spec fd).params.length := by
              simp [makeWorker, hlen]
            simp only [evalCall, hfdWork] at hne
            rw [hlenW] at hne
            simp only [↓reduceIte] at hne
            have hbindW : bindAll .leaf ((makeWorker spec fd).params.map (·.1)) (vs ++ [Val.lit (.nat a)]) =
                (bindAll .leaf (fd.params.map (·.1)) vs).insert (workerBase fd) (.lit (.nat a)) := by
              simp only [makeWorker, List.map_append, List.map_cons, List.map_nil]
              exact bindAll_append_one .leaf (fd.params.map (·.1)) vs (workerBase fd) (.lit (.nat a))
                (by simp [hlen])
            rw [hbindW] at hne
            have hbodyW : (makeWorker spec fd).body =
                (rewriteTail spec.orig spec.worker fd.params.length spec.op (workerBase fd) true []
                  (workerBase fd + 1) fd.body).1 := by
              simp [makeWorker, hmd]
            rw [hbodyW] at hne
            obtain ⟨k₁, hk₁⟩ := (ihK k0 (Nat.lt_succ_self _)).2.2.2 fd hfd hmd [] (workerBase fd + 1) a
              (bindAll .leaf (fd.params.map (·.1)) vs)
              ((bindAll .leaf (fd.params.map (·.1)) vs).insert (workerBase fd) (.lit (.nat a)))
              [] [] fd.body (workerBase_gt_body fd) (Nat.lt_succ_self _) ha hdom (domEnvOk_nil _ _)
              (envAgreesLt_insert_ge (fun _ _ => rfl) (Nat.le_refl _)) (nm_get?_insert_self _ _ _) .nil hne
            exact ⟨k₁ + 1, by simp [evalCall, hfd, hlen, hk₁]⟩
        · exact ⟨0, by simp [evalCall, hfd, hlen]⟩
    have hCallG : ∀ g vs, g ≠ spec.worker → evalCall (applySpec Q spec) k g vs ≠ .timeout →
        ∃ k₁, evalCall Q k₁ g vs ≠ .timeout := by
      intro g vs hgw hne
      by_cases hgf : g = spec.orig
      · subst hgf
        by_cases hlen : vs.length = fd.params.length
        · cases k with
          | zero =>
            simp only [evalCall, hfdOrig, makeWrapper, hlen, ↓reduceIte] at hne
            exact absurd rfl hne
          | succ k0 =>
            conv at hne => lhs; unfold evalCall
            rw [hfdOrig] at hne; dsimp only [makeWrapper] at hne
            simp only [hlen, ↓reduceIte, eval] at hne
            rw [evalArgs_append (evalArgs_map_var_bindAll hdist hlen)
              (ws := [Val.lit (.nat spec.op.idNat)]) rfl] at hne
            dsimp only at hne
            exact (ihK k0 (Nat.lt_succ_self _)).2.1 vs spec.op.idNat spec.op.idNat_inDomain hne
        · exact ⟨0, by simp [evalCall, hfd, hlen]⟩
      · have hoth := applySpec_fun?_other (Q := Q) hgf hgw
        cases hgd : Q.fun? g with
        | none => exact ⟨0, by simp [evalCall, hgd]⟩
        | some gd =>
          by_cases hlen : vs.length = gd.params.length
          · cases k with
            | zero =>
              simp only [evalCall, hoth, hgd, hlen, ↓reduceIte] at hne
              exact absurd rfl hne
            | succ k0 =>
              simp only [evalCall, hoth, hgd, hlen, ↓reduceIte] at hne
              obtain ⟨k₁, hk₁⟩ := (ihK k0 (Nat.lt_succ_self _)).2.2.1
                (bindAll .leaf (gd.params.map (·.1)) vs) [] gd.body hne
              exact ⟨k₁ + 1, by simp [evalCall, hgd, hlen, hk₁]⟩
          · exact ⟨0, by simp [evalCall, hgd, hlen]⟩
    refine ⟨hCallG, hCallW, ?_, ?_⟩
    · intro ρ J c hne
      exact eval_id_backward Q spec hok k hCallG (fun k' hk => (ihK k' hk).2.2.1)
        (c.size + jweight J) c ρ J (Nat.le_refl _) hne
    · intro fd' hfd' hmd domVars nv a ρ₁ ρ₂ J₁ J₂ c hmax hnv ha hchk hdom hag hacc hJ hne
      rw [hfd] at hfd'; cases hfd'
      exact eval_worker_domSafe_backward Q spec fd hok hfd hmd k hCallG hCallW
        (fun k' hk => (ihK k' hk).2.2.2 fd hfd hmd)
        (c.size + jweight J₁) c domVars nv a ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _)
        hmax hnv ha hchk hdom hag hacc hJ hne

/-! ## Behavioural refinement (`run_retained`, `run_refines`) and clocked simulation (`tailAssoc_sim`) -/

private theorem applySpec_call_retained (Q : Program) (spec : Spec) (hok : specOk Q spec = true)
    (f : FunId) (hf : f ≠ spec.worker) (vs : List Val) :
    Behaviour.Refines Eq (Sem.behaviour (fun k => Fir.run Q k f vs))
      (Sem.behaviour (fun k => Fir.run (applySpec Q spec) k f vs)) := by
  have hm1 : ClockMono (fun k => Fir.run Q k f vs) := run_mono Q f vs
  have hm2 : ClockMono (fun k => Fir.run (applySpec Q spec) k f vs) := run_mono (applySpec Q spec) f vs
  by_cases hex : ∃ k, Fir.run Q k f vs ≠ .timeout
  · obtain ⟨k, hk⟩ := hex
    rw [Sem.behaviour_of_ne_timeout hm1 hk]
    have hfwd := (applySpec_forward_ind Q spec hok k).1 f vs hk
    by_cases hk2 : Fir.run (applySpec Q spec) (2 * k) f vs = .timeout
    · change evalCall (applySpec Q spec) (2 * k) f vs = .timeout at hk2
      rw [hk2] at hfwd
      rcases hfwd.of_timeout with ht | hs
      · exact absurd ht hk
      · change Behaviour.Refines Eq (evalCall Q k f vs).toBehaviour _
        rw [hs]; exact .stuck
    · rw [Sem.behaviour_of_ne_timeout hm2 hk2]
      exact hfwd.toBehaviour
  · have hdiv : ∀ k, Fir.run Q k f vs = .timeout := fun k =>
      Classical.byContradiction fun hk => hex ⟨k, hk⟩
    rw [Sem.behaviour_of_forall_timeout hdiv]
    have hdiv2 : ∀ k, Fir.run (applySpec Q spec) k f vs = .timeout := fun k =>
      Classical.byContradiction fun hk => by
        obtain ⟨k₁, hk₁⟩ := (applySpec_backward_ind Q spec hok k).1 f vs hf hk
        exact hk₁ (hdiv k₁)
    rw [Sem.behaviour_of_forall_timeout hdiv2]
    exact .diverges

private theorem entryRun_behaviour_refines {n : Nat} {c₁ c₂ : List Nat → Nat → Result Val}
    (hm₁ : ∀ ns, ClockMono (c₁ ns)) (hm₂ : ∀ ns, ClockMono (c₂ ns))
    (href : ∀ ns, Behaviour.Refines Eq (Sem.behaviour (c₁ ns)) (Sem.behaviour (c₂ ns)))
    (ns : List Nat) :
    Behaviour.Refines Eq
      (Sem.behaviour (Sem.entryRun n .erased c₁ ns))
      (Sem.behaviour (Sem.entryRun n .erased c₂ ns)) := by
  unfold Sem.entryRun
  by_cases he : ns.length = n
  · simp only [he, ↓reduceIte]
    exact href ns
  · by_cases hlt : ns.length < n
    · simp only [he, hlt, ↓reduceIte]
      by_cases hnil : ns = []
      · simp only [hnil, ↓reduceIte]; exact Behaviour.Refines.refl (fun _ => rfl)
      · simp only [hnil, ↓reduceIte]; exact Behaviour.Refines.refl (fun _ => rfl)
    · simp only [he, hlt, ↓reduceIte]
      let ns' := ns.take n
      have hmo1 : ClockMono (fun k => (c₁ ns' k).bind fun _ => (Result.stuck : Result Val)) :=
        ClockMono.bind (hm₁ ns') fun _ => ClockMono.const (Result.stuck : Result Val)
      have hmo2 : ClockMono (fun k => (c₂ ns' k).bind fun _ => (Result.stuck : Result Val)) :=
        ClockMono.bind (hm₂ ns') fun _ => ClockMono.const (Result.stuck : Result Val)
      by_cases hex : ∃ k, c₁ ns' k ≠ .timeout
      · obtain ⟨k, hk⟩ := hex
        have hne1 : ((c₁ ns' k).bind fun _ => (Result.stuck : Result Val)) ≠ .timeout := by
          cases hc : c₁ ns' k <;> simp [Result.bind, hc] at hk ⊢
        rw [Sem.behaviour_of_ne_timeout hmo1 hne1]
        have hrb := href ns'
        rw [Sem.behaviour_of_ne_timeout (hm₁ ns') hk] at hrb
        cases hc1 : c₁ ns' k with
        | timeout => exact absurd hc1 hk
        | ok _ => simp [Result.bind]; exact .stuck
        | stuck => simp [Result.bind]; exact .stuck
        | trap =>
          rw [hc1] at hrb; simp only [Result.toBehaviour_trap] at hrb
          generalize hb2 : Sem.behaviour (c₂ ns') = b2 at hrb
          cases hrb with
          | trap =>
            have hex2 : ∃ k₂, c₂ ns' k₂ ≠ .timeout :=
              Classical.byContradiction fun h => by
                have hdiv : ∀ k₂, c₂ ns' k₂ = .timeout := fun k₂ =>
                  Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
                rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
            obtain ⟨k₂, hk₂⟩ := hex2
            rw [Sem.behaviour_of_ne_timeout (hm₂ ns') hk₂] at hb2
            have htr2 : c₂ ns' k₂ = .trap := Result.toBehaviour_injective hb2
            rw [Sem.behaviour_of_ne_timeout hmo2 (k := k₂) (by simp [Result.bind, htr2])]
            simp [Result.bind, htr2]; exact .trap
          | resource e =>
            have hex2 : ∃ k₂, c₂ ns' k₂ ≠ .timeout :=
              Classical.byContradiction fun h => by
                have hdiv : ∀ k₂, c₂ ns' k₂ = .timeout := fun k₂ =>
                  Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
                rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
            obtain ⟨k₂, hk₂⟩ := hex2
            rw [Sem.behaviour_of_ne_timeout (hm₂ ns') hk₂] at hb2
            have hres2 : c₂ ns' k₂ = .resource e := Result.toBehaviour_injective hb2
            rw [Sem.behaviour_of_ne_timeout hmo2 (k := k₂) (by simp [Result.bind, hres2])]
            simp [Result.bind, hres2]; exact .resource e
        | resource e =>
          rw [hc1] at hrb; simp only [Result.toBehaviour_resource] at hrb
          generalize hb2 : Sem.behaviour (c₂ ns') = b2 at hrb
          cases hrb with
          | resource e' =>
            have hex2 : ∃ k₂, c₂ ns' k₂ ≠ .timeout :=
              Classical.byContradiction fun h => by
                have hdiv : ∀ k₂, c₂ ns' k₂ = .timeout := fun k₂ =>
                  Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
                rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
            obtain ⟨k₂, hk₂⟩ := hex2
            rw [Sem.behaviour_of_ne_timeout (hm₂ ns') hk₂] at hb2
            have hres2 : c₂ ns' k₂ = .resource e' := Result.toBehaviour_injective hb2
            rw [Sem.behaviour_of_ne_timeout hmo2 (k := k₂) (by simp [Result.bind, hres2])]
            simp [Result.bind, hres2]; exact .resource e'
      · have hdiv1 : ∀ k, c₁ ns' k = .timeout := fun k =>
          Classical.byContradiction fun hk => hex ⟨k, hk⟩
        have hrb := href ns'
        rw [Sem.behaviour_of_forall_timeout hdiv1] at hrb
        rw [Sem.behaviour_of_forall_timeout (fun k => by simp [Result.bind, ns', hdiv1 k])]
        generalize hb2 : Sem.behaviour (c₂ ns') = b2 at hrb
        cases hrb with
        | diverges =>
          have hdiv2 : ∀ k, c₂ ns' k = .timeout := (Sem.behaviour_eq_diverges_iff (hm₂ ns')).mp hb2
          rw [Sem.behaviour_of_forall_timeout (fun k => by simp [Result.bind, ns', hdiv2 k])]
          exact .diverges
        | resource e =>
          have hex2 : ∃ k₂, c₂ ns' k₂ ≠ .timeout :=
            Classical.byContradiction fun h => by
              have hdiv : ∀ k₂, c₂ ns' k₂ = .timeout := fun k₂ =>
                Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
              rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
          obtain ⟨k₂, hk₂⟩ := hex2
          rw [Sem.behaviour_of_ne_timeout (hm₂ ns') hk₂] at hb2
          have hres2 : c₂ ns' k₂ = .resource e := Result.toBehaviour_injective hb2
          rw [Sem.behaviour_of_ne_timeout hmo2 (k := k₂) (by simp [Result.bind, hres2])]
          simp [Result.bind, hres2]; exact .resource e

theorem applySpec_retained (Q : Program) (spec : Spec) (hok : specOk Q spec = true)
    (i : Nat × List Nat) :
    Behaviour.Refines Eq (Lang.behaviour Q i) (Lang.behaviour (applySpec Q spec) i) := by
  obtain ⟨_, _, hnone, fd, hfd, _, _, _, _⟩ := specOk_parts hok
  obtain ⟨r, ns⟩ := i
  change Behaviour.Refines Eq (Sem.behaviour (firRun Q (r, ns)))
    (Sem.behaviour (firRun (applySpec Q spec) (r, ns)))
  unfold firRun
  rw [applySpec_exports]
  cases Q.exports[r]? with
  | none => exact Behaviour.Refines.refl (fun _ => rfl)
  | some f =>
    dsimp only
    by_cases hfw : f = spec.worker
    · subst hfw
      rw [hnone]; dsimp only
      rw [Sem.behaviour_of_ne_timeout (ClockMono.const _) (k := 0) (by simp)]
      exact .stuck
    · by_cases hfo : f = spec.orig
      · subst hfo
        rw [hfd, applySpec_fun?_orig hok hfd]
        dsimp only [makeWrapper]
        exact entryRun_behaviour_refines (fun ns' => run_mono Q spec.orig (litArgs ns'))
          (fun ns' => run_mono (applySpec Q spec) spec.orig (litArgs ns'))
          (fun ns' => applySpec_call_retained Q spec hok spec.orig hfw (litArgs ns')) ns
      · rw [applySpec_fun?_other hfo hfw]
        cases Q.fun? f with
        | none => exact Behaviour.Refines.refl (fun _ => rfl)
        | some gf =>
          dsimp only
          exact entryRun_behaviour_refines (fun ns' => run_mono Q f (litArgs ns'))
            (fun ns' => run_mono (applySpec Q spec) f (litArgs ns'))
            (fun ns' => applySpec_call_retained Q spec hok f hfw (litArgs ns')) ns

theorem stepOne_retained (Q : Program) (f : FunId) (i : Nat × List Nat) :
    Behaviour.Refines Eq (Lang.behaviour Q i) (Lang.behaviour (stepOne Q f) i) := by
  unfold stepOne
  cases findSpec Q f with
  | none => exact Behaviour.Refines.refl (fun _ => rfl)
  | some spec =>
    dsimp only; split
    · next hok => exact applySpec_retained Q spec hok i
    · exact Behaviour.Refines.refl (fun _ => rfl)

private theorem foldl_stepOne_retained (fs : List FunId) (i : Nat × List Nat) :
    ∀ Q : Program, Behaviour.Refines Eq (Lang.behaviour Q i) (Lang.behaviour (fs.foldl stepOne Q) i) := by
  induction fs with
  | nil => intro Q; exact Behaviour.Refines.refl (fun _ => rfl)
  | cons f rest ih =>
    intro Q
    rw [List.foldl_cons]
    exact ((stepOne_retained Q f i).trans (ih (stepOne Q f))).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-- End-to-end behavioural refinement of `TailAssoc.run` on every input. -/
theorem run_retained (P : Program) (i : Nat × List Nat) :
    Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  foldl_stepOne_retained (List.range P.size) i P

/-- Language-level semantic refinement `Sem.Refines P (TailAssoc.run P)`. -/
theorem run_refines (P : Program) : Sem.Refines P (run P) := by
  intro i
  exact (run_retained P i).mono fun _ _ h => by rw [h]; rfl

open Classical in
/-- Clock witness witnessing `tailAssoc_sim` from `run_retained` and `ClockMono`. -/
noncomputable def clockMap (P : Program) (i : Nat × List Nat) (k : Nat) : Nat :=
  if h : ∃ k₁, firRun P i k₁ ≠ .timeout then Classical.choose h else k

/-- Clocked simulation `Sim Eq (clockMap P i) (firRun P i) (firRun (TailAssoc.run P) i)`. -/
theorem tailAssoc_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P i) (firRun P i) (firRun (run P) i) := by
  have hm1 : ClockMono (firRun P i) := Lang.mono P i
  have hm2 : ClockMono (firRun (run P) i) := Lang.mono (run P) i
  have hret := run_retained P i
  refine ⟨?_, ?_⟩
  · intro k hk
    change Behaviour.Refines Eq (Sem.behaviour (firRun P i)) (Sem.behaviour (firRun (run P) i)) at hret
    rw [Sem.behaviour_of_ne_timeout hm1 hk] at hret
    cases hr1 : firRun P i k with
    | timeout => exact absurd hr1 hk
    | stuck => exact ⟨0, .stuck⟩
    | ok v =>
      rw [hr1, Result.toBehaviour_ok] at hret
      generalize hb2 : Sem.behaviour (firRun (run P) i) = b2 at hret
      cases hret with
      | terminates heq =>
        subst heq
        have hex2 : ∃ k₂, firRun (run P) i k₂ ≠ .timeout :=
          Classical.byContradiction fun h => by
            have hdiv : ∀ k₂, firRun (run P) i k₂ = .timeout := fun k₂ =>
              Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
            rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
        obtain ⟨k₂, hk₂⟩ := hex2
        rw [Sem.behaviour_of_ne_timeout hm2 hk₂] at hb2
        have hok2 : firRun (run P) i k₂ = .ok v := Result.toBehaviour_injective hb2
        exact ⟨k₂, by rw [hok2]; exact .ok rfl⟩
      | resource e =>
        have hex2 : ∃ k₂, firRun (run P) i k₂ ≠ .timeout :=
          Classical.byContradiction fun h => by
            have hdiv : ∀ k₂, firRun (run P) i k₂ = .timeout := fun k₂ =>
              Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
            rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
        obtain ⟨k₂, hk₂⟩ := hex2
        rw [Sem.behaviour_of_ne_timeout hm2 hk₂] at hb2
        have hres2 : firRun (run P) i k₂ = .resource e := Result.toBehaviour_injective hb2
        exact ⟨k₂, by rw [hres2]; exact .resource e⟩
    | trap =>
      rw [hr1, Result.toBehaviour_trap] at hret
      generalize hb2 : Sem.behaviour (firRun (run P) i) = b2 at hret
      cases hret with
      | trap =>
        have hex2 : ∃ k₂, firRun (run P) i k₂ ≠ .timeout :=
          Classical.byContradiction fun h => by
            have hdiv : ∀ k₂, firRun (run P) i k₂ = .timeout := fun k₂ =>
              Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
            rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
        obtain ⟨k₂, hk₂⟩ := hex2
        rw [Sem.behaviour_of_ne_timeout hm2 hk₂] at hb2
        have htr2 : firRun (run P) i k₂ = .trap := Result.toBehaviour_injective hb2
        exact ⟨k₂, by rw [htr2]; exact .trap⟩
      | resource e =>
        have hex2 : ∃ k₂, firRun (run P) i k₂ ≠ .timeout :=
          Classical.byContradiction fun h => by
            have hdiv : ∀ k₂, firRun (run P) i k₂ = .timeout := fun k₂ =>
              Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
            rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
        obtain ⟨k₂, hk₂⟩ := hex2
        rw [Sem.behaviour_of_ne_timeout hm2 hk₂] at hb2
        have hres2 : firRun (run P) i k₂ = .resource e := Result.toBehaviour_injective hb2
        exact ⟨k₂, by rw [hres2]; exact .resource e⟩
    | resource e =>
      rw [hr1, Result.toBehaviour_resource] at hret
      generalize hb2 : Sem.behaviour (firRun (run P) i) = b2 at hret
      cases hret with
      | resource e' =>
        have hex2 : ∃ k₂, firRun (run P) i k₂ ≠ .timeout :=
          Classical.byContradiction fun h => by
            have hdiv : ∀ k₂, firRun (run P) i k₂ = .timeout := fun k₂ =>
              Classical.byContradiction fun hk2 => h ⟨k₂, hk2⟩
            rw [Sem.behaviour_of_forall_timeout hdiv] at hb2; cases hb2
        obtain ⟨k₂, hk₂⟩ := hex2
        rw [Sem.behaviour_of_ne_timeout hm2 hk₂] at hb2
        have hres2 : firRun (run P) i k₂ = .resource e' := Result.toBehaviour_injective hb2
        exact ⟨k₂, by rw [hres2]; exact .resource e'⟩
  · intro k hk
    unfold clockMap at hk
    split at hk
    · next hex => exact absurd hk (Classical.choose_spec hex)
    · next hnex =>
      have hdiv1 : ∀ k₁, firRun P i k₁ = .timeout := fun k₁ =>
        Classical.byContradiction fun hk1 => hnex ⟨k₁, hk1⟩
      change Behaviour.Refines Eq (Sem.behaviour (firRun P i)) (Sem.behaviour (firRun (run P) i)) at hret
      rw [Sem.behaviour_of_forall_timeout hdiv1] at hret
      generalize hb2 : Sem.behaviour (firRun (run P) i) = b2 at hret
      cases hret with
      | diverges =>
        exact .inl ((Sem.behaviour_eq_diverges_iff hm2).mp hb2 k)
      | resource e =>
        by_cases htk : firRun (run P) i k = .timeout
        · exact .inl htk
        · rw [Sem.behaviour_of_ne_timeout hm2 htk] at hb2
          exact .inr ⟨e, Result.toBehaviour_injective hb2⟩

/-! ## Call-level refinement and parameter preservation -/

/-- Call-level behavioural refinement of one validated `applySpec` for every callee: the
fresh worker slot is unbound in `Q`, so calls to it are stuck in the source. -/
theorem applySpec_call_refines (Q : Program) (spec : Spec) (hok : specOk Q spec = true)
    (f : FunId) (vs : List Val) :
    Behaviour.Refines Eq (Sem.behaviour (fun k => Fir.run Q k f vs))
      (Sem.behaviour (fun k => Fir.run (applySpec Q spec) k f vs)) := by
  by_cases hfw : f = spec.worker
  · obtain ⟨_, _, hnone, _⟩ := specOk_parts hok
    subst hfw
    have hst : (fun k => Fir.run Q k spec.worker vs) = fun _ => (.stuck : Result Val) := by
      funext k
      show evalCall Q k spec.worker vs = .stuck
      simp only [evalCall, hnone]
    rw [hst, Sem.behaviour_of_ne_timeout (ClockMono.const _) (k := 0) (by simp)]
    exact .stuck
  · exact applySpec_call_retained Q spec hok f hfw vs

theorem stepOne_call_refines (Q : Program) (g f : FunId) (vs : List Val) :
    Behaviour.Refines Eq (Sem.behaviour (fun k => Fir.run Q k f vs))
      (Sem.behaviour (fun k => Fir.run (stepOne Q g) k f vs)) := by
  unfold stepOne
  cases findSpec Q g with
  | none => exact Behaviour.Refines.refl (fun _ => rfl)
  | some spec =>
    dsimp only; split
    · next hok => exact applySpec_call_refines Q spec hok f vs
    · exact Behaviour.Refines.refl (fun _ => rfl)

private theorem foldl_stepOne_call_refines (fs : List FunId) (f : FunId) (vs : List Val) :
    ∀ Q : Program, Behaviour.Refines Eq (Sem.behaviour (fun k => Fir.run Q k f vs))
      (Sem.behaviour (fun k => Fir.run (fs.foldl stepOne Q) k f vs)) := by
  induction fs with
  | nil => intro Q; exact Behaviour.Refines.refl (fun _ => rfl)
  | cons g rest ih =>
    intro Q
    rw [List.foldl_cons]
    exact ((stepOne_call_refines Q g f vs).trans (ih (stepOne Q g))).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-- Call-level behavioural refinement of `TailAssoc.run` for every callee and argument list. -/
theorem run_call_refines (P : Program) (f : FunId) (vs : List Val) :
    Behaviour.Refines Eq (Sem.behaviour (fun k => Fir.run P k f vs))
      (Sem.behaviour (fun k => Fir.run (run P) k f vs)) :=
  foldl_stepOne_call_refines (List.range P.size) f vs P

theorem applySpec_fun_params (Q : Program) (spec : Spec) (hok : specOk Q spec = true)
    {f : FunId} {fd : Fun} (hfd : Q.fun? f = some fd) :
    ∃ fd', (applySpec Q spec).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  obtain ⟨_, _, hnone, _⟩ := specOk_parts hok
  by_cases hfw : f = spec.worker
  · subst hfw; rw [hnone] at hfd; cases hfd
  · by_cases hfo : f = spec.orig
    · subst hfo
      exact ⟨makeWrapper spec fd, applySpec_fun?_orig hok hfd, rfl⟩
    · exact ⟨fd, by rw [applySpec_fun?_other hfo hfw, hfd], rfl⟩

theorem stepOne_fun_params (Q : Program) (g : FunId) {f : FunId} {fd : Fun}
    (hfd : Q.fun? f = some fd) :
    ∃ fd', (stepOne Q g).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold stepOne
  cases findSpec Q g with
  | none => exact ⟨fd, hfd, rfl⟩
  | some spec =>
    dsimp only; split
    · next hok => exact applySpec_fun_params Q spec hok hfd
    · exact ⟨fd, hfd, rfl⟩

private theorem foldl_stepOne_fun_params (fs : List FunId) :
    ∀ (Q : Program) {f : FunId} {fd : Fun}, Q.fun? f = some fd →
      ∃ fd', (fs.foldl stepOne Q).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  induction fs with
  | nil => intro Q f fd h; exact ⟨fd, h, rfl⟩
  | cons g rest ih =>
    intro Q f fd h
    rw [List.foldl_cons]
    obtain ⟨fd1, h1, hp1⟩ := stepOne_fun_params Q g h
    obtain ⟨fd2, h2, hp2⟩ := ih (stepOne Q g) h1
    exact ⟨fd2, h2, hp2.trans hp1⟩

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length :=
  foldl_stepOne_fun_params (List.range P.size) P hfd

end IxCC.Own.Plain.TailAssoc



