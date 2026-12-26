import IxCCAiur.DeadJpErase
import IxCC.Fir.Semantics
import IxCC.Fir.Proof.Unfold

/-! # Certified Semantic Equivalence of Dead Join-Point Erasure (`IxCCAiur.DeadJpEraseProof`)

Proves exact two-way big-step semantic equality for `IxCCAiur.DeadJpErase.eraseProgram`:
```
evalCall (eraseProgram P).1 k f vs = evalCall P k f vs
```
for every FIR program `P`, fuel `k`, function `f`, and argument list `vs`.

In particular, both backward soundness (`evalCall P' k f vs = .ok v → evalCall P k f vs = .ok v`)
and forward preservation hold unconditionally, with zero custom axioms. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.DeadJpErase

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Fun Program Val Env JEntry
  jweight lookupJ evalRhs eval evalAlts evalCall run evalArgs bindAll)

/-! ## 1. Counting / Pure Correspondence & Program Accessors -/

mutual

theorem eraseCodeCount_fst : ∀ c : Code, (eraseCodeCount c).1 = eraseCode c
  | .bind x r k => by
    simp only [eraseCodeCount, eraseCode, ← eraseCodeCount_fst k]
  | .jp j ps r b k => by
    simp only [eraseCodeCount, eraseCode, ← eraseCodeCount_fst k]
    split
    · rfl
    · simp only [← eraseCodeCount_fst b]
  | .case x alts d => by
    simp only [eraseCodeCount, eraseCode, ← eraseAltsCount_fst alts, ← eraseOptCount_fst d]
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => rfl

theorem eraseAltsCount_fst : ∀ alts : List Alt, (eraseAltsCount alts).1 = eraseAlts alts
  | [] => rfl
  | .mk key b :: rest => by
    simp only [eraseAltsCount, eraseAlts, ← eraseCodeCount_fst b, ← eraseAltsCount_fst rest]

theorem eraseOptCount_fst : ∀ d : Option Code, (eraseOptCount d).1 = eraseOpt d
  | none => rfl
  | some c => by
    simp only [eraseOptCount, eraseOpt, ← eraseCodeCount_fst c]

end

theorem eraseFunCount_fst (fd : Fun) : (eraseFunCount fd).1 = eraseFun fd := by
  simp only [eraseFunCount, eraseFun, ← eraseCodeCount_fst fd.body]

theorem mapCountNatMap_fst {α β : Type} (f : α → β × Nat) :
    ∀ m : Src.NatMap α, (mapCountNatMap f m).1 = m.map (fun a => (f a).1)
  | .leaf => rfl
  | .node v z o => by
    cases v with
    | none => simp only [mapCountNatMap, Src.NatMap.map, Option.map_none,
        mapCountNatMap_fst f z, mapCountNatMap_fst f o]
    | some a => simp only [mapCountNatMap, Src.NatMap.map, Option.map_some,
        mapCountNatMap_fst f z, mapCountNatMap_fst f o]

theorem natMap_get?_map {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?_node_eq]
    split
    · rfl
    · split
      · exact natMap_get?_map f z _
      · exact natMap_get?_map f o _

theorem eraseProgram_ctors (P : Program) : (eraseProgram P).1.ctors = P.ctors := rfl
theorem eraseProgram_known (P : Program) : (eraseProgram P).1.known = P.known := rfl
theorem eraseProgram_exports (P : Program) : (eraseProgram P).1.exports = P.exports := rfl
theorem eraseProgram_size (P : Program) : (eraseProgram P).1.size = P.size := rfl

theorem eraseProgram_fun? (P : Program) (f : FunId) :
    (eraseProgram P).1.fun? f = (P.fun? f).map eraseFun := by
  unfold Program.fun? eraseProgram
  change (mapCountNatMap eraseFunCount P.funs).1.get? f = (P.funs.get? f).map eraseFun
  rw [mapCountNatMap_fst, natMap_get?_map]
  have hfun : (fun a => (eraseFunCount a).1) = eraseFun := funext eraseFunCount_fst
  rw [hfun]

theorem evalRhs_eraseProgram (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (eraseProgram P).1 ρ r = evalRhs P ρ r := by
  cases r <;> rfl

/-! ## 2. Join-Stack Relation -/

/-- Two join-stack entries match when all metadata agrees and the erased entry holds the
dead-jp-erased body of the original entry. -/
def JEntryRel (e' e : JEntry) : Prop :=
  e'.id = e.id ∧ e'.charged = e.charged ∧ e'.env = e.env ∧
  e'.params = e.params ∧ e'.isRec = e.isRec ∧ e'.body = eraseCode e.body

/-- Join-stack simulation relation: `J'` is obtained from `J` by erasing dead join points inside
each entry's body and dropping entries whose `id` is not in `live`. Every matched pair `(e', e)`
requires its tails `(rest', rest)` to agree on every non-shadowed free jump of `e'.body`. -/
def JStackRel : List JEntry → List JEntry → (JoinId → Prop) → Prop
  | [], [], _ => True
  | [], e :: rest, live => ¬ live e.id ∧ JStackRel [] rest live
  | _ :: _, [], _ => False
  | e' :: rest', e :: rest, live =>
    (JEntryRel e' e ∧
      JStackRel rest' rest (fun j =>
        (j ≠ e'.id ∧ live j) ∨
        (if e'.isRec then j ≠ e'.id ∧ codeHasJmp j e'.body = true
         else codeHasJmp j e'.body = true)))
    ∨
    (¬ live e.id ∧ JStackRel (e' :: rest') rest live)

theorem JStackRel.mono {live₁ live₂ : JoinId → Prop}
    (hsub : ∀ j, live₁ j → live₂ j) :
    ∀ {J' J : List JEntry}, JStackRel J' J live₂ → JStackRel J' J live₁
  | [], [], _ => trivial
  | [], e :: rest, ⟨hnot, hrest⟩ =>
    ⟨fun h => hnot (hsub e.id h), JStackRel.mono hsub hrest⟩
  | _ :: _, [], h => False.elim h
  | e' :: rest', e :: rest, h => by
    rcases h with ⟨he, hrest⟩ | ⟨hnot, hrest⟩
    · left
      refine ⟨he, JStackRel.mono ?_ hrest⟩
      intro j hj
      rcases hj with ⟨hne, hl⟩ | hb
      · exact Or.inl ⟨hne, hsub j hl⟩
      · exact Or.inr hb
    · right
      exact ⟨fun hl => hnot (hsub e.id hl), JStackRel.mono hsub hrest⟩

theorem JStackRel.skip_right {J' J : List JEntry} {e : JEntry} {live : JoinId → Prop}
    (hnot : ¬ live e.id) (h : JStackRel J' J live) :
    JStackRel J' (e :: J) live := by
  cases J' with
  | nil => exact ⟨hnot, h⟩
  | cons _ _ => exact Or.inr ⟨hnot, h⟩

theorem lookupJ_of_JStackRel {j : JoinId} {live : JoinId → Prop} (hlive : live j) :
    ∀ {J' J : List JEntry}, JStackRel J' J live →
      (lookupJ j J' = none ∧ lookupJ j J = none) ∨
      ∃ e' rest' e rest,
        lookupJ j J' = some (e', rest') ∧
        lookupJ j J = some (e, rest) ∧
        JEntryRel e' e ∧
        JStackRel (e'.after rest') (e.after rest) (fun j' => codeHasJmp j' e'.body = true)
  | [], [], _ => Or.inl ⟨rfl, rfl⟩
  | [], e :: rest, ⟨hnot, hrest⟩ => by
    have hne : e.id ≠ j := fun heq => hnot (heq ▸ hlive)
    have ih := lookupJ_of_JStackRel hlive hrest
    have hskip : lookupJ j (e :: rest) = lookupJ j rest := by simp [lookupJ, hne]
    rw [hskip]
    exact ih
  | _ :: _, [], h => False.elim h
  | e' :: rest', e :: rest, h => by
    rcases h with ⟨he, hrest⟩ | ⟨hnot, hrest⟩
    · obtain ⟨hid, hch, henv, hps, hrec, hbody⟩ := he
      by_cases hj : e'.id = j
      · right
        have hj' : e.id = j := hid.symm.trans hj
        refine ⟨e', rest', e, rest, ?_, ?_, ⟨hid, hch, henv, hps, hrec, hbody⟩, ?_⟩
        · simp [lookupJ, hj]
        · simp [lookupJ, hj']
        · unfold JEntry.after
          rw [← hrec]
          cases hr : e'.isRec with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine JStackRel.mono (fun j' hj' => Or.inr ?_) hrest
            simpa [hr] using hj'
          | true =>
            simp only [↓reduceIte]
            left
            refine ⟨⟨hid, rfl, henv, hps, rfl, hbody⟩, ?_⟩
            refine JStackRel.mono ?_ hrest
            intro j' hj'
            simp only [hr, ↓reduceIte] at hj' ⊢
            rcases hj' with h1 | h2
            · exact Or.inr h1
            · exact Or.inr h2
      · have hj' : e.id ≠ j := fun h' => hj (hid.trans h')
        have hskip1 : lookupJ j (e' :: rest') = lookupJ j rest' := by simp [lookupJ, hj]
        have hskip2 : lookupJ j (e :: rest) = lookupJ j rest := by simp [lookupJ, hj']
        rw [hskip1, hskip2]
        have hlive' : (j ≠ e'.id ∧ live j) ∨
            (if e'.isRec then j ≠ e'.id ∧ codeHasJmp j e'.body = true
             else codeHasJmp j e'.body = true) :=
          Or.inl ⟨Ne.symm hj, hlive⟩
        exact lookupJ_of_JStackRel hlive' hrest
    · have hne : e.id ≠ j := fun heq => hnot (heq ▸ hlive)
      have hskip : lookupJ j (e :: rest) = lookupJ j rest := by simp [lookupJ, hne]
      rw [hskip]
      exact lookupJ_of_JStackRel hlive hrest

/-! ## 3. Exact Two-Way Evaluation Equivalence -/

private abbrev SimIH (P : Program) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs, evalCall (eraseProgram P).1 j f vs = evalCall P j f vs) ∧
    (∀ ρ J' J c,
      JStackRel J' J (fun id => codeHasJmp id (eraseCode c) = true) →
      eval (eraseProgram P).1 j ρ J' (eraseCode c) = eval P j ρ J c)

private theorem evalCall_step {P : Program} {k : Nat} (ih : SimIH P k)
    (f : FunId) (vs : List Val) :
    evalCall (eraseProgram P).1 k f vs = evalCall P k f vs := by
  unfold evalCall
  rw [eraseProgram_fun?]
  cases hfun : P.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, eraseFun]
    split
    · cases k with
      | zero => rfl
      | succ k' =>
        exact (ih k' (Nat.lt_succ_self k')).2 _ [] [] fd.body trivial
    · rfl

mutual

private theorem eval_step {P : Program} {k : Nat} (ih : SimIH P k) :
    ∀ (ρ : Env) (J' J : List JEntry) (c : Code),
      JStackRel J' J (fun id => codeHasJmp id (eraseCode c) = true) →
      eval (eraseProgram P).1 k ρ J' (eraseCode c) = eval P k ρ J c
  | ρ, J', J, .bind x (.call f as) c', hJ => by
    simp only [eraseCode]
    rw [Fir.eval_bindCall, Fir.eval_bindCall]
    cases evalArgs ρ as with
    | none => rfl
    | some vs =>
      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
      rw [evalCall_step ih f vs]
      cases evalCall P k f vs with
      | ok v =>
        simp only [Sem.Result.bind_ok]
        exact eval_step ih (ρ.insert x v) J' J c' hJ
      | timeout | resource _ | trap | stuck => rfl
  | ρ, J', J, .bind x (.arg a) c', hJ => by
    simp only [eraseCode]
    rw [Fir.eval_bind_arg, Fir.eval_bind_arg, evalRhs_eraseProgram]
    cases evalRhs P ρ (.arg a) with
    | ok v =>
      simp only [Sem.Result.bind_ok]
      exact eval_step ih (ρ.insert x v) J' J c' hJ
    | timeout | resource _ | trap | stuck => rfl
  | ρ, J', J, .bind x (.ctor ci as) c', hJ => by
    simp only [eraseCode]
    rw [Fir.eval_bind_ctor, Fir.eval_bind_ctor, evalRhs_eraseProgram]
    cases evalRhs P ρ (.ctor ci as) with
    | ok v =>
      simp only [Sem.Result.bind_ok]
      exact eval_step ih (ρ.insert x v) J' J c' hJ
    | timeout | resource _ | trap | stuck => rfl
  | ρ, J', J, .bind x (.proj y ci i) c', hJ => by
    simp only [eraseCode]
    rw [Fir.eval_bind_proj, Fir.eval_bind_proj, evalRhs_eraseProgram]
    cases evalRhs P ρ (.proj y ci i) with
    | ok v =>
      simp only [Sem.Result.bind_ok]
      exact eval_step ih (ρ.insert x v) J' J c' hJ
    | timeout | resource _ | trap | stuck => rfl
  | ρ, J', J, .bind x (.prim op as) c', hJ => by
    simp only [eraseCode]
    rw [Fir.eval_bind_prim, Fir.eval_bind_prim, evalRhs_eraseProgram]
    cases evalRhs P ρ (.prim op as) with
    | ok v =>
      simp only [Sem.Result.bind_ok]
      exact eval_step ih (ρ.insert x v) J' J c' hJ
    | timeout | resource _ | trap | stuck => rfl
  | ρ, J', J, .jp j ps r b c', hJ => by
    simp only [eraseCode] at hJ ⊢
    by_cases huse : codeHasJmp j (eraseCode c') = true
    · simp only [huse, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hJ ⊢
      rw [Fir.eval_jp, Fir.eval_jp]
      let e' : JEntry := { id := j, charged := false, env := ρ, params := ps, body := eraseCode b, isRec := r }
      let e  : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := r }
      have hJ' : JStackRel (e' :: J') (e :: J) (fun id => codeHasJmp id (eraseCode c') = true) := by
        left
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, JStackRel.mono ?_ hJ⟩
        intro id hid
        simp only [codeHasJmp, Bool.or_eq_true]
        rcases hid with ⟨hne, hk⟩ | hb
        · right
          have hbeq : (j == id) = false := beq_false_of_ne (Ne.symm hne)
          simp [hbeq, hk]
        · left
          cases r with
          | false => simpa using hb
          | true =>
            dsimp only [e'] at hb
            simp only [↓reduceIte] at hb
            have hbeq : (j == id) = false := beq_false_of_ne (Ne.symm hb.1)
            simpa [hbeq] using hb.2
      exact eval_step ih ρ (e' :: J') (e :: J) c' hJ'
    · have huseF : codeHasJmp j (eraseCode c') = false := Bool.eq_false_iff.mpr huse
      simp only [huseF, Bool.not_false, ↓reduceIte] at hJ ⊢
      rw [Fir.eval_jp]
      let e : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := r }
      have hJ' : JStackRel J' (e :: J) (fun id => codeHasJmp id (eraseCode c') = true) :=
        JStackRel.skip_right (by simpa [e] using huse) hJ
      exact eval_step ih ρ J' (e :: J) c' hJ'
  | ρ, J', J, .jmp j as, hJ => by
    simp only [eraseCode] at hJ ⊢
    rw [Fir.eval_jmp, Fir.eval_jmp]
    have hlive : codeHasJmp j (.jmp j as) = true := by simp [codeHasJmp]
    rcases lookupJ_of_JStackRel hlive hJ with ⟨h1, h2⟩ | ⟨e', rest', e, rest, h1, h2, he, hJ'⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      obtain ⟨_, hch, henv, hps, _, hbody⟩ := he
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
        unfold Fir.jumpTo
        rw [hps]
        split
        · rw [hch, henv, hbody]
          cases hc : e.charged with
          | true =>
            simp only [↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' =>
              exact (ih k' (Nat.lt_succ_self k')).2 _ (e'.after rest') (e.after rest) e.body
                (by simpa [hbody] using hJ')
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hw : e.body.size + jweight (e.after rest) < Code.size (.jmp j as) + jweight J := by
              have hl := Fir.lookupJ_weight j h2
              rw [JEntry.jweight_after]
              simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hl
              simp only [Code.size]
              omega
            exact eval_step ih (bindAll e.env e.params vs) (e'.after rest') (e.after rest) e.body
              (by simpa [hbody] using hJ')
        · rfl
  | ρ, J', J, .case x alts d, hJ => by
    simp only [eraseCode] at hJ ⊢
    rw [Fir.eval_case, Fir.eval_case, eraseProgram_known]
    cases ρ.get? x with
    | none => rfl
    | some v =>
      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
      cases v.asCtor P.known with
      | none => rfl
      | some p =>
        exact evalAlts_step ih ρ J' J p.1 alts d hJ
  | ρ, _, _, .ret a, _ => by
    simp only [eraseCode]
    rw [Fir.eval_ret, Fir.eval_ret]
  | ρ, _, _, .tcall f as, _ => by
    simp only [eraseCode]
    rw [Fir.eval_tcall, Fir.eval_tcall]
    cases evalArgs ρ as with
    | none => rfl
    | some vs =>
      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
      exact evalCall_step ih f vs
  | _, _, _, .trap, _ => by
    simp only [eraseCode]
    rw [Fir.eval_trap, Fir.eval_trap]
termination_by _ _ J c _ => c.size + jweight J
decreasing_by
  all_goals first
    | exact hw
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem evalAlts_step {P : Program} {k : Nat} (ih : SimIH P k) :
    ∀ (ρ : Env) (J' J : List JEntry) (key : Key.CtorKey) (alts : List Alt) (d : Option Code),
      JStackRel J' J (fun id => (altsHasJmp id (eraseAlts alts) || optHasJmp id (eraseOpt d)) = true) →
      evalAlts (eraseProgram P).1 k ρ J' key (eraseAlts alts) (eraseOpt d) =
        evalAlts P k ρ J key alts d
  | ρ, J', J, key, [], none, _ => by
    simp [eraseAlts, eraseOpt, evalAlts]
  | ρ, J', J, key, [], some c, hJ => by
    simp only [eraseAlts, eraseOpt, evalAlts]
    have hJ' : JStackRel J' J (fun id => codeHasJmp id (eraseCode c) = true) :=
      JStackRel.mono (fun id hid => by simp [eraseOpt, optHasJmp, hid]) hJ
    exact eval_step ih ρ J' J c hJ'
  | ρ, J', J, key, .mk key' b :: rest, d, hJ => by
    have _hbpos : 0 < b.size := Code.size_pos b
    simp only [eraseAlts, evalAlts]
    split
    · have hJ' : JStackRel J' J (fun id => codeHasJmp id (eraseCode b) = true) :=
        JStackRel.mono (fun id hid => by simp [eraseAlts, altsHasJmp, hid]) hJ
      exact eval_step ih ρ J' J b hJ'
    · have hJ' : JStackRel J' J (fun id => (altsHasJmp id (eraseAlts rest) || optHasJmp id (eraseOpt d)) = true) :=
        JStackRel.mono (fun id hid => by
          simp only [eraseAlts, altsHasJmp, Bool.or_eq_true] at hid ⊢
          rcases hid with hr | hd
          · exact Or.inl (Or.inr hr)
          · exact Or.inr hd) hJ
      exact evalAlts_step ih ρ J' J key rest d hJ'
termination_by _ _ J _ alts d _ => Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals try simp only [Code.optSize]
  all_goals omega

end

private theorem sim_strong (P : Program) : ∀ k, SimIH P k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimIH P j := ih j hjk
    exact ⟨evalCall_step ihJ, eval_step ihJ⟩

/-- **Main Semantic Equivalence Theorem for Dead Join-Point Erasure**:
`eraseProgram P` produces the exact same big-step `Fir.evalCall` result as `P` for every fuel
`k`, function `f`, and argument list `vs`. -/
theorem evalCall_eraseProgram (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (eraseProgram P).1 k f vs = evalCall P k f vs :=
  evalCall_step (sim_strong P k) f vs

/-- **Exact `Fir.run` Equivalence Theorem**. -/
theorem run_eraseProgram (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    run (eraseProgram P).1 k f vs = run P k f vs :=
  evalCall_eraseProgram P k f vs

/-- **Backward Soundness Corollary** (matches `DeadFieldErase.evalCall_deadFieldErase_lit` shape):
if `(eraseProgram P).1` evaluates `f vs` to `.ok v`, then `P` evaluates `f vs` to the exact same
`.ok v`. -/
theorem evalCall_deadJpErase_backward {P : Program} {k : Nat} {f : FunId} {vs : List Val}
    {v : Val} (h : evalCall (eraseProgram P).1 k f vs = .ok v) :
    evalCall P k f vs = .ok v := by
  rwa [evalCall_eraseProgram] at h

/-! ## 4. Axiom Locks -/

/-- info: 'IxCC.AiurBackend.DeadJpErase.evalCall_eraseProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_eraseProgram

/-- info: 'IxCC.AiurBackend.DeadJpErase.evalCall_deadJpErase_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadJpErase_backward

end IxCC.AiurBackend.DeadJpErase
