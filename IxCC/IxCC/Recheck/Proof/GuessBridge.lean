import IxCC.Src.EvalG
import IxCC.Recheck.Proof.RunFir
import IxCC.Recheck.Proof.StructuredFront

/-! # `Src.RunG ↔ Fir` Bridge Across `Recheck.runFir` (`IxCC.Recheck.Proof.GuessBridge`)

Bridges the thin relational `SrcG` operational semantics (`IxCC.Src.RunG` / `IxCC.Src.EvalG`)
and deterministic `SrcEval` (`IxCC.Src.run` / `IxCC.Src.eval`) across the checked front-half
pipeline `Recheck.runFir` (`Recheck.front_fir`, `Recheck.front_fir_structured_forward_vr`,
`Recheck.front_fir_structured_backward`) into `Fir.run`.

Strictly production `IxCC.*` imports ONLY (zero `IxCCGrounding`, `IxCCCorrect`, or `IxCK` proof
imports), keeping the `check-build-graph` and `check-trusted-externs` import boundaries intact.

## Main Results

1. **Inclusion & No-Guess Collapse (`Src.run ↔ Src.RunG`, `Src.eval ↔ Src.EvalG`)**:
   - `run_implies_runG`, `runAt_implies_runG`: every deterministic `Src.run` / `Src.runAt`
     derivation lifts unconditionally into `Src.RunG`.
   - `runG_of_noGuess_eq_run`, `runG_of_noGuessReach_eq_run`, `runG_of_empty_table_eq_run`:
     whenever `p.table.guessOf root = none` (in particular when `p.table.guess = .leaf` or no
     `AxiomReach`-reachable constant has a `guess` entry), `Src.RunG` coincides with deterministic
     `Src.run`.
   - `evalG_of_guessFree_eq_eval`: term-level collapse whenever every constant occurring in `t`
     has no `guess` entry (`TermGuessFree`).
2. **Deterministic & Observation-Level Guess Agreement (`GuessDetAgree`, `GuessObsAgree`)**:
   - `runG_to_runAt_of_detAgree` / `runG_to_run_of_detAgree`: arbitrary-depth `RunG` derivations
     collapse to deterministic `Src.runAt` / `Src.run` under `GuessDetAgree`.
   - `runG_to_runAt_of_obsAgree` / `runG_to_run_of_obsAgree`: observation-level collapse allowing
     guessed witnesses and deterministic values to differ on erased proof slots (`.irr`).
3. **Table Guess Preservation across `Recheck.runFir`**:
   - `runFir_table_guess_validated`: every `guess` entry in `f.src.table.guess` of an accepted
     `FrontFir` passed `Src.Table.Guess.validateGuess P`.
   - `runFir_table_guess_leaf_of_nil`: empty `c.table.guess = []` yields `f.src.table.guess = .leaf`.
4. **`Src.RunG ↔ Fir.run` Front-Half Bridges**:
   - `front_fir_guess_backward` / `front_fir_guess_backward_cap` (`Nat` inputs via `front_fir` /
     `front_fir_cap`) and `front_fir_structured_guess_backward` /
     `front_fir_structured_guess_backward_safe` (arbitrary `StructuredArgs`).
   - `front_fir_of_runG_det` (`GuessDetAgree` → `Fir.run` retaining `Fir.Proof.VR`),
     `front_fir_guess_forward` (`GuessObsAgree f.src f.srcObs` → `Fir.run` retaining `Fir.Proof.VR`),
     `front_fir_guess_forward_box` (non-lossy `BoxObs`), `front_fir_guess_forward_nat` /
     `front_fir_guess_forward_nat_cap` (`Nat` inputs via `front_fir` / `front_fir_cap`),
     `front_fir_of_runG_noGuess`, and `front_fir_guess_verify_obs`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)
open IxCC.Lam.Erase.Proof (CheckedProgram)

/-! ## Section 1: Lifting, No-Guess Collapse, and Deterministic Agreement -/

/-- Every deterministic `Src.run p k root args = .ok v` lifts unconditionally into `Src.RunG`. -/
theorem run_implies_runG {p : Src.Program} {k : Nat} {root : Src.CId}
    {args : List Src.Value} {v : Src.Value}
    (h : Src.run p k root args = .ok v) :
    Src.RunG p [] root args v :=
  Src.runG_of_run h

/-- Every deterministic `Src.runAt p k ls f args = .ok v` lifts unconditionally into `Src.RunG`. -/
theorem runAt_implies_runG {p : Src.Program} {k : Nat} {ls : Src.Levels} {f : Src.CId}
    {args : List Src.Value} {v : Src.Value}
    (h : Src.runAt p k ls f args = .ok v) :
    Src.RunG p ls f args v :=
  Src.runG_of_runAt h

/-- When `root` has no `guess` entry in `p.table` (`p.table.guessOf root = none`),
`Src.RunG p [] root args v` coincides with deterministic `Src.run`. -/
theorem runG_of_noGuess_eq_run {p : Src.Program} {root : Src.CId}
    (hno : p.table.guessOf root = none)
    {args : List Src.Value} {v : Src.Value} :
    Src.RunG p [] root args v ↔ ∃ k, Src.run p k root args = .ok v :=
  Src.runG_iff_src_of_no_entry hno

/-- When no constant transitively reachable from `root` along `AxiomReach` carries a `guess`
entry in `p.table`, `Src.RunG p [] root args v` coincides with deterministic `Src.run`. -/
theorem runG_of_noGuessReach_eq_run {p : Src.Program} {root : Src.CId}
    (hno : ∀ c, Src.Table.AxiomReach p root c → p.table.guessOf c = none)
    {args : List Src.Value} {v : Src.Value} :
    Src.RunG p [] root args v ↔ ∃ k, Src.run p k root args = .ok v :=
  runG_of_noGuess_eq_run (hno root .refl)

/-- When `p.table.guess` is empty (`p.table.guess = .leaf`), `Src.RunG p [] root args v`
coincides with deterministic `Src.run`. -/
theorem runG_of_empty_table_eq_run {p : Src.Program} (hleaf : p.table.guess = .leaf)
    {root : Src.CId} {args : List Src.Value} {v : Src.Value} :
    Src.RunG p [] root args v ↔ ∃ k, Src.run p k root args = .ok v :=
  Src.runG_root_iff_src_of_leaf hleaf

/-- Every constant occurring syntactically in `t` has no `guess` entry in `p.table`. -/
def TermGuessFree (p : Src.Program) : Src.Term → Prop
  | .var _ | .sort _ | .natLit _ | .strLit _ => True
  | .const c _ => p.table.guessOf c = none
  | .app f a _ _ => TermGuessFree p f ∧ TermGuessFree p a
  | .lam _ d b | .pi _ d b => TermGuessFree p d ∧ TermGuessFree p b
  | .letE _ _ _ ty v b => TermGuessFree p ty ∧ TermGuessFree p v ∧ TermGuessFree p b
  | .proj _ _ e => TermGuessFree p e

theorem termGuessFree_mkApps_head {p : Src.Program} :
    ∀ (args : List Src.Term.Arg) (h : Src.Term),
      TermGuessFree p (Src.Term.mkApps h args) → TermGuessFree p h
  | [], _, ht => ht
  | (a, m, r) :: rest, h, ht =>
    (termGuessFree_mkApps_head rest (.app h a m r) ht).1

/-- When every constant occurring syntactically in `t` has no `guess` entry (`TermGuessFree p t`),
`Src.EvalG` coincides with deterministic `Src.eval`. -/
theorem evalG_of_guessFree_eq_eval {p : Src.Program} {ls : Src.Levels} {ρ : Src.Env}
    {t : Src.Term} {v : Src.Value} (hgf : TermGuessFree p t) :
    Src.EvalG p ls ρ t v ↔ ∃ k, Src.eval p k ls ρ t = .ok v := by
  constructor
  · intro h
    cases h with
    | src hk => exact ⟨_, hk⟩
    | guess hg _ _ _ _ _ =>
      have hnone : p.table.guessOf _ = none := termGuessFree_mkApps_head _ (.const _ _) hgf
      rw [hnone] at hg
      cases hg
  · rintro ⟨k, hk⟩
    exact .src hk

/-- Deterministic agreement at every `guess` entry in `p.table`:
whenever a `guess` checker accepts `(xs, y)` via deterministic `Src.runAt` (returning the pinned
`Bool.true` constructor), deterministic `Src.runAt` of the subject `f` on `xs` also terminates
with `y`. -/
def GuessDetAgree (p : Src.Program) : Prop :=
  ∀ (ls : Src.Levels) (f : Src.CId) (g : Src.GuessEntry) (xs : List Src.Value) (y : Src.Value)
    (boolTrueC : Src.CId) (k : Nat),
    p.table.guessOf f = some g →
    xs.length = g.arity →
    p.known.boolTrue = some boolTrueC →
    Src.runAt p k ls g.checker (xs ++ [y]) = .ok (.con boolTrueC [] [] []) →
    ∃ kf, Src.runAt p kf ls f xs = .ok y

/-- Observation-level deterministic agreement at every `guess` entry in `p.table`:
whenever a `guess` checker accepts `(xs, y)` in `Src.RunG`, deterministic `Src.runAt` of the
subject `f` on `xs` terminates with a value `vDet` having the same observation `obs vDet = obs y`
(allowing guessed witnesses and deterministic values to differ in erased proof slots `.irr`). -/
def GuessObsAgree {α : Type} (p : Src.Program) (obs : Src.Value → α) : Prop :=
  ∀ (ls : Src.Levels) (f : Src.CId) (g : Src.GuessEntry) (xs : List Src.Value) (y : Src.Value)
    (boolTrueC : Src.CId),
    p.table.guessOf f = some g →
    xs.length = g.arity →
    p.known.boolTrue = some boolTrueC →
    Src.RunG p ls g.checker (xs ++ [y]) (.con boolTrueC [] [] []) →
    ∃ kf vDet, Src.runAt p kf ls f xs = .ok vDet ∧ obs vDet = obs y

theorem guessDetAgree_of_empty {p : Src.Program} (hempty : ∀ c, p.table.guessOf c = none) :
    GuessDetAgree p := by
  intro _ f _ _ _ _ _ hg
  rw [hempty f] at hg
  cases hg

theorem guessDetAgree_of_leaf {p : Src.Program} (hleaf : p.table.guess = .leaf) :
    GuessDetAgree p :=
  guessDetAgree_of_empty (fun _ => by simp [Src.Table.guessOf, hleaf, Src.NatMap.get?])

/-- Any `Src.RunG` derivation (of arbitrary `guess` nesting depth) collapses to deterministic
`Src.runAt` under `GuessDetAgree`. -/
theorem runG_to_runAt_of_detAgree {p : Src.Program} (hAgree : GuessDetAgree p)
    {ls : Src.Levels} {f : Src.CId} {xs : List Src.Value} {y : Src.Value}
    (hRun : Src.RunG p ls f xs y) :
    ∃ k, Src.runAt p k ls f xs = .ok y := by
  induction hRun with
  | src hk => exact ⟨_, hk⟩
  | guess hg hlen hbt _ ih =>
    obtain ⟨kc, hkc⟩ := ih
    exact hAgree _ _ _ _ _ _ kc hg hlen hbt hkc

/-- Root (`ls = []`) specialization of `runG_to_runAt_of_detAgree`. -/
theorem runG_to_run_of_detAgree {p : Src.Program} (hAgree : GuessDetAgree p)
    {root : Src.CId} {xs : List Src.Value} {y : Src.Value}
    (hRun : Src.RunG p [] root xs y) :
    ∃ k, Src.run p k root xs = .ok y :=
  runG_to_runAt_of_detAgree hAgree hRun

/-- Exact deterministic agreement implies observation-level agreement for every observation `obs`. -/
theorem guessObsAgree_of_detAgree {α : Type} {p : Src.Program} (hAgree : GuessDetAgree p)
    (obs : Src.Value → α) :
    GuessObsAgree p obs := by
  intro ls f g xs y boolTrueC hg hlen hbt hchk
  obtain ⟨kc, hkc⟩ := runG_to_runAt_of_detAgree hAgree hchk
  obtain ⟨kf, hkf⟩ := hAgree ls f g xs y boolTrueC kc hg hlen hbt hkc
  exact ⟨kf, y, hkf, rfl⟩

/-- Any `Src.RunG` derivation collapses to a deterministic `Src.runAt` with equal observation
under `GuessObsAgree p obs`. -/
theorem runG_to_runAt_of_obsAgree {α : Type} {p : Src.Program} {obs : Src.Value → α}
    (hAgree : GuessObsAgree p obs)
    {ls : Src.Levels} {f : Src.CId} {xs : List Src.Value} {y : Src.Value}
    (hRun : Src.RunG p ls f xs y) :
    ∃ k vDet, Src.runAt p k ls f xs = .ok vDet ∧ obs vDet = obs y := by
  cases hRun with
  | src hk => exact ⟨_, y, hk, rfl⟩
  | guess hg hlen hbt hchk => exact hAgree _ _ _ _ _ _ hg hlen hbt hchk

/-- Root (`ls = []`) specialization of `runG_to_runAt_of_obsAgree`. -/
theorem runG_to_run_of_obsAgree {α : Type} {p : Src.Program} {obs : Src.Value → α}
    (hAgree : GuessObsAgree p obs)
    {root : Src.CId} {xs : List Src.Value} {y : Src.Value}
    (hRun : Src.RunG p [] root xs y) :
    ∃ k vDet, Src.run p k root xs = .ok vDet ∧ obs vDet = obs y :=
  runG_to_runAt_of_obsAgree hAgree hRun

/-! ## Section 2: `table.guess` Preservation Across `Recheck.front` / `Recheck.runFir` -/

private theorem setTerm_table_guess (p : Src.Program) (key : Src.TermKey) (t : Src.Term) :
    (p.setTerm key t).table.guess = p.table.guess := by
  unfold Src.Program.setTerm
  split <;> try split
  all_goals try split
  all_goals try split
  all_goals rfl

private theorem installNodes_table_guess :
    ∀ (p q : Src.Program) (nodes : List (Src.TermKey × List Src.Relevance.Tag)),
      Src.Relevance.installNodes p nodes = .ok q → q.table.guess = p.table.guess
  | p, q, [], h => by
    simp only [Src.Relevance.installNodes, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | p, q, (key, tags) :: rest, h => by
    unfold Src.Relevance.installNodes at h
    cases ht : p.termOf key with
    | none => simp [ht, throw, MonadExcept.throw] at h
    | some term =>
      simp only [ht, bind, Except.bind] at h
      cases hi : Src.Relevance.installTerm term tags 0 with
      | error _ => simp [hi] at h
      | ok res =>
        rcases res with ⟨t', left, _⟩
        simp only [hi] at h
        by_cases hEmpty : left.isEmpty = true
        · simp only [hEmpty, ↓reduceIte] at h
          exact (installNodes_table_guess (p.setTerm key t') q rest h).trans
            (setTerm_table_guess p key t')
        · simp [hEmpty, throw, MonadExcept.throw] at h

private theorem lazify_step_table_guess (p : Src.Program) (key : Src.TermKey) :
    (Src.Lazify.step p key).table.guess = p.table.guess := by
  unfold Src.Lazify.step
  split <;> try split
  all_goals try split
  all_goals first | rfl | exact setTerm_table_guess p _ _

private theorem lazify_run_table_guess (p : Src.Program) :
    ∀ keys : List Src.TermKey, (Src.Lazify.run p keys).table.guess = p.table.guess
  | [] => rfl
  | key :: keys => (lazify_run_table_guess (Src.Lazify.step p key) keys).trans
      (lazify_step_table_guess p key)

private theorem annotation_table_guess {p q : Src.Program} {ann : Src.Relevance.Ann}
    {ch : Src.Relevance.Checked}
    (h : Src.Recheck.annotation p ann = .ok (q, ch)) :
    q.table.guess = p.table.guess := by
  unfold Src.Recheck.annotation at h
  cases hi : Src.Relevance.install p ann with
  | error _ => rw [hi] at h; cases h
  | ok p1 =>
    rw [hi] at h
    dsimp only at h
    cases hc : Src.Relevance.check p1 ann with
    | error _ => rw [hc] at h; cases h
    | ok ch' =>
      rw [hc] at h
      dsimp only at h
      split at h
      · cases h
      · injection h with hpair
        injection hpair with hq _
        subst hq
        exact (lazify_run_table_guess p1 ch'.keys).trans (installNodes_table_guess p p1 ann.nodes hi)

/-- `Recheck.front` preserves the `table.guess` column rebuilt by `Src.Table.ofCert`, so every
`guess` entry in `src.table.guess` passed `Src.Table.Guess.validateGuess P`. -/
theorem front_table_guess_validated {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (h : front cfg P c = .ok (src, ch)) :
    ∃ t : Src.Table,
      Src.Table.ofCert cfg.table P c.table = .ok t ∧
      src.table.guess = t.guess ∧
      ∀ f g, src.table.guessOf f = some g → Src.Table.Guess.validateGuess P f g = .ok () := by
  unfold front at h
  simp only [bind, Except.bind] at h
  cases hm : checkMidCert c.mid with
  | error _ => rw [hm] at h; cases h
  | ok _ =>
    rw [hm] at h
    cases ht : Src.Table.ofCert cfg.table P c.table with
    | error _ => simp [ht, Except.mapError] at h
    | ok t =>
      simp only [ht, Except.mapError] at h
      cases hr : checkRelevanceKeys P c.relevance with
      | error _ => rw [hr] at h; cases h
      | ok _ =>
        rw [hr] at h
        cases ha : Src.Recheck.annotation { P with table := t } c.relevance with
        | error e => cases e <;> simp [ha, throw, MonadExcept.throw] at h
        | ok pair =>
          rcases pair with ⟨src', ch'⟩
          simp only [ha, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hgEq : src'.table.guess = t.guess := annotation_table_guess ha
          have hVal := (Src.Table.ofCert_hardened ht).2.2
          refine ⟨t, rfl, hgEq, fun f g hget => ?_⟩
          have hget' : t.guessOf f = some g := by
            unfold Src.Table.guessOf at hget ⊢
            rwa [← hgEq]
          exact hVal f g hget'

/-- Every `guess` entry in `f.src.table.guess` of an accepted `FrontFir` passed
`Src.Table.Guess.validateGuess P`. -/
theorem runFir_table_guess_validated {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f) :
    ∀ cid g, f.src.table.guessOf cid = some g → Src.Table.Guess.validateGuess P cid g = .ok () := by
  obtain ⟨hfr, -, -, -⟩ := runFir_spec h
  obtain ⟨_, _, _, hVal⟩ := front_table_guess_validated hfr
  exact hVal

/-- When the certificate carries no `guess` entries (`c.table.guess = []`), `runFir` produces
a source program with `f.src.table.guess = .leaf`. -/
theorem runFir_table_guess_leaf_of_nil {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f) (hnil : c.table.guess = []) :
    f.src.table.guess = .leaf := by
  obtain ⟨hfr, -, -, -⟩ := runFir_spec h
  obtain ⟨t, hcert, hgEq, -⟩ := front_table_guess_validated hfr
  rw [hgEq]
  unfold Src.Table.ofCert at hcert
  cases hkn : Src.Pinned.knownOk P with
  | false => rw [hkn] at hcert; cases hcert
  | true =>
    simp only [hkn, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hcert
    cases hkeys : c.table.keysOk P.size with
    | false => simp [hkeys] at hcert
    | true =>
      simp only [hkeys, ↓reduceIte] at hcert
      cases hres : Src.Table.resolveOfCert cfg.table P c.table.resolve .leaf with
      | error _ => rw [hres] at hcert; cases hcert
      | ok resolve =>
        rw [hres] at hcert; dsimp only at hcert
        cases hcs : Src.Table.csimpTargetsOk P resolve resolve.toList with
        | error _ => rw [hcs] at hcert; cases hcert
        | ok u =>
          cases u; rw [hcs] at hcert; dsimp only at hcert
          cases heqn : Src.Table.eqnTargetsAcyclic P resolve resolve.toList with
          | error _ => rw [heqn] at hcert; cases hcert
          | ok u =>
            cases u; rw [heqn] at hcert; dsimp only at hcert
            cases hrk : Src.Table.recKindOfCert P c.table.recKind .leaf with
            | error _ => rw [hrk] at hcert; cases hcert
            | ok recKind =>
              rw [hrk] at hcert; dsimp only at hcert
              cases hlz : Src.Table.columnOfCert (Src.Table.checkLazy P) id c.table.lazy .leaf with
              | error _ => rw [hlz] at hcert; cases hcert
              | ok lazy =>
                rw [hlz] at hcert; dsimp only at hcert
                cases hlr : Src.Table.lazyResolveOk P resolve c.table.lazy with
                | error _ => rw [hlr] at hcert; cases hcert
                | ok u =>
                  cases u; rw [hlr] at hcert; dsimp only at hcert
                  cases hpl : Src.Table.pinnedLazyRequired P lazy with
                  | error _ => rw [hpl] at hcert; cases hcert
                  | ok u =>
                    cases u; rw [hpl] at hcert; dsimp only at hcert
                    cases hinl : Src.Table.columnOfCert
                        (fun cid (_ : Unit) => Src.Table.checkInline P cid cfg.table.inlineCap) id
                        (c.table.inline.map (·, ())) .leaf with
                    | error _ => rw [hinl] at hcert; cases hcert
                    | ok inline =>
                      rw [hinl] at hcert; dsimp only at hcert
                      cases hopq : Src.Table.columnOfCert (Src.Table.validateOpaque P) id
                          (c.table.opaqueByValue.map (·, ())) .leaf with
                      | error _ => rw [hopq] at hcert; cases hcert
                      | ok opaqueByValue =>
                        rw [hopq] at hcert; dsimp only at hcert
                        rw [hnil] at hcert
                        simp only [Src.Table.columnOfCert, pure, Except.pure, Except.ok.injEq] at hcert
                        subst hcert
                        rfl

/-! ## Section 3: `Src.RunG ↔ Fir.run` Bridges Across `Recheck.runFir` -/

private theorem fir_lang_run_ne_resource (F : Fir.Program) (i : Nat × List Nat) (k : Nat)
    (fl : Sem.Resource) : Sem.Lang.run F i k ≠ .resource fl := by
  rw [Fir.lang_run]
  unfold Fir.firRun
  cases hexp : F.exports[i.1]? with
  | none => simp
  | some g =>
    dsimp only
    cases hfun : F.fun? g with
    | none => simp
    | some fd =>
      dsimp only
      unfold Sem.entryRun
      by_cases heq : i.2.length = fd.params.length
      · simp only [heq, ↓reduceIte]
        exact fir_run_ne_resource F k g (Fir.litArgs i.2) fl
      · simp only [heq, ↓reduceIte]
        by_cases hlt : i.2.length < fd.params.length
        · simp only [hlt, ↓reduceIte]
          by_cases hnil : i.2 = []
          · simp [hnil]
          · simp only [hnil, ↓reduceIte]
            cases k <;> simp [Sem.later]
        · simp only [hlt, ↓reduceIte]
          cases hcall : Fir.run F k g (Fir.litArgs (i.2.take fd.params.length)) with
          | ok _ => simp [Result.bind]
          | timeout => simp [Result.bind]
          | trap => simp [Result.bind]
          | stuck => simp [Result.bind]
          | resource fl' =>
            exact False.elim (fir_run_ne_resource F k g _ fl' hcall)

private theorem checkedProgram_run_eq_ok {f : FrontFir} {idx : Nat} {ns : List Nat}
    {addr : Ixon.Address} {root : Src.CId} {k : Nat}
    {x : Lam.Erase.Input × Src.Value}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hrun : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) k = .ok x) :
    Src.run f.src k root (ns.map .lit) = .ok x.2 ∧
      Sem.Lang.obs (S := CheckedProgram) x = f.srcObs x.2 := by
  change (match f.src.roots[idx]? with
    | some (_, c) => (Src.run f.src k c (ns.map .lit)).map fun v =>
        (Lam.Erase.Input.ofProgram f.src f.checked, v)
    | none => .stuck) = .ok x at hrun
  rw [hsrc] at hrun
  dsimp only at hrun
  cases hr : Src.run f.src k root (ns.map .lit) with
  | ok v =>
    simp only [hr, Result.map, Result.bind, Result.ok.injEq] at hrun
    subst hrun
    exact ⟨rfl, rfl⟩
  | timeout | resource _ | trap | stuck =>
    simp [hr, Result.map, Result.bind] at hrun

private theorem checkedProgram_run_eq_stuck {f : FrontFir} {idx : Nat} {ns : List Nat}
    {addr : Ixon.Address} {root : Src.CId} {k : Nat}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hrun : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) k = .stuck) :
    Src.run f.src k root (ns.map .lit) = .stuck := by
  change (match f.src.roots[idx]? with
    | some (_, c) => (Src.run f.src k c (ns.map .lit)).map fun v =>
        (Lam.Erase.Input.ofProgram f.src f.checked, v)
    | none => .stuck) = .stuck at hrun
  rw [hsrc] at hrun
  dsimp only at hrun
  cases hr : Src.run f.src k root (ns.map .lit) with
  | stuck => rfl
  | ok _ | timeout | resource _ | trap =>
    simp [hr, Result.map, Result.bind] at hrun

/-- **Backward bridge (`Fir` → `Src.RunG`, `Nat` inputs via `Recheck.front_fir`)**:
every terminating `Fir` execution on a covered `Nat` input lifts unconditionally to a `Src.RunG`
derivation with equal observation, or a stuck source execution. -/
theorem front_fir_guess_backward {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.Covered c (idx, ns))
    (hsrc : f.src.roots[idx]? = some (addr, root))
    {k : Nat} {w : Fir.Val}
    (hrun : Sem.Lang.run f.fir (idx, ns) k = .ok w) :
    (∃ v, Src.RunG f.src [] root (ns.map .lit) v ∧ f.srcObs v = Fir.obsV w) ∨
      ∃ k', Src.run f.src k' root (ns.map .lit) = .stuck := by
  rcases (front_fir h).backward hcov hrun with ⟨k', x, hSrc, hObs⟩ | ⟨k', hStuck⟩
  · obtain ⟨hSrcRun, hObsEq⟩ := checkedProgram_run_eq_ok hsrc hSrc
    exact .inl ⟨x.2, run_implies_runG hSrcRun, hObsEq.symm.trans hObs⟩
  · exact .inr ⟨k', checkedProgram_run_eq_stuck hsrc hStuck⟩

/-- **Backward bridge (`Fir` → `Src.RunG`, `Nat` inputs at `cfg.maxBackWork` via
`Recheck.front_fir_cap`)**. -/
theorem front_fir_guess_backward_cap {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.CoveredAt cfg c (idx, ns))
    (hsrc : f.src.roots[idx]? = some (addr, root))
    {k : Nat} {w : Fir.Val}
    (hrun : Sem.Lang.run f.fir (idx, ns) k = .ok w) :
    (∃ v, Src.RunG f.src [] root (ns.map .lit) v ∧ f.srcObs v = Fir.obsV w) ∨
      ∃ k', Src.run f.src k' root (ns.map .lit) = .stuck := by
  rcases (front_fir_cap h).backward hcov hrun with ⟨k', x, hSrc, hObs⟩ | ⟨k', hStuck⟩
  · obtain ⟨hSrcRun, hObsEq⟩ := checkedProgram_run_eq_ok hsrc hSrc
    exact .inl ⟨x.2, run_implies_runG hSrcRun, hObsEq.symm.trans hObs⟩
  · exact .inr ⟨k', checkedProgram_run_eq_stuck hsrc hStuck⟩

/-- **Structured backward bridge (`Fir.run` → `Src.RunG`)**:
every terminating `Fir.run` on aligned structured first-order inputs lifts unconditionally to a
`Src.RunG` derivation with equal observation, or a stuck source execution. -/
theorem front_fir_structured_guess_backward {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w) :
    (∃ v, Src.RunG f.src [] root srcArgs v ∧ f.srcObs v = Fir.obsV w) ∨
      ∃ k', Src.run f.src k' root srcArgs = .stuck := by
  rcases front_fir_structured_backward h hsrc hexp hargs hcov hrun with
    ⟨k', v, hSrcRun, hObs⟩ | ⟨k', hStuck⟩
  · exact .inl ⟨v, run_implies_runG hSrcRun, hObs⟩
  · exact .inr ⟨k', hStuck⟩

/-- **Safe non-lossy structured backward bridge (`Fir.run` → `Src.RunG`)**:
eliminates the `.stuck` disjunct given a non-stuck source guarantee `hns` and retains
`StructuredOutRel f v w` (including `Fir.Proof.VR` and sibling-preserving `BoxObs`). -/
theorem front_fir_structured_guess_backward_safe {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w)
    (hns : ∀ k', Src.run f.src k' root srcArgs ≠ .stuck) :
    ∃ v, Src.RunG f.src [] root srcArgs v ∧ StructuredOutRel f v w ∧ f.srcObs v = Fir.obsV w := by
  obtain ⟨k', v, hSrcRun, hRel, hObs⟩ :=
    front_fir_structured_backward_rel_safe h hsrc hexp hargs hcov hrun hns
  exact ⟨v, run_implies_runG hSrcRun, hRel, hObs⟩

/-- **Forward bridge from `Src.RunG` under deterministic agreement (`front_fir_of_runG_det`)**:
given `Recheck.runFir cfg P c = .ok f`, aligned structured inputs of exact declared arity,
and deterministic agreement at `f.src`'s `guess` entries (`GuessDetAgree f.src`), any
`Src.RunG f.src [] root srcArgs vSrc` derivation compiles forward across `Recheck.runFir`
(`front_fir_structured_forward_vr`) into a terminating `Fir.run` retaining `Fir.Proof.VR`,
`f.srcObs vSrc = Fir.obsV w`, and `f.fir.ctors = f.anf.ctors`. -/
theorem front_fir_of_runG_det {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    (hAgree : GuessDetAgree f.src)
    {vSrc : Src.Value} (hRunG : Src.RunG f.src [] root srcArgs vSrc) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨kSrc, hSrcRun⟩ := runG_to_run_of_detAgree hAgree hRunG
  exact front_fir_structured_forward_vr h hsrc hexp hargs hexact hSrcRun

/-- **Forward bridge from `Src.RunG` under observation-level agreement (`front_fir_guess_forward`)**:
generalizes `front_fir_of_runG_det` by allowing guessed witnesses and deterministic `Src.run`
values to differ on erased proof slots (requiring only `GuessObsAgree f.src f.srcObs`).
Bridges `Src.RunG` across `Recheck.runFir` into `Fir.run`, retaining `Fir.Proof.VR f.anf vAnf w`,
`f.srcObs vSrc = Fir.obsV w`, and `f.fir.ctors = f.anf.ctors`. -/
theorem front_fir_guess_forward {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    (hAgree : GuessObsAgree f.src f.srcObs)
    {vSrc : Src.Value} (hRunG : Src.RunG f.src [] root srcArgs vSrc) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨kSrc, vDet, hSrcRun, hObsEq⟩ := runG_to_run_of_obsAgree hAgree hRunG
  obtain ⟨kFir, vAnf, w, hFirOk, hvr, hObsDet, hCtors⟩ :=
    front_fir_structured_forward_vr h hsrc hexp hargs hexact hSrcRun
  exact ⟨kFir, vAnf, w, hFirOk, hvr, hObsEq.symm.trans hObsDet, hCtors⟩

/-- **Non-lossy (`BoxObs`) forward bridge from `Src.RunG`**: under `GuessObsAgree f.src f.srcBoxObs`,
retains both `Fir.Proof.VR f.anf vAnf w` and non-lossy `f.srcBoxObs vSrc = Anf.firBoxObs w`
(preserving sibling fields even inside constructors carrying erased proof slots). -/
theorem front_fir_guess_forward_box {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    (hAgree : GuessObsAgree f.src f.srcBoxObs)
    {vSrc : Src.Value} (hRunG : Src.RunG f.src [] root srcArgs vSrc) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcBoxObs vSrc = Anf.firBoxObs w ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨kSrc, vDet, hSrcRun, hBoxEq⟩ := runG_to_run_of_obsAgree hAgree hRunG
  obtain ⟨kFir, w, hFirOk, hRel, hCtors⟩ :=
    front_fir_structured_forward_rel h hsrc hexp hargs hexact hSrcRun
  obtain ⟨vAnf, hvr⟩ := hRel.vr
  exact ⟨kFir, vAnf, w, hFirOk, hvr, hBoxEq.symm.trans hRel.boxObs_eq, hCtors⟩

/-- **Forward bridge from `Src.RunG` over `Recheck.front_fir` (`Nat` inputs)**:
bridges `Src.RunG f.src [] root (ns.map .lit) vSrc` under `GuessObsAgree f.src f.srcObs` directly
across `Recheck.front_fir` into `Sem.Lang.run f.fir (idx, ns) kFir = .ok w`. -/
theorem front_fir_guess_forward_nat {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.Covered c (idx, ns))
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hAgree : GuessObsAgree f.src f.srcObs)
    {vSrc : Src.Value} (hRunG : Src.RunG f.src [] root (ns.map .lit) vSrc) :
    ∃ kFir w, Sem.Lang.run f.fir (idx, ns) kFir = .ok w ∧ f.srcObs vSrc = Fir.obsV w := by
  obtain ⟨kSrc, vDet, hSrcRun, hObsEq⟩ := runG_to_run_of_obsAgree hAgree hRunG
  have href := front_fir h (idx, ns) hcov
  have hSrcLang : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) kSrc =
      .ok (Lam.Erase.Input.ofProgram f.src f.checked, vDet) := by
    show (match f.src.roots[idx]? with
      | some (_, c) => (Src.run f.src kSrc c (ns.map .lit)).map fun v =>
          (Lam.Erase.Input.ofProgram f.src f.checked, v)
      | none => .stuck) = _
    rw [hsrc]
    dsimp only
    rw [hSrcRun]
    rfl
  have hbehSrc : Sem.Lang.behaviour (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) =
      .terminates (Lam.Erase.Input.ofProgram f.src f.checked, vDet) :=
    (Sem.behaviour_eq_terminates_iff
      (Sem.Lang.mono (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns))).2 ⟨kSrc, hSrcLang⟩
  rw [hbehSrc] at href
  generalize hbf : Sem.Lang.behaviour f.fir (idx, ns) = bf at href
  cases href with
  | terminates hObsDet =>
    obtain ⟨kFir, hFirOk⟩ :=
      (Sem.behaviour_eq_terminates_iff (Sem.Lang.mono f.fir (idx, ns))).1 hbf
    exact ⟨kFir, _, hFirOk, hObsEq.symm.trans hObsDet⟩
  | resource fl =>
    obtain ⟨kFir, hFirRes⟩ :=
      (Sem.behaviour_eq_resource_iff (Sem.Lang.mono f.fir (idx, ns))).1 hbf
    exact False.elim (fir_lang_run_ne_resource f.fir (idx, ns) kFir fl hFirRes)

/-- **Forward bridge from `Src.RunG` over `Recheck.front_fir_cap` (`Nat` inputs at
`cfg.maxBackWork`)**. -/
theorem front_fir_guess_forward_nat_cap {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.CoveredAt cfg c (idx, ns))
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hAgree : GuessObsAgree f.src f.srcObs)
    {vSrc : Src.Value} (hRunG : Src.RunG f.src [] root (ns.map .lit) vSrc) :
    ∃ kFir w, Sem.Lang.run f.fir (idx, ns) kFir = .ok w ∧ f.srcObs vSrc = Fir.obsV w := by
  obtain ⟨kSrc, vDet, hSrcRun, hObsEq⟩ := runG_to_run_of_obsAgree hAgree hRunG
  have href := front_fir_cap h (idx, ns) hcov
  have hSrcLang : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) kSrc =
      .ok (Lam.Erase.Input.ofProgram f.src f.checked, vDet) := by
    show (match f.src.roots[idx]? with
      | some (_, c) => (Src.run f.src kSrc c (ns.map .lit)).map fun v =>
          (Lam.Erase.Input.ofProgram f.src f.checked, v)
      | none => .stuck) = _
    rw [hsrc]
    dsimp only
    rw [hSrcRun]
    rfl
  have hbehSrc : Sem.Lang.behaviour (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) =
      .terminates (Lam.Erase.Input.ofProgram f.src f.checked, vDet) :=
    (Sem.behaviour_eq_terminates_iff
      (Sem.Lang.mono (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns))).2 ⟨kSrc, hSrcLang⟩
  rw [hbehSrc] at href
  generalize hbf : Sem.Lang.behaviour f.fir (idx, ns) = bf at href
  cases href with
  | terminates hObsDet =>
    obtain ⟨kFir, hFirOk⟩ :=
      (Sem.behaviour_eq_terminates_iff (Sem.Lang.mono f.fir (idx, ns))).1 hbf
    exact ⟨kFir, _, hFirOk, hObsEq.symm.trans hObsDet⟩
  | resource fl =>
    obtain ⟨kFir, hFirRes⟩ :=
      (Sem.behaviour_eq_resource_iff (Sem.Lang.mono f.fir (idx, ns))).1 hbf
    exact False.elim (fir_lang_run_ne_resource f.fir (idx, ns) kFir fl hFirRes)

/-- **Unconditional no-guess forward bridge**: when `root` has no `guess` entry in `f.src.table`
(in particular whenever `c.table.guess = []` via `runFir_table_guess_leaf_of_nil`), any
`Src.RunG f.src [] root srcArgs vSrc` compiles forward directly into `Fir.run` with NO agreement
premise. -/
theorem front_fir_of_runG_noGuess {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    (hno : f.src.table.guessOf root = none)
    {vSrc : Src.Value} (hRunG : Src.RunG f.src [] root srcArgs vSrc) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨kSrc, hSrcRun⟩ := (runG_of_noGuess_eq_run hno).mp hRunG
  exact front_fir_structured_forward_vr h hsrc hexp hargs hexact hSrcRun

/-- **Verification bridge for `Src.RunG` + `Fir.run`**: combining `Recheck.runFir`,
`Src.RunG f.src [] root srcArgs vSrc`, `GuessObsAgree f.src f.srcObs`, and a terminating
`Fir.run f.fir kFir g firArgs = .ok w` proves exact observation equality
`f.srcObs vSrc = Fir.obsV w`. -/
theorem front_fir_guess_verify_obs {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (hAgree : GuessObsAgree f.src f.srcObs)
    {vSrc : Src.Value} (hRunG : Src.RunG f.src [] root srcArgs vSrc)
    {kFir : Nat} {w : Fir.Val} (hrun : Fir.run f.fir kFir g firArgs = .ok w) :
    f.srcObs vSrc = Fir.obsV w := by
  obtain ⟨kSrc, vDet, hSrcRun, hObsEq⟩ := runG_to_run_of_obsAgree hAgree hRunG
  exact hObsEq.symm.trans (verify_of_fir_run_obs h hsrc hexp hargs hcov hSrcRun hrun)

/-! ## Section 4: Axiom Footprint Pins -/

/--
info: 'IxCC.Recheck.run_implies_runG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_implies_runG

/--
info: 'IxCC.Recheck.runG_of_noGuess_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runG_of_noGuess_eq_run

/--
info: 'IxCC.Recheck.runFir_table_guess_validated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runFir_table_guess_validated

/--
info: 'IxCC.Recheck.front_fir_guess_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_guess_backward

/--
info: 'IxCC.Recheck.front_fir_structured_guess_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_guess_backward

/--
info: 'IxCC.Recheck.front_fir_of_runG_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_of_runG_det

/--
info: 'IxCC.Recheck.front_fir_guess_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_guess_forward

/--
info: 'IxCC.Recheck.front_fir_guess_forward_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_guess_forward_box

/--
info: 'IxCC.Recheck.front_fir_guess_forward_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_guess_forward_nat

/--
info: 'IxCC.Recheck.front_fir_of_runG_noGuess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_of_runG_noGuess

/--
info: 'IxCC.Recheck.front_fir_guess_verify_obs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_guess_verify_obs

end IxCC.Recheck
