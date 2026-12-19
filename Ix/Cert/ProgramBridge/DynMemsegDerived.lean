import Lean
import Ix.Cert.ProgramBridge.DynMemsegBase
import Ix.Cert.ProgramBridge.DynMemsegBfs

set_option autoImplicit false

/-! # Derived facts of `BoolAnalysis.build` for dynamic-channel `MEMSEG` certificates

Facts that `AdmissionSpec.BoolAnalysis.build` derives *inside* its fixpoint, proven
propositionally about the **unmodified** definitions (the kernel cannot evaluate `build`:
`Hashable Affine` goes through the opaque `mixHash`).

* **Splitting.** `#split_def f as N` lifts every `__do_jp` join point, every `forIn` loop body and
  every `forIn` continuation of `f` into a closed definition `N.jpK` / `N.bodyK` / `N.contK`.
  Each applied to its captured variables is syntactically the original subterm, so every piece is
  verified in its own declaration. The `zjp` tactic spine-reduces a goal (zeta, beta, tuple
  projections, constructor matches) without entering lambdas or join-point values, so those stay
  syntactically equal to the lifted definitions.
* **Step relation.** `SR` relates `buildInnerStep` states `(st, leEdges, zwoCols, changed)`:
  well-formedness (`BSInv`, well-formed maps, `leEdges` targets `< affs.size`), monotonicity of
  facts, and an unchanged `changed` flag means no new boolean / product fact (`NoFact`).
* **One step** (`buildInnerStep_post`): `SR` to the output, plus the firing of the direct and
  transitive `zwoCols` rules and rule 3 (disjoint boolean sums), and closure of `zwoCols` when
  `changed = false`.
* **Fixpoint** (`buildInnerFixpoint_reach`, `buildInnerFixpoint_derived`): well-formedness and
  monotonicity across `buildInnerFixpoint`. Every fact of a derivation accepted by the
  kernel-cheap checker `checkDeriv B ds` (`ds.length ≤ 128`; rule 3 sums, direct and transitive
  `zwoCols`) holds at the output, in both exit modes: fuel exhaustion, and `changed = false`
  (through `NoFact` and `zwoCols` closedness).
* **After the fixpoint** (`buildInner_final`, `build_final`): `varBool`, `varLe` (from `zwoCols`
  and from `varAnc`), `leEdgesVec` (edges from `leEdges` and `zwoCols`, bounded targets),
  `varAnc` (`bfsAncestors` from each boolean column), and sorted `varPosSums`.
* **Headlines** (`DerivWit` witnesses): `build_varsDisjoint_sum` / `_ups` / `_anc` (the three
  `varsDisjoint` routes), `build_varLe_zwo` / `build_varLe_path` (`varLe` dominance), and
  `build_varAnc_mem` (`varAnc` sum ancestors).

The meta code is total (recursion on explicit fuel). Zero `sorry`, zero `admit`, zero custom
axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

namespace SplitDef

open Lean Meta Elab Command

structure SSt where
  counter : Nat := 0
  names : Array Name := #[]

abbrev SM := StateRefT SSt MetaM


def mkAux (base : Name) (kind : String) (v : Expr) : SM Expr := do
  let fvs := (collectFVars {} v).fvarSet
  let lctx ← getLCtx
  let ordered := lctx.foldl (init := (#[] : Array Expr)) fun acc d =>
    if fvs.contains d.fvarId then acc.push (mkFVar d.fvarId) else acc
  let val ← mkLambdaFVars ordered v
  if val.hasFVar || val.hasMVar then throwError "SplitDef: auxiliary term is not closed"
  let s ← get
  let name := base ++ Name.mkSimple s!"{kind}{s.counter}"
  set { s with counter := s.counter + 1, names := s.names.push name }
  let type ← inferType val
  let dv : DefinitionVal :=
    { name := name, levelParams := [], type := type, value := val,
      hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe, all := [name] }
  addDecl (Declaration.defnDecl dv)
  return mkAppN (mkConst name) ordered

def go (base : Name) (fuel : Nat) (e : Expr) : SM Unit := do
  match fuel with
  | 0 => return ()
  | fuel + 1 =>
      match e with
      | .app .. =>
        let fn := e.getAppFn
        let args := e.getAppArgs
        if e.isAppOf ``Bind.bind && args.size ≥ 2 then
          let k := args[args.size - 1]!
          if args[args.size - 2]!.isAppOf ``ForIn.forIn && k.isLambda then
            discard <| mkAux base "cont" k
        if e.isAppOf ``ForIn.forIn && args.size ≥ 8 then
          let f := args[args.size - 1]!
          if f.isLambda then
            discard <| mkAux base "body" f
        go base fuel fn
        for a in args do go base fuel a
      | .lam n t b bi =>
        withLocalDecl n bi t fun x => go base fuel (b.instantiate1 x)
      | .letE n t v b _ =>
        if n.eraseMacroScopes == `__do_jp then
          discard <| mkAux base "jp" v
        go base fuel v
        withLocalDecl n .default t fun x => go base fuel (b.instantiate1 x)
      | .mdata _ b => go base fuel b
      | .proj _ _ b => go base fuel b
      | _ => return ()
    
/-- `#split_def f as N` lifts every `__do_jp` join point, every `forIn` loop body and every
continuation of a `forIn` bind occurring in the body of the definition `f` into its own closed
definition `N.jpK` / `N.bodyK` / `N.contK` (abstracted over the captured variables, numbered in
pre-order). The original definition is untouched: each auxiliary definition, applied to the
captured variables, is syntactically the original subterm after `delta`/`beta`, so proofs can
`show`/`change` a subterm into it and reason about it in a separate declaration. -/
elab "#split_def " id:ident " as " nm:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfoDefn declName
    let base := nm.getId
    let ((), st) ← (go base 100000 info.value).run {}
    discard <| pure st

/-- Components of a (2- or 3-) tuple `d`, as projections. -/
def tupleComps? (d : Expr) (n : Nat) : MetaM (Option (Array Expr)) := do
  if n == 2 then
    return some #[← mkAppM ``Prod.fst #[d], ← mkAppM ``Prod.snd #[d]]
  else if n == 3 then
    let s ← mkAppM ``Prod.snd #[d]
    return some #[← mkAppM ``Prod.fst #[d], ← mkAppM ``Prod.fst #[s], ← mkAppM ``Prod.snd #[s]]
  else
    return none

/-- Values kept as `have`s by `zjpk`: `if`s and `match`es. -/
def isComplexVal (v : Expr) : MetaM Bool := do
  if v.isAppOf ``ite || v.isAppOf ``dite then return true
  if let .const fn _ := v.getAppFn then
    return (← getMatcherInfo? fn).isSome
  return false

/-- Spine reduction of a `do`-desugared body, never entering lambdas (loop bodies,
continuations) or join-point values, so those stay syntactically equal to the lifted
`#split_def` definitions:
* zeta-reduce every non-join-point `let`/`have`, beta-reduce head redexes;
* reduce `Prod.fst`/`Prod.snd`/`.proj` of `Prod.mk`;
* reduce matchers whose discriminants are constructor applications;
* rewrite a single-alternative tuple match `match d with | (a, b) => t` to `t[d.1, d.2]`. -/
def spineRed (keep tsplit : Bool) (fuel : Nat) (e : Expr) : MetaM Expr := do
  match fuel with
  | 0 => return e
  | fuel + 1 =>
      match e with
      | .letE n t v b nd =>
        if n.eraseMacroScopes == `__do_jp then
          withLetDecl n t v fun x => do
            let b' ← spineRed keep tsplit fuel (b.instantiate1 x)
            return .letE n t v (b'.abstract #[x]) nd
        else
          let v' ← spineRed keep tsplit fuel v
          if keep && (← isComplexVal v') then
            withLetDecl n t v' fun x => do
              let b' ← spineRed keep tsplit fuel (b.instantiate1 x)
              return .letE n t v' (b'.abstract #[x]) nd
          else spineRed keep tsplit fuel (b.instantiate1 v')
      | .mdata d b => return .mdata d (← spineRed keep tsplit fuel b)
      | .proj s i b =>
        let b' ← spineRed keep tsplit fuel b
        if s == ``Prod && b'.isAppOfArity ``Prod.mk 4 then
          return b'.getArg! (2 + i)
        return .proj s i b'
      | .app .. =>
        let f := e.getAppFn
        let args := e.getAppArgs
        if f.isLambda then return ← spineRed keep tsplit fuel e.headBeta
        let args' ← args.mapM fun a => if a.isLambda then pure a else spineRed keep tsplit fuel a
        let e' := mkAppN f args'
        if e'.isAppOfArity ``Prod.fst 3 || e'.isAppOfArity ``Prod.snd 3 then
          let d := e'.appArg!
          if d.isAppOfArity ``Prod.mk 4 then
            return (if e'.isAppOf ``Prod.fst then d.getArg! 2 else d.getArg! 3)
        if let .const fn _ := f then
          if let some info ← getMatcherInfo? fn then
            if args'.size == info.arity then
              let discrs := args'.extract (info.numParams + 1) (info.numParams + 1 + info.numDiscrs)
              if ← discrs.allM isConstructorApp then
                match ← reduceMatcher? e' with
                | ReduceMatcherResult.reduced e'' => return ← spineRed keep tsplit fuel e''
                | _ => pure ()
              else if tsplit && info.numDiscrs == 1 && info.altNumParams.size == 1 then
                let alt := args'[info.numParams + 1 + info.numDiscrs]!
                if let some comps ← tupleComps? discrs[0]! info.altNumParams[0]! then
                  return ← spineRed keep tsplit fuel (alt.beta comps)
        return e'
      | _ => return e

/-- `zjp`: spine-reduce the goal (see `spineRed`), keeping join points and lambdas intact. -/
elab "zjp" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← spineRed false true 100000 t
  if t' == t then throwError "zjp: no progress"
  Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq t']

/-- `zjpk`: like `zjp`, but keeps `have`s whose value is an `if` or a `match`. -/
elab "zjpk" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← spineRed true true 100000 t
  if t' == t then throwError "zjpk: no progress"
  Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq t']

/-- `zjp0`: like `zjp`, but never splits a tuple match on a non-constructor discriminant. -/
elab "zjp0" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← spineRed false false 100000 t
  if t' == t then throwError "zjp0: no progress"
  Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq t']

end SplitDef

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

#split_def BoolAnalysis.buildInnerStep as BIS
#split_def BoolAnalysis.buildInner as BIN

/-! ## Section 1: `HashMap`-of-`HashSet` edge maps (`leEdges`, `zwoCols`) -/

/-- The `leEdges` / `zwoCols` map type of `buildInnerStep`. -/
abbrev LeMap := Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)

/-- Well-formed map whose every `getD` bucket is a well-formed set. -/
def MapSetWF (m : LeMap) : Prop := m.WF ∧ ∀ k, (m.getD k rawSetEmpty).WF

/-- `v ∈ m[u]` (through `getD`, exactly as `buildInnerStep` / `buildInner` read it). -/
def MapHas (m : LeMap) (u v : Nat) : Prop := (m.getD u rawSetEmpty).contains v = true

def MapMono (m m' : LeMap) : Prop := ∀ u v, MapHas m u v → MapHas m' u v

/-- Every edge target is `< n`. -/
def MapBd (m : LeMap) (n : Nat) : Prop := ∀ u v, MapHas m u v → v < n

theorem MapMono.refl (m : LeMap) : MapMono m m := fun _ _ h => h

theorem MapMono.trans {m1 m2 m3 : LeMap} (h12 : MapMono m1 m2) (h23 : MapMono m2 m3) :
    MapMono m1 m3 := fun u v h => h23 u v (h12 u v h)

theorem MapBd.mono {m : LeMap} {n n' : Nat} (h : MapBd m n) (hn : n ≤ n') : MapBd m n' :=
  fun u v huv => Nat.lt_of_lt_of_le (h u v huv) hn

theorem rawMapEmpty_getD {β : Type} (k : Nat) (fallback : β) :
    (rawMapEmpty : Std.HashMap.Raw Nat β).getD k fallback = fallback :=
  Std.HashMap.Raw.getD_of_isEmpty rawMapEmpty_wf rfl

theorem mapSetWF_empty : MapSetWF rawMapEmpty :=
  ⟨rawMapEmpty_wf, fun k => by rw [rawMapEmpty_getD]; exact rawSetEmpty_wf⟩

theorem mapBd_empty (n : Nat) : MapBd rawMapEmpty n := by
  intro u v h
  unfold MapHas at h
  rw [rawMapEmpty_getD, rawSetEmpty_contains] at h
  cases h

theorem mapInsert_getD {m : LeMap} (hm : MapSetWF m) (u k : Nat) (S : Std.HashSet.Raw Nat) :
    (m.insert u S).getD k rawSetEmpty = if u = k then S else m.getD k rawSetEmpty := by
  rw [Std.HashMap.Raw.getD_insert hm.1]
  by_cases h : u = k
  · simp [h]
  · simp [h]

theorem mapInsert_wf {m : LeMap} (hm : MapSetWF m) (u : Nat) {S : Std.HashSet.Raw Nat}
    (hS : S.WF) : MapSetWF (m.insert u S) := by
  refine ⟨hm.1.insert, fun k => ?_⟩
  rw [mapInsert_getD hm]
  split
  · exact hS
  · exact hm.2 k

theorem mapInsert_has {m : LeMap} (hm : MapSetWF m) (u : Nat) (S : Std.HashSet.Raw Nat)
    (a b : Nat) : MapHas (m.insert u S) a b ↔ (if u = a then S.contains b = true else MapHas m a b) := by
  unfold MapHas
  rw [mapInsert_getD hm]
  split <;> exact Iff.rfl

/-- Inserting a superset bucket is monotone. -/
theorem mapInsert_mono {m : LeMap} (hm : MapSetWF m) (u : Nat) {S : Std.HashSet.Raw Nat}
    (hS : ∀ v, MapHas m u v → S.contains v = true) : MapMono m (m.insert u S) := by
  intro a b h
  rw [mapInsert_has hm]
  split
  · rename_i hua; subst hua; exact hS b h
  · exact h

/-- `m.insert u ((m.getD u ∅).insert v)`: the single-edge insertion pattern. -/
def addEdge (m : LeMap) (u v : Nat) : LeMap := m.insert u ((m.getD u rawSetEmpty).insert v)

theorem addEdge_wf {m : LeMap} (hm : MapSetWF m) (u v : Nat) : MapSetWF (addEdge m u v) :=
  mapInsert_wf hm u (hm.2 u).insert

theorem addEdge_has {m : LeMap} (hm : MapSetWF m) (u v a b : Nat) :
    MapHas (addEdge m u v) a b ↔ MapHas m a b ∨ (a = u ∧ b = v) := by
  unfold addEdge
  rw [mapInsert_has hm]
  split
  · rename_i hua; subst hua
    unfold MapHas
    rw [Std.HashSet.Raw.contains_insert (hm.2 u), Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨rfl, h.symm⟩
      · exact Or.inl h
    · rintro (h | ⟨_, h⟩)
      · exact Or.inr h
      · exact Or.inl h.symm
  · rename_i hua
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact absurd h.symm hua

theorem addEdge_mono {m : LeMap} (hm : MapSetWF m) (u v : Nat) : MapMono m (addEdge m u v) :=
  fun a b h => (addEdge_has hm u v a b).mpr (Or.inl h)

theorem addEdge_self {m : LeMap} (hm : MapSetWF m) (u v : Nat) : MapHas (addEdge m u v) u v :=
  (addEdge_has hm u v u v).mpr (Or.inr ⟨rfl, rfl⟩)

theorem addEdge_bd {m : LeMap} (hm : MapSetWF m) {n : Nat} (hb : MapBd m n) {u v : Nat}
    (hv : v < n) : MapBd (addEdge m u v) n := by
  intro a b h
  rcases (addEdge_has hm u v a b).mp h with h | ⟨_, rfl⟩
  · exact hb a b h
  · exact hv

theorem insertLeEdge_eq (m : LeMap) (u v : Nat) :
    insertLeEdge m u v =
      if (m.getD u rawSetEmpty).contains v = true then (false, m) else (true, addEdge m u v) := by
  unfold insertLeEdge addEdge
  rfl

theorem insertLeEdge_spec {m : LeMap} (hm : MapSetWF m) (u v : Nat) :
    MapSetWF (insertLeEdge m u v).2 ∧ MapMono m (insertLeEdge m u v).2 ∧
      MapHas (insertLeEdge m u v).2 u v ∧
      (∀ a b, MapHas (insertLeEdge m u v).2 a b → MapHas m a b ∨ (a = u ∧ b = v)) := by
  rw [insertLeEdge_eq]
  split
  · rename_i hc
    exact ⟨hm, MapMono.refl m, hc, fun a b h => Or.inl h⟩
  · exact ⟨addEdge_wf hm u v, addEdge_mono hm u v, addEdge_self hm u v,
      fun a b h => (addEdge_has hm u v a b).mp h⟩

/-! ## Section 2: the step relation `SR` and its primitive updates -/

/-- No new boolean / product facts: `s'` has no `isBool` flag or product pair that `s` lacks. -/
def NoFact (s s' : BuildState) : Prop :=
  (∀ a, StHasBool s' a → StHasBool s a) ∧ (∀ i : Nat, s'.isBool[i]! = true → s.isBool[i]! = true) ∧
    (∀ p ∈ s'.prodPairs.toList, p ∈ s.prodPairs.toList)

theorem NoFact.refl (s : BuildState) : NoFact s s := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem NoFact.trans {s1 s2 s3 : BuildState} (h12 : NoFact s1 s2) (h23 : NoFact s2 s3) :
    NoFact s1 s3 :=
  ⟨fun a h => h12.1 a (h23.1 a h), fun id h => h12.2.1 id (h23.2.1 id h),
    fun p h => h12.2.2 p (h23.2.2 p h)⟩

theorem SameFrame.noFact {s s' : BuildState} (h : SameFrame s s') : NoFact s s' := by
  obtain ⟨hI, _, hB, hP, _⟩ := h
  refine ⟨fun a ⟨id, hid, hb⟩ => ⟨id, by rw [← hI]; exact hid, by rw [← hB]; exact hb⟩,
    fun id hb => by rw [← hB]; exact hb, fun p hp => by rw [← hP]; exact hp⟩

/-- Well-formedness of a `buildInnerStep` state triple. -/
structure Good (st : BuildState) (le zwo : LeMap) : Prop where
  bs : BSInv st
  leWF : MapSetWF le
  leBd : MapBd le st.affs.size
  zwoWF : MapSetWF zwo

/-- One-way step relation between `buildInnerStep` states `(st, leEdges, zwoCols, changed)`:
well-formed target, monotone facts, and an unchanged `changed` flag means no new
boolean / product fact. -/
structure SR (st : BuildState) (le zwo : LeMap) (ch : Bool)
    (st' : BuildState) (le' zwo' : LeMap) (ch' : Bool) : Prop where
  good : Good st' le' zwo'
  mono : BSMono st st'
  leM : MapMono le le'
  zwoM : MapMono zwo zwo'
  nf : ch' = false → ch = false ∧ NoFact st st'

theorem SR.refl {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo) :
    SR st le zwo ch st le zwo ch :=
  ⟨h, BSMono.refl st, MapMono.refl le, MapMono.refl zwo, fun hc => ⟨hc, NoFact.refl st⟩⟩

theorem SR.trans {st1 st2 st3 : BuildState} {le1 le2 le3 zwo1 zwo2 zwo3 : LeMap}
    {ch1 ch2 ch3 : Bool} (h12 : SR st1 le1 zwo1 ch1 st2 le2 zwo2 ch2)
    (h23 : SR st2 le2 zwo2 ch2 st3 le3 zwo3 ch3) : SR st1 le1 zwo1 ch1 st3 le3 zwo3 ch3 where
  good := h23.good
  mono := h12.mono.trans h23.mono
  leM := h12.leM.trans h23.leM
  zwoM := h12.zwoM.trans h23.zwoM
  nf hc :=
    let ⟨hc2, hn23⟩ := h23.nf hc
    let ⟨hc1, hn12⟩ := h12.nf hc2
    ⟨hc1, hn12.trans hn23⟩

/-- Setting `changed := true` (or anything implied) is always allowed. -/
theorem SR.toTrue {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo) :
    SR st le zwo ch st le zwo true :=
  ⟨h, BSMono.refl st, MapMono.refl le, MapMono.refl zwo, fun hc => by cases hc⟩

theorem Good.of_mono {st st' : BuildState} {le zwo : LeMap} (h : Good st le zwo) (hi : BSInv st')
    (hm : BSMono st st') : Good st' le zwo :=
  ⟨hi, h.leWF, h.leBd.mono (by
    by_cases h0 : st.affs.size = 0
    · omega
    · have := (hm.affs (st.affs.size - 1) (by omega)).1; omega), h.zwoWF⟩

theorem internSt_noFact (st : BuildState) (a : Affine) (hi : BSInv st) :
    NoFact st (internSt st a).2 := by
  unfold internSt
  cases hm : st.internMap[a]? with
  | some id => exact NoFact.refl st
  | none =>
    dsimp only
    have hpushF : ∀ id, (st.isBool.push false)[id]! = true → id < st.isBool.size ∧
        st.isBool[id]! = true := by
      intro id hb
      by_cases hlt : id < st.isBool.size
      · rw [push_getElem!_lt _ _ hlt] at hb
        exact ⟨hlt, hb⟩
      · exfalso
        by_cases heq : id = st.isBool.size
        · subst heq
          rw [push_getElem!_size] at hb
          cases hb
        · simp [getElem!_def, Array.getElem?_eq_none (show (st.isBool.push false).size ≤ id by
            simp; omega)] at hb
    refine ⟨?_, fun id hb => (hpushF id hb).2, fun p hp => hp⟩
    rintro x ⟨id, hid, hb⟩
    rw [Std.HashMap.Raw.getElem?_insert hi.internWF] at hid
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
      subst hid
      have := (hpushF _ hb).1
      rw [hi.boolSz] at this
      exact absurd this (Nat.lt_irrefl _)
    · simp only [beq_false_of_ne hax, Bool.false_eq_true, ↓reduceIte] at hid
      exact ⟨id, hid, (hpushF id hb).2⟩

theorem SR.intern {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (a : Affine) : SR st le zwo ch (internSt st a).2 le zwo ch :=
  let ⟨hi, hm, _, _⟩ := internSt_spec st a h.bs
  ⟨h.of_mono hi hm, hm, MapMono.refl le, MapMono.refl zwo,
    fun hc => ⟨hc, internSt_noFact st a h.bs⟩⟩

theorem SR.setBool {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo) (id : Nat) :
    SR st le zwo ch { st with isBool := st.isBool.set! id true } le zwo true :=
  let ⟨hi, hm⟩ := setBool_spec st id h.bs
  ⟨h.of_mono hi hm, hm, MapMono.refl le, MapMono.refl zwo, fun hc => by cases hc⟩

theorem SR.insertProd {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (p : Nat × Nat) :
    SR st le zwo ch { st with prodSet := st.prodSet.insert p, prodPairs := st.prodPairs.push p }
      le zwo true :=
  let ⟨hi, hm, _⟩ := insertProd_spec st p h.bs
  ⟨h.of_mono hi hm, hm, MapMono.refl le, MapMono.refl zwo, fun hc => by cases hc⟩

theorem SR.sortPairs {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo) :
    SR st le zwo ch (sortPairs st) le zwo ch := by
  obtain ⟨hi, hm⟩ := sortPairs_spec st h.bs
  refine ⟨h.of_mono hi hm, hm, MapMono.refl le, MapMono.refl zwo, fun hc => ⟨hc, ?_⟩⟩
  refine ⟨fun a hb => hb, fun id hb => hb, fun p hp => ?_⟩
  unfold BoolAnalysis.sortPairs at hp
  exact Array.mem_toList_iff.mpr ((Ix.CompileCert.Canon.mem_qsort).mp (Array.mem_toList_iff.mp hp))

theorem SR.frame {st st' : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (hf : SameFrame st st') : SR st le zwo ch st' le zwo ch :=
  ⟨h.of_mono (hf.bsInv h.bs) hf.bsMono, hf.bsMono, MapMono.refl le, MapMono.refl zwo,
    fun hc => ⟨hc, hf.noFact⟩⟩

theorem SR.setZeroTrue {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (z : Std.HashSet.Raw Nat) : SR st le zwo ch { st with zeroVars := z } le zwo (ch || true) := by
  have h1 := SR.frame ch h (SameFrame.setZero st z)
  simpa using h1.trans (SR.toTrue ch h1.good)

theorem SR.leEdge {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (u v : Nat) (hv : v < st.affs.size) :
    SR st le zwo ch st (insertLeEdge le u v).2 zwo (ch || (insertLeEdge le u v).1) := by
  obtain ⟨hw, hmo, _, hback⟩ := insertLeEdge_spec h.leWF u v
  refine ⟨⟨h.bs, hw, fun a b hab => ?_, h.zwoWF⟩, BSMono.refl st, hmo, MapMono.refl zwo,
    fun hc => ⟨by simp at hc; exact hc.1, NoFact.refl st⟩⟩
  rcases hback a b hab with h' | ⟨_, rfl⟩
  · exact h.leBd a b h'
  · exact hv

theorem SR.addEdgeLe {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (u v : Nat) (hv : v < st.affs.size) :
    SR st le zwo ch st (addEdge le u v) zwo true :=
  ⟨⟨h.bs, addEdge_wf h.leWF u v, addEdge_bd h.leWF h.leBd hv, h.zwoWF⟩, BSMono.refl st,
    addEdge_mono h.leWF u v, MapMono.refl zwo, fun hc => by cases hc⟩

theorem SR.addEdgeZwo {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (u v : Nat) : SR st le zwo ch st le (addEdge zwo u v) ch :=
  ⟨⟨h.bs, h.leWF, h.leBd, addEdge_wf h.zwoWF u v⟩, BSMono.refl st, MapMono.refl le,
    addEdge_mono h.zwoWF u v, fun hc => ⟨hc, NoFact.refl st⟩⟩

/-! ### `markBoolSt` / `recordPairSt`: an unflagged call adds no fact -/

theorem markBoolSt_noFact (st : BuildState) (x : Affine) (hi : BSInv st) :
    (markBoolSt st x).1 = false → NoFact st (markBoolSt st x).2 := by
  unfold markBoolSt
  have hnf := internSt_noFact st x hi
  generalize internSt st x = r at hnf
  obtain ⟨id, s1⟩ := r
  dsimp only at hnf ⊢
  split
  · intro _; exact hnf
  · intro h; cases h

theorem SR.markBool {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (x : Affine) : SR st le zwo ch (markBoolSt st x).2 le zwo (ch || (markBoolSt st x).1) := by
  obtain ⟨hi, hm, _⟩ := markBoolSt_spec st x h.bs
  refine ⟨h.of_mono hi hm, hm, MapMono.refl le, MapMono.refl zwo, fun hc => ?_⟩
  simp only [Bool.or_eq_false_iff] at hc
  exact ⟨hc.1, markBoolSt_noFact st x h.bs hc.2⟩

theorem SR.markTwo {st s : BuildState} {le zwo : LeMap} {ch ad : Bool}
    (h : SR st le zwo ch s le zwo (ch || ad)) (x y : Affine) :
    SR st le zwo ch (markBoolSt (markBoolSt s x).2 y).2 le zwo
      (ch || (ad || (markBoolSt s x).1 || (markBoolSt (markBoolSt s x).2 y).1)) := by
  have h1 := SR.markBool (ch || ad) h.good x
  have h2 := SR.markBool (ch || ad || (markBoolSt s x).1) h1.good y
  have h3 := (h.trans h1).trans h2
  simpa [Bool.or_assoc] using h3

theorem SR.recordPair {st : BuildState} {le zwo : LeMap} (ch : Bool) (h : Good st le zwo)
    (a b : Affine) :
    SR st le zwo ch (recordPairSt st a b).2 le zwo (ch || (recordPairSt st a b).1) := by
  unfold recordPairSt
  extract_lets one st' added jp1 added' jpTail na nb jpMark
  have hst' : st' = st := rfl
  have hadded : added = false := rfl
  have hadded' : added' = true := rfl
  clear_value added added'
  subst hadded hadded'
  have hjp1 : ∀ (r : Unit) (s : BuildState) (ad : Bool), (jp1 r s ad).run = (ad, s) :=
    fun _ _ _ => rfl
  clear_value jp1
  have hjpTail : ∀ (r : Unit) (s : BuildState) (ad : Bool) (c : Bool),
      SR st le zwo ch s le zwo (c || ad) →
      SR st le zwo ch (jpTail r s ad).run.2 le zwo (c || (jpTail r s ad).run.1) := by
    intro r s ad c hs
    simp only [jpTail]
    have hA := SR.intern (c || ad) hs.good a
    generalize internSt s a = pA at hA ⊢
    obtain ⟨aid, s1⟩ := pA
    dsimp only at hA ⊢
    have hB := SR.intern (c || ad) hA.good b
    generalize internSt s1 b = pB at hB ⊢
    obtain ⟨bid, s2⟩ := pB
    dsimp only at hB ⊢
    have h02 := (hs.trans hA).trans hB
    split
    · have h3 := h02.trans (SR.insertProd (c || ad) h02.good (aid, bid))
      split
      · have h4 := h3.trans (SR.insertProd true h3.good (bid, aid))
        rw [hjp1]
        simpa using h4
      · rw [hjp1]
        simpa using h3
    · split
      · have h4 := h02.trans (SR.insertProd (c || ad) h02.good (bid, aid))
        rw [hjp1]
        simpa using h4
      · rw [hjp1]
        simpa using h02
  clear_value jpTail
  have hjpMark : ∀ (r : Unit) (s : BuildState) (ad : Bool),
      SR st le zwo ch s le zwo (ch || ad) →
      SR st le zwo ch (jpMark r s ad).run.2 le zwo (ch || (jpMark r s ad).run.1) := by
    intro r s ad hs
    simp only [jpMark]
    have hone : one = Affine.constant 1 := rfl
    have hna : na = a.neg := rfl
    have hnb : nb = b.neg := rfl
    clear_value one na nb
    subst hone hna hnb
    by_cases c1 : (b == a.sub (Affine.constant 1)) = true
    · simp only [c1, ↓reduceIte]
      exact hjpTail _ _ _ ch (SR.markTwo hs _ _)
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (a == b.sub (Affine.constant 1)) = true
    · simp only [c2, ↓reduceIte]
      exact hjpTail _ _ _ ch (SR.markTwo hs _ _)
    simp only [c2, Bool.false_eq_true, ↓reduceIte]
    by_cases c3 : (a.add b == Affine.constant 1) = true
    · simp only [c3, ↓reduceIte]
      exact hjpTail _ _ _ ch (SR.markTwo hs _ _)
    simp only [c3, Bool.false_eq_true, ↓reduceIte]
    by_cases c4 : (b == a.add (Affine.constant 1)) = true
    · simp only [c4, ↓reduceIte]
      exact hjpTail _ _ _ ch (SR.markTwo hs _ _)
    simp only [c4, Bool.false_eq_true, ↓reduceIte]
    by_cases c5 : (a == b.add (Affine.constant 1)) = true
    · simp only [c5, ↓reduceIte]
      exact hjpTail _ _ _ ch (SR.markTwo hs _ _)
    simp only [c5, Bool.false_eq_true, ↓reduceIte]
    by_cases c6 : (a.add b == (Affine.constant 1).neg) = true
    · simp only [c6, ↓reduceIte]
      exact hjpTail _ _ _ ch (SR.markTwo hs _ _)
    simp only [c6, Bool.false_eq_true, ↓reduceIte]
    exact hjpTail _ _ _ ch hs
  clear_value jpMark
  clear_value st'
  subst hst'
  have h0 : SR st' le zwo ch st' le zwo (ch || false) := by simpa using SR.refl ch h
  split
  · split
    · split
      · exact hjpMark _ _ _ (SR.setZeroTrue ch h _)
      · exact hjpMark _ _ _ h0
    · exact hjpMark _ _ _ h0
  · exact hjpMark _ _ _ h0

/-! ### `forIn` over `HashMap.Raw` / `HashSet.Raw` -/

theorem forIn_hashMap_inv {β σ : Type} (P : σ → Prop) (m : Std.HashMap.Raw Nat β) (hm : m.WF)
    (init : σ) (f : Nat × β → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ x ∈ m.toList, ∀ s, P s → P (f x s).run.value) :
    P (forIn (m := Id) m init f).run := by
  rw [Std.HashMap.Raw.forIn_eq_forIn_toList hm]
  exact forIn_list_inv P _ init f hinit hstep

theorem forIn_hashSet_inv {σ : Type} (P : σ → Prop) (m : Std.HashSet.Raw Nat) (hm : m.WF)
    (init : σ) (f : Nat → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ x ∈ m.toList, ∀ s, P s → P (f x s).run.value) :
    P (forIn (m := Id) m init f).run := by
  rw [Std.HashSet.Raw.forIn_eq_forIn_toList hm]
  exact forIn_list_inv P _ init f hinit hstep

/-! ## Section 3: `buildInnerStep`, tail (rule 3b) -/

/-- Loop invariant over `(st, leEdges, changed)` loop states with `zwoCols` fixed. -/
def LP (st0 : BuildState) (le0 zwo : LeMap) (ch0 : Bool) (s : BuildState × LeMap × Bool) : Prop :=
  SR st0 le0 zwo ch0 s.1 s.2.1 zwo s.2.2

abbrev BStepOut := Bool × Nat × Nat × BuildState × LeMap × LeMap

def OutSR (st : BuildState) (le zwo : LeMap) (ch : Bool) (o : BStepOut) : Prop :=
  SR st le zwo ch o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 o.1

/-- Post-condition of every segment after the `zwoCols` closure: `SR` to the output, whose
`zwoCols` is exactly the (captured) closed map. -/
def PostA (zwo : LeMap) (st : BuildState) (le : LeMap) (ch : Bool) (o : BStepOut) : Prop :=
  OutSR st le zwo ch o ∧ o.2.2.2.2.2 = zwo

theorem jp62_spec {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool} (bid did : Nat) (le : LeMap)
    (st : BuildState) (ch : Bool) (h : LP st0 le0 zwo ch0 (st, le, ch)) :
    LP st0 le0 zwo ch0 (BIS.jp62 bid did le () st ch).run.value := by
  unfold BIS.jp62
  split
  · exact SR.trans h (SR.insertProd ch h.good (did, bid))
  · exact h

theorem jp61_spec {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool} (le : LeMap)
    (sid bid did : Nat) (st : BuildState) (ch : Bool) (h : LP st0 le0 zwo ch0 (st, le, ch))
    (hsid : sid < st.affs.size) :
    LP st0 le0 zwo ch0 (BIS.jp61 le sid bid did () st ch).run.value := by
  unfold BIS.jp61
  zjp
  have h1 := SR.trans h (SR.leEdge ch h.good bid sid hsid)
  have h2 := SR.trans h1 (SR.leEdge _ h1.good did sid hsid)
  extract_lets -underBinder +onlyGivenNames jp
  have hjp : ∀ s c, LP st0 le0 zwo ch0 (s, (insertLeEdge (insertLeEdge le bid sid).2 did sid).2, c) →
      LP st0 le0 zwo ch0 (jp () s c).run.value :=
    fun s c hs => jp62_spec bid did _ s c hs
  clear_value jp
  split
  · exact hjp _ _ (SR.trans h2 (SR.insertProd _ h2.good (bid, did)))
  · exact hjp _ _ h2

theorem body60_spec {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool} (x : Nat × Nat)
    (s : BuildState × LeMap × Bool) (hs : LP st0 le0 zwo ch0 s) (hx : x.1 < st0.affs.size) :
    LP st0 le0 zwo ch0 (BIS.body60 x s).run.value := by
  obtain ⟨sid, bid⟩ := x
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.body60
  zjp
  have hsid : sid < st.affs.size := (hs.mono.affs sid hx).1
  split
  · have hI := SR.trans hs (SR.intern ch hs.good (st.affs[sid]!.sub st.affs[bid]!))
    have hspec := internSt_spec st (st.affs[sid]!.sub st.affs[bid]!) hs.good.bs
    extract_lets -underBinder +onlyGivenNames jp
    have hsid1 : sid < (internSt st (st.affs[sid]!.sub st.affs[bid]!)).2.affs.size :=
      (hspec.2.1.affs sid hsid).1
    have hjp : ∀ s c, LP st0 le0 zwo ch0 (s, le, c) → sid < s.affs.size →
        LP st0 le0 zwo ch0 (jp () s c).run.value :=
      fun s c h hb => jp61_spec le sid bid _ s c h hb
    clear_value jp
    split
    · exact hjp _ _ (SR.trans hI (SR.setBool ch hI.good _)) hsid1
    · exact hjp _ _ hI hsid1
  · exact hs

theorem cont59_spec {st0 : BuildState} {le0 : LeMap} {ch0 : Bool} (pbc pzl : Nat) (zwo : LeMap)
    (s : BuildState × LeMap × Bool) (hs : LP st0 le0 zwo ch0 s) :
    PostA zwo st0 le0 ch0 (BIS.cont59 pbc pzl zwo s).run := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.cont59
  zjp
  exact ⟨hs, rfl⟩

theorem cont55_spec (pbc pzl : Nat) (zwo : LeMap) (st : BuildState) (le : LeMap) (ch : Bool)
    (zwoBools : Array (Nat × Nat)) (h : Good st le zwo)
    (hzb : ∀ x ∈ zwoBools.toList, x.1 < st.affs.size) :
    PostA zwo st le ch (BIS.cont55 pbc pzl zwo st le ch zwoBools).run := by
  unfold BIS.cont55
  refine id_run_bind_of (R := LP st le zwo ch) (Q := PostA zwo st le ch) ?_ ?_
  · exact forIn_array_inv (LP st le zwo ch) zwoBools (st, le, ch) BIS.body60 (SR.refl ch h)
      (fun x hx s hs => body60_spec x s hs (hzb x hx))
  · intro s hs
    exact cont59_spec pbc pzl zwo s hs

/-- Every recorded `(sid, bid)` has `sid < n`. -/
def ZB (n : Nat) (arr : Array (Nat × Nat)) : Prop := ∀ x ∈ arr.toList, x.1 < n

theorem ZB.push {n : Nat} {arr : Array (Nat × Nat)} (h : ZB n arr) {x : Nat × Nat} (hx : x.1 < n) :
    ZB n (arr.push x) := by
  intro y hy
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact h y hy
  · exact hx

theorem body58_spec (st : BuildState) (s : Nat) (zset : Std.HashSet.Raw Nat) (sid : Nat)
    (hsid : sid < st.affs.size) (bid : Nat) (arr : Array (Nat × Nat)) (h : ZB st.affs.size arr) :
    ZB st.affs.size (BIS.body58 st s zset sid bid arr).run.value := by
  unfold BIS.body58
  zjp
  repeat' split
  all_goals first | exact h | exact h.push hsid

theorem body56_spec (st : BuildState) (hi : BSInv st) (curLen : Nat)
    (x : Nat × Std.HashSet.Raw Nat) (arr : Array (Nat × Nat)) (h : ZB st.affs.size arr) :
    ZB st.affs.size (BIS.body56 st curLen x arr).run.value := by
  obtain ⟨s, zset⟩ := x
  unfold BIS.body56
  zjp
  split
  · rename_i sid hsid
    have hsidlt : sid < st.affs.size := (hi.intern_sound _ sid hsid).1
    split
    · refine id_run_bind_of (R := ZB st.affs.size)
        (Q := fun r : ForInStep (Array (Nat × Nat)) => ZB st.affs.size r.value) ?_ ?_
      · exact forIn_range_inv (ZB st.affs.size) curLen arr (BIS.body58 st s zset sid) h
          (fun bid _ a ha => body58_spec st s zset sid hsidlt bid a ha)
      · intro r hr
        exact hr
    · exact h
  · exact h

theorem cont38_spec (pbc pzl : Nat) (zwo : LeMap) (s : BuildState × LeMap × Bool)
    (h : Good s.1 s.2.1 zwo) : PostA zwo s.1 s.2.1 s.2.2 (BIS.cont38 pbc pzl zwo s).run := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.cont38
  zjp
  refine id_run_bind_of (R := ZB st.affs.size) (Q := PostA zwo st le ch) ?_ ?_
  · exact forIn_hashMap_inv (ZB st.affs.size) zwo h.zwoWF.1 #[] (BIS.body56 st st.affs.size)
      (fun x hx => by simp at hx) (fun x _ arr ha => body56_spec st h.bs _ x arr ha)
  · intro zb hzb
    exact cont55_spec pbc pzl zwo st le ch zb h hzb

/-! ## Section 4: `buildInnerStep`, rule 3 (disjoint boolean sums) -/

/-- `prodPairs` only grew by pushes. -/
def PO (s s' : BuildState) : Prop :=
  s.prodPairs.size ≤ s'.prodPairs.size ∧ ∀ j, j < s.prodPairs.size → s'.prodPairs[j]! = s.prodPairs[j]!

theorem PO.refl (s : BuildState) : PO s s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem PO.trans {s1 s2 s3 : BuildState} (h12 : PO s1 s2) (h23 : PO s2 s3) : PO s1 s3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun j hj => (h23.2 j (Nat.lt_of_lt_of_le hj h12.1)).trans (h12.2 j hj)⟩

theorem PO.of_eq {s s' : BuildState} (h : s'.prodPairs = s.prodPairs) : PO s s' :=
  ⟨by rw [h]; exact Nat.le_refl _, fun j _ => by rw [h]⟩

theorem PO.push (s : BuildState) (p : Nat × Nat) :
    PO s { s with prodSet := s.prodSet.insert p, prodPairs := s.prodPairs.push p } :=
  ⟨by simp, fun j hj => push_getElem!_lt s.prodPairs p hj⟩

theorem internSt_pairs (st : BuildState) (a : Affine) : (internSt st a).2.prodPairs = st.prodPairs := by
  unfold internSt
  split <;> rfl

theorem internSt_bd {st : BuildState} (hi : BSInv st) (a : Affine) {v : Nat} (hv : v < st.affs.size) :
    v < (internSt st a).2.affs.size :=
  ((internSt_spec st a hi).2.1.affs v hv).1

/-- Loop invariant of the rule-3 loop: `SR` from the base plus push-only `prodPairs`. -/
def L3 (st0 : BuildState) (le0 zwo : LeMap) (ch0 : Bool) (s : BuildState × LeMap × Bool) : Prop :=
  SR st0 le0 zwo ch0 s.1 s.2.1 zwo s.2.2 ∧ PO st0 s.1

/-- The loop body yielded (did not `break`) a state satisfying `P`. -/
def YP {σ : Type} (P : σ → Prop) (r : ForInStep σ) : Prop := ∃ s', r = .yield s' ∧ P s'

theorem YP.yield {σ : Type} {P : σ → Prop} {s : σ} (h : P s) : YP P (ForInStep.yield s) := ⟨s, rfl, h⟩

theorem YP.value {σ : Type} {P : σ → Prop} {r : ForInStep σ} (h : YP P r) : P r.value := by
  obtain ⟨s, rfl, hs⟩ := h
  exact hs

theorem YP.mono {σ : Type} {P Q : σ → Prop} {r : ForInStep σ} (h : YP P r)
    (hPQ : ∀ s, P s → Q s) : YP Q r := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨s, rfl, hPQ s hs⟩

section L3
variable {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool}

theorem L3.self {st : BuildState} {le : LeMap} {ch : Bool} (hg : Good st le zwo) :
    L3 st le zwo ch (st, le, ch) :=
  ⟨SR.refl ch hg, PO.refl st⟩

theorem L3.trans {s : BuildState × LeMap × Bool} {s' : BuildState × LeMap × Bool}
    (h1 : L3 st0 le0 zwo ch0 s) (h2 : L3 s.1 s.2.1 zwo s.2.2 s') : L3 st0 le0 zwo ch0 s' :=
  ⟨SR.trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem L3.bd {st : BuildState} {le : LeMap} {ch : Bool} (h : L3 st0 le0 zwo ch0 (st, le, ch))
    {v : Nat} (hv : v < st0.affs.size) : v < st.affs.size :=
  (h.1.mono.affs v hv).1

theorem L3.intern {st : BuildState} {le : LeMap} {ch : Bool} (h : L3 st0 le0 zwo ch0 (st, le, ch))
    (a : Affine) : L3 st0 le0 zwo ch0 ((internSt st a).2, le, ch) :=
  ⟨SR.trans h.1 (SR.intern ch h.1.good a), h.2.trans (PO.of_eq (internSt_pairs st a))⟩

theorem L3.setBool {st : BuildState} {le : LeMap} {ch : Bool} (h : L3 st0 le0 zwo ch0 (st, le, ch))
    (i : Nat) : L3 st0 le0 zwo ch0 ({ st with isBool := st.isBool.set! i true }, le, true) :=
  ⟨SR.trans h.1 (SR.setBool ch h.1.good i), h.2.trans (PO.of_eq rfl)⟩

theorem L3.insertProd {st : BuildState} {le : LeMap} {ch : Bool}
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (p : Nat × Nat) :
    L3 st0 le0 zwo ch0
      ({ st with prodSet := st.prodSet.insert p, prodPairs := st.prodPairs.push p }, le, true) :=
  ⟨SR.trans h.1 (SR.insertProd ch h.1.good p), h.2.trans (PO.push st p)⟩

theorem L3.leEdge {st : BuildState} {le : LeMap} {ch : Bool} (h : L3 st0 le0 zwo ch0 (st, le, ch))
    (u v : Nat) (hv : v < st.affs.size) :
    L3 st0 le0 zwo ch0 (st, (insertLeEdge le u v).2, ch || (insertLeEdge le u v).1) :=
  ⟨SR.trans h.1 (SR.leEdge ch h.1.good u v hv), h.2⟩

end L3

/-- Continuation hypothesis: a join point taking `(st, leEdges, changed)` yields an `L3` state
from any base it is started at. -/
def JK (j : Unit → BuildState → LeMap → Bool →
    Id (ForInStep (BuildState × LeMap × Bool))) (zwo : LeMap) : Prop :=
  ∀ (st0 : BuildState) (le0 : LeMap) (ch0 : Bool) (s : BuildState) (l : LeMap) (c : Bool),
    L3 st0 le0 zwo ch0 (s, l, c) → YP (L3 st0 le0 zwo ch0) (j () s l c).run

section R3jp
variable {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool}

theorem jp45_spec (qid did : Nat) (le : LeMap) (st : BuildState) (ch : Bool)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp45 qid did le () st ch).run := by
  unfold BIS.jp45
  split <;> try zjp
  · exact YP.yield (h.insertProd _)
  · exact YP.yield h

theorem jp44_spec (aid : Nat) (le : LeMap) (qid did : Nat) (st : BuildState) (ch : Bool)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (haid : aid < st.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp44 aid le qid did () st ch).run := by
  unfold BIS.jp44
  try zjp
  have h2 := (h.leEdge qid aid haid).leEdge did aid haid
  extract_lets -underBinder +onlyGivenNames jp
  have hjp : ∀ s c, L3 st0 le0 zwo ch0 (s, (insertLeEdge (insertLeEdge le qid aid).2 did aid).2, c) →
      YP (L3 st0 le0 zwo ch0) (jp () s c).run :=
    fun s c hs => jp45_spec qid did _ s c hs
  clear_value jp
  split <;> try zjp
  · exact hjp _ _ (h2.insertProd _)
  · exact hjp _ _ h2

theorem jp43_spec (a : Affine) (aid : Nat) (qCand : Affine) (st : BuildState) (le : LeMap)
    (ch : Bool) (h : L3 st0 le0 zwo ch0 (st, le, ch)) (haid : aid < st.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp43 a aid qCand () st le ch).run := by
  unfold BIS.jp43
  try zjp
  split <;> try zjp
  · rename_i qid _
    split <;> try zjp
    · split <;> try zjp
      · have hI := h.intern (a.sub qCand)
        have haid1 := internSt_bd h.1.good.bs (a.sub qCand) haid
        extract_lets -underBinder +onlyGivenNames jp
        have hjp : ∀ s c, L3 st0 le0 zwo ch0 (s, le, c) → aid < s.affs.size →
            YP (L3 st0 le0 zwo ch0) (jp () s c).run :=
          fun s c hs hb => jp44_spec aid le qid _ s c hs hb
        clear_value jp
        split <;> try zjp
        · exact hjp _ _ (hI.setBool _) haid1
        · exact hjp _ _ hI haid1
      · exact YP.yield h
    · exact YP.yield h
  · exact YP.yield h

theorem jp47_spec (j43 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (bid qid : Nat) (le : LeMap) (st : BuildState) (ch : Bool)
    (hj : ∀ s l c, L3 st0 le0 zwo ch0 (s, l, c) → YP (L3 st0 le0 zwo ch0) (j43 () s l c).run)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp47 j43 bid qid le () st ch).run := by
  unfold BIS.jp47
  split <;> try zjp
  · exact hj _ _ _ (h.insertProd _)
  · exact hj _ _ _ h

theorem jp46_spec (aid : Nat) (le : LeMap) (j43 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (bid qid : Nat) (st : BuildState) (ch : Bool)
    (hj : ∀ s l c, L3 st0 le0 zwo ch0 (s, l, c) → YP (L3 st0 le0 zwo ch0) (j43 () s l c).run)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (haid : aid < st.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp46 aid le j43 bid qid () st ch).run := by
  unfold BIS.jp46
  try zjp
  have h2 := (h.leEdge qid aid haid).leEdge bid aid haid
  split <;> try zjp
  · extract_lets -underBinder +onlyGivenNames jp
    have hjp : ∀ s c, L3 st0 le0 zwo ch0 (s, (insertLeEdge (insertLeEdge le qid aid).2 bid aid).2, c) →
        YP (L3 st0 le0 zwo ch0) (jp () s c).run :=
      fun s c hs => jp47_spec j43 bid qid _ s c hj hs
    clear_value jp
    split <;> try zjp
    · exact hjp _ _ (h2.insertProd _)
    · exact hjp _ _ h2
  · exact hj _ _ _ h2

theorem body42_spec (a : Affine) (aid : Nat) (qCand : Affine) (s : BuildState × LeMap × Bool)
    (h : L3 st0 le0 zwo ch0 s) (haid : aid < st0.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.body42 a aid qCand s).run := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.body42
  try zjp
  split <;> try zjp
  · exact YP.yield h
  · extract_lets -underBinder +onlyGivenNames jp
    have hj43 : ∀ s l c, L3 st0 le0 zwo ch0 (s, l, c) → YP (L3 st0 le0 zwo ch0) (jp () s l c).run :=
      fun s l c hs => jp43_spec a aid qCand s l c hs (hs.bd haid)
    clear_value jp
    split <;> try zjp
    · split <;> try zjp
      · rename_i bid _
        split <;> try zjp
        · have hI := h.intern qCand
          extract_lets -underBinder +onlyGivenNames jp2
          have hj46 : ∀ s c, L3 st0 le0 zwo ch0 (s, le, c) → YP (L3 st0 le0 zwo ch0) (jp2 () s c).run :=
            fun s c hs => jp46_spec aid le jp bid _ s c hj43 hs (hs.bd haid)
          clear_value jp2
          split <;> try zjp
          · exact hj46 _ _ (hI.setBool _)
          · exact hj46 _ _ hI
        · exact hj43 _ _ _ h
      · exact hj43 _ _ _ h
    · exact hj43 _ _ _ h

theorem jp40_spec (one pAff qAff : Affine) (pc qc : Nat) (st : BuildState) (le : LeMap)
    (ch : Bool) (h : L3 st0 le0 zwo ch0 (st, le, ch)) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp40 one pAff qAff pc qc () st le ch).run := by
  unfold BIS.jp40
  try zjp
  split <;> try zjp
  · generalize (if (pc == 1) = true then one.sub pAff else one.add pAff) = a
    split <;> try zjp
    · split <;> try zjp
      · rename_i aid haid
        split <;> try zjp
        · have haidlt : aid < st.affs.size := (h.1.good.bs.intern_sound _ aid haid).1
          refine id_run_bind_of (R := L3 st le zwo ch) (Q := YP (L3 st0 le0 zwo ch0)) ?_ ?_
          · exact forIn_array_inv (L3 st le zwo ch) _ (st, le, ch) (BIS.body42 _ aid)
              (L3.self h.1.good) (fun x _ s hs => (body42_spec _ aid x s hs haidlt).value)
          · intro s hs
            obtain ⟨st', le', ch'⟩ := s
            exact YP.yield (L3.trans h hs)
        · exact YP.yield h
      · exact YP.yield h
    · exact YP.yield h
  · exact YP.yield h

theorem jp40_jk (one pAff qAff : Affine) (pc qc : Nat) (zwo : LeMap) :
    JK (BIS.jp40 one pAff qAff pc qc) zwo :=
  fun _ _ _ s l c h => jp40_spec one pAff qAff pc qc s l c h

theorem jp51_spec (pi : Nat) (j40 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (le : LeMap) (sid nqid : Nat) (st : BuildState) (ch : Bool) (hj : JK j40 zwo)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (hsid : sid < st.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp51 pi j40 le sid nqid () st ch).run := by
  unfold BIS.jp51
  try zjp
  exact hj _ _ _ _ _ _ ((h.leEdge pi sid hsid).leEdge nqid sid hsid)

theorem jp50_spec (pi : Nat) (j40 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (le : LeMap) (sid nqid : Nat) (st : BuildState) (ch : Bool) (hj : JK j40 zwo)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (hsid : sid < st.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp50 pi j40 le sid nqid () st ch).run := by
  unfold BIS.jp50
  try zjp
  extract_lets -underBinder +onlyGivenNames jp
  have hjp : ∀ s c, L3 st0 le0 zwo ch0 (s, le, c) → sid < s.affs.size →
      YP (L3 st0 le0 zwo ch0) (jp () s c).run :=
    fun s c hs hb => jp51_spec pi j40 le sid nqid s c hj hs hb
  clear_value jp
  split <;> try zjp
  · exact hjp _ _ (h.setBool _) hsid
  · exact hjp _ _ h hsid

theorem jp49_spec (pi : Nat) (pAff qAff : Affine) (j40 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (st : BuildState) (le : LeMap) (ch : Bool) (hj : JK j40 zwo)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp49 pi pAff qAff j40 () st le ch).run := by
  unfold BIS.jp49
  try zjp
  split <;> try zjp
  · split <;> try zjp
    · rename_i sid hsid
      split <;> try zjp
      · have hsidlt : sid < st.affs.size := (h.1.good.bs.intern_sound _ sid hsid).1
        have hI := h.intern qAff.neg
        have hsid1 := internSt_bd h.1.good.bs qAff.neg hsidlt
        extract_lets -underBinder +onlyGivenNames jp
        have hjp : ∀ s c, L3 st0 le0 zwo ch0 (s, le, c) → sid < s.affs.size →
            YP (L3 st0 le0 zwo ch0) (jp () s c).run :=
          fun s c hs hb => jp50_spec pi j40 le sid _ s c hj hs hb
        clear_value jp
        split <;> try zjp
        · exact hjp _ _ (hI.setBool _) hsid1
        · exact hjp _ _ hI hsid1
      · exact hj _ _ _ _ _ _ h
    · exact hj _ _ _ _ _ _ h
  · exact hj _ _ _ _ _ _ h

theorem jp49_jk (pi : Nat) (pAff qAff : Affine) (j40 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool))) (hj : JK j40 zwo) :
    JK (BIS.jp49 pi pAff qAff j40) zwo :=
  fun _ _ _ s l c h => jp49_spec pi pAff qAff j40 s l c hj h

theorem jp53_spec (pi qi : Nat) (le : LeMap) (j49 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (sid : Nat) (st : BuildState) (ch : Bool) (hj : JK j49 zwo)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (hsid : sid < st.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp53 pi qi le j49 sid () st ch).run := by
  unfold BIS.jp53
  try zjp
  exact hj _ _ _ _ _ _ ((h.leEdge pi sid hsid).leEdge qi sid hsid)

theorem jp52_spec (pi qi : Nat) (le : LeMap) (j49 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (sid : Nat) (st : BuildState) (ch : Bool) (hj : JK j49 zwo)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (hsid : sid < st.affs.size) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp52 pi qi le j49 sid () st ch).run := by
  unfold BIS.jp52
  try zjp
  extract_lets -underBinder +onlyGivenNames jp
  have hjp : ∀ s c, L3 st0 le0 zwo ch0 (s, le, c) → sid < s.affs.size →
      YP (L3 st0 le0 zwo ch0) (jp () s c).run :=
    fun s c hs hb => jp53_spec pi qi le j49 sid s c hj hs hb
  clear_value jp
  split <;> try zjp
  · exact hjp _ _ (h.setBool _) hsid
  · exact hjp _ _ h hsid

theorem jp48_spec (pi qi : Nat) (pAff qAff : Affine) (j40 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (st : BuildState) (le : LeMap) (ch : Bool) (hj : JK j40 zwo)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) :
    YP (L3 st0 le0 zwo ch0) (BIS.jp48 pi qi pAff qAff j40 () st le ch).run := by
  unfold BIS.jp48
  try zjp
  extract_lets -underBinder +onlyGivenNames j49
  have hj49 : JK j49 zwo := jp49_jk pi pAff qAff j40 hj
  clear_value j49
  split <;> try zjp
  · split <;> try zjp
    · rename_i sid hsid
      split <;> try zjp
      · have hsidlt : sid < st.affs.size := (h.1.good.bs.intern_sound _ sid hsid).1
        extract_lets -underBinder +onlyGivenNames jp
        have hjp : ∀ s c, L3 st0 le0 zwo ch0 (s, le, c) → sid < s.affs.size →
            YP (L3 st0 le0 zwo ch0) (jp () s c).run :=
          fun s c hs hb => jp52_spec pi qi le j49 sid s c hj49 hs hb
        clear_value jp
        split <;> try zjp
        · exact hjp _ _ (h.setBool _) hsidlt
        · exact hjp _ _ h hsidlt
      · exact hj49 _ _ _ _ _ _ h
    · exact hj49 _ _ _ _ _ _ h
  · exact hj49 _ _ _ _ _ _ h

theorem jp48_jk (pi qi : Nat) (pAff qAff : Affine) (j40 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool))) (hj : JK j40 zwo) :
    JK (BIS.jp48 pi qi pAff qAff j40) zwo :=
  fun _ _ _ s l c h => jp48_spec pi qi pAff qAff j40 s l c hj h

/-- Rule-3 core: the two `leEdges` into the sum, then the rest of the iteration. -/
theorem jp54_spec (le : LeMap) (j48 : Unit → BuildState → LeMap → Bool →
      Id (ForInStep (BuildState × LeMap × Bool)))
    (pai qai sid : Nat) (st : BuildState) (ch : Bool) (hj : JK j48 zwo)
    (h : L3 st0 le0 zwo ch0 (st, le, ch)) (hsid : sid < st.affs.size) :
    YP (fun s' => L3 st0 le0 zwo ch0 s' ∧ MapHas s'.2.1 pai sid ∧ MapHas s'.2.1 qai sid ∧
      BSMono st s'.1) (BIS.jp54 le j48 pai qai sid () st ch).run := by
  unfold BIS.jp54
  try zjp
  have h2 := (h.leEdge pai sid hsid).leEdge qai sid hsid
  have e1 := (insertLeEdge_spec h.1.good.leWF pai sid)
  have e2 := (insertLeEdge_spec e1.1 qai sid)
  exact (hj _ _ _ _ _ _ (L3.self h2.1.good)).mono fun s' hs' =>
    ⟨L3.trans h2 hs', hs'.1.leM _ _ (e2.2.1 _ _ e1.2.2.1), hs'.1.leM _ _ e2.2.2.1, hs'.1.mono⟩

end R3jp

/-! ### Rule-3 firing -/

/-- Shape side conditions of rule 3 on a product pair `p * q = 0`. -/
def R3Shape (p q : Affine) : Prop :=
  p.c = 0 ∧ q.c = 0 ∧ p.terms ≠ #[] ∧ q.terms ≠ #[] ∧ (p.add q).terms ≠ #[]

/-- At loop index `idx`, the snapshot pair is the (boolean) pair `(id p, id q)`. -/
def R3At (st : BuildState) (idx : Nat) (p q : Affine) : Prop :=
  ∃ pi qi, st.prodPairs[idx]! = (pi, qi) ∧ st.internMap[p]? = some pi ∧ st.internMap[q]? = some qi ∧
    st.isBool[pi]! = true ∧ st.isBool[qi]! = true ∧ R3Shape p q

/-- `leEdges[id a] ∋ id b`. -/
def LeHas (st : BuildState) (le : LeMap) (a b : Affine) : Prop :=
  ∃ ai bi, st.internMap[a]? = some ai ∧ st.internMap[b]? = some bi ∧ MapHas le ai bi

/-- Conclusion of rule 3: `p + q` is boolean with `p ≤ p + q`, `q ≤ p + q`. -/
def R3Concl (st : BuildState) (le : LeMap) (p q : Affine) : Prop :=
  StHasBool st (p.add q) ∧ LeHas st le p (p.add q) ∧ LeHas st le q (p.add q)

theorem LeHas.mono {st st' : BuildState} {le le' : LeMap} {a b : Affine} (h : LeHas st le a b)
    (hm : BSMono st st') (hl : MapMono le le') : LeHas st' le' a b :=
  let ⟨ai, bi, ha, hb, he⟩ := h
  ⟨ai, bi, hm.intern a ai ha, hm.intern b bi hb, hl ai bi he⟩

theorem R3Concl.mono {st st' : BuildState} {le le' : LeMap} {p q : Affine} (h : R3Concl st le p q)
    (hm : BSMono st st') (hl : MapMono le le') : R3Concl st' le' p q :=
  ⟨h.1.mono hm, h.2.1.mono hm hl, h.2.2.mono hm hl⟩

theorem terms_isEmpty_false {a : Affine} (h : a.terms ≠ #[]) : a.terms.isEmpty = false := by
  rcases a with ⟨c, ⟨l⟩⟩
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => rfl

theorem add_c_zero {p q : Affine} (hp : p.c = 0) (hq : q.c = 0) : (p.add q).c = 0 := by
  show gfAdd p.c q.c = 0
  rw [hp, hq]
  rfl

section R3fire
variable {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool}

/-- Firing in the sum branch, given the state handed to the `leEdges` join point. -/
theorem r3_fire_core {st st3 : BuildState} {s' : BuildState × LeMap × Bool} {p q : Affine}
    {pi qi sid : Nat} (hi : BSInv st) (hp : st.internMap[p]? = some pi)
    (hq : st.internMap[q]? = some qi) (hap : st.affs[pi]! = p) (haq : st.affs[qi]! = q)
    (hm23 : BSMono st st3) (hS : st3.internMap[st.affs[pi]!.add st.affs[qi]!]? = some sid)
    (hb : st3.isBool[sid]! = true) (hm1 : MapHas s'.2.1 pi sid) (hm2 : MapHas s'.2.1 qi sid)
    (hmono : BSMono st3 s'.1) : R3Concl s'.1 s'.2.1 p q := by
  have _ := hi
  rw [hap, haq] at hS
  refine ⟨⟨sid, hmono.intern _ sid hS, hmono.bools sid hb⟩,
    ⟨pi, sid, hmono.intern p pi (hm23.intern p pi hp), hmono.intern _ sid hS, hm1⟩,
    ⟨qi, sid, hmono.intern q qi (hm23.intern q qi hq), hmono.intern _ sid hS, hm2⟩⟩

theorem body39_spec (one : Affine) (idx : Nat) (s : BuildState × LeMap × Bool) (p q : Affine)
    (h : L3 st0 le0 zwo ch0 s) :
    YP (fun s' => L3 st0 le0 zwo ch0 s' ∧ (R3At s.1 idx p q → R3Concl s'.1 s'.2.1 p q))
      (BIS.body39 one idx s).run := by
  obtain ⟨st, le, ch⟩ := s
  have hi := h.1.good.bs
  unfold BIS.body39
  try zjp
  extract_lets -underBinder +onlyGivenNames j40
  have hj40 : JK j40 zwo := jp40_jk one _ _ _ _ zwo
  clear_value j40
  split <;> try zjp
  · rename_i hcond
    extract_lets -underBinder +onlyGivenNames j48
    have hj48 : JK j48 zwo := jp48_jk _ _ _ _ j40 hj40
    clear_value j48
    split <;> try zjp
    · rename_i pai qai hpa hqa
      split <;> try zjp
      · rename_i hSc
        have hI := h.intern (st.affs[pai]!.add st.affs[qai]!)
        have hsp := internSt_spec st (st.affs[pai]!.add st.affs[qai]!) hi
        extract_lets -underBinder +onlyGivenNames j54
        have hj54 : ∀ (s : BuildState) (c : Bool), L3 st0 le0 zwo ch0 (s, le, c) →
            (internSt st (st.affs[pai]!.add st.affs[qai]!)).1 < s.affs.size →
            YP (fun s' => L3 st0 le0 zwo ch0 s' ∧
              MapHas s'.2.1 pai (internSt st (st.affs[pai]!.add st.affs[qai]!)).1 ∧
              MapHas s'.2.1 qai (internSt st (st.affs[pai]!.add st.affs[qai]!)).1 ∧
              BSMono s s'.1) (j54 () s c).run :=
          fun s c hs hb => jp54_spec le j48 pai qai _ s c hj48 hs hb
        clear_value j54
        have hfire : ∀ (st3 : BuildState) (s' : BuildState × LeMap × Bool),
            BSMono st st3 →
            st3.internMap[st.affs[pai]!.add st.affs[qai]!]? =
              some (internSt st (st.affs[pai]!.add st.affs[qai]!)).1 →
            st3.isBool[(internSt st (st.affs[pai]!.add st.affs[qai]!)).1]! = true →
            MapHas s'.2.1 pai (internSt st (st.affs[pai]!.add st.affs[qai]!)).1 →
            MapHas s'.2.1 qai (internSt st (st.affs[pai]!.add st.affs[qai]!)).1 →
            BSMono st3 s'.1 → R3At st idx p q → R3Concl s'.1 s'.2.1 p q := by
          intro st3 s' hm23 hS hb hm1 hm2 hmono hR
          obtain ⟨pi, qi, hidx, hp, hq, hbp, hbq, _⟩ := hR
          rw [hidx] at hpa hqa
          dsimp only at hpa hqa
          simp only [hbp, hbq, ↓reduceIte] at hpa hqa
          cases hpa
          cases hqa
          exact r3_fire_core hi hp hq (hi.intern_sound p _ hp).2 (hi.intern_sound q _ hq).2
            hm23 hS hb hm1 hm2 hmono
        split <;> try zjp
        · exact (hj54 _ _ (hI.setBool _) hsp.2.2.2).mono fun s' hs' =>
            ⟨hs'.1, hfire _ s' (hsp.2.1.trans (setBool_spec _ _ hsp.1).2) hsp.2.2.1
              (setBool_true _ (by rw [hsp.1.boolSz]; exact hsp.2.2.2)) hs'.2.1 hs'.2.2.1 hs'.2.2.2⟩
        · rename_i hnb
          have hb : (internSt st (st.affs[pai]!.add st.affs[qai]!)).2.isBool[
              (internSt st (st.affs[pai]!.add st.affs[qai]!)).1]! = true := by
            simpa using hnb
          exact (hj54 _ _ hI hsp.2.2.2).mono fun s' hs' =>
            ⟨hs'.1, hfire _ s' hsp.2.1 hsp.2.2.1 hb hs'.2.1 hs'.2.2.1 hs'.2.2.2⟩
      · rename_i hSc
        refine (hj48 _ _ _ _ _ _ h).mono fun s' hs' => ⟨hs', fun hR => ?_⟩
        exfalso
        obtain ⟨pi, qi, hidx, hp, hq, hbp, hbq, hsh⟩ := hR
        rw [hidx] at hpa hqa
        dsimp only at hpa hqa
        simp only [hbp, hbq, ↓reduceIte] at hpa hqa
        cases hpa
        cases hqa
        rw [(hi.intern_sound p _ hp).2, (hi.intern_sound q _ hq).2] at hSc
        simp [add_c_zero hsh.1 hsh.2.1, terms_isEmpty_false hsh.2.2.2.2] at hSc
    · rename_i hcase
      refine (hj48 _ _ _ _ _ _ h).mono fun s' hs' => ⟨hs', fun hR => ?_⟩
      exfalso
      obtain ⟨pi, qi, hidx, hp, hq, hbp, hbq, hsh⟩ := hR
      apply hcase pi qi
      · simp only [hidx, hbp, ↓reduceIte]
      · simp only [hidx, hbq, ↓reduceIte]
  · rename_i hcond
    refine (hj40 _ _ _ _ _ _ h).mono fun s' hs' => ⟨hs', fun hR => ?_⟩
    exfalso
    obtain ⟨pi, qi, hidx, hp, hq, hbp, hbq, hsh⟩ := hR
    rw [hidx] at hcond
    dsimp only at hcond
    rw [(hi.intern_sound p _ hp).2, (hi.intern_sound q _ hq).2] at hcond
    simp [hsh.1, hsh.2.1, terms_isEmpty_false hsh.2.2.1, terms_isEmpty_false hsh.2.2.2.1] at hcond

end R3fire

/-! ### `jp37`: the rule-3 loop with firing, then the tail -/

theorem forIn_range_witness {σ : Type} (P Q : σ → Prop) (n : Nat) (init : σ)
    (f : Nat → σ → Id (ForInStep σ)) (hinit : P init)
    (hpres : ∀ i, i < n → ∀ s, P s → YP P (f i s).run)
    (hq : ∀ i, i < n → ∀ s s', P s → Q s → (f i s).run = .yield s' → Q s')
    (i0 : Nat) (hi0 : i0 < n) (hfire : ∀ s s', P s → (f i0 s).run = .yield s' → Q s') :
    Q (forIn (m := Id) [:n] init f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hmem : ∀ i, i ∈ List.range' [:n].start [:n].size [:n].step → i < n := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
    simp [Std.Legacy.Range.size] at hk ⊢
    omega
  have hi0' : i0 ∈ List.range' [:n].start [:n].size [:n].step :=
    List.mem_range'.mpr ⟨i0, by simp [Std.Legacy.Range.size]; omega, by simp⟩
  exact forIn_list_witness P Q _ init f hinit (fun x hx s hs => hpres x (hmem x hx) s hs)
    (fun x hx => hq x (hmem x hx)) i0 hi0' hfire

/-- Premise of rule 3 on the step input. -/
def R3Prem (st : BuildState) (p q : Affine) : Prop :=
  StHasPair st p q ∧ StHasBool st p ∧ StHasBool st q ∧ R3Shape p q

theorem R3Prem.mono {st st' : BuildState} {p q : Affine} (h : R3Prem st p q) (hm : BSMono st st') :
    R3Prem st' p q :=
  ⟨h.1.mono hm, h.2.1.mono hm, h.2.2.1.mono hm, h.2.2.2⟩

/-- Post-condition of the segments before (and including) rule 3. -/
def PostB (zwo : LeMap) (st : BuildState) (le : LeMap) (ch : Bool) (o : BStepOut) : Prop :=
  PostA zwo st le ch o ∧ ∀ p q, R3Prem st p q → R3Concl o.2.2.2.1 o.2.2.2.2.1 p q

theorem PostB.pre {zwo : LeMap} {st st' : BuildState} {le le' : LeMap} {ch ch' : Bool}
    {o : BStepOut} (h : SR st le zwo ch st' le' zwo ch') (hp : PostB zwo st' le' ch' o) :
    PostB zwo st le ch o :=
  ⟨⟨SR.trans h hp.1.1, hp.1.2⟩, fun p q hpq => hp.2 p q (hpq.mono h.mono)⟩

theorem getElem!_of_mem_toList {α : Type} [Inhabited α] {a : Array α} {x : α}
    (h : x ∈ a.toList) : ∃ i, i < a.size ∧ a[i]! = x := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  have hi' : i < a.size := by simpa using hi
  refine ⟨i, hi', ?_⟩
  rw [show a[i]! = a[i]'hi' from by simp [getElem!_def, Array.getElem?_eq_getElem hi']]
  simpa using he

theorem jp37_spec (one : Affine) (pbc pzl : Nat) (zwo le : LeMap) (st : BuildState) (ch : Bool)
    (h : Good st le zwo) : PostB zwo st le ch (BIS.jp37 one pbc pzl zwo le () st ch).run := by
  unfold BIS.jp37
  try zjp
  refine id_run_bind_of
    (R := fun s => L3 st le zwo ch s ∧ ∀ p q, R3Prem st p q → R3Concl s.1 s.2.1 p q)
    (Q := PostB zwo st le ch) ?_ ?_
  · refine ⟨forIn_range_inv (L3 st le zwo ch) _ (st, le, ch) (BIS.body39 one) (L3.self h)
      (fun i _ s hs => (body39_spec one i s one one hs).value.1), fun p q hpq => ?_⟩
    obtain ⟨⟨ai, bi, hai, hbi, hmem⟩, ⟨pid, hpid, hpb⟩, ⟨qid, hqid, hqb⟩, hsh⟩ := hpq
    rw [hai] at hpid
    rw [hbi] at hqid
    cases hpid
    cases hqid
    obtain ⟨i0, hi0, hget⟩ := getElem!_of_mem_toList hmem
    refine forIn_range_witness (L3 st le zwo ch) (fun s => R3Concl s.1 s.2.1 p q) _ _
      (BIS.body39 one) (L3.self h)
      (fun i _ s hs => (body39_spec one i s p q hs).mono fun _ h' => h'.1)
      (fun i _ s s' hs hQ hrun => ?_) i0 hi0 (fun s s' hs hrun => ?_)
    · obtain ⟨st', le', ch'⟩ := s
      obtain ⟨s'', he, hs''⟩ := body39_spec one i (st', le', ch') p q (L3.self hs.1.good)
      rw [hrun] at he
      cases he
      exact hQ.mono hs''.1.1.mono hs''.1.1.leM
    · obtain ⟨st', le', ch'⟩ := s
      obtain ⟨s'', he, hs''⟩ := body39_spec one i0 (st', le', ch') p q hs
      rw [hrun] at he
      cases he
      refine hs''.2 ⟨ai, bi, ?_, hs.1.mono.intern p ai hai, hs.1.mono.intern q bi hbi,
        hs.1.mono.bools ai hpb, hs.1.mono.bools bi hqb, hsh⟩
      rw [hs.2.2 i0 hi0]
      exact hget
  · intro s hs
    obtain ⟨st', le', ch'⟩ := s
    have hc := cont38_spec pbc pzl zwo (st', le', ch') hs.1.1.good
    exact ⟨⟨SR.trans hs.1.1 hc.1, hc.2⟩, fun p q hpq => (hs.2 p q hpq).mono hc.1.mono hc.1.leM⟩

/-! ### `newPairs` recording, `sortPairs`, and rule 2c -/

/-- Invariant of `(st, changed)` loops (fixed `leEdges` / `zwoCols`). -/
def LP2 (st0 : BuildState) (le zwo : LeMap) (ch0 : Bool) (s : BuildState × Bool) : Prop :=
  SR st0 le zwo ch0 s.1 le zwo s.2

/-- Invariant of `(leEdges, changed)` loops (fixed state / `zwoCols`). -/
def LPL (st0 : BuildState) (le0 zwo : LeMap) (ch0 : Bool) (st : BuildState) (s : LeMap × Bool) :
    Prop :=
  SR st0 le0 zwo ch0 st s.1 zwo s.2

section Seg2
variable {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool}

theorem body64_spec {le : LeMap} (x : Affine × Affine) (s : BuildState × Bool)
    (h : LP2 st0 le zwo ch0 s) : LP2 st0 le zwo ch0 (BIS.body64 x s).run.value := by
  obtain ⟨a, b⟩ := x
  obtain ⟨st, ch⟩ := s
  unfold BIS.body64
  try zjp
  exact SR.trans h (SR.recordPair ch h.good a b)

theorem cont63_spec {le : LeMap} (j : Unit → BuildState → Bool → Id BStepOut)
    (hj : ∀ st ch, Good st le zwo → PostB zwo st le ch (j () st ch).run)
    (s : BuildState × Bool) (h : LP2 st0 le zwo ch0 s) :
    PostB zwo st0 le ch0 (BIS.cont63 j s).run := by
  obtain ⟨st, ch⟩ := s
  unfold BIS.cont63
  try zjp
  have h2 := SR.trans h (SR.sortPairs ch h.good)
  exact PostB.pre h2 (hj _ _ h2.good)

end Seg2

theorem cont32_spec (one : Affine) (pbc pzl : Nat) (zwo : LeMap)
    (newPairs : Array (Affine × Affine)) (s : BuildState × LeMap × Bool) (h : Good s.1 s.2.1 zwo) :
    PostB zwo s.1 s.2.1 s.2.2 (BIS.cont32 one pbc pzl zwo newPairs s).run := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.cont32
  try zjp
  extract_lets -underBinder +onlyGivenNames j37
  have hj37 : ∀ st' ch', Good st' le zwo → PostB zwo st' le ch' (j37 () st' ch').run :=
    fun st' ch' hg => jp37_spec one pbc pzl zwo le st' ch' hg
  clear_value j37
  split <;> try zjp
  · refine id_run_bind_of (R := LP2 st le zwo ch) (Q := PostB zwo st le ch) ?_ ?_
    · exact forIn_array_inv (LP2 st le zwo ch) newPairs (st, ch) BIS.body64 (SR.refl ch h)
        (fun x _ s hs => body64_spec x s hs)
    · intro s hs
      exact cont63_spec j37 hj37 s hs
  · exact PostB.pre (SR.refl ch h) (hj37 st ch h)

section Seg2c
variable {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool}

theorem body36_spec (bid : Nat) (st : BuildState) (hbid : bid < st.affs.size)
    (x : Nat × Nat) (s : LeMap × Bool) (h : LPL st0 le0 zwo ch0 st s) :
    LPL st0 le0 zwo ch0 st (BIS.body36 bid st x s).run.value := by
  obtain ⟨k, v⟩ := x
  obtain ⟨l, c⟩ := s
  unfold BIS.body36
  try zjp
  split <;> try zjp
  · exact SR.trans h (SR.leEdge c h.good _ bid hbid)
  · exact h

theorem jp34_spec (le : LeMap) (bAff : Affine) (bid : Nat) (st : BuildState) (ch : Bool)
    (h : LP st0 le0 zwo ch0 (st, le, ch)) (hbid : bid < st.affs.size) :
    LP st0 le0 zwo ch0 (BIS.jp34 le bAff bid () st ch).run.value := by
  unfold BIS.jp34
  try zjp
  refine id_run_bind_of (R := LPL st0 le0 zwo ch0 st)
    (Q := fun r : ForInStep (BuildState × LeMap × Bool) => LP st0 le0 zwo ch0 r.value) ?_ ?_
  · exact forIn_array_inv _ _ (le, ch) (BIS.body36 bid st) h
      (fun x _ s hs => body36_spec bid st hbid x s hs)
  · intro s hs
    obtain ⟨l, c⟩ := s
    exact hs

theorem body33_spec (one : Affine) (qi : Nat) (s : BuildState × LeMap × Bool)
    (h : LP st0 le0 zwo ch0 s) : LP st0 le0 zwo ch0 (BIS.body33 one qi s).run.value := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.body33
  try zjp
  generalize (if (st.affs[qi]!.c == GOLDILOCKS_P_MINUS_1) = true then one.add st.affs[qi]!
    else one.sub st.affs[qi]!) = bAff
  have branch : (h' : LP st0 le0 zwo ch0 (st, le, ch)) → LP st0 le0 zwo ch0
      (have __do_jp := BIS.jp34 le bAff (internSt st bAff).1
       if (!(internSt st bAff).2.isBool[(internSt st bAff).1]!) = true then
         __do_jp () { (internSt st bAff).2 with
           isBool := (internSt st bAff).2.isBool.set! (internSt st bAff).1 true } true
       else __do_jp () (internSt st bAff).2 ch : Id (ForInStep (BuildState × LeMap × Bool))).run.value := by
    intro h'
    have hI := SR.trans h' (SR.intern ch h'.good bAff)
    have hsp := internSt_spec st bAff h'.good.bs
    dsimp only
    split
    · exact jp34_spec le bAff _ _ _ (SR.trans hI (SR.setBool ch hI.good _)) hsp.2.2.2
    · exact jp34_spec le bAff _ _ _ hI hsp.2.2.2
  split <;> try zjp
  · exact h
  · split <;> try zjp
    · split <;> try zjp
      · exact h
      · split <;> try zjp
        · exact branch h
        · exact h
    · split <;> try zjp
      · exact h
      · split <;> try zjp
        · exact branch h
        · exact h

end Seg2c

section Seg2b
variable {st0 : BuildState} {le0 zwo : LeMap} {ch0 : Bool}

theorem cont30_spec (one : Affine) (pbc pzl : Nat) (zwo : LeMap) (st : BuildState) (le : LeMap)
    (ch : Bool) (newPairs : Array (Affine × Affine)) (cs : Std.HashSet.Raw Nat) (hcs : cs.WF)
    (h : Good st le zwo) :
    PostB zwo st le ch (BIS.cont30 one pbc pzl zwo st le ch newPairs cs).run := by
  unfold BIS.cont30
  try zjp
  refine id_run_bind_of (R := LP st le zwo ch) (Q := PostB zwo st le ch) ?_ ?_
  · exact forIn_hashSet_inv (LP st le zwo ch) cs hcs (st, le, ch) (BIS.body33 one) (SR.refl ch h)
      (fun x _ s hs => body33_spec one x s hs)
  · intro s hs
    obtain ⟨st', le', ch'⟩ := s
    exact PostB.pre hs (cont32_spec one pbc pzl zwo newPairs (st', le', ch') hs.good)

theorem body31_spec (st : BuildState) (x : Nat × Nat) (cs : Std.HashSet.Raw Nat) (h : cs.WF) :
    (BIS.body31 st x cs).run.value.WF := by
  obtain ⟨pi, qi⟩ := x
  unfold BIS.body31
  try zjp
  split
  · exact h.insert
  · exact h

theorem cont28_spec (one : Affine) (pbc pzl : Nat) (zwo : LeMap) (st : BuildState) (le : LeMap)
    (ch : Bool) (newPairs : Array (Affine × Affine)) (h : Good st le zwo) :
    PostB zwo st le ch (BIS.cont28 one pbc pzl zwo st le ch newPairs).run := by
  unfold BIS.cont28
  try zjp
  refine id_run_bind_of (R := fun cs : Std.HashSet.Raw Nat => cs.WF) (Q := PostB zwo st le ch) ?_ ?_
  · exact forIn_array_inv (fun cs : Std.HashSet.Raw Nat => cs.WF) _ _ (BIS.body31 st)
      rawSetEmpty_wf (fun x _ cs hcs => body31_spec st x cs hcs)
  · intro cs hcs
    exact cont30_spec one pbc pzl zwo st le ch newPairs cs hcs h

theorem cont26_spec (one : Affine) (pbc pzl : Nat) (zwo : LeMap) (st : BuildState) (le : LeMap)
    (ch : Bool) (newPairs : Array (Affine × Affine)) (zwv : LeMap) (h : Good st le zwo) :
    PostB zwo st le ch (BIS.cont26 one pbc pzl zwo st le ch newPairs zwv).run := by
  unfold BIS.cont26
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := PostB zwo st le ch) trivial
    (fun np _ => cont28_spec one pbc pzl zwo st le ch np h)

theorem cont24_spec (one : Affine) (pbc pzl : Nat) (zwo : LeMap) (st : BuildState) (le : LeMap)
    (ch : Bool) (newPairs : Array (Affine × Affine)) (h : Good st le zwo) :
    PostB zwo st le ch (BIS.cont24 one pbc pzl zwo st le ch newPairs).run := by
  unfold BIS.cont24
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := PostB zwo st le ch) trivial
    (fun zwv _ => cont26_spec one pbc pzl zwo st le ch newPairs zwv h)

theorem cont14_spec (one : Affine) (pbc pzl : Nat) (zwo : LeMap)
    (newPairs : Array (Affine × Affine)) (s : BuildState × LeMap × Bool) (h : Good s.1 s.2.1 zwo) :
    PostB zwo s.1 s.2.1 s.2.2 (BIS.cont14 one pbc pzl zwo newPairs s).run := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.cont14
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := PostB zwo st le ch) trivial
    (fun np _ => cont24_spec one pbc pzl zwo st le ch np h)

theorem body23_spec (sid : Nat) (st : BuildState) (hsid : sid < st.affs.size) (c : Nat)
    (s : LeMap × Bool) (h : LPL st0 le0 zwo ch0 st s) :
    LPL st0 le0 zwo ch0 st (BIS.body23 sid st c s).run.value := by
  obtain ⟨l, ch⟩ := s
  unfold BIS.body23
  try zjp
  split <;> try zjp
  · rename_i cid _
    split
    · exact SR.trans h (SR.addEdgeLe ch h.good cid sid hsid)
    · exact h
  · exact h

theorem jp21_spec (negCols : Array Nat) (sid : Nat) (st : BuildState) (le : LeMap) (ch : Bool)
    (h : LP st0 le0 zwo ch0 (st, le, ch)) (hsid : sid < st.affs.size) :
    LP st0 le0 zwo ch0 (BIS.jp21 negCols sid st () le ch).run.value := by
  unfold BIS.jp21
  try zjp
  refine id_run_bind_of (R := LPL st0 le0 zwo ch0 st)
    (Q := fun r : ForInStep (BuildState × LeMap × Bool) => LP st0 le0 zwo ch0 r.value) ?_ ?_
  · exact forIn_array_inv _ _ (le, ch) (BIS.body23 sid st) h
      (fun x _ s hs => body23_spec sid st hsid x s hs)
  · intro s hs
    obtain ⟨l, c⟩ := s
    exact hs

theorem jp20_spec (le : LeMap) (negCols : Array Nat) (sid bid : Nat) (st : BuildState) (ch : Bool)
    (h : LP st0 le0 zwo ch0 (st, le, ch)) (hsid : sid < st.affs.size) :
    LP st0 le0 zwo ch0 (BIS.jp20 le negCols sid bid () st ch).run.value := by
  unfold BIS.jp20
  try zjp
  extract_lets -underBinder +onlyGivenNames j21
  have hj21 : ∀ l c, LP st0 le0 zwo ch0 (st, l, c) → LP st0 le0 zwo ch0 (j21 () l c).run.value :=
    fun l c hl => jp21_spec negCols sid st l c hl hsid
  clear_value j21
  split
  · exact hj21 _ _ (SR.trans h (SR.addEdgeLe ch h.good bid sid hsid))
  · exact hj21 _ _ h

theorem cont18_spec (cand : Affine) (st : BuildState) (le : LeMap) (ch : Bool)
    (ps : Option Nat × Array Nat × Bool) (h : LP st0 le0 zwo ch0 (st, le, ch)) :
    LP st0 le0 zwo ch0 (BIS.cont18 cand st le ch ps).run.value := by
  obtain ⟨pos, negCols, ok⟩ := ps
  unfold BIS.cont18
  try zjpk
  split <;> try zjpk
  · split <;> try zjpk
    · rename_i s
      split <;> try zjpk
      · rename_i sid heq
        have hso := (Prod.mk.inj heq).1
        have hsid : sid < st.affs.size := by
          split at hso
          · rename_i id hid
            split at hso
            · cases hso
              exact (h.good.bs.intern_sound _ _ hid).1
            · cases hso
          · cases hso
        have hI := SR.trans h (SR.intern ch h.good ((Affine.mainCur s).sub cand))
        have hsid1 := internSt_bd h.good.bs ((Affine.mainCur s).sub cand) hsid
        extract_lets -underBinder +onlyGivenNames j20
        have hj20 : ∀ s' c, LP st0 le0 zwo ch0 (s', le, c) → sid < s'.affs.size →
            LP st0 le0 zwo ch0 (j20 () s' c).run.value :=
          fun s' c hs hb => jp20_spec le negCols sid _ s' c hs hb
        clear_value j20
        split
        · exact hj20 _ _ (SR.trans hI (SR.setBool ch hI.good _)) hsid1
        · exact hj20 _ _ hI hsid1
      · exact h
    · exact h
  · exact h

theorem body17_spec (one : Affine) (cand : Affine) (s : BuildState × LeMap × Bool)
    (h : LP st0 le0 zwo ch0 s) : LP st0 le0 zwo ch0 (BIS.body17 one cand s).run.value := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.body17
  try zjp
  split <;> try zjp
  · have hI := SR.trans h (SR.intern ch h.good (one.sub cand))
    split
    · exact SR.trans hI (SR.setBool ch hI.good _)
    · exact hI
  · split <;> try zjp
    · exact id_run_bind_of (R := fun _ => True)
        (Q := fun r : ForInStep (BuildState × LeMap × Bool) => LP st0 le0 zwo ch0 r.value) trivial
        (fun ps _ => cont18_spec cand st le ch ps h)
    · exact h

theorem body15_spec (one : Affine) (lz : Affine) (s : BuildState × LeMap × Bool)
    (h : LP st0 le0 zwo ch0 s) : LP st0 le0 zwo ch0 (BIS.body15 one lz s).run.value := by
  obtain ⟨st, le, ch⟩ := s
  unfold BIS.body15
  try zjp
  refine id_run_bind_of (R := LP st0 le0 zwo ch0)
    (Q := fun r : ForInStep (BuildState × LeMap × Bool) => LP st0 le0 zwo ch0 r.value) ?_ ?_
  · exact forIn_array_inv _ _ (st, le, ch) (BIS.body17 one) h
      (fun x _ s hs => body17_spec one x s hs)
  · intro s hs
    obtain ⟨st', le', ch'⟩ := s
    exact hs

end Seg2b

theorem cont10_spec (linearZeros : Array Affine) (one : Affine) (le : LeMap) (pbc : Nat)
    (st : BuildState) (pzl : Nat) (zwo : LeMap) (ch : Bool) (newPairs : Array (Affine × Affine))
    (h : Good st le zwo) :
    PostB zwo st le ch (BIS.cont10 linearZeros one le pbc st pzl zwo ch newPairs).run := by
  unfold BIS.cont10
  try zjp
  refine id_run_bind_of (R := LP st le zwo ch) (Q := PostB zwo st le ch) ?_ ?_
  · exact forIn_array_inv _ linearZeros (st, le, ch) (BIS.body15 one) (SR.refl ch h)
      (fun x _ s hs => body15_spec one x s hs)
  · intro s hs
    obtain ⟨st', le', ch'⟩ := s
    exact PostB.pre hs (cont14_spec one pbc pzl zwo newPairs (st', le', ch') hs.good)

theorem cont4_spec (tripleZeros : Array (Nat × Nat × Nat)) (linearZeros : Array Affine)
    (one : Affine) (le : LeMap) (pbc : Nat) (st : BuildState) (pzl : Nat)
    (s : LeMap × Bool) (h : Good st le s.1) :
    PostB s.1 st le s.2 (BIS.cont4 tripleZeros linearZeros one le pbc st pzl s).run := by
  obtain ⟨zwo, ch⟩ := s
  unfold BIS.cont4
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := PostB zwo st le ch) trivial
    (fun np _ => cont10_spec linearZeros one le pbc st pzl zwo ch np h)

/-! ## Section 5: `zwoCols` direct loop and transitive closure -/

/-- Transitively closed `zwoCols`. -/
def ZwoClosed (m : LeMap) : Prop := ∀ s p c, MapHas m s p → MapHas m p c → MapHas m s c

/-- Step relation of the `(entry, updated)` inner closure loops. -/
def EStep (a b : Std.HashSet.Raw Nat × Bool) : Prop :=
  b.1.WF ∧ (∀ v, a.1.contains v = true → b.1.contains v = true) ∧
    (b.2 = false → a.2 = false ∧ ∀ v, b.1.contains v = true → a.1.contains v = true)

theorem EStep.refl {a : Std.HashSet.Raw Nat × Bool} (h : a.1.WF) : EStep a a :=
  ⟨h, fun _ hv => hv, fun hu => ⟨hu, fun _ hv => hv⟩⟩

theorem EStep.trans {a b c : Std.HashSet.Raw Nat × Bool} (hab : EStep a b) (hbc : EStep b c) :
    EStep a c :=
  ⟨hbc.1, fun v hv => hbc.2.1 v (hab.2.1 v hv), fun hu =>
    let ⟨hb, hcb⟩ := hbc.2.2 hu
    let ⟨ha, hba⟩ := hab.2.2 hb
    ⟨ha, fun v hv => hba v (hcb v hv)⟩⟩

theorem getD_of_getElem? {m : LeMap} (hm : MapSetWF m) {s : Nat} {ps : Std.HashSet.Raw Nat}
    (h : m[s]? = some ps) : m.getD s rawSetEmpty = ps := by
  rw [Std.HashMap.Raw.getD_eq_getD_getElem? hm.1, h]
  rfl

theorem mapHas_getElem? {m : LeMap} (hm : MapSetWF m) {s p : Nat} (h : MapHas m s p) :
    ∃ ps, m[s]? = some ps ∧ ps.contains p = true := by
  unfold MapHas at h
  rw [Std.HashMap.Raw.getD_eq_getD_getElem? hm.1] at h
  cases hs : m[s]? with
  | none =>
    rw [hs] at h
    have h' : (rawSetEmpty : Std.HashSet.Raw Nat).contains p = true := h
    rw [rawSetEmpty_contains] at h'
    cases h'
  | some ps =>
    rw [hs] at h
    exact ⟨ps, rfl, h⟩

theorem mapInsert_has_self {m : LeMap} (hm : MapSetWF m) (u : Nat) (S : Std.HashSet.Raw Nat)
    (b : Nat) : MapHas (m.insert u S) u b ↔ S.contains b = true := by
  rw [mapInsert_has hm]
  simp

theorem forIn_list_all {α σ : Type} (P : σ → Prop) (Q : α → σ → Prop) (L : List α) (init : σ)
    (f : α → σ → Id (ForInStep σ)) (hinit : P init)
    (hpres : ∀ x ∈ L, ∀ s, P s → YP P (f x s).run)
    (hq : ∀ x ∈ L, ∀ y ∈ L, ∀ s s', P s → Q y s → (f x s).run = .yield s' → Q y s')
    (hfire : ∀ x ∈ L, ∀ s s', P s → (f x s).run = .yield s' → Q x s') :
    P (forIn (m := Id) L init f).run ∧ ∀ x ∈ L, Q x (forIn (m := Id) L init f).run :=
  ⟨forIn_list_inv P L init f hinit (fun x hx s hs => (hpres x hx s hs).value), fun y hy =>
    forIn_list_witness P (Q y) L init f hinit (fun x hx s hs => hpres x hx s hs)
      (fun x hx s s' hs hQ hrun => hq x hx y hy s s' hs hQ hrun) y hy
      (fun s s' hs hrun => hfire y hy s s' hs hrun)⟩

theorem forIn_array_all {α σ : Type} (P : σ → Prop) (Q : α → σ → Prop) (xs : Array α) (init : σ)
    (f : α → σ → Id (ForInStep σ)) (hinit : P init)
    (hpres : ∀ x ∈ xs.toList, ∀ s, P s → YP P (f x s).run)
    (hq : ∀ x ∈ xs.toList, ∀ y ∈ xs.toList, ∀ s s', P s → Q y s → (f x s).run = .yield s' → Q y s')
    (hfire : ∀ x ∈ xs.toList, ∀ s s', P s → (f x s).run = .yield s' → Q x s') :
    P (forIn (m := Id) xs init f).run ∧ ∀ x ∈ xs.toList, Q x (forIn (m := Id) xs init f).run := by
  rw [← Array.forIn_toList]
  exact forIn_list_all P Q xs.toList init f hinit hpres hq hfire

theorem forIn_hashSet_all {σ : Type} (P : σ → Prop) (Q : Nat → σ → Prop) (m : Std.HashSet.Raw Nat)
    (hm : m.WF) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (hinit : P init)
    (hpres : ∀ x s, P s → YP P (f x s).run)
    (hq : ∀ x y s s', P s → Q y s → (f x s).run = .yield s' → Q y s')
    (hfire : ∀ x s s', P s → (f x s).run = .yield s' → Q x s') :
    P (forIn (m := Id) m init f).run ∧
      ∀ x, m.contains x = true → Q x (forIn (m := Id) m init f).run := by
  rw [Std.HashSet.Raw.forIn_eq_forIn_toList hm]
  have h := forIn_list_all P Q m.toList init f hinit (fun x _ s hs => hpres x s hs)
    (fun x _ y _ s s' hs hQ hrun => hq x y s s' hs hQ hrun) (fun x _ s s' hs hrun => hfire x s s' hs hrun)
  refine ⟨h.1, fun x hx => h.2 x ?_⟩
  exact (Std.HashSet.Raw.mem_toList hm).mpr (Std.HashSet.Raw.contains_iff_mem.mp hx)

theorem body9_spec (gc : Nat) (a : Std.HashSet.Raw Nat × Bool) (ha : a.1.WF) :
    YP (fun b => EStep a b ∧ b.1.contains gc = true) (BIS.body9 gc a).run := by
  obtain ⟨e, u⟩ := a
  unfold BIS.body9
  try zjp
  split
  · refine YP.yield ⟨⟨ha.insert, fun v hv => ?_, fun hu => by cases hu⟩, ?_⟩
    · rw [Std.HashSet.Raw.contains_insert ha]
      simp [hv]
    · rw [Std.HashSet.Raw.contains_insert ha]
      simp
  · rename_i hc
    exact YP.yield ⟨EStep.refl ha, by simpa using hc⟩

theorem body7_spec (Z : LeMap) (hZ : MapSetWF Z) (p : Nat) (a : Std.HashSet.Raw Nat × Bool)
    (ha : a.1.WF) :
    YP (fun b => EStep a b ∧ ∀ c, MapHas Z p c → b.1.contains c = true) (BIS.body7 Z p a).run := by
  obtain ⟨e, u⟩ := a
  unfold BIS.body7
  try zjp
  split <;> try zjp
  · rename_i gcs hg
    have hgD := getD_of_getElem? hZ hg
    have hgw : gcs.WF := hgD ▸ hZ.2 p
    refine id_run_bind_of
      (R := fun b => EStep (e, u) b ∧ ∀ c, gcs.contains c = true → b.1.contains c = true)
      (Q := YP (fun b => EStep (e, u) b ∧ ∀ c, MapHas Z p c → b.1.contains c = true)) ?_ ?_
    · exact forIn_hashSet_all (EStep (e, u)) (fun c b => b.1.contains c = true) gcs hgw (e, u)
        BIS.body9 (EStep.refl ha)
        (fun x s hs => (body9_spec x s hs.1).mono fun b hb => hs.trans hb.1)
        (fun x y s s' hs hy hrun => by
          obtain ⟨b, he, hb⟩ := body9_spec x s hs.1
          rw [hrun] at he
          cases he
          exact hb.1.2.1 y hy)
        (fun x s s' hs hrun => by
          obtain ⟨b, he, hb⟩ := body9_spec x s hs.1
          rw [hrun] at he
          cases he
          exact hb.2)
    · intro b hb
      obtain ⟨e', u'⟩ := b
      exact YP.yield ⟨hb.1, fun c hc => hb.2 c (by unfold MapHas at hc; rwa [hgD] at hc)⟩
  · rename_i hn
    refine YP.yield ⟨EStep.refl ha, fun c hc => ?_⟩
    exfalso
    obtain ⟨ps, hps, _⟩ := mapHas_getElem? hZ hc
    exact hn ps hps

theorem body5_spec (x : Nat × Std.HashSet.Raw Nat) (hx : x.2.WF) (Z : LeMap) (ch : Bool)
    (hZ : MapSetWF Z) :
    YP (fun r : LeMap × Bool => MapSetWF r.1 ∧ MapMono Z r.1 ∧ (r.2 = false → ch = false ∧ r.1 = Z) ∧
      ∀ p c, x.2.contains p = true → MapHas Z p c → MapHas r.1 x.1 c) (BIS.body5 x (Z, ch)).run := by
  obtain ⟨s, ps⟩ := x
  unfold BIS.body5
  try zjp
  refine id_run_bind_of
    (R := fun b => EStep (Z.getD s rawSetEmpty, false) b ∧
      ∀ p, ps.contains p = true → ∀ c, MapHas Z p c → b.1.contains c = true)
    (Q := YP (fun r : LeMap × Bool => MapSetWF r.1 ∧ MapMono Z r.1 ∧
      (r.2 = false → ch = false ∧ r.1 = Z) ∧
      ∀ p c, ps.contains p = true → MapHas Z p c → MapHas r.1 s c)) ?_ ?_
  · exact forIn_hashSet_all (EStep (Z.getD s rawSetEmpty, false))
      (fun p b => ∀ c, MapHas Z p c → b.1.contains c = true) ps hx _ (BIS.body7 Z)
      (EStep.refl (hZ.2 s))
      (fun x b hb => (body7_spec Z hZ x b hb.1).mono fun b' hb' => hb.trans hb'.1)
      (fun x y b b' hb hy hrun => by
        obtain ⟨b'', he, h''⟩ := body7_spec Z hZ x b hb.1
        rw [hrun] at he
        cases he
        exact fun c hc => h''.1.2.1 c (hy c hc))
      (fun x b b' hb hrun => by
        obtain ⟨b'', he, h''⟩ := body7_spec Z hZ x b hb.1
        rw [hrun] at he
        cases he
        exact h''.2)
  · intro b hb
    obtain ⟨e, u⟩ := b
    try zjp
    split
    · exact YP.yield ⟨mapInsert_wf hZ s hb.1.1, mapInsert_mono hZ s (fun v hv => hb.1.2.1 v hv),
        fun h => (by cases h), fun p c hp hc => (mapInsert_has_self hZ s e c).mpr (hb.2 p hp c hc)⟩
    · rename_i hu
      have hu' : u = false := by simpa using hu
      exact YP.yield ⟨hZ, MapMono.refl Z, fun hc => ⟨hc, rfl⟩,
        fun p c hp hc => (hb.1.2.2 hu').2 c (hb.2 p hp c hc)⟩

/-- Post-condition of the closure segment (`cont2`), relative to the post-direct-loop map. -/
def Post2 (Z1 : LeMap) (st : BuildState) (le : LeMap) (ch : Bool) (o : BStepOut) : Prop :=
  OutSR st le Z1 ch o ∧ (∀ s p c, MapHas Z1 s p → MapHas Z1 p c → MapHas o.2.2.2.2.2 s c) ∧
    (o.1 = false → ZwoClosed o.2.2.2.2.2) ∧
    (∀ p q, R3Prem st p q → R3Concl o.2.2.2.1 o.2.2.2.2.1 p q)

theorem mem_toArray_wf {Z : LeMap} (hZ : MapSetWF Z) {x : Nat × Std.HashSet.Raw Nat}
    (hx : x ∈ Z.toArray.toList) : Z[x.1]? = some x.2 := by
  obtain ⟨s, ps⟩ := x
  exact (Std.HashMap.Raw.mem_toArray_iff_getElem?_eq_some hZ.1).mp (Array.mem_toList_iff.mp hx)

theorem cont2_spec (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (one : Affine) (le : LeMap)
    (pbc : Nat) (st : BuildState) (pzl : Nat) (ch : Bool) (Z1 : LeMap) (h : Good st le Z1) :
    Post2 Z1 st le ch (BIS.cont2 tz lz one le pbc st pzl ch Z1).run := by
  unfold BIS.cont2
  try zjp
  refine id_run_bind_of
    (R := fun r : LeMap × Bool => MapSetWF r.1 ∧ MapMono Z1 r.1 ∧
      (r.2 = false → ch = false ∧ r.1 = Z1) ∧
      (∀ s p c, MapHas Z1 s p → MapHas Z1 p c → MapHas r.1 s c) ∧ (r.2 = false → ZwoClosed Z1))
    (Q := Post2 Z1 st le ch) ?_ ?_
  · have hall := forIn_array_all
      (fun r : LeMap × Bool => MapSetWF r.1 ∧ MapMono Z1 r.1 ∧ (r.2 = false → ch = false ∧ r.1 = Z1))
      (fun x r => (∀ p c, x.2.contains p = true → MapHas Z1 p c → MapHas r.1 x.1 c) ∧
        (r.2 = false → ∀ p c, x.2.contains p = true → MapHas Z1 p c → MapHas Z1 x.1 c))
      Z1.toArray (Z1, ch) BIS.body5 ⟨h.zwoWF, MapMono.refl Z1, fun hc => ⟨hc, rfl⟩⟩
      (fun x hx r hr => by
        obtain ⟨Z, c⟩ := r
        have hxw : x.2.WF := getD_of_getElem? h.zwoWF (mem_toArray_wf h.zwoWF hx) ▸ h.zwoWF.2 x.1
        exact (body5_spec x hxw Z c hr.1).mono fun r' h' =>
          ⟨h'.1, hr.2.1.trans h'.2.1, fun hc =>
            let ⟨hc0, hZ⟩ := h'.2.2.1 hc
            ⟨(hr.2.2 hc0).1, hZ.trans (hr.2.2 hc0).2⟩⟩)
      (fun x hx y _ r r' hr hy hrun => by
        obtain ⟨Z, c⟩ := r
        have hxw : x.2.WF := getD_of_getElem? h.zwoWF (mem_toArray_wf h.zwoWF hx) ▸ h.zwoWF.2 x.1
        obtain ⟨r'', he, h''⟩ := body5_spec x hxw Z c hr.1
        rw [hrun] at he
        cases he
        exact ⟨fun p c' hp hc => h''.2.1 _ _ (hy.1 p c' hp hc),
          fun hc => hy.2 (h''.2.2.1 hc).1⟩)
      (fun x hx r r' hr hrun => by
        obtain ⟨Z, c⟩ := r
        have hxw : x.2.WF := getD_of_getElem? h.zwoWF (mem_toArray_wf h.zwoWF hx) ▸ h.zwoWF.2 x.1
        obtain ⟨r'', he, h''⟩ := body5_spec x hxw Z c hr.1
        rw [hrun] at he
        cases he
        refine ⟨fun p c' hp hc => h''.2.2.2 p c' hp (hr.2.1 p c' hc), fun hc p c' hp hpc => ?_⟩
        obtain ⟨hc0, hZ⟩ := h''.2.2.1 hc
        have hZ1 : Z = Z1 := (hr.2.2 hc0).2
        have := h''.2.2.2 p c' hp (hZ1 ▸ hpc)
        rw [hZ, hZ1] at this
        exact this)
    refine ⟨hall.1.1, hall.1.2.1, hall.1.2.2, fun s p c hsp hpc => ?_, fun hc s p c hsp hpc => ?_⟩
    · obtain ⟨ps, hps, hpin⟩ := mapHas_getElem? h.zwoWF hsp
      have hmem : (s, ps) ∈ Z1.toArray.toList :=
        Array.mem_toList_iff.mpr ((Std.HashMap.Raw.mem_toArray_iff_getElem?_eq_some h.zwoWF.1).mpr hps)
      exact (hall.2 (s, ps) hmem).1 p c hpin hpc
    · obtain ⟨ps, hps, hpin⟩ := mapHas_getElem? h.zwoWF hsp
      have hmem : (s, ps) ∈ Z1.toArray.toList :=
        Array.mem_toList_iff.mpr ((Std.HashMap.Raw.mem_toArray_iff_getElem?_eq_some h.zwoWF.1).mpr hps)
      exact (hall.2 (s, ps) hmem).2 hc p c hpin hpc
  · intro r hr
    obtain ⟨Z, ch'⟩ := r
    have hg : Good st le Z := ⟨h.bs, h.leWF, h.leBd, hr.1⟩
    have hsr : SR st le Z1 ch st le Z ch' :=
      ⟨hg, BSMono.refl st, MapMono.refl le, hr.2.1, fun hc' => ⟨(hr.2.2.1 hc').1, NoFact.refl st⟩⟩
    have fin : ∀ o : BStepOut, PostB Z st le ch' o → Post2 Z1 st le ch o := by
      intro o hc
      refine ⟨SR.trans hsr hc.1.1, fun s p c h1 h2 => ?_, fun ho => ?_, hc.2⟩
      · rw [hc.1.2]
        exact hr.2.2.2.1 s p c h1 h2
      · have hch' : ch' = false := (hc.1.1.nf ho).1
        have hZ : Z = Z1 := (hr.2.2.1 hch').2
        rw [hc.1.2, hZ]
        exact hr.2.2.2.2 hch'
    exact fin _ (cont4_spec tz lz one le pbc st pzl (Z, ch') hg)

/-- Post-condition of `jp1` (direct loop onward), relative to its input. -/
def Post1 (st : BuildState) (le zwo : LeMap) (ch : Bool) (o : BStepOut) : Prop :=
  OutSR st le zwo ch o ∧
    (∀ a b s c, StHasPair st a b → isOneMinusVar? a = some s → isSingleVar? b = some c →
      MapHas o.2.2.2.2.2 s c) ∧
    (∀ s p c, MapHas zwo s p → MapHas zwo p c → MapHas o.2.2.2.2.2 s c) ∧
    (o.1 = false → ZwoClosed o.2.2.2.2.2) ∧
    (∀ p q, R3Prem st p q → R3Concl o.2.2.2.1 o.2.2.2.2.1 p q)

theorem Post1.pre {st st' : BuildState} {le zwo : LeMap} {ch ch' : Bool} {o : BStepOut}
    (h : SR st le zwo ch st' le zwo ch') (hp : Post1 st' le zwo ch' o) : Post1 st le zwo ch o :=
  ⟨SR.trans h hp.1, fun a b s c hab => hp.2.1 a b s c (hab.mono h.mono), hp.2.2.1, hp.2.2.2.1,
    fun p q hpq => hp.2.2.2.2 p q (hpq.mono h.mono)⟩

theorem body3_spec (st : BuildState) (x : Nat × Nat) (Z : LeMap) (hZ : MapSetWF Z) :
    YP (fun Z' => MapSetWF Z' ∧ MapMono Z Z' ∧ ∀ s c, isOneMinusVar? st.affs[x.1]! = some s →
      isSingleVar? st.affs[x.2]! = some c → MapHas Z' s c) (BIS.body3 st x Z).run := by
  obtain ⟨pi, qi⟩ := x
  unfold BIS.body3
  try zjp
  split <;> try zjp
  · rename_i s col h1 h2
    split
    · refine YP.yield ⟨addEdge_wf hZ s col, addEdge_mono hZ s col, fun s' c' h1' h2' => ?_⟩
      rw [h1] at h1'
      rw [h2] at h2'
      cases h1'
      cases h2'
      exact addEdge_self hZ s col
    · rename_i hc
      refine YP.yield ⟨hZ, MapMono.refl Z, fun s' c' h1' h2' => ?_⟩
      rw [h1] at h1'
      rw [h2] at h2'
      cases h1'
      cases h2'
      unfold MapHas
      simpa using hc
  · rename_i hn
    exact YP.yield ⟨hZ, MapMono.refl Z, fun s' c' h1' h2' => absurd (hn s' c' h1' h2') id⟩

theorem jp1_spec (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (one : Affine) (le zwo : LeMap)
    (pbc : Nat) (st : BuildState) (pzl : Nat) (ch : Bool) (h : Good st le zwo) :
    Post1 st le zwo ch (BIS.jp1 tz lz one le zwo pbc () st pzl ch).run := by
  unfold BIS.jp1
  try zjp
  refine id_run_bind_of
    (R := fun Z => MapSetWF Z ∧ MapMono zwo Z ∧ ∀ a b s c, StHasPair st a b →
      isOneMinusVar? a = some s → isSingleVar? b = some c → MapHas Z s c)
    (Q := Post1 st le zwo ch) ?_ ?_
  · have hall := forIn_array_all (fun Z => MapSetWF Z ∧ MapMono zwo Z)
      (fun x Z => ∀ s c, isOneMinusVar? st.affs[x.1]! = some s →
        isSingleVar? st.affs[x.2]! = some c → MapHas Z s c)
      st.prodPairs zwo (BIS.body3 st) ⟨h.zwoWF, MapMono.refl zwo⟩
      (fun x _ Z hZ => (body3_spec st x Z hZ.1).mono fun Z' h' => ⟨h'.1, hZ.2.trans h'.2.1⟩)
      (fun x _ y _ Z Z' hZ hy hrun => by
        obtain ⟨Z'', he, h''⟩ := body3_spec st x Z hZ.1
        rw [hrun] at he
        cases he
        exact fun s c h1 h2 => h''.2.1 _ _ (hy s c h1 h2))
      (fun x _ Z Z' hZ hrun => by
        obtain ⟨Z'', he, h''⟩ := body3_spec st x Z hZ.1
        rw [hrun] at he
        cases he
        exact h''.2.2)
    refine ⟨hall.1.1, hall.1.2, fun a b s c hab h1 h2 => ?_⟩
    obtain ⟨ai, bi, hai, hbi, hmem⟩ := hab
    have hx := hall.2 (ai, bi) hmem s c
    dsimp only at hx
    rw [(h.bs.intern_sound a ai hai).2, (h.bs.intern_sound b bi hbi).2] at hx
    exact hx h1 h2
  · intro Z hZ
    have hg : Good st le Z := ⟨h.bs, h.leWF, h.leBd, hZ.1⟩
    have hc := cont2_spec tz lz one le pbc st pzl ch Z hg
    have hsr : SR st le zwo ch st le Z ch :=
      ⟨hg, BSMono.refl st, MapMono.refl le, hZ.2.1, fun hc' => ⟨hc', NoFact.refl st⟩⟩
    exact ⟨SR.trans hsr hc.1, fun a b s c hab h1 h2 => hc.1.zwoM s c (hZ.2.2 a b s c hab h1 h2),
      fun s p c h1 h2 => hc.2.1 s p c (hZ.2.1 s p h1) (hZ.2.1 p c h2), hc.2.2.1, hc.2.2.2⟩

/-! ## Section 6: rule 0b, the top level, and the fixpoint -/

section Seg0b
variable {st0 : BuildState} {le zwo : LeMap} {ch0 : Bool}

theorem body71_spec (da : Affine) (s : BuildState × Bool) (h : LP2 st0 le zwo ch0 s) :
    LP2 st0 le zwo ch0 (BIS.body71 da s).run.value := by
  obtain ⟨st, ch⟩ := s
  unfold BIS.body71
  try zjp
  have hI := SR.trans h (SR.intern ch h.good da)
  split
  · exact SR.trans hI (SR.setBool ch hI.good _)
  · exact hI

theorem body73_spec (x : Affine × Affine) (s : BuildState × Bool) (h : LP2 st0 le zwo ch0 s) :
    LP2 st0 le zwo ch0 (BIS.body73 x s).run.value := by
  obtain ⟨a, b⟩ := x
  obtain ⟨st, ch⟩ := s
  unfold BIS.body73
  try zjp
  exact SR.trans h (SR.recordPair ch h.good a b)

theorem cont70_spec (j1 : Unit → BuildState → Nat → Bool → Id BStepOut)
    (hj1 : ∀ st' pzl' ch', Good st' le zwo → Post1 st' le zwo ch' (j1 () st' pzl' ch').run)
    (pzl : Nat) (s : BuildState × Bool) (h : LP2 st0 le zwo ch0 s) :
    Post1 st0 le zwo ch0 (BIS.cont70 j1 pzl s).run := by
  obtain ⟨st, ch⟩ := s
  unfold BIS.cont70
  try zjp
  exact Post1.pre h (hj1 _ _ _ h.good)

theorem cont72_spec (j67 : Unit → BuildState → Bool → Id BStepOut)
    (hj67 : ∀ st' ch', Good st' le zwo → Post1 st' le zwo ch' (j67 () st' ch').run)
    (s : BuildState × Bool) (h : LP2 st0 le zwo ch0 s) :
    Post1 st0 le zwo ch0 (BIS.cont72 j67 s).run := by
  obtain ⟨st, ch⟩ := s
  unfold BIS.cont72
  try zjp
  exact Post1.pre h (hj67 _ _ h.good)

end Seg0b

theorem cont68_spec {le zwo : LeMap} (j1 : Unit → BuildState → Nat → Bool → Id BStepOut)
    (hj1 : ∀ st' pzl' ch', Good st' le zwo → Post1 st' le zwo ch' (j1 () st' pzl' ch').run)
    (pzl : Nat) (st : BuildState) (ch : Bool) (db : Array Affine) (h : Good st le zwo) :
    Post1 st le zwo ch (BIS.cont68 j1 pzl st ch db).run := by
  unfold BIS.cont68
  try zjp
  refine id_run_bind_of (R := LP2 st le zwo ch) (Q := Post1 st le zwo ch) ?_ ?_
  · exact forIn_array_inv _ db (st, ch) BIS.body71 (SR.refl ch h) (fun x _ s hs => body71_spec x s hs)
  · intro s hs
    exact cont70_spec j1 hj1 pzl s hs

theorem jp67_spec {le zwo : LeMap} (bal : Nat) (j1 : Unit → BuildState → Nat → Bool → Id BStepOut)
    (hj1 : ∀ st' pzl' ch', Good st' le zwo → Post1 st' le zwo ch' (j1 () st' pzl' ch').run)
    (pzl : Nat) (st : BuildState) (ch : Bool) (h : Good st le zwo) :
    Post1 st le zwo ch (BIS.jp67 bal j1 pzl () st ch).run := by
  unfold BIS.jp67
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := Post1 st le zwo ch) trivial
    (fun db _ => cont68_spec j1 hj1 pzl st ch db h)

theorem cont65_spec {le zwo : LeMap} (bal : Nat) (st : BuildState) (ch : Bool)
    (j1 : Unit → BuildState → Nat → Bool → Id BStepOut)
    (hj1 : ∀ st' pzl' ch', Good st' le zwo → Post1 st' le zwo ch' (j1 () st' pzl' ch').run)
    (pzl : Nat) (dp : Array (Affine × Affine)) (h : Good st le zwo) :
    Post1 st le zwo ch (BIS.cont65 bal st ch j1 pzl dp).run := by
  unfold BIS.cont65
  try zjp
  extract_lets -underBinder +onlyGivenNames j67
  have hj67 : ∀ st' ch', Good st' le zwo → Post1 st' le zwo ch' (j67 () st' ch').run :=
    fun st' ch' hg => jp67_spec bal j1 hj1 pzl st' ch' hg
  clear_value j67
  split <;> try zjp
  · refine id_run_bind_of (R := LP2 st le zwo ch) (Q := Post1 st le zwo ch) ?_ ?_
    · exact forIn_array_inv _ dp (st, ch) BIS.body73 (SR.refl ch h)
        (fun x _ s hs => body73_spec x s hs)
    · intro s hs
      exact cont72_spec j67 hj67 s hs
  · exact hj67 st ch h

theorem jp0_spec (ao : Option Nat) (bpl bal : Nat) (tz : Array (Nat × Nat × Nat))
    (lz : Array Affine) (one : Affine) (le zwo : LeMap) (pzl : Nat) (st : BuildState) (pbc : Nat)
    (ch : Bool) (h : Good st le zwo) :
    Post1 st le zwo ch (BIS.jp0 ao bpl bal tz lz one le zwo pzl () st pbc ch).run := by
  unfold BIS.jp0
  try zjp
  extract_lets -underBinder +onlyGivenNames j1
  have hj1 : ∀ st' pzl' ch', Good st' le zwo → Post1 st' le zwo ch' (j1 () st' pzl' ch').run :=
    fun st' pzl' ch' hg => jp1_spec tz lz one le zwo pbc st' pzl' ch' hg
  clear_value j1
  split <;> try zjp
  · exact id_run_bind_of (R := fun _ => True) (Q := Post1 st le zwo ch) trivial
      (fun dp _ => cont65_spec bal st ch j1 hj1 _ dp h)
  · exact hj1 st pzl ch h

/-- **One `buildInnerStep`.** `SR` from the input to the output, plus every firing fact. -/
theorem buildInnerStep_post (ao : Option Nat) (bpl bal zf : Nat) (tz : Array (Nat × Nat × Nat))
    (lz : Array Affine) (isFirst : Bool) (pzl pbc : Nat) (st : BuildState) (le zwo : LeMap)
    (h : Good st le zwo) :
    Post1 st le zwo false (buildInnerStep ao bpl bal zf tz lz isFirst pzl pbc st le zwo) := by
  unfold buildInnerStep
  try zjp
  extract_lets -underBinder +onlyGivenNames j0
  have hj0 : ∀ st' pbc' ch', Good st' le zwo → Post1 st' le zwo ch' (j0 () st' pbc' ch').run :=
    fun st' pbc' ch' hg => jp0_spec ao bpl bal tz lz _ le zwo pzl st' pbc' ch' hg
  clear_value j0
  split <;> try zjp
  · have hd := SR.frame false h (discoverZeroVarsFixpoint_frame bpl lz zf st false)
    split
    · have hd' := SR.trans hd (SR.toTrue false hd.good)
      exact Post1.pre hd' (hj0 _ _ _ hd'.good)
    · exact Post1.pre hd (hj0 _ _ _ hd.good)
  · exact Post1.pre (SR.refl false h) (hj0 _ _ _ h)

/-- `buildInnerFixpoint` preserves `Good` and is monotone. -/
theorem buildInnerFixpoint_good (ao : Option Nat) (bpl bal zf : Nat)
    (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) :
    ∀ (fuel : Nat) (isFirst : Bool) (pzl pbc : Nat) (st : BuildState) (le zwo : LeMap),
      Good st le zwo →
      Good (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).1
          (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).2.1
          (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).2.2 ∧
        BSMono st (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).1 ∧
        MapMono le (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).2.1 ∧
        MapMono zwo (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).2.2
  | 0, _, _, _, st, le, zwo, h => ⟨h, BSMono.refl st, MapMono.refl le, MapMono.refl zwo⟩
  | fuel + 1, isFirst, pzl, pbc, st, le, zwo, h => by
    unfold buildInnerFixpoint
    have hs := (buildInnerStep_post ao bpl bal zf tz lz isFirst pzl pbc st le zwo h).1
    generalize buildInnerStep ao bpl bal zf tz lz isFirst pzl pbc st le zwo = o at hs ⊢
    obtain ⟨ch, pzl', pbc', st', le', zwo'⟩ := o
    dsimp only at hs ⊢
    split
    · have ih := buildInnerFixpoint_good ao bpl bal zf tz lz fuel false pzl' pbc' st' le' zwo' hs.good
      exact ⟨ih.1, hs.mono.trans ih.2.1, hs.leM.trans ih.2.2.1, hs.zwoM.trans ih.2.2.2⟩
    · exact ⟨hs.good, hs.mono, hs.leM, hs.zwoM⟩

/-- **`buildInnerFixpoint` reach**: well-formedness and monotonicity of the `BuildState`. -/
theorem buildInnerFixpoint_reach (ao : Option Nat) (bpl bal zf : Nat)
    (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (fuel : Nat) (isFirst : Bool)
    (pzl pbc : Nat) (st : BuildState) (le zwo : LeMap) (hi : BSInv st) (hle : MapSetWF le)
    (hbd : MapBd le st.affs.size) (hzwo : MapSetWF zwo) :
    BSInv (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).1 ∧
      BSMono st (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo).1 :=
  let h := buildInnerFixpoint_good ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo
    ⟨hi, hle, hbd, hzwo⟩
  ⟨h.1.bs, h.2.1⟩

/-- `buildInnerFixpoint` reach from empty `leEdges` / `zwoCols` (how `buildInner` calls it). -/
theorem buildInnerFixpoint_reach_empty (ao : Option Nat) (bpl bal zf : Nat)
    (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (fuel : Nat) (isFirst : Bool)
    (pzl pbc : Nat) (st : BuildState) (hi : BSInv st) :
    BSInv (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st rawMapEmpty rawMapEmpty).1 ∧
      BSMono st
        (buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st rawMapEmpty rawMapEmpty).1 :=
  buildInnerFixpoint_reach ao bpl bal zf tz lz fuel isFirst pzl pbc st rawMapEmpty rawMapEmpty hi
    mapSetWF_empty (mapBd_empty _) mapSetWF_empty

/-! ## Section 7: derivations through the fixpoint -/

/-- Facts derived by the fixpoint rules covered here. -/
inductive DFact where
  /-- `a` is interned with `isBool` set. -/
  | bool (a : Affine)
  /-- `(id a, id b) ∈ prodPairs`. -/
  | pair (a b : Affine)
  /-- `c ∈ zwoCols[s]` (`(1 - s) * c = 0`). -/
  | zwo (s c : Nat)
  /-- `id b ∈ leEdges[id a]` (`a ≤ b`). -/
  | le (a b : Affine)
  deriving DecidableEq, Repr

namespace DFact

def isPair : DFact → Bool
  | .pair _ _ => true
  | _ => false

/-- Meaning of a fact at a fixpoint state `(st, leEdges, zwoCols)`. -/
def Holds (st : BuildState) (le zwo : LeMap) : DFact → Prop
  | .bool a => StHasBool st a
  | .pair a b => StHasPair st a b
  | .zwo s c => MapHas zwo s c
  | .le a b => LeHas st le a b

theorem Holds.mono {st st' : BuildState} {le le' zwo zwo' : LeMap} {f : DFact}
    (h : f.Holds st le zwo) (hm : BSMono st st') (hl : MapMono le le') (hz : MapMono zwo zwo') :
    f.Holds st' le' zwo' := by
  cases f with
  | bool a => exact StHasBool.mono h hm
  | pair a b => exact StHasPair.mono h hm
  | zwo s c => exact hz s c h
  | le a b => exact LeHas.mono h hm hl

end DFact

/-- Decidable form of `R3Shape`. -/
def r3ShapeB (p q : Affine) : Bool :=
  p.c == 0 && q.c == 0 && !p.terms.isEmpty && !q.terms.isEmpty && !(p.add q).terms.isEmpty

theorem ne_empty_of_isEmpty {a : Array (Nat × Nat)} (h : (!a.isEmpty) = true) : a ≠ #[] := by
  intro he
  rw [he] at h
  cases h

theorem r3ShapeB_spec {p q : Affine} (h : r3ShapeB p q = true) : R3Shape p q := by
  simp only [r3ShapeB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, ne_empty_of_isEmpty h3, ne_empty_of_isEmpty h4, ne_empty_of_isEmpty h5⟩

/-- One derivation step against the known facts `K`:
* `bool (p + q)`, `le p (p + q)`, `le q (p + q)` by rule 3 from `pair p q`, `bool p`, `bool q`;
* `zwo s c` from `pair (1 - s) c` (direct) or from `zwo s p`, `zwo p c` (transitive). -/
def checkStep (K : List DFact) : DFact → Bool
  | .bool s => K.any fun f => match f with
      | .pair p q => s == p.add q && K.contains (.bool p) && K.contains (.bool q) && r3ShapeB p q
      | _ => false
  | .le a s => K.any fun f => match f with
      | .pair p q => s == p.add q && (a == p || a == q) && K.contains (.bool p) &&
          K.contains (.bool q) && r3ShapeB p q
      | _ => false
  | .zwo s c =>
      (K.any fun f => match f with
        | .pair a b => isOneMinusVar? a == some s && isSingleVar? b == some c
        | _ => false) ||
      (K.any fun f => match f with
        | .zwo s' p => s' == s && K.contains (.zwo p c)
        | _ => false)
  | .pair _ _ => false

/-- Check a derivation `fs` from the known facts `K` (each step may use all earlier facts). -/
def checkDerivGo : List DFact → List DFact → Bool
  | _, [] => true
  | K, f :: fs => checkStep K f && checkDerivGo (f :: K) fs

/-- Kernel-cheap derivation checker: base facts `B`, derived facts `ds` in order. -/
def checkDeriv (B ds : List DFact) : Bool := checkDerivGo B ds

theorem checkStep_not_pair {K : List DFact} {f : DFact} (h : checkStep K f = true) :
    f.isPair = false := by
  cases f with
  | pair a b => simp [checkStep] at h
  | _ => rfl

theorem checkStep_fire {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) {K : List DFact} (hK : ∀ g ∈ K, g.Holds st le zwo)
    {f : DFact} (hc : checkStep K f = true) : f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 := by
  cases f with
  | bool s =>
    simp only [checkStep, List.any_eq_true] at hc
    obtain ⟨g, hg, hgc⟩ := hc
    cases g with
    | pair p q =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hgc
      obtain ⟨⟨⟨hs, hbp⟩, hbq⟩, hsh⟩ := hgc
      subst hs
      exact (hpost.2.2.2.2 p q ⟨hK _ hg, hK _ hbp, hK _ hbq, r3ShapeB_spec hsh⟩).1
    | _ => simp at hgc
  | le a s =>
    simp only [checkStep, List.any_eq_true] at hc
    obtain ⟨g, hg, hgc⟩ := hc
    cases g with
    | pair p q =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hgc
      obtain ⟨⟨⟨⟨hs, ha⟩, hbp⟩, hbq⟩, hsh⟩ := hgc
      subst hs
      have hc := hpost.2.2.2.2 p q ⟨hK _ hg, hK _ hbp, hK _ hbq, r3ShapeB_spec hsh⟩
      rcases ha with rfl | rfl
      · exact hc.2.1
      · exact hc.2.2
    | _ => simp at hgc
  | zwo s c =>
    simp only [checkStep, Bool.or_eq_true, List.any_eq_true] at hc
    rcases hc with ⟨g, hg, hgc⟩ | ⟨g, hg, hgc⟩
    · cases g with
      | pair a b =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hgc
        exact hpost.2.1 a b s c (hK _ hg) hgc.1 hgc.2
      | _ => simp at hgc
    · cases g with
      | zwo s' p =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hgc
        obtain ⟨rfl, hpc⟩ := hgc
        exact hpost.2.2.1 s' p c (hK _ hg) (hK _ hpc)
      | _ => simp at hgc
  | pair a b => simp [checkStep] at hc

theorem checkStep_closed {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) (hch : o.1 = false) {K : List DFact}
    (hK : ∀ g ∈ K, g.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2)
    (hKp : ∀ g ∈ K, g.isPair = true → g.Holds st le zwo)
    {f : DFact} (hc : checkStep K f = true) : f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 := by
  have hnf := (hpost.1.nf hch).2
  have hb : ∀ a, DFact.bool a ∈ K → StHasBool st a := fun a ha => hnf.1 a (hK _ ha)
  cases f with
  | bool s =>
    simp only [checkStep, List.any_eq_true] at hc
    obtain ⟨g, hg, hgc⟩ := hc
    cases g with
    | pair p q =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hgc
      obtain ⟨⟨⟨hs, hbp⟩, hbq⟩, hsh⟩ := hgc
      subst hs
      exact (hpost.2.2.2.2 p q ⟨hKp _ hg rfl, hb p hbp, hb q hbq, r3ShapeB_spec hsh⟩).1
    | _ => simp at hgc
  | le a s =>
    simp only [checkStep, List.any_eq_true] at hc
    obtain ⟨g, hg, hgc⟩ := hc
    cases g with
    | pair p q =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hgc
      obtain ⟨⟨⟨⟨hs, ha⟩, hbp⟩, hbq⟩, hsh⟩ := hgc
      subst hs
      have hc := hpost.2.2.2.2 p q ⟨hKp _ hg rfl, hb p hbp, hb q hbq, r3ShapeB_spec hsh⟩
      rcases ha with rfl | rfl
      · exact hc.2.1
      · exact hc.2.2
    | _ => simp at hgc
  | zwo s c =>
    simp only [checkStep, Bool.or_eq_true, List.any_eq_true] at hc
    rcases hc with ⟨g, hg, hgc⟩ | ⟨g, hg, hgc⟩
    · cases g with
      | pair a b =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hgc
        exact hpost.2.1 a b s c (hKp _ hg rfl) hgc.1 hgc.2
      | _ => simp at hgc
    · cases g with
      | zwo s' p =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hgc
        obtain ⟨rfl, hpc⟩ := hgc
        exact hpost.2.2.2.1 hch s' p c (hK _ hg) (hK _ hpc)
      | _ => simp at hgc
  | pair a b => simp [checkStep] at hc

theorem closure_all {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) (hch : o.1 = false) :
    ∀ (K fs : List DFact), (∀ g ∈ K, g.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2) →
      (∀ g ∈ K, g.isPair = true → g.Holds st le zwo) → checkDerivGo K fs = true →
      ∀ g ∈ fs, g.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2
  | _, [], _, _, _ => by simp
  | K, f :: fs, hK, hKp, hc => by
    simp only [checkDerivGo, Bool.and_eq_true] at hc
    have hf := checkStep_closed hpost hch hK hKp hc.1
    have hnp := checkStep_not_pair hc.1
    have ih := closure_all hpost hch (f :: K) fs
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hf
        · exact hK g hg)
      (fun g hg hgp => by
        rcases List.mem_cons.mp hg with rfl | hg
        · rw [hnp] at hgp; cases hgp
        · exact hKp g hg hgp) hc.2
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact ih g hg

theorem fixpoint_derived (ao : Option Nat) (bpl bal zf : Nat) (tz : Array (Nat × Nat × Nat))
    (lz : Array Affine) (B : List DFact) :
    ∀ (fuel : Nat) (isFirst : Bool) (pzl pbc : Nat) (st : BuildState) (le zwo : LeMap)
      (K ds : List DFact), Good st le zwo → (∀ g ∈ B, g.Holds st le zwo) →
      (∀ g ∈ K, g.Holds st le zwo) → (∀ g ∈ K, g.isPair = true → g ∈ B) →
      checkDerivGo K ds = true → ds.length ≤ fuel →
      ∀ o, buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo = o →
      ∀ g ∈ K ++ ds, g.Holds o.1 o.2.1 o.2.2
  | 0, _, _, _, st, le, zwo, K, ds, _, _, hK, _, _, hlen, o, ho => by
    have hds : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hds
    rw [← ho]
    simpa [buildInnerFixpoint] using hK
  | fuel + 1, isFirst, pzl, pbc, st, le, zwo, K, ds, hg, hB, hK, hKp, hc, hlen, o, ho => by
    unfold buildInnerFixpoint at ho
    have hpost := buildInnerStep_post ao bpl bal zf tz lz isFirst pzl pbc st le zwo hg
    generalize buildInnerStep ao bpl bal zf tz lz isFirst pzl pbc st le zwo = o' at hpost ho
    obtain ⟨ch, pzl', pbc', st', le', zwo'⟩ := o'
    dsimp only at hpost ho
    have hsr := hpost.1
    have hB' : ∀ g ∈ B, g.Holds st' le' zwo' := fun g h' => (hB g h').mono hsr.mono hsr.leM hsr.zwoM
    have hK' : ∀ g ∈ K, g.Holds st' le' zwo' := fun g h' => (hK g h').mono hsr.mono hsr.leM hsr.zwoM
    cases ds with
    | nil =>
      split at ho
      · exact fixpoint_derived ao bpl bal zf tz lz B fuel false pzl' pbc' st' le' zwo' K []
          hsr.good hB' hK' hKp rfl (Nat.zero_le _) o ho
      · subst ho
        simpa using hK'
    | cons f fs =>
      simp only [checkDerivGo, Bool.and_eq_true] at hc
      have hf : f.Holds st' le' zwo' := checkStep_fire hpost hK hc.1
      have hnp := checkStep_not_pair hc.1
      have hK2 : ∀ g ∈ f :: K, g.Holds st' le' zwo' := fun g h' => by
        rcases List.mem_cons.mp h' with rfl | h'
        · exact hf
        · exact hK' g h'
      have hKp2 : ∀ g ∈ f :: K, g.isPair = true → g ∈ B := fun g h' hgp => by
        rcases List.mem_cons.mp h' with rfl | h'
        · rw [hnp] at hgp; cases hgp
        · exact hKp g h' hgp
      have hsub : ∀ g ∈ K ++ f :: fs, g ∈ (f :: K) ++ fs := fun g h' => by
        rcases List.mem_append.mp h' with h' | h'
        · exact List.mem_append_left _ (List.mem_cons_of_mem f h')
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact List.mem_append_left _ (List.mem_cons_self ..)
          · exact List.mem_append_right _ h'
      split at ho
      · have ih := fixpoint_derived ao bpl bal zf tz lz B fuel false pzl' pbc' st' le' zwo' (f :: K) fs
          hsr.good hB' hK2 hKp2 hc.2 (by simp at hlen; omega) o ho
        exact fun g h' => ih g (hsub g h')
      · rename_i hch
        subst ho
        have hch' : ch = false := by simpa using hch
        have hall := closure_all hpost hch' (f :: K) fs hK2
          (fun g h' hgp => hB g (hKp2 g h' hgp)) hc.2
        intro g h'
        rcases List.mem_append.mp (hsub g h') with h' | h'
        · exact hK2 g h'
        · exact hall g h'

/-- **Derived facts at the fixpoint output.** If the base facts `B` hold at the fixpoint input
`st` (with empty `leEdges` / `zwoCols`, as in `buildInner`) and `checkDeriv B ds` accepts a
derivation of length `≤ 128`, then every fact of `B ++ ds` holds at the output. -/
theorem buildInnerFixpoint_derived (ao : Option Nat) (bpl bal zf : Nat)
    (tz : Array (Nat × Nat × Nat)) (lz : Array Affine) (st : BuildState) (hi : BSInv st)
    (B ds : List DFact) (hB : ∀ g ∈ B, g.Holds st rawMapEmpty rawMapEmpty)
    (hc : checkDeriv B ds = true) (hlen : ds.length ≤ 128) :
    ∀ g ∈ B ++ ds, g.Holds
      (buildInnerFixpoint ao bpl bal zf tz lz 128 true 0 0 st rawMapEmpty rawMapEmpty).1
      (buildInnerFixpoint ao bpl bal zf tz lz 128 true 0 0 st rawMapEmpty rawMapEmpty).2.1
      (buildInnerFixpoint ao bpl bal zf tz lz 128 true 0 0 st rawMapEmpty rawMapEmpty).2.2 :=
  fixpoint_derived ao bpl bal zf tz lz B 128 true 0 0 st rawMapEmpty rawMapEmpty B ds
    ⟨hi, mapSetWF_empty, mapBd_empty _, mapSetWF_empty⟩ hB hB (fun _ hg _ => hg) hc hlen _ rfl

/-! ## Section 8: `buildInner` after the fixpoint -/

theorem forIn_hashMap_all {β σ : Type} (P : σ → Prop) (Q : Nat × β → σ → Prop)
    (m : Std.HashMap.Raw Nat β) (hm : m.WF) (init : σ) (f : Nat × β → σ → Id (ForInStep σ))
    (hinit : P init) (hpres : ∀ x ∈ m.toList, ∀ s, P s → YP P (f x s).run)
    (hq : ∀ x ∈ m.toList, ∀ y ∈ m.toList, ∀ s s', P s → Q y s → (f x s).run = .yield s' → Q y s')
    (hfire : ∀ x ∈ m.toList, ∀ s s', P s → (f x s).run = .yield s' → Q x s') :
    P (forIn (m := Id) m init f).run ∧ ∀ x ∈ m.toList, Q x (forIn (m := Id) m init f).run := by
  rw [Std.HashMap.Raw.forIn_eq_forIn_toList hm]
  exact forIn_list_all P Q _ init f hinit hpres hq hfire

theorem forIn_range_all {σ : Type} (P : σ → Prop) (Q : Nat → σ → Prop) (n : Nat) (init : σ)
    (f : Nat → σ → Id (ForInStep σ)) (hinit : P init)
    (hpres : ∀ i, i < n → ∀ s, P s → YP P (f i s).run)
    (hq : ∀ i, i < n → ∀ j, j < n → ∀ s s', P s → Q j s → (f i s).run = .yield s' → Q j s')
    (hfire : ∀ i, i < n → ∀ s s', P s → (f i s).run = .yield s' → Q i s') :
    P (forIn (m := Id) [:n] init f).run ∧ ∀ i, i < n → Q i (forIn (m := Id) [:n] init f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hmem : ∀ i, i ∈ List.range' [:n].start [:n].size [:n].step → i < n := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
    simp [Std.Legacy.Range.size] at hk ⊢
    omega
  have hmem' : ∀ i, i < n → i ∈ List.range' [:n].start [:n].size [:n].step := fun i hi =>
    List.mem_range'.mpr ⟨i, by simp [Std.Legacy.Range.size]; omega, by simp⟩
  have h := forIn_list_all P Q _ init f hinit (fun x hx s hs => hpres x (hmem x hx) s hs)
    (fun x hx y hy s s' hs hQ hrun => hq x (hmem x hx) y (hmem y hy) s s' hs hQ hrun)
    (fun x hx s s' hs hrun => hfire x (hmem x hx) s s' hs hrun)
  exact ⟨h.1, fun i hi => h.2 i (hmem' i hi)⟩

/-- Facts about the post-fixpoint `leEdgesVec` (= `ba.leEdges`). -/
structure LeVecOK (st : BuildState) (le zwo : LeMap) (lv : Std.HashMap.Raw Nat (Array Nat)) :
    Prop where
  edge : ∀ u v, MapHas le u v → ∃ arr : Array Nat, lv[u]? = some arr ∧ v ∈ arr.toList
  zedge : ∀ s c sid cid, MapHas zwo s c → c ≠ s → st.internMap[Affine.mainCur s]? = some sid →
    st.isBool[sid]! = true → st.internMap[Affine.mainCur c]? = some cid → st.isBool[cid]! = true →
    ∃ arr : Array Nat, lv[cid]? = some arr ∧ sid ∈ arr.toList
  bd : ∀ (u : Nat) (arr : Array Nat), lv[u]? = some arr → ∀ v ∈ arr.toList, v < st.affs.size

/-- Facts about `ba := buildInner …` in terms of the fixpoint output `(st, le, zwo)`. -/
structure FinalP (st : BuildState) (le zwo : LeMap) (ba : BoolAnalysis) : Prop where
  internMap : ba.internMap = st.internMap
  affs : ba.affs = st.affs
  isBool : ba.isBool = st.isBool
  zwoCols : ba.zwoCols = zwo
  varBool : ∀ c, StHasBool st (Affine.mainCur c) → ba.varBool.contains c = true
  varLeWF : MapSetWF ba.varLe
  varLeZwo : ∀ s c, MapHas zwo s c → StHasBool st (Affine.mainCur s) →
    StHasBool st (Affine.mainCur c) → MapHas ba.varLe c s
  leVec : LeVecOK st le zwo ba.leEdges
  varAnc : ∀ v vid, StHasBool st (Affine.mainCur v) → st.internMap[Affine.mainCur v]? = some vid →
    ba.varAnc[v]? = some (bfsAncestors ba.leEdges (st.affs.size + 1) vid)
  varLeAnc : ∀ v vid aid col, StHasBool st (Affine.mainCur v) →
    st.internMap[Affine.mainCur v]? = some vid →
    aid ∈ (bfsAncestors ba.leEdges (st.affs.size + 1) vid).toList →
    st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas ba.varLe v col
  varPosSums : ∀ id, st.isBool[id]! = true → (st.affs[id]!).c = 0 →
    2 ≤ (st.affs[id]!).terms.size →
    (∀ x ∈ (st.affs[id]!).terms.toList, x.1 % 2 = 0 ∧ x.2 = 1 ∧
      StHasBool st (Affine.mainCur (x.1 / 2))) →
    ∀ x ∈ (st.affs[id]!).terms.toList, ∃ arr : Array Nat, ba.varPosSums[x.1 / 2]? = some arr ∧
      arr.toList.Pairwise (· < ·) ∧ id ∈ arr.toList

/-- `varPosSums` facts (before sorting). -/
def VPHas (vp : Std.HashMap.Raw Nat (Array Nat)) (col i : Nat) : Prop :=
  ∃ ids : Array Nat, vp[col]? = some ids ∧ i ∈ ids.toList

/-- The `varPosSums` premise for id `id`. -/
def VPPrem (st : BuildState) (id : Nat) : Prop :=
  st.isBool[id]! = true ∧ (st.affs[id]!).c = 0 ∧ 2 ≤ (st.affs[id]!).terms.size ∧
    (∀ x ∈ (st.affs[id]!).terms.toList, x.1 % 2 = 0 ∧ x.2 = 1 ∧
      StHasBool st (Affine.mainCur (x.1 / 2)))

section Post
variable {st : BuildState} {le zwo : LeMap}

theorem bin_cont45_spec (zwo' : LeMap) (disjAdj : Array (Array Nat)) (varBool : Std.HashSet.Raw Nat)
    (mbi gateVars : Array Nat) (lv : Std.HashMap.Raw Nat (Array Nat)) (varLe : LeMap)
    (varAnc vpss : Std.HashMap.Raw Nat (Array Nat)) (hz : zwo' = zwo)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true)
    (hvlw : MapSetWF varLe)
    (hvlz : ∀ s c, MapHas zwo s c → StHasBool st (Affine.mainCur s) →
      StHasBool st (Affine.mainCur c) → MapHas varLe c s)
    (hlv : LeVecOK st le zwo lv)
    (hva : ∀ v vid, StHasBool st (Affine.mainCur v) → st.internMap[Affine.mainCur v]? = some vid →
      varAnc[v]? = some (bfsAncestors lv (st.affs.size + 1) vid))
    (hvla : ∀ v vid aid col, StHasBool st (Affine.mainCur v) →
      st.internMap[Affine.mainCur v]? = some vid →
      aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList →
      st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas varLe v col)
    (hvp : ∀ id, VPPrem st id → ∀ x ∈ (st.affs[id]!).terms.toList, ∃ arr,
      vpss[x.1 / 2]? = some arr ∧ arr.toList.Pairwise (· < ·) ∧ id ∈ arr.toList) :
    FinalP st le zwo
      (BIN.cont45 st zwo' disjAdj varBool mbi gateVars lv varLe varAnc vpss).run := by
  subst hz
  unfold BIN.cont45
  exact ⟨rfl, rfl, rfl, rfl, hvb, hvlw, hvlz, hlv, hva, hvla,
    fun id h1 h2 h3 h4 => hvp id ⟨h1, h2, h3, h4⟩⟩

theorem bin_body46_spec (x : Nat × Array Nat) (vs : Std.HashMap.Raw Nat (Array Nat)) (hvs : vs.WF) :
    YP (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧ r[x.1]? = some (sortedDedup x.2) ∧
      ∀ k, k ≠ x.1 → r[k]? = vs[k]?) (BIN.body46 x vs).run := by
  obtain ⟨col, ids⟩ := x
  unfold BIN.body46
  try zjp
  refine YP.yield ⟨hvs.insert, ?_, fun k hk => ?_⟩
  · simp [Std.HashMap.Raw.getElem?_insert hvs]
  · rw [Std.HashMap.Raw.getElem?_insert hvs]
    simp [Ne.symm hk]

theorem bin_cont41_spec (zwo' : LeMap) (disjAdj : Array (Array Nat)) (varBool : Std.HashSet.Raw Nat)
    (mbi gateVars : Array Nat) (lv : Std.HashMap.Raw Nat (Array Nat)) (varLe : LeMap)
    (varAnc vp : Std.HashMap.Raw Nat (Array Nat)) (hz : zwo' = zwo) (hvpw : vp.WF)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true)
    (hvlw : MapSetWF varLe)
    (hvlz : ∀ s c, MapHas zwo s c → StHasBool st (Affine.mainCur s) →
      StHasBool st (Affine.mainCur c) → MapHas varLe c s)
    (hlv : LeVecOK st le zwo lv)
    (hva : ∀ v vid, StHasBool st (Affine.mainCur v) → st.internMap[Affine.mainCur v]? = some vid →
      varAnc[v]? = some (bfsAncestors lv (st.affs.size + 1) vid))
    (hvla : ∀ v vid aid col, StHasBool st (Affine.mainCur v) →
      st.internMap[Affine.mainCur v]? = some vid →
      aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList →
      st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas varLe v col)
    (hvp : ∀ id, VPPrem st id → ∀ x ∈ (st.affs[id]!).terms.toList, VPHas vp (x.1 / 2) id) :
    FinalP st le zwo (BIN.cont41 st zwo' disjAdj varBool mbi gateVars lv varLe varAnc vp).run := by
  unfold BIN.cont41
  try zjp
  refine id_run_bind_of
    (R := fun r : Std.HashMap.Raw Nat (Array Nat) => ∀ (col : Nat) (ids : Array Nat), vp[col]? = some ids →
      r[col]? = some (sortedDedup ids))
    (Q := FinalP st le zwo) ?_ ?_
  · have hall := forIn_hashMap_all (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF)
      (fun x r => r[x.1]? = some (sortedDedup x.2)) vp hvpw rawMapEmpty BIN.body46 rawMapEmpty_wf
      (fun x _ s hs => (bin_body46_spec x s hs).mono fun r h => h.1)
      (fun x hx y hy s s' hs hQ hrun => by
        obtain ⟨r, he, h⟩ := bin_body46_spec x s hs
        rw [hrun] at he
        cases he
        by_cases hxy : y.1 = x.1
        · have hx' := (Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hvpw).mp hx
          have hy' := (Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hvpw).mp hy
          rw [hxy, hx'] at hy'
          have hyx : x.2 = y.2 := Option.some.inj hy'
          rw [hxy, ← hyx]
          exact h.2.1
        · rw [h.2.2 y.1 hxy]
          exact hQ)
      (fun x _ s s' hs hrun => by
        obtain ⟨r, he, h⟩ := bin_body46_spec x s hs
        rw [hrun] at he
        cases he
        exact h.2.1)
    intro col ids hci
    exact hall.2 (col, ids) ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hvpw).mpr hci)
  · intro r hr
    refine bin_cont45_spec zwo' disjAdj varBool mbi gateVars lv varLe varAnc r hz hvb hvlw hvlz hlv hva
      hvla (fun id hid x hx => ?_)
    obtain ⟨ids, hids, hmem⟩ := hvp id hid x hx
    exact ⟨_, hr _ _ hids, (sortedDedup_spec ids).1, ((sortedDedup_spec ids).2 id).mpr hmem⟩

end Post

section Post2
variable {st : BuildState} {le zwo : LeMap}

def VPMono (vp vp' : Std.HashMap.Raw Nat (Array Nat)) : Prop :=
  ∀ col i, VPHas vp col i → VPHas vp' col i

theorem VPMono.refl (vp : Std.HashMap.Raw Nat (Array Nat)) : VPMono vp vp := fun _ _ h => h

theorem VPMono.trans {a b c : Std.HashMap.Raw Nat (Array Nat)} (h1 : VPMono a b) (h2 : VPMono b c) :
    VPMono a c := fun col i h => h2 col i (h1 col i h)

theorem bin_body44_spec (id : Nat) (x : Nat × Nat) (vp : Std.HashMap.Raw Nat (Array Nat))
    (hvp : vp.WF) :
    YP (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧ VPMono vp r ∧ VPHas r (x.1 / 2) id)
      (BIN.body44 id x vp).run := by
  obtain ⟨k, v⟩ := x
  unfold BIN.body44
  try zjp
  refine YP.yield ⟨hvp.insert, fun col i ⟨ids, hids, hi⟩ => ?_, ?_⟩
  · by_cases hc : k / 2 = col
    · subst hc
      refine ⟨(vp.getD (k / 2) #[]).push id, by simp [Std.HashMap.Raw.getElem?_insert hvp], ?_⟩
      rw [Std.HashMap.Raw.getD_eq_getD_getElem? hvp, hids]
      simp [hi]
    · refine ⟨ids, ?_, hi⟩
      rw [Std.HashMap.Raw.getElem?_insert hvp]
      simp [hc, hids]
  · exact ⟨(vp.getD (k / 2) #[]).push id, by simp [Std.HashMap.Raw.getElem?_insert hvp], by simp⟩

theorem isBool_lt {st : BuildState} (hi : BSInv st) {id : Nat} (h : st.isBool[id]! = true) :
    id < st.affs.size := by
  rw [← hi.boolSz]
  rcases Nat.lt_or_ge id st.isBool.size with hlt | hge
  · exact hlt
  · simp [getElem!_def, Array.getElem?_eq_none hge] at h

theorem bin_body42_spec (varBool : Std.HashSet.Raw Nat)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true) (id : Nat)
    (vp : Std.HashMap.Raw Nat (Array Nat)) (hvp : vp.WF) :
    YP (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧ VPMono vp r ∧
      (VPPrem st id → ∀ x ∈ (st.affs[id]!).terms.toList, VPHas r (x.1 / 2) id))
      (BIN.body42 st varBool id vp).run := by
  unfold BIN.body42
  try zjp
  split
  · rename_i hc
    refine YP.yield ⟨hvp, VPMono.refl vp, fun hP => ?_⟩
    rw [hP.1] at hc
    cases hc
  · split
    · rename_i hc
      refine YP.yield ⟨hvp, VPMono.refl vp, fun hP => ?_⟩
      exfalso
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      rcases hc with hc | hc
      · exact hc hP.2.1
      · have := hP.2.2.1
        omega
    · split
      · refine id_run_bind_of
          (R := fun r : Std.HashMap.Raw Nat (Array Nat) => (r.WF ∧ VPMono vp r) ∧
            ∀ x ∈ (st.affs[id]!).terms.toList, VPHas r (x.1 / 2) id)
          (Q := YP (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧ VPMono vp r ∧
            (VPPrem st id → ∀ x ∈ (st.affs[id]!).terms.toList, VPHas r (x.1 / 2) id))) ?_ ?_
        · exact forIn_array_all (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧ VPMono vp r)
            (fun x r => VPHas r (x.1 / 2) id) _ vp (BIN.body44 id) ⟨hvp, VPMono.refl vp⟩
            (fun x _ s hs => (bin_body44_spec id x s hs.1).mono fun r h => ⟨h.1, hs.2.trans h.2.1⟩)
            (fun x _ y _ s s' hs hy hrun => by
              obtain ⟨r, he, h⟩ := bin_body44_spec id x s hs.1
              rw [hrun] at he
              cases he
              exact h.2.1 _ _ hy)
            (fun x _ s s' hs hrun => by
              obtain ⟨r, he, h⟩ := bin_body44_spec id x s hs.1
              rw [hrun] at he
              cases he
              exact h.2.2)
        · intro r hr
          exact YP.yield ⟨hr.1.1, hr.1.2, fun _ => hr.2⟩
      · rename_i hc
        refine YP.yield ⟨hvp, VPMono.refl vp, fun hP => ?_⟩
        exfalso
        apply hc
        rw [Array.all_eq_true_iff_forall_mem]
        intro x hx
        obtain ⟨h1, h2, h3⟩ := hP.2.2.2 x (Array.mem_toList_iff.mpr hx)
        obtain ⟨k, v⟩ := x
        dsimp only at h1 h2 h3 ⊢
        simp [h1, h2, hvb _ h3]

end Post2
section Post3
variable {st : BuildState} {le zwo : LeMap}

theorem mainCur_terms0 (col : Nat) : (Affine.mainCur col).terms[0]! = (2 * col, 1) := rfl

theorem bin_body40_spec (v aid : Nat) (varLe : LeMap) (hw : MapSetWF varLe) :
    YP (fun r : LeMap => MapSetWF r ∧ MapMono varLe r ∧
      ∀ col, st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas r v col)
      (BIN.body40 st v aid varLe).run := by
  unfold BIN.body40
  try zjp
  split
  · split
    · split
      · rename_i h1 h2 h3
        refine YP.yield ⟨addEdge_wf hw v _, addEdge_mono hw v _, fun col ha hcv => ?_⟩
        rw [ha, mainCur_terms0] at h3 ⊢
        have : 2 * col / 2 = col := by omega
        simp only [this]
        exact addEdge_self hw v col
      · rename_i h1 h2 h3
        refine YP.yield ⟨hw, MapMono.refl varLe, fun col ha hcv => ?_⟩
        rw [ha, mainCur_terms0] at h3
        have : 2 * col / 2 = col := by omega
        simp [this] at h3
        exact absurd h3 hcv
    · rename_i h1 h2
      refine YP.yield ⟨hw, MapMono.refl varLe, fun col ha _ => ?_⟩
      rw [ha, mainCur_terms0] at h2
      simp at h2
  · rename_i h1
    refine YP.yield ⟨hw, MapMono.refl varLe, fun col ha _ => ?_⟩
    rw [ha] at h1
    simp [Affine.mainCur] at h1

theorem bin_body38_spec (lv : Std.HashMap.Raw Nat (Array Nat)) (v : Nat)
    (s : LeMap × Std.HashMap.Raw Nat (Array Nat)) (hw : MapSetWF s.1) (hva : s.2.WF) :
    YP (fun r : LeMap × Std.HashMap.Raw Nat (Array Nat) => MapSetWF r.1 ∧ MapMono s.1 r.1 ∧
      r.2.WF ∧ (∀ u, u ≠ v → r.2[u]? = s.2[u]?) ∧
      ∀ vid, st.internMap[Affine.mainCur v]? = some vid →
        r.2[v]? = some (bfsAncestors lv (st.affs.size + 1) vid) ∧
        ∀ aid col, aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList →
          st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas r.1 v col)
      (BIN.body38 st lv v s).run := by
  obtain ⟨varLe, varAnc⟩ := s
  unfold BIN.body38
  try zjp
  split
  · rename_i vid hvid
    refine id_run_bind_of
      (R := fun r : LeMap => (MapSetWF r ∧ MapMono varLe r) ∧
        ∀ aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList,
          ∀ col, st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas r v col)
      (Q := YP (fun r : LeMap × Std.HashMap.Raw Nat (Array Nat) => MapSetWF r.1 ∧
        MapMono varLe r.1 ∧ r.2.WF ∧ (∀ u, u ≠ v → r.2[u]? = varAnc[u]?) ∧
        ∀ vid, st.internMap[Affine.mainCur v]? = some vid →
          r.2[v]? = some (bfsAncestors lv (st.affs.size + 1) vid) ∧
          ∀ aid col, aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList →
            st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas r.1 v col)) ?_ ?_
    · exact forIn_array_all (fun r : LeMap => MapSetWF r ∧ MapMono varLe r)
        (fun aid r => ∀ col, st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas r v col)
        _ varLe (BIN.body40 st v) ⟨hw, MapMono.refl varLe⟩
        (fun x _ s hs => (bin_body40_spec v x s hs.1).mono fun r h => ⟨h.1, hs.2.trans h.2.1⟩)
        (fun x _ y _ s s' hs hy hrun => by
          obtain ⟨r, he, h⟩ := bin_body40_spec (st := st) v x s hs.1
          rw [hrun] at he
          cases he
          exact fun col ha hcv => h.2.1 _ _ (hy col ha hcv))
        (fun x _ s s' hs hrun => by
          obtain ⟨r, he, h⟩ := bin_body40_spec (st := st) v x s hs.1
          rw [hrun] at he
          cases he
          exact h.2.2)
    · intro r hr
      refine YP.yield ⟨hr.1.1, hr.1.2, hva.insert, fun u hu => ?_, fun vid' hvid' => ?_⟩
      · rw [Std.HashMap.Raw.getElem?_insert hva]
        simp [Ne.symm hu]
      · rw [hvid] at hvid'
        cases hvid'
        exact ⟨by simp [Std.HashMap.Raw.getElem?_insert hva], fun aid col haid ha hcv =>
          hr.2 aid haid col ha hcv⟩
  · rename_i hn
    exact YP.yield ⟨hw, MapMono.refl varLe, hva, fun _ _ => rfl,
      fun vid hvid => absurd hvid (hn vid)⟩

end Post3
section Post4
variable {st : BuildState} {le zwo : LeMap}

theorem bin_cont37_spec (hi : BSInv st) (zwo' : LeMap) (disjAdj : Array (Array Nat))
    (varBool : Std.HashSet.Raw Nat) (mbi gateVars : Array Nat) (lv : Std.HashMap.Raw Nat (Array Nat))
    (s : LeMap × Std.HashMap.Raw Nat (Array Nat)) (hz : zwo' = zwo)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true)
    (hvlw : MapSetWF s.1)
    (hvlz : ∀ s' c, MapHas zwo s' c → StHasBool st (Affine.mainCur s') →
      StHasBool st (Affine.mainCur c) → MapHas s.1 c s')
    (hlv : LeVecOK st le zwo lv)
    (hva : ∀ v vid, StHasBool st (Affine.mainCur v) → st.internMap[Affine.mainCur v]? = some vid →
      s.2[v]? = some (bfsAncestors lv (st.affs.size + 1) vid))
    (hvla : ∀ v vid aid col, StHasBool st (Affine.mainCur v) →
      st.internMap[Affine.mainCur v]? = some vid →
      aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList →
      st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas s.1 v col) :
    FinalP st le zwo (BIN.cont37 st zwo' disjAdj varBool mbi gateVars lv s).run := by
  obtain ⟨varLe, varAnc⟩ := s
  unfold BIN.cont37
  try zjp
  refine id_run_bind_of
    (R := fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧ ∀ id, VPPrem st id →
      ∀ x ∈ (st.affs[id]!).terms.toList, VPHas r (x.1 / 2) id)
    (Q := FinalP st le zwo) ?_ ?_
  · have hall := forIn_range_all (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF)
      (fun id r => VPPrem st id → ∀ x ∈ (st.affs[id]!).terms.toList, VPHas r (x.1 / 2) id)
      st.affs.size rawMapEmpty (BIN.body42 st varBool) rawMapEmpty_wf
      (fun i _ s hs => (bin_body42_spec varBool hvb i s hs).mono fun r h => h.1)
      (fun i _ j _ s s' hs hQ hrun => by
        obtain ⟨r, he, h⟩ := bin_body42_spec varBool hvb i s hs
        rw [hrun] at he
        cases he
        exact fun hP x hx => h.2.1 _ _ (hQ hP x hx))
      (fun i _ s s' hs hrun => by
        obtain ⟨r, he, h⟩ := bin_body42_spec varBool hvb i s hs
        rw [hrun] at he
        cases he
        exact h.2.2)
    exact ⟨hall.1, fun id hP => hall.2 id (isBool_lt hi hP.1) hP⟩
  · intro r hr
    exact bin_cont41_spec zwo' disjAdj varBool mbi gateVars lv varLe varAnc r hz hr.1 hvb hvlw
      hvlz hlv hva hvla hr.2

theorem bin_cont35_spec (hi : BSInv st) (zwo' : LeMap) (disjAdj : Array (Array Nat))
    (varBool : Std.HashSet.Raw Nat) (mbi gateVars : Array Nat) (varLe : LeMap)
    (lv : Std.HashMap.Raw Nat (Array Nat)) (hz : zwo' = zwo) (hvbw : varBool.WF)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true)
    (hvlw : MapSetWF varLe)
    (hvlz : ∀ s' c, MapHas zwo s' c → StHasBool st (Affine.mainCur s') →
      StHasBool st (Affine.mainCur c) → MapHas varLe c s')
    (hlv : LeVecOK st le zwo lv) :
    FinalP st le zwo (BIN.cont35 st zwo' disjAdj varBool mbi gateVars varLe lv).run := by
  unfold BIN.cont35
  try zjp
  refine id_run_bind_of
    (R := fun r : LeMap × Std.HashMap.Raw Nat (Array Nat) =>
      (MapSetWF r.1 ∧ MapMono varLe r.1 ∧ r.2.WF) ∧ ∀ v, varBool.contains v = true →
        ∀ vid, st.internMap[Affine.mainCur v]? = some vid →
          r.2[v]? = some (bfsAncestors lv (st.affs.size + 1) vid) ∧
          ∀ aid col, aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList →
            st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas r.1 v col)
    (Q := FinalP st le zwo) ?_ ?_
  · exact forIn_hashSet_all
      (fun r : LeMap × Std.HashMap.Raw Nat (Array Nat) => MapSetWF r.1 ∧ MapMono varLe r.1 ∧ r.2.WF)
      (fun v r => ∀ vid, st.internMap[Affine.mainCur v]? = some vid →
          r.2[v]? = some (bfsAncestors lv (st.affs.size + 1) vid) ∧
          ∀ aid col, aid ∈ (bfsAncestors lv (st.affs.size + 1) vid).toList →
            st.affs[aid]! = Affine.mainCur col → col ≠ v → MapHas r.1 v col)
      varBool hvbw (varLe, rawMapEmpty) (BIN.body38 st lv)
      ⟨hvlw, MapMono.refl _, rawMapEmpty_wf⟩
      (fun x s hs => (bin_body38_spec lv x s hs.1 hs.2.2).mono fun r h =>
        ⟨h.1, hs.2.1.trans h.2.1, h.2.2.1⟩)
      (fun x y s s' hs hQ hrun => by
        obtain ⟨r, he, h⟩ := bin_body38_spec (st := st) lv x s hs.1 hs.2.2
        rw [hrun] at he
        cases he
        intro vid hvid
        by_cases hxy : y = x
        · subst hxy
          exact h.2.2.2.2 vid hvid
        · obtain ⟨h1, h2⟩ := hQ vid hvid
          exact ⟨by rw [h.2.2.2.1 y hxy]; exact h1,
            fun aid col ha hb hc => h.2.1 _ _ (h2 aid col ha hb hc)⟩)
      (fun x s s' hs hrun => by
        obtain ⟨r, he, h⟩ := bin_body38_spec (st := st) lv x s hs.1 hs.2.2
        rw [hrun] at he
        cases he
        exact h.2.2.2.2)
  · intro r hr
    obtain ⟨varLe', varAnc'⟩ := r
    exact bin_cont37_spec hi zwo' disjAdj varBool mbi gateVars lv (varLe', varAnc') hz hvb hr.1.1
      (fun s c h1 h2 h3 => hr.1.2.1 _ _ (hvlz s c h1 h2 h3)) hlv
      (fun v vid hv hvid => (hr.2 v (hvb v hv) vid hvid).1)
      (fun v vid aid col hv hvid ha hb hc => (hr.2 v (hvb v hv) vid hvid).2 aid col ha hb hc)

theorem bin_body36_spec (x : Nat × Std.HashSet.Raw Nat) (lv : Std.HashMap.Raw Nat (Array Nat))
    (hlv : lv.WF) :
    YP (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧
      r[x.1]? = some (sortedDedup x.2.toArray) ∧ ∀ k, k ≠ x.1 → r[k]? = lv[k]?)
      (BIN.body36 x lv).run := by
  obtain ⟨k, vs⟩ := x
  unfold BIN.body36
  try zjp
  refine YP.yield ⟨hlv.insert, ?_, fun k' hk => ?_⟩
  · simp [Std.HashMap.Raw.getElem?_insert hlv]
  · rw [Std.HashMap.Raw.getElem?_insert hlv]
    simp [Ne.symm hk]

theorem mem_sortedDedup_toArray {vs : Std.HashSet.Raw Nat} (hw : vs.WF) (v : Nat) :
    v ∈ (sortedDedup vs.toArray).toList ↔ vs.contains v = true := by
  rw [(sortedDedup_spec _).2 v, Array.mem_toList_iff, Std.HashSet.Raw.mem_toArray hw]
  exact Std.HashSet.Raw.contains_iff_mem.symm

theorem bin_cont31_spec (hi : BSInv st) (zwo' : LeMap) (disjAdj : Array (Array Nat))
    (varBool : Std.HashSet.Raw Nat) (mbi gateVars : Array Nat) (varLe leExt : LeMap)
    (hz : zwo' = zwo) (hvbw : varBool.WF)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true)
    (hvlw : MapSetWF varLe)
    (hvlz : ∀ s' c, MapHas zwo s' c → StHasBool st (Affine.mainCur s') →
      StHasBool st (Affine.mainCur c) → MapHas varLe c s')
    (hlew : MapSetWF leExt) (hleb : MapBd leExt st.affs.size) (hle : MapMono le leExt)
    (hlz : ∀ s c sid cid, MapHas zwo s c → c ≠ s → st.internMap[Affine.mainCur s]? = some sid →
      st.isBool[sid]! = true → st.internMap[Affine.mainCur c]? = some cid →
      st.isBool[cid]! = true → MapHas leExt cid sid) :
    FinalP st le zwo (BIN.cont31 st zwo' disjAdj varBool mbi gateVars varLe leExt).run := by
  unfold BIN.cont31
  try zjp
  refine id_run_bind_of
    (R := fun r : Std.HashMap.Raw Nat (Array Nat) =>
      (r.WF ∧ ∀ (u : Nat) (arr : Array Nat), r[u]? = some arr →
        ∃ vs, leExt[u]? = some vs ∧ arr = sortedDedup vs.toArray) ∧
      ∀ x ∈ leExt.toList, r[x.1]? = some (sortedDedup x.2.toArray))
    (Q := FinalP st le zwo) ?_ ?_
  · exact forIn_hashMap_all
      (fun r : Std.HashMap.Raw Nat (Array Nat) => r.WF ∧ ∀ (u : Nat) (arr : Array Nat),
        r[u]? = some arr → ∃ vs, leExt[u]? = some vs ∧ arr = sortedDedup vs.toArray)
      (fun x r => r[x.1]? = some (sortedDedup x.2.toArray)) leExt hlew.1 rawMapEmpty BIN.body36
      ⟨rawMapEmpty_wf, fun u arr h => by rw [rawMapEmpty_getElem?] at h; cases h⟩
      (fun x hx s hs => (bin_body36_spec x s hs.1).mono fun r h => ⟨h.1, fun u arr hu => by
        by_cases hux : u = x.1
        · subst hux
          rw [h.2.1] at hu
          cases hu
          exact ⟨x.2, (Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hlew.1).mp hx, rfl⟩
        · rw [h.2.2 u hux] at hu
          exact hs.2 u arr hu⟩)
      (fun x hx y hy s s' hs hQ hrun => by
        obtain ⟨r, he, h⟩ := bin_body36_spec x s hs.1
        rw [hrun] at he
        cases he
        by_cases hxy : y.1 = x.1
        · have hx' := (Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hlew.1).mp hx
          have hy' := (Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hlew.1).mp hy
          rw [hxy, hx'] at hy'
          have hyx : x.2 = y.2 := Option.some.inj hy'
          rw [hxy, ← hyx]
          exact h.2.1
        · rw [h.2.2 y.1 hxy]
          exact hQ)
      (fun x _ s s' hs hrun => by
        obtain ⟨r, he, h⟩ := bin_body36_spec x s hs.1
        rw [hrun] at he
        cases he
        exact h.2.1)
  · intro lv hr
    have hentry : ∀ u v, MapHas leExt u v → ∃ arr : Array Nat, lv[u]? = some arr ∧ v ∈ arr.toList := by
      intro u v huv
      obtain ⟨vs, hvs, hv⟩ := mapHas_getElem? hlew huv
      have hw : vs.WF := getD_of_getElem? hlew hvs ▸ hlew.2 u
      exact ⟨_, hr.2 (u, vs) ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hlew.1).mpr hvs),
        (mem_sortedDedup_toArray hw v).mpr hv⟩
    refine bin_cont35_spec hi zwo' disjAdj varBool mbi gateVars varLe lv hz hvbw hvb hvlw hvlz
      ⟨fun u v huv => hentry u v (hle u v huv),
       fun s c sid cid h1 h2 h3 h4 h5 h6 => hentry cid sid (hlz s c sid cid h1 h2 h3 h4 h5 h6),
       fun u arr hu v hv => ?_⟩
    obtain ⟨vs, hvs, rfl⟩ := hr.1.2 u arr hu
    have hw : vs.WF := getD_of_getElem? hlew hvs ▸ hlew.2 u
    have hc := (mem_sortedDedup_toArray hw v).mp hv
    exact hleb u v (by unfold MapHas; rw [getD_of_getElem? hlew hvs]; exact hc)

end Post4
section Post5
variable {st : BuildState} {le zwo : LeMap}

theorem bin_body34_spec (s sid : Nat) (hsid : sid < st.affs.size) (c : Nat) (L : LeMap)
    (hL : MapSetWF L) (hLb : MapBd L st.affs.size) :
    YP (fun r : LeMap => MapSetWF r ∧ MapBd r st.affs.size ∧ MapMono L r ∧
      (c ≠ s → ∀ cid, st.internMap[Affine.mainCur c]? = some cid → st.isBool[cid]! = true →
        MapHas r cid sid))
      (BIN.body34 st s sid c L).run := by
  unfold BIN.body34
  try zjp
  split
  · rename_i hcs
    split <;> try zjp
    · rename_i cid hcid
      split
      · exact YP.yield ⟨addEdge_wf hL cid sid, addEdge_bd hL hLb hsid, addEdge_mono hL cid sid,
          fun _ cid' hcid' _ => by rw [hcid] at hcid'; cases hcid'; exact addEdge_self hL cid sid⟩
      · rename_i hb
        exact YP.yield ⟨hL, hLb, MapMono.refl L, fun _ cid' hcid' hb' => by
          rw [hcid] at hcid'; cases hcid'; rw [hb'] at hb; exact absurd rfl hb⟩
    · rename_i hn
      exact YP.yield ⟨hL, hLb, MapMono.refl L, fun _ cid' hcid' _ => absurd hcid' (hn cid')⟩
  · rename_i hcs
    exact YP.yield ⟨hL, hLb, MapMono.refl L, fun hne => by simp [hne] at hcs⟩

theorem bin_body32_spec (hi : BSInv st) (x : Nat × Std.HashSet.Raw Nat) (hx : x.2.WF) (L : LeMap)
    (hL : MapSetWF L) (hLb : MapBd L st.affs.size) :
    YP (fun r : LeMap => MapSetWF r ∧ MapBd r st.affs.size ∧ MapMono L r ∧
      ∀ c sid cid, x.2.contains c = true → c ≠ x.1 → st.internMap[Affine.mainCur x.1]? = some sid →
        st.isBool[sid]! = true → st.internMap[Affine.mainCur c]? = some cid →
        st.isBool[cid]! = true → MapHas r cid sid)
      (BIN.body32 st x L).run := by
  obtain ⟨s, cols⟩ := x
  unfold BIN.body32
  try zjp
  split <;> try zjp
  · rename_i sid hsid
    have hsidlt : sid < st.affs.size := (hi.intern_sound _ sid hsid).1
    split
    · refine id_run_bind_of
        (R := fun r : LeMap => (MapSetWF r ∧ MapBd r st.affs.size ∧ MapMono L r) ∧
          ∀ c, cols.contains c = true → c ≠ s → ∀ cid, st.internMap[Affine.mainCur c]? = some cid →
            st.isBool[cid]! = true → MapHas r cid sid)
        (Q := YP (fun r : LeMap => MapSetWF r ∧ MapBd r st.affs.size ∧ MapMono L r ∧
          ∀ c sid' cid, cols.contains c = true → c ≠ s → st.internMap[Affine.mainCur s]? = some sid' →
            st.isBool[sid']! = true → st.internMap[Affine.mainCur c]? = some cid →
            st.isBool[cid]! = true → MapHas r cid sid')) ?_ ?_
      · exact forIn_hashSet_all
          (fun r : LeMap => MapSetWF r ∧ MapBd r st.affs.size ∧ MapMono L r)
          (fun c r => c ≠ s → ∀ cid, st.internMap[Affine.mainCur c]? = some cid →
            st.isBool[cid]! = true → MapHas r cid sid) cols hx L (BIN.body34 st s sid)
          ⟨hL, hLb, MapMono.refl L⟩
          (fun c r hr => (bin_body34_spec s sid hsidlt c r hr.1 hr.2.1).mono fun r' h =>
            ⟨h.1, h.2.1, hr.2.2.trans h.2.2.1⟩)
          (fun c y r r' hr hy hrun => by
            obtain ⟨r'', he, h⟩ := bin_body34_spec (st := st) s sid hsidlt c r hr.1 hr.2.1
            rw [hrun] at he
            cases he
            exact fun hne cid h1 h2 => h.2.2.1 _ _ (hy hne cid h1 h2))
          (fun c r r' hr hrun => by
            obtain ⟨r'', he, h⟩ := bin_body34_spec (st := st) s sid hsidlt c r hr.1 hr.2.1
            rw [hrun] at he
            cases he
            exact h.2.2.2)
      · intro r hr
        refine YP.yield ⟨hr.1.1, hr.1.2.1, hr.1.2.2, fun c sid' cid hc hne hsid' _ hcid hcb => ?_⟩
        rw [hsid] at hsid'
        cases hsid'
        exact hr.2 c hc hne cid hcid hcb
    · rename_i hb
      exact YP.yield ⟨hL, hLb, MapMono.refl L, fun c sid' cid _ _ hsid' hb' _ _ => by
        rw [hsid] at hsid'; cases hsid'; rw [hb'] at hb; exact absurd rfl hb⟩
  · rename_i hn
    exact YP.yield ⟨hL, hLb, MapMono.refl L, fun c sid' cid _ _ hsid' _ _ _ =>
      absurd hsid' (hn sid')⟩

theorem bin_cont27_spec (hg : Good st le zwo) (disjAdj : Array (Array Nat))
    (varBool : Std.HashSet.Raw Nat) (mbi gateVars : Array Nat) (varLe : LeMap)
    (hvbw : varBool.WF)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true)
    (hvlw : MapSetWF varLe)
    (hvlz : ∀ s' c, MapHas zwo s' c → StHasBool st (Affine.mainCur s') →
      StHasBool st (Affine.mainCur c) → MapHas varLe c s') :
    FinalP st le zwo (BIN.cont27 st le zwo disjAdj varBool mbi gateVars varLe).run := by
  unfold BIN.cont27
  try zjp
  refine id_run_bind_of
    (R := fun r : LeMap => (MapSetWF r ∧ MapBd r st.affs.size ∧ MapMono le r) ∧
      ∀ x ∈ zwo.toList, ∀ c sid cid, x.2.contains c = true → c ≠ x.1 →
        st.internMap[Affine.mainCur x.1]? = some sid → st.isBool[sid]! = true →
        st.internMap[Affine.mainCur c]? = some cid → st.isBool[cid]! = true → MapHas r cid sid)
    (Q := FinalP st le zwo) ?_ ?_
  · exact forIn_hashMap_all (fun r : LeMap => MapSetWF r ∧ MapBd r st.affs.size ∧ MapMono le r)
      (fun x r => ∀ c sid cid, x.2.contains c = true → c ≠ x.1 →
        st.internMap[Affine.mainCur x.1]? = some sid → st.isBool[sid]! = true →
        st.internMap[Affine.mainCur c]? = some cid → st.isBool[cid]! = true → MapHas r cid sid)
      zwo hg.zwoWF.1 le (BIN.body32 st) ⟨hg.leWF, hg.leBd, MapMono.refl le⟩
      (fun x hx r hr => by
        have hxw : x.2.WF := getD_of_getElem? hg.zwoWF
          ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mp hx) ▸ hg.zwoWF.2 x.1
        exact (bin_body32_spec hg.bs x hxw r hr.1 hr.2.1).mono fun r' h =>
          ⟨h.1, h.2.1, hr.2.2.trans h.2.2.1⟩)
      (fun x hx y _ r r' hr hy hrun => by
        have hxw : x.2.WF := getD_of_getElem? hg.zwoWF
          ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mp hx) ▸ hg.zwoWF.2 x.1
        obtain ⟨r'', he, h⟩ := bin_body32_spec hg.bs x hxw r hr.1 hr.2.1
        rw [hrun] at he
        cases he
        exact fun c sid cid h1 h2 h3 h4 h5 h6 => h.2.2.1 _ _ (hy c sid cid h1 h2 h3 h4 h5 h6))
      (fun x hx r r' hr hrun => by
        have hxw : x.2.WF := getD_of_getElem? hg.zwoWF
          ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mp hx) ▸ hg.zwoWF.2 x.1
        obtain ⟨r'', he, h⟩ := bin_body32_spec hg.bs x hxw r hr.1 hr.2.1
        rw [hrun] at he
        cases he
        exact h.2.2.2)
  · intro leExt hr
    refine bin_cont31_spec hg.bs zwo disjAdj varBool mbi gateVars varLe leExt rfl hvbw hvb hvlw hvlz
      hr.1.1 hr.1.2.1 hr.1.2.2 (fun s c sid cid hsc hne h1 h2 h3 h4 => ?_)
    obtain ⟨cols, hcols, hc⟩ := mapHas_getElem? hg.zwoWF hsc
    exact hr.2 (s, cols) ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mpr hcols)
      c sid cid hc hne h1 h2 h3 h4

theorem bin_body30_spec (varBool : Std.HashSet.Raw Nat) (s c : Nat) (V : LeMap) (hV : MapSetWF V) :
    YP (fun r : LeMap => MapSetWF r ∧ MapMono V r ∧ (varBool.contains c = true → MapHas r c s))
      (BIN.body30 varBool s c V).run := by
  unfold BIN.body30
  try zjp
  split
  · exact YP.yield ⟨addEdge_wf hV c s, addEdge_mono hV c s, fun _ => addEdge_self hV c s⟩
  · rename_i hn
    exact YP.yield ⟨hV, MapMono.refl V, fun h => absurd h hn⟩

theorem bin_body28_spec (varBool : Std.HashSet.Raw Nat) (x : Nat × Std.HashSet.Raw Nat)
    (hx : x.2.WF) (V : LeMap) (hV : MapSetWF V) :
    YP (fun r : LeMap => MapSetWF r ∧ MapMono V r ∧ ∀ c, x.2.contains c = true →
      varBool.contains x.1 = true → varBool.contains c = true → MapHas r c x.1)
      (BIN.body28 varBool x V).run := by
  obtain ⟨s, cols⟩ := x
  unfold BIN.body28
  try zjp
  split
  · refine id_run_bind_of
      (R := fun r : LeMap => (MapSetWF r ∧ MapMono V r) ∧
        ∀ c, cols.contains c = true → varBool.contains c = true → MapHas r c s)
      (Q := YP (fun r : LeMap => MapSetWF r ∧ MapMono V r ∧ ∀ c, cols.contains c = true →
        varBool.contains s = true → varBool.contains c = true → MapHas r c s)) ?_ ?_
    · exact forIn_hashSet_all (fun r : LeMap => MapSetWF r ∧ MapMono V r)
        (fun c r => varBool.contains c = true → MapHas r c s) cols hx V (BIN.body30 varBool s)
        ⟨hV, MapMono.refl V⟩
        (fun c r hr => (bin_body30_spec varBool s c r hr.1).mono fun r' h =>
          ⟨h.1, hr.2.trans h.2.1⟩)
        (fun c y r r' hr hy hrun => by
          obtain ⟨r'', he, h⟩ := bin_body30_spec varBool s c r hr.1
          rw [hrun] at he
          cases he
          exact fun hb => h.2.1 _ _ (hy hb))
        (fun c r r' hr hrun => by
          obtain ⟨r'', he, h⟩ := bin_body30_spec varBool s c r hr.1
          rw [hrun] at he
          cases he
          exact h.2.2)
    · intro r hr
      exact YP.yield ⟨hr.1.1, hr.1.2, fun c hc _ hb => hr.2 c hc hb⟩
  · rename_i hn
    exact YP.yield ⟨hV, MapMono.refl V, fun c _ hs _ => absurd hs hn⟩

theorem bin_jp26_spec (hg : Good st le zwo) (disjAdj : Array (Array Nat))
    (varBool : Std.HashSet.Raw Nat) (mbi : Array Nat) (hvbw : varBool.WF)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → varBool.contains c = true)
    (gateSet : Std.HashSet.Raw Nat) :
    FinalP st le zwo (BIN.jp26 st le zwo disjAdj varBool mbi () gateSet).run := by
  unfold BIN.jp26
  try zjp
  refine id_run_bind_of
    (R := fun r : LeMap => MapSetWF r ∧ ∀ x ∈ zwo.toList, ∀ c, x.2.contains c = true →
      varBool.contains x.1 = true → varBool.contains c = true → MapHas r c x.1)
    (Q := FinalP st le zwo) ?_ ?_
  · exact forIn_hashMap_all (fun r : LeMap => MapSetWF r)
      (fun x r => ∀ c, x.2.contains c = true → varBool.contains x.1 = true →
        varBool.contains c = true → MapHas r c x.1)
      zwo hg.zwoWF.1 rawMapEmpty (BIN.body28 varBool) mapSetWF_empty
      (fun x hx r hr => by
        have hxw : x.2.WF := getD_of_getElem? hg.zwoWF
          ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mp hx) ▸ hg.zwoWF.2 x.1
        exact (bin_body28_spec varBool x hxw r hr).mono fun r' h => h.1)
      (fun x hx y _ r r' hr hy hrun => by
        have hxw : x.2.WF := getD_of_getElem? hg.zwoWF
          ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mp hx) ▸ hg.zwoWF.2 x.1
        obtain ⟨r'', he, h⟩ := bin_body28_spec varBool x hxw r hr
        rw [hrun] at he
        cases he
        exact fun c h1 h2 h3 => h.2.1 _ _ (hy c h1 h2 h3))
      (fun x hx r r' hr hrun => by
        have hxw : x.2.WF := getD_of_getElem? hg.zwoWF
          ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mp hx) ▸ hg.zwoWF.2 x.1
        obtain ⟨r'', he, h⟩ := bin_body28_spec varBool x hxw r hr
        rw [hrun] at he
        cases he
        exact h.2.2)
  · intro varLe hr
    refine bin_cont27_spec hg disjAdj varBool mbi _ varLe hvbw hvb hr.1
      (fun s c hsc hs hc => ?_)
    obtain ⟨cols, hcols, hcc⟩ := mapHas_getElem? hg.zwoWF hsc
    exact hr.2 (s, cols) ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hg.zwoWF.1).mpr hcols)
      c hcc (hvb s hs) (hvb c hc)

theorem bin_cont23_spec (hg : Good st le zwo) (ao : Option Nat) (tz : Array (Nat × Nat × Nat))
    (disjAdj : Array (Array Nat)) (s : Std.HashSet.Raw Nat × Array Nat) (hvbw : s.1.WF)
    (hvb : ∀ c, StHasBool st (Affine.mainCur c) → s.1.contains c = true) :
    FinalP st le zwo (BIN.cont23 ao tz st le zwo disjAdj s).run := by
  obtain ⟨varBool, mbi⟩ := s
  unfold BIN.cont23
  try zjp
  extract_lets -underBinder +onlyGivenNames j26
  have hj26 : ∀ gs, FinalP st le zwo (j26 () gs).run :=
    fun gs => bin_jp26_spec hg disjAdj varBool _ hvbw hvb gs
  clear_value j26
  split
  · exact id_run_bind_of (R := fun _ => True) (Q := FinalP st le zwo) trivial
      (fun gs _ => hj26 gs)
  · exact hj26 _

theorem bin_jp25_spec (id : Nat) (mbi : Array Nat) (a : Affine) (varBool : Std.HashSet.Raw Nat) :
    YP (fun r : Std.HashSet.Raw Nat × Array Nat => r.1 = varBool)
      (BIN.jp25 id mbi a () varBool).run := by
  unfold BIN.jp25
  try zjp
  split
  · exact YP.yield rfl
  · exact YP.yield rfl

theorem bin_body24_spec (id : Nat) (s : Std.HashSet.Raw Nat × Array Nat) (hw : s.1.WF) :
    YP (fun r : Std.HashSet.Raw Nat × Array Nat => r.1.WF ∧
      (∀ c, s.1.contains c = true → r.1.contains c = true) ∧
      (∀ c, st.isBool[id]! = true → st.affs[id]! = Affine.mainCur c → r.1.contains c = true))
      (BIN.body24 st id s).run := by
  obtain ⟨varBool, mbi⟩ := s
  unfold BIN.body24
  try zjp
  split
  · rename_i hn
    exact YP.yield ⟨hw, fun _ h => h, fun c hb _ => by rw [hb] at hn; cases hn⟩
  · extract_lets -underBinder +onlyGivenNames j25
    have hj25 : ∀ vb, YP (fun r : Std.HashSet.Raw Nat × Array Nat => r.1 = vb) (j25 () vb).run :=
      fun vb => bin_jp25_spec id mbi _ vb
    clear_value j25
    split
    · split
      · rename_i h1 h2
        refine (hj25 _).mono fun r hr => ⟨hr ▸ hw.insert, fun c hc => ?_, fun c _ ha => ?_⟩
        · rw [hr, Std.HashSet.Raw.contains_insert hw]
          simp [hc]
        · rw [hr, Std.HashSet.Raw.contains_insert hw]
          rw [ha, mainCur_terms0] at h2 ⊢
          have : 2 * c / 2 = c := by omega
          simp [this]
      · rename_i h1 h2
        refine (hj25 _).mono fun r hr => ⟨hr ▸ hw, fun c hc => hr ▸ hc, fun c _ ha => ?_⟩
        rw [ha, mainCur_terms0] at h2
        simp at h2
    · rename_i h1
      refine (hj25 _).mono fun r hr => ⟨hr ▸ hw, fun c hc => hr ▸ hc, fun c _ ha => ?_⟩
      rw [ha] at h1
      simp [Affine.mainCur] at h1

theorem bin_cont15_spec (hg : Good st le zwo) (ao : Option Nat) (tz : Array (Nat × Nat × Nat))
    (disjAdj : Array (Array Nat)) :
    FinalP st le zwo (BIN.cont15 ao tz st le zwo disjAdj).run := by
  unfold BIN.cont15
  try zjp
  refine id_run_bind_of
    (R := fun r : Std.HashSet.Raw Nat × Array Nat => r.1.WF ∧ ∀ id, id < st.affs.size →
      ∀ c, st.isBool[id]! = true → st.affs[id]! = Affine.mainCur c → r.1.contains c = true)
    (Q := FinalP st le zwo) ?_ ?_
  · exact forIn_range_all (fun r : Std.HashSet.Raw Nat × Array Nat => r.1.WF)
      (fun id r => ∀ c, st.isBool[id]! = true → st.affs[id]! = Affine.mainCur c →
        r.1.contains c = true) st.affs.size (rawSetEmpty, #[]) (BIN.body24 st) rawSetEmpty_wf
      (fun i _ s hs => (bin_body24_spec i s hs).mono fun r h => h.1)
      (fun i _ j _ s s' hs hQ hrun => by
        obtain ⟨r, he, h⟩ := bin_body24_spec (st := st) i s hs
        rw [hrun] at he
        cases he
        exact fun c h1 h2 => h.2.1 c (hQ c h1 h2))
      (fun i _ s s' hs hrun => by
        obtain ⟨r, he, h⟩ := bin_body24_spec (st := st) i s hs
        rw [hrun] at he
        cases he
        exact h.2.2)
  · intro r hr
    refine bin_cont23_spec hg ao tz _ r hr.1 (fun c ⟨id, hid, hb⟩ => ?_)
    have hs := hg.bs.intern_sound _ id hid
    exact hr.2 id hs.1 c hb hs.2

theorem bin_cont13_spec (hg : Good st le zwo) (ao : Option Nat) (tz : Array (Nat × Nat × Nat))
    (disjAdj : Array (Array Nat)) (tagEqs : Std.HashMap.Raw Nat (Array (Nat × Nat))) :
    FinalP st le zwo (BIN.cont13 ao tz st le zwo disjAdj tagEqs).run := by
  unfold BIN.cont13
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := FinalP st le zwo) trivial
    (fun d _ => bin_cont15_spec hg ao tz d)

theorem bin_cont7_spec (hg : Good st le zwo) (ao : Option Nat) (tz : Array (Nat × Nat × Nat))
    (disjAdj : Array (Array Nat)) :
    FinalP st le zwo (BIN.cont7 ao tz st le zwo disjAdj).run := by
  unfold BIN.cont7
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := FinalP st le zwo) trivial
    (fun t _ => bin_cont13_spec hg ao tz disjAdj t)

theorem bin_cont5_spec (hg : Good st le zwo) (ao : Option Nat) (tz : Array (Nat × Nat × Nat))
    (disjAdj : Array (Array Nat)) :
    FinalP st le zwo (BIN.cont5 ao tz st le zwo disjAdj).run := by
  unfold BIN.cont5
  try zjp
  exact id_run_bind_of (R := fun _ => True) (Q := FinalP st le zwo) trivial
    (fun d _ => bin_cont7_spec hg ao tz d)

end Post5

/-- The fixpoint output of `buildInner`, as a function of the zero-scan result `s`. -/
def scanFixOut (ao : Option Nat) (s : BuildState × Array (Nat × Nat × Nat) × Array Affine) :
    BuildState × LeMap × LeMap :=
  buildInnerFixpoint ao (sortPairs s.1).prodPairs.size (sortPairs s.1).affs.size
    (Array.foldl (fun acc a => acc + a.terms.size) 1 (sortPairs s.1).affs +
      Array.foldl (fun acc a => acc + a.terms.size) 0 s.2.2)
    s.2.1 s.2.2 128 true 0 0 (sortPairs s.1) rawMapEmpty rawMapEmpty

theorem scanFixOut_good (ao : Option Nat) (s : BuildState × Array (Nat × Nat × Nat) × Array Affine)
    (hi : BSInv s.1) :
    Good (scanFixOut ao s).1 (scanFixOut ao s).2.1 (scanFixOut ao s).2.2 :=
  (buildInnerFixpoint_good ao _ _ _ s.2.1 s.2.2 128 true 0 0 (sortPairs s.1) rawMapEmpty rawMapEmpty
    ⟨(sortPairs_spec _ hi).1, mapSetWF_empty, mapBd_empty _, mapSetWF_empty⟩).1

theorem bin_cont0_spec (ao : Option Nat) (s : BuildState × Array (Nat × Nat × Nat) × Array Affine)
    (hi : BSInv s.1) :
    FinalP (scanFixOut ao s).1 (scanFixOut ao s).2.1 (scanFixOut ao s).2.2 (BIN.cont0 ao s).run := by
  have hg := scanFixOut_good ao s hi
  unfold BIN.cont0
  try zjp
  generalize hfo : buildInnerFixpoint _ _ _ _ _ _ _ _ _ _ _ _ _ = fo
  have hX : scanFixOut ao s = fo := hfo
  rw [hX] at hg ⊢
  exact id_run_bind_of (R := fun _ => True) (Q := FinalP fo.1 fo.2.1 fo.2.2) trivial
    (fun d _ => bin_cont5_spec hg ao s.2.1 d)

/-- Initial state of the zero scan of `buildInner`. -/
def scanInit : BuildState × Array (Nat × Nat × Nat) × Array Affine :=
  ((markBoolSt (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1)).2, #[], #[])

/-- Result of the zero scan of `buildInner` (its loop body is `BIN.body1`). -/
noncomputable def scanOut (nodes : Array NodeView) (zeros : Array Nat) (nodeAffs : Array (Option Affine))
    (ao : Option Nat) : BuildState × Array (Nat × Nat × Nat) × Array Affine :=
  (forIn (m := Id) zeros scanInit (BIN.body1 nodes nodeAffs ao)).run

/-- **Post-fixpoint facts of `buildInner`**, in terms of the fixpoint output
`scanFixOut ao (scanOut …)`, whose input is `sortPairs (scanOut …).1`. -/
theorem buildInner_final (nodes : Array NodeView) (zeros : Array Nat)
    (nodeAffs : Array (Option Affine)) (ao : Option Nat)
    (hi : BSInv (scanOut nodes zeros nodeAffs ao).1) :
    FinalP (scanFixOut ao (scanOut nodes zeros nodeAffs ao)).1
      (scanFixOut ao (scanOut nodes zeros nodeAffs ao)).2.1
      (scanFixOut ao (scanOut nodes zeros nodeAffs ao)).2.2 (buildInner nodes zeros nodeAffs ao) := by
  have hg := scanFixOut_good ao _ hi
  have hinit : scanInit =
      ((markBoolSt (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1)).2, #[], #[]) := rfl
  delta buildInner
  extract_lets -underBinder +onlyGivenNames one st0
  have hone : one = Affine.constant 1 := rfl
  have hst0 : st0 = {} := rfl
  clear_value one st0
  subst hone hst0
  generalize hm0 : markBoolSt {} (Affine.constant 0) = m0 at hinit ⊢
  obtain ⟨f0, s0⟩ := m0
  dsimp only at hinit
  zjp0
  generalize hm1 : markBoolSt s0 (Affine.constant 1) = m1 at hinit ⊢
  obtain ⟨f1, s1⟩ := m1
  dsimp only at hinit
  zjp0
  refine id_run_bind_of
    (R := fun r : BuildState × Array (Nat × Nat × Nat) × Array Affine =>
      r = scanOut nodes zeros nodeAffs ao)
    (Q := FinalP (scanFixOut ao (scanOut nodes zeros nodeAffs ao)).1
      (scanFixOut ao (scanOut nodes zeros nodeAffs ao)).2.1
      (scanFixOut ao (scanOut nodes zeros nodeAffs ao)).2.2) ?_ ?_
  · show _ = (forIn (m := Id) zeros scanInit (BIN.body1 nodes nodeAffs ao)).run
    rw [hinit]
    rfl
  · intro r hr
    subst hr
    try zjp
    generalize hfo : buildInnerFixpoint _ _ _ _ _ _ _ _ _ _ _ _ _ = fo
    have hX : scanFixOut ao (scanOut nodes zeros nodeAffs ao) = fo := hfo
    rw [hX] at hg ⊢
    exact id_run_bind_of (R := fun _ => True) (Q := FinalP fo.1 fo.2.1 fo.2.2) trivial
      (fun d _ => bin_cont5_spec hg ao (scanOut nodes zeros nodeAffs ao).2.1 d)

/-- `BoolAnalysis.build` is `buildInner … none`. -/
theorem build_final (nodes : Array NodeView) (zeros : Array Nat) (nodeAffs : Array (Option Affine))
    (hi : BSInv (scanOut nodes zeros nodeAffs none).1) :
    FinalP (scanFixOut none (scanOut nodes zeros nodeAffs none)).1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.2
      (BoolAnalysis.build nodes zeros nodeAffs) :=
  buildInner_final nodes zeros nodeAffs none hi

/-! ## Section 9: headline facts about `BoolAnalysis.build` from kernel-cheap witnesses -/

/-- Witness hypotheses for derived facts of `build nodes zeros nodeAffs`: the zero-scan state is
well-formed, the base facts `B` hold at the fixpoint input `sortPairs (scanOut …).1`, and
`checkDeriv B ds` accepts the derivation `ds` (at most 128 steps). -/
structure DerivWit (nodes : Array NodeView) (zeros : Array Nat) (nodeAffs : Array (Option Affine))
    (B ds : List DFact) : Prop where
  inv : BSInv (scanOut nodes zeros nodeAffs none).1
  base : ∀ g ∈ B, g.Holds (sortPairs (scanOut nodes zeros nodeAffs none).1) rawMapEmpty rawMapEmpty
  check : checkDeriv B ds = true
  len : ds.length ≤ 128

section Headline
variable {nodes : Array NodeView} {zeros : Array Nat} {nodeAffs : Array (Option Affine)}
  {B ds : List DFact}

theorem DerivWit.holds (h : DerivWit nodes zeros nodeAffs B ds) :
    ∀ g ∈ B ++ ds, g.Holds (scanFixOut none (scanOut nodes zeros nodeAffs none)).1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.2 :=
  buildInnerFixpoint_derived none _ _ _ _ _ _ (sortPairs_spec _ h.inv).1 B ds h.base h.check h.len

theorem DerivWit.final (h : DerivWit nodes zeros nodeAffs B ds) :
    FinalP (scanFixOut none (scanOut nodes zeros nodeAffs none)).1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.2
      (BoolAnalysis.build nodes zeros nodeAffs) :=
  build_final nodes zeros nodeAffs h.inv

theorem DerivWit.good (h : DerivWit nodes zeros nodeAffs B ds) :
    Good (scanFixOut none (scanOut nodes zeros nodeAffs none)).1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.1
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).2.2 :=
  scanFixOut_good none _ h.inv

/-- **`varLe` from `zwoCols`**: a derived `zwo s c` (`(1 - s) * c = 0`) with boolean `s`, `c`
gives `s ∈ varLe[c]`. -/
theorem build_varLe_zwo (h : DerivWit nodes zeros nodeAffs B ds) {s c : Nat}
    (hz : DFact.zwo s c ∈ B ++ ds) (hs : DFact.bool (Affine.mainCur s) ∈ B ++ ds)
    (hc : DFact.bool (Affine.mainCur c) ∈ B ++ ds) :
    ((BoolAnalysis.build nodes zeros nodeAffs).varLe.getD c rawSetEmpty).contains s = true :=
  h.final.varLeZwo s c (h.holds _ hz) (h.holds _ hs) (h.holds _ hc)

end Headline

/-- One witnessed `leEdgesVec` edge: a derived `le a b`, or the `zwoCols` edge
`mainCur c → mainCur s` for a derived `zwo s c` with `c ≠ s` and boolean `s`, `c`. -/
inductive EStepW where
  | le (a b : Affine)
  | zwo (s c : Nat)
  deriving DecidableEq, Repr

def EStepW.src : EStepW → Affine
  | .le a _ => a
  | .zwo _ c => Affine.mainCur c

def EStepW.dst : EStepW → Affine
  | .le _ b => b
  | .zwo s _ => Affine.mainCur s

def EStepW.ok (K : List DFact) : EStepW → Bool
  | .le a b => K.contains (.le a b)
  | .zwo s c => c != s && K.contains (.zwo s c) && K.contains (.bool (Affine.mainCur s)) &&
      K.contains (.bool (Affine.mainCur c))

/-- A witnessed `leEdgesVec` path from `a` to `e`. -/
def pathOK (K : List DFact) : Affine → List EStepW → Affine → Bool
  | a, [], e => a == e
  | a, w :: ws, e => w.src == a && w.ok K && pathOK K w.dst ws e

theorem LeReach.cons {le : Std.HashMap.Raw Nat (Array Nat)} {a b c : Nat} (hab : LeEdge le a b)
    (hbc : LeReach le b c) : LeReach le a c := by
  induction hbc with
  | refl => exact LeReach.step (LeReach.refl a) hab
  | step _ hcd ih => exact LeReach.step ih hcd

theorem pathOK_reach {st : BuildState} {le zwo : LeMap} {ba : BoolAnalysis}
    (hF : FinalP st le zwo ba) {K : List DFact} (hK : ∀ g ∈ K, g.Holds st le zwo) :
    ∀ (ws : List EStepW) (a e : Affine), pathOK K a ws e = true → ∀ ai,
      st.internMap[a]? = some ai → ∃ ei, st.internMap[e]? = some ei ∧ LeReach ba.leEdges ai ei
  | [], a, e, hp, ai, hai => by
    simp only [pathOK, beq_iff_eq] at hp
    subst hp
    exact ⟨ai, hai, LeReach.refl ai⟩
  | w :: ws, a, e, hp, ai, hai => by
    simp only [pathOK, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hsrc, hok⟩, hrest⟩ := hp
    cases w with
    | le a' b =>
      simp only [EStepW.src] at hsrc
      subst hsrc
      simp only [EStepW.ok, List.contains_iff_mem] at hok
      obtain ⟨ai', bi, ha, hb, hm⟩ := hK _ hok
      rw [hai] at ha
      cases ha
      obtain ⟨ei, he, hr⟩ := pathOK_reach hF hK ws b e hrest bi hb
      exact ⟨ei, he, LeReach.cons (hF.leVec.edge _ _ hm) hr⟩
    | zwo s c =>
      simp only [EStepW.src] at hsrc
      subst hsrc
      simp only [EStepW.ok, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hok
      obtain ⟨⟨⟨hcs, hz⟩, hbs⟩, hbc⟩ := hok
      obtain ⟨sid, hsid, hsb⟩ := hK _ hbs
      obtain ⟨cid, hcid, hcb⟩ := hK _ hbc
      rw [hai] at hcid
      cases hcid
      obtain ⟨ei, he, hr⟩ := pathOK_reach hF hK ws (Affine.mainCur s) e hrest sid hsid
      exact ⟨ei, he, LeReach.cons (hF.leVec.zedge s c sid ai (hK _ hz) hcs hsid hsb hai hcb) hr⟩

section Headline2
variable {nodes : Array NodeView} {zeros : Array Nat} {nodeAffs : Array (Option Affine)}
  {B ds : List DFact}

/-- Ancestors through a witnessed path land in `varAnc`. -/
theorem build_anc_of_path (h : DerivWit nodes zeros nodeAffs B ds) {v : Nat} {S : Affine}
    (hv : DFact.bool (Affine.mainCur v) ∈ B ++ ds) (ws : List EStepW)
    (hp : pathOK (B ++ ds) (Affine.mainCur v) ws S = true) :
    ∃ vid ei, (scanFixOut none (scanOut nodes zeros nodeAffs none)).1.internMap[Affine.mainCur v]? =
        some vid ∧
      (scanFixOut none (scanOut nodes zeros nodeAffs none)).1.internMap[S]? = some ei ∧
      (BoolAnalysis.build nodes zeros nodeAffs).varAnc[v]? =
        some (bfsAncestors (BoolAnalysis.build nodes zeros nodeAffs).leEdges
          ((scanFixOut none (scanOut nodes zeros nodeAffs none)).1.affs.size + 1) vid) ∧
      ei ∈ (bfsAncestors (BoolAnalysis.build nodes zeros nodeAffs).leEdges
          ((scanFixOut none (scanOut nodes zeros nodeAffs none)).1.affs.size + 1) vid).toList := by
  have hF := h.final
  have hg := h.good
  have hbv := h.holds _ hv
  obtain ⟨vid, hvid, _⟩ := id hbv
  obtain ⟨ei, he, hr⟩ := pathOK_reach hF h.holds ws _ S hp vid hvid
  refine ⟨vid, ei, hvid, he, hF.varAnc v vid hbv hvid, ?_⟩
  exact bfsAncestors_complete _ _ hF.leVec.bd vid (hg.bs.intern_sound _ _ hvid).1 ei hr

/-- **`varAnc` sum ancestors**: a witnessed path from `mainCur n` to `S` puts (the id of) `S` in
`varAnc[n]`. -/
theorem build_varAnc_mem (h : DerivWit nodes zeros nodeAffs B ds) {n : Nat} {S : Affine}
    (hn : DFact.bool (Affine.mainCur n) ∈ B ++ ds) (ws : List EStepW)
    (hp : pathOK (B ++ ds) (Affine.mainCur n) ws S = true) :
    ∃ anc, (BoolAnalysis.build nodes zeros nodeAffs).varAnc[n]? = some anc ∧
      ∃ aid ∈ anc.toList, (BoolAnalysis.build nodes zeros nodeAffs).affs[aid]! = S := by
  obtain ⟨vid, ei, _, he, hanc, hmem⟩ := build_anc_of_path h hn ws hp
  refine ⟨_, hanc, ei, hmem, ?_⟩
  rw [h.final.affs]
  exact (h.good.bs.intern_sound _ _ he).2

/-- **`varLe` dominance through `varAnc`**: a witnessed path from `mainCur v` to `mainCur col`
(`col ≠ v`) gives `col ∈ varLe[v]`. -/
theorem build_varLe_path (h : DerivWit nodes zeros nodeAffs B ds) {v col : Nat}
    (hv : DFact.bool (Affine.mainCur v) ∈ B ++ ds) (hcol : col ≠ v) (ws : List EStepW)
    (hp : pathOK (B ++ ds) (Affine.mainCur v) ws (Affine.mainCur col) = true) :
    ((BoolAnalysis.build nodes zeros nodeAffs).varLe.getD v rawSetEmpty).contains col = true := by
  obtain ⟨vid, ei, hvid, he, _, hmem⟩ := build_anc_of_path h hv ws hp
  exact h.final.varLeAnc v vid ei col (h.holds _ hv) hvid hmem
    (h.good.bs.intern_sound _ _ he).2 hcol

/-- A witnessed positive boolean sum `S = Σ x_j` (all `x_j` boolean). -/
def sumOK (K : List DFact) (S : Affine) : Bool :=
  K.contains (.bool S) && S.c == 0 && decide (2 ≤ S.terms.size) &&
    S.terms.all (fun x => x.1 % 2 == 0 && x.2 == 1 && K.contains (.bool (Affine.mainCur (x.1 / 2))))

theorem build_varPosSums (h : DerivWit nodes zeros nodeAffs B ds) {S : Affine}
    (hS : sumOK (B ++ ds) S = true) {u : Nat} (hu : (2 * u, 1) ∈ S.terms.toList) :
    ∃ id arr, (scanFixOut none (scanOut nodes zeros nodeAffs none)).1.internMap[S]? = some id ∧
      (BoolAnalysis.build nodes zeros nodeAffs).varPosSums[u]? = some arr ∧
      arr.toList.Pairwise (· < ·) ∧ id ∈ arr.toList := by
  simp only [sumOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hS
  obtain ⟨⟨⟨hb, hc⟩, hsz⟩, hall⟩ := hS
  obtain ⟨id, hid, hib⟩ := h.holds _ hb
  have hs := h.good.bs.intern_sound _ _ hid
  rw [Array.all_eq_true_iff_forall_mem] at hall
  have hterms : ∀ x ∈ (scanFixOut none (scanOut nodes zeros nodeAffs none)).1.affs[id]!.terms.toList,
      x.1 % 2 = 0 ∧ x.2 = 1 ∧ StHasBool (scanFixOut none (scanOut nodes zeros nodeAffs none)).1
        (Affine.mainCur (x.1 / 2)) := by
    intro x hx
    rw [hs.2] at hx
    have := hall x (Array.mem_toList_iff.mp hx)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    exact ⟨this.1.1, this.1.2, h.holds _ this.2⟩
  obtain ⟨arr, harr, hsort, hmem⟩ := h.final.varPosSums id hib (by rw [hs.2]; exact hc)
    (by rw [hs.2]; exact hsz) hterms (2 * u, 1) (by rw [hs.2]; exact hu)
  have : 2 * u / 2 = u := by omega
  rw [this] at harr
  exact ⟨id, arr, hid, harr, hsort, hmem⟩

/-- **Route 1**: `u`, `v` are two distinct terms of one witnessed boolean sum. -/
theorem build_varsDisjoint_sum (h : DerivWit nodes zeros nodeAffs B ds) {u v : Nat} (huv : u ≠ v)
    {S : Affine} (hS : sumOK (B ++ ds) S = true) (hu : (2 * u, 1) ∈ S.terms.toList)
    (hv : (2 * v, 1) ∈ S.terms.toList) :
    (BoolAnalysis.build nodes zeros nodeAffs).varsDisjoint u v = true := by
  obtain ⟨id, su, hid, hsu, hsu', hmu⟩ := build_varPosSums h hS hu
  obtain ⟨id', sv, hid', hsv, hsv', hmv⟩ := build_varPosSums h hS hv
  rw [hid] at hid'
  cases hid'
  exact varsDisjoint_of_posSums _ huv hsu hsv hsu' hsv' hmu hmv

/-- A witnessed `a ∈ {u} ∪ varLe[u]`. -/
inductive UpW where
  | self
  | zwo
  | path (ws : List EStepW)
  deriving Repr

def upOK (K : List DFact) (u a : Nat) : UpW → Bool
  | .self => u == a
  | .zwo => K.contains (.zwo a u) && K.contains (.bool (Affine.mainCur a)) &&
      K.contains (.bool (Affine.mainCur u))
  | .path ws => a != u && K.contains (.bool (Affine.mainCur u)) &&
      pathOK K (Affine.mainCur u) ws (Affine.mainCur a)

theorem upOK_spec (h : DerivWit nodes zeros nodeAffs B ds) {u a : Nat} (w : UpW)
    (hw : upOK (B ++ ds) u a w = true) :
    a = u ∨ ((BoolAnalysis.build nodes zeros nodeAffs).varLe.getD u rawSetEmpty).contains a = true := by
  cases w with
  | self =>
    simp only [upOK, beq_iff_eq] at hw
    exact Or.inl hw.symm
  | zwo =>
    simp only [upOK, Bool.and_eq_true, List.contains_iff_mem] at hw
    exact Or.inr (build_varLe_zwo h hw.1.1 hw.1.2 hw.2)
  | path ws =>
    simp only [upOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hw
    exact Or.inr (build_varLe_path h hw.1.2 hw.1.1 ws hw.2)

/-- **Route 2**: `a ≥ u`, `b ≥ v` are two distinct terms of one witnessed boolean sum. -/
theorem build_varsDisjoint_ups (h : DerivWit nodes zeros nodeAffs B ds) {u v a b : Nat}
    (huv : u ≠ v) (wa wb : UpW) (ha : upOK (B ++ ds) u a wa = true)
    (hb : upOK (B ++ ds) v b wb = true) (hab : a ≠ b) {S : Affine} (hS : sumOK (B ++ ds) S = true)
    (haS : (2 * a, 1) ∈ S.terms.toList) (hbS : (2 * b, 1) ∈ S.terms.toList) :
    (BoolAnalysis.build nodes zeros nodeAffs).varsDisjoint u v = true := by
  obtain ⟨id, sa, hid, hsa, hsa', hma⟩ := build_varPosSums h hS haS
  obtain ⟨id', sb, hid', hsb, hsb', hmb⟩ := build_varPosSums h hS hbS
  rw [hid] at hid'
  cases hid'
  exact varsDisjoint_of_ups _ huv (h.final.varLeWF.2 u) (h.final.varLeWF.2 v) (upOK_spec h wa ha)
    (upOK_spec h wb hb) hab hsa hsb hsa' hsb' hma hmb

/-- **Route 3**: witnessed ancestors `A` of `mainCur u` and `C` of `mainCur v` with
`id C ∈ disjAdj[id A]` (the `disjAdj` fact is a hypothesis, discharged by the `disjAdj` loops). -/
theorem build_varsDisjoint_anc (h : DerivWit nodes zeros nodeAffs B ds) {u v : Nat} (huv : u ≠ v)
    {A C : Affine} (hu : DFact.bool (Affine.mainCur u) ∈ B ++ ds)
    (hv : DFact.bool (Affine.mainCur v) ∈ B ++ ds) (wu wv : List EStepW)
    (hpu : pathOK (B ++ ds) (Affine.mainCur u) wu A = true)
    (hpv : pathOK (B ++ ds) (Affine.mainCur v) wv C = true)
    (hadj : ∀ sa tc, (BoolAnalysis.build nodes zeros nodeAffs).internMap[A]? = some sa →
      (BoolAnalysis.build nodes zeros nodeAffs).internMap[C]? = some tc →
      ((BoolAnalysis.build nodes zeros nodeAffs).disjAdj[sa]!).toList.Pairwise (· < ·) ∧
        tc ∈ ((BoolAnalysis.build nodes zeros nodeAffs).disjAdj[sa]!).toList) :
    (BoolAnalysis.build nodes zeros nodeAffs).varsDisjoint u v = true := by
  obtain ⟨uid, sa, _, hsa, hau, hmu⟩ := build_anc_of_path h hu wu hpu
  obtain ⟨vid, tc, _, htc, hav, hmv⟩ := build_anc_of_path h hv wv hpv
  have hI := h.final.internMap
  obtain ⟨hsort, hmem⟩ := hadj sa tc (by rw [hI]; exact hsa) (by rw [hI]; exact htc)
  exact varsDisjoint_of_anc _ huv hau hav hmu hmv hsort hmem

end Headline2

/-! ## Axiom fences -/

section DerivedAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.buildInnerStep_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInnerStep_post

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.buildInnerFixpoint_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInnerFixpoint_reach

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.buildInnerFixpoint_reach_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInnerFixpoint_reach_empty

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.buildInnerFixpoint_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInnerFixpoint_derived

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.buildInner_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInner_final

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_final

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_varLe_zwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_varLe_zwo

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_varLe_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_varLe_path

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_varAnc_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_varAnc_mem

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_varPosSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_varPosSums

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_varsDisjoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_varsDisjoint_sum

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_varsDisjoint_ups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_varsDisjoint_ups

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_varsDisjoint_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_varsDisjoint_anc

end DerivedAxiomFences

end Ix.Cert.ProgramBridge.DynamicMemsegCert
