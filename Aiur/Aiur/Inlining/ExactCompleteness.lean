import Aiur.Inlining.Program
import Aiur.Generic.ExactSemantics

/-!
# Exact-Address Completeness of Mandatory Inlining

Mirrors `Aiur.Inlining.Scope`, `Aiur.Inlining.Completeness`, and the completeness
side of `Aiur.Inlining.Program` for exact-address `ptrEq` semantics
(`OpenCore.ExactEvalExpr`, `Engine.ExactEvalExpr`, `Engine.ExactEvalFn`, and
`Aiur.ExactEvalFn`), with no `ptrEqFree` restriction.
-/

namespace Aiur.Inlining
open Generic

/-! ## 1. Scope invariance for `OpenCore.ExactEvalExpr` -/

theorem changeLocals_exact {F : Type} [Field F] [DecidableEq F] {world : Engine.World F}
    {calls : Generic.CallRelation F} {locals : Environment F Nat} {expr : Aiur.Expr F}
    {before after : Heap F} {result : SourceValue F}
    (ev : OpenCore.ExactEvalExpr world calls locals expr before result after) :
    ∀ names other, hasScope names expr = true → Engine.EnvAgrees names locals other →
      OpenCore.ExactEvalExpr world calls other expr before result after := by
  induction ev using OpenCore.ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ => ∀ names other,
      (∀ e ∈ es, hasScope names e = true) → Engine.EnvAgrees names ls other →
      OpenCore.ExactEvalArgs world calls other es b vs a) with
  | literal => intros; exact .literal
  | var found =>
      intro names other safe agree
      exact .var (by rw [← agree _ (by simpa [hasScope] using safe)]; exact found)
  | tuple _ ih =>
      intro names other safe agree
      exact .tuple (ih names other (by simpa [hasScope] using safe) agree)
  | construct _ ih =>
      intro names other safe agree
      exact .construct (ih names other (by simpa [hasScope] using safe) agree)
  | project _ op ih =>
      intro names other safe agree
      exact .project (ih names other (by simpa only [hasScope] using safe) agree) op
  | store _ ih =>
      intro names other safe agree
      exact .store (ih names other (by simpa only [hasScope] using safe) agree)
  | load _ op ih =>
      intro names other safe agree
      exact .load (ih names other (by simpa only [hasScope] using safe) agree) op
  | hint _ op ih =>
      intro names other safe agree
      exact .hint (ih names other (by simpa only [hasScope] using safe) agree) op
  | neg _ op ih =>
      intro names other safe agree
      exact .neg (ih names other (by simpa only [hasScope] using safe) agree) op
  | binary _ _ op ih1 ih2 =>
      intro names other safe agree
      simp only [hasScope, Bool.and_eq_true] at safe
      exact .binary (ih1 names other safe.1 agree) (ih2 names other safe.2 agree) op
  | assertEq _ _ op ih1 ih2 =>
      intro names other safe agree
      simp only [hasScope, Bool.and_eq_true] at safe
      exact .assertEq (ih1 names other safe.1 agree) (ih2 names other safe.2 agree) op
  | ptrEq _ _ h1 h2 ih1 ih2 =>
      intro names other safe agree
      simp only [hasScope, Bool.and_eq_true] at safe
      exact .ptrEq (ih1 names other safe.1 agree) (ih2 names other safe.2 agree) h1 h2
  | letValue _ matched _ ih1 ih2 =>
      intro names other safe agree
      simp only [hasScope, Bool.and_eq_true] at safe
      exact .letValue (ih1 names other safe.1 agree) matched
        (ih2 _ _ safe.2 (by rw [← PatternLowering.bindings_names matched]; exact agree_prepend agree _))
  | call _ called ih =>
      intro names other safe agree
      exact .call (ih names other (by simpa [hasScope] using safe) agree) called
  | matchValue _ selected _ ih1 ih2 =>
      intro names other safe agree
      simp only [hasScope, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_def, id_eq] at safe
      exact .matchValue (ih1 names other safe.1 agree) selected
        (ih2 _ _ (selected_hasScope selected safe.2) (agree_prepend agree _))
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
      rename_i names other safe agree
      exact .cons (ih1 names other (safe _ (by simp)) agree)
        (ih2 names other (fun e h => safe e (by simp [h])) agree)

theorem isolated_exact_iff {F : Type} [Field F] [DecidableEq F] {world : Engine.World F}
    {calls : Generic.CallRelation F} {locals extra : Environment F Nat} {expr : Aiur.Expr F}
    {b a : Heap F} {v : SourceValue F}
    (safe : hasScope (locals.map Prod.fst) expr = true) :
    OpenCore.ExactEvalExpr world calls locals expr b v a ↔
      OpenCore.ExactEvalExpr world calls (locals ++ extra) expr b v a :=
  ⟨fun h => changeLocals_exact h _ _ safe (agree_extension _ _),
   fun h => changeLocals_exact h _ _ safe (agree_extension _ _).symm⟩

/-! ## 2. Expression-level exact completeness for mandatory inlining -/

theorem completeExpr_exact {F : Type} [Field F] [DecidableEq F] {p q : Aiur.Program F}
    {names : List String} {locals : Environment F Nat} {expr : Aiur.Expr F}
    {before after : Heap F} {result : SourceValue F}
    (sameEnums : p.enums = q.enums) (forward : ForwardCalls p q names)
    (ev : Engine.ExactEvalExpr (.ofProgram p) locals expr before result after) :
    ∀ tree : Tree F, tree.source = expr → tree.Safe p names →
      Engine.ExactEvalExpr (.ofProgram q) locals tree.target before result after := by
  induction ev using Engine.ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ => ∀ trees : List (Tree F),
      trees.map Tree.source = es → (∀ t ∈ trees, t.Safe p names) →
      Engine.ExactEvalArgs (.ofProgram q) ls (trees.map Tree.target) b vs a)
    (motive_3 := fun n xs b v a _ => ∀ (tree : Tree F) ls,
      prepareCall p n xs = .ok (ls, tree.source) → tree.Safe p names →
      Engine.ExactEvalExpr (.ofProgram q) ls tree.target b v a) with
  | literal =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.literal.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      subst_vars; exact .literal
  | var found =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.var.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      subst_vars; exact .var found
  | tuple _ ih =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.tuple.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      exact .tuple (ih _ same safe)
  | construct _ ih =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.construct.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rcases same with ⟨rfl, rfl, same⟩
      exact .construct (ih _ same safe)
  | project _ op ih =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.project.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rcases same with ⟨same, rfl⟩
      exact .project (ih _ same safe) op
  | letValue _ matched _ ih1 ih2 =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.letValue.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rcases same with ⟨rfl, first, last⟩
      exact .letValue (ih1 _ first safe.1) matched (ih2 _ last safe.2)
  | store _ ih =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.store.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      exact .store (ih _ same safe)
  | load _ op ih =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.load.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      exact .load (ih _ same safe) op
  | hint _ typed ih =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.hint.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rcases same with ⟨rfl, same, rfl⟩
      exact .hint (ih _ same safe) (by simpa only [Engine.World.ofProgram, sameEnums] using typed)
  | neg _ op ih =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.neg.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      exact .neg (ih _ same safe) op
  | binary _ _ op ih1 ih2 =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.binary.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rcases same with ⟨rfl, first, last⟩
      exact .binary (ih1 _ first safe.1) (ih2 _ last safe.2) op
  | assertEq _ _ op ih1 ih2 =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.assertEq.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rcases same with ⟨rfl, first, last⟩
      exact .assertEq (ih1 _ first safe.1) (ih2 _ last safe.2) op
  | ptrEq _ _ h1 h2 ih1 ih2 =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.ptrEq.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rcases same with ⟨first, last⟩
      exact .ptrEq (ih1 _ first safe.1) (ih2 _ last safe.2) h1 h2
  | @call ls es b values middle n v a arguments callee ih1 ih2 =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.call.injEq, reduceCtorEq] at same <;>
        simp only [Tree.Safe] at safe <;> simp only [Tree.target]
      · rcases same with ⟨rfl, args⟩
        cases callee with
        | intro prepared body =>
            obtain ⟨out, source, valid, preparedOut⟩ := forward _ safe.1 _ _ _ prepared
            exact .call (ih1 _ args safe.2)
              (.intro preparedOut
                (ih2 out _ (by simpa only [source, Engine.World.ofProgram] using prepared) valid))
      · rename_i f children body
        rcases same with ⟨rfl, args⟩
        obtain ⟨found, _, bodySource, scope, bodySafe, childrenSafe⟩ := safe
        cases callee with
        | intro prepared evaluated =>
            rcases prepareCall_spec prepared with ⟨g, looked, types, formed, rfl, rfl⟩ | ⟨value, absent, _⟩
            · have eq : g = f := Option.some.inj (looked.symm.trans found)
              subst g
              have bodyEv :=
                ih2 body _ (by simpa only [bodySource, Engine.World.ofProgram] using prepared) bodySafe
              have length : (f.params.map Prod.fst).length = values.length := by
                simpa using congrArg List.length types
              have binding := PatternLowering.bindingsList_binders (f.params.map Prod.fst) values length
              have scope : hasScope (((f.params.map Prod.fst).zip values).map Prod.fst) body.target = true := by
                rwa [List.map_fst_zip (by omega)]
              apply Engine.ExactEvalExpr.letValue (bindings := (f.params.map Prod.fst).zip values)
                (.tuple (ih1 _ args childrenSafe))
              · simpa only [Aiur.Pattern.bindings, List.map_map, Function.comp_def] using binding
              · exact ((isolated_exact_iff scope).mp (OpenCore.exact_of_closed bodyEv)).close
            · simp [found] at absent
  | @matchValue ls e b input mid arms bs body v a scrutinee selected branch ih1 ih2 =>
      intro tree same safe
      cases tree <;> simp only [Tree.source, Aiur.Expr.matchValue.injEq, reduceCtorEq] at same
      simp only [Tree.Safe] at safe
      simp only [Tree.target]
      rename_i value armsOut
      rcases same with ⟨valueSame, rfl⟩
      rw [select_map] at selected
      obtain ⟨⟨bindings, chosen⟩, chosenEq, same⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain ⟨pat, member, _⟩ := choose_member chosenEq
      exact .matchValue (ih1 _ valueSame safe.1)
        (by rw [select_map, chosenEq]; rfl) (ih2 chosen rfl (safe.2 (pat, chosen) member))
  | nil =>
      rename_i trees same safe
      cases trees <;> simp_all only [List.map_nil, List.map_cons, reduceCtorEq]
      exact .nil
  | cons _ _ ih1 ih2 =>
      rename_i trees same safe
      cases trees with
      | nil => simp at same
      | cons head tail =>
          obtain ⟨headEq, tailEq⟩ := List.cons.inj same
          exact .cons (ih1 head headEq (safe _ (by simp)))
            (ih2 tail tailEq (fun t ht => safe _ (by simp [ht])))
  | intro prepared _ ih =>
      rename_i tree ls preparedTree safe
      obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj (prepared.symm.trans preparedTree))
      exact ih tree same.symm safe

/-! ## 3. Program-level exact completeness for `Prepared` inlining certificates -/

theorem Prepared.complete_exact {F : Type} [Field F] [DecidableEq F]
    {p : Aiur.Program F} {names entries : List String}
    (c : Prepared p names entries) {name : String} (retained : name ∉ names)
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (evaluated : Engine.ExactEvalFn (.ofProgram p) name args before result after) :
    Engine.ExactEvalFn (.ofProgram c.program) name args before result after := by
  cases evaluated with
  | intro prepared body =>
      obtain ⟨tree, source, safe, prepared'⟩ := c.forward name retained _ _ _ prepared
      exact .intro prepared'
        (completeExpr_exact (p := p) (q := c.program) rfl c.forward body tree source safe)

theorem Prepared.complete_exact_core {F : Type} [Field F] [DecidableEq F]
    {p : Aiur.Program F} {names entries : List String}
    (c : Prepared p names entries) {name : String} (retained : name ∉ names)
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (evaluated : Aiur.ExactEvalFn p name args before result after) :
    Aiur.ExactEvalFn c.program name args before result after :=
  Engine.ExactEvalFn.iff_core.mp (c.complete_exact retained (Engine.ExactEvalFn.iff_core.mpr evaluated))

theorem Prepared.entry_exact_complete {F : Type} [Field F] [DecidableEq F]
    {p : Aiur.Program F} {names entries : List String}
    (c : Prepared p names entries) {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Aiur.ExactEvalFn p name args [] value heap) :
    Aiur.ExactEvalFn c.program name args [] value heap :=
  c.complete_exact_core (c.valid.2.2 name selected).1 evaluated

/-! ## 4. Axiom Pins -/

/-- info: 'Aiur.Inlining.completeExpr_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Inlining.completeExpr_exact

/-- info: 'Aiur.Inlining.Prepared.entry_exact_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Inlining.Prepared.entry_exact_complete

end Aiur.Inlining
