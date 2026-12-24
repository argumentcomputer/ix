import Aiur.Inlining.Program
import Aiur.Generic.CallsClaimed

set_option autoImplicit false

/-!
# Mandatory inlining keeps the constraint on retained calls

`Inlining.soundExprWith` reflects an expanded body into the original program for any monotone
call-closed family. Its closure step is asked for every callee; `soundExprGuarded` asks it only for
the inlined callees, the only ones an expansion calls through it. Every retained call is a call of
the expanded program, reflected unchanged.

`Prepared.sound_ok`: a core evaluation of the expanded program whose every call satisfies `ok`
reflects to a core evaluation of the original program whose every call is inlined or satisfies
`ok`.
-/

namespace Aiur.Inlining
open Generic

variable {F : Type}

/-- `soundExprWith` with the closure step asked only for inlined callees. -/
theorem soundExprGuarded [Field F] [DecidableEq F]
    {p q : Aiur.Program F} {names : List String} {calls : Generic.CallRelation F}
    {target : Nat → Generic.CallRelation F}
    (mono : ∀ {a b}, a ≤ b → ∀ n args hb v ha, target a n args hb v ha → target b n args hb v ha)
    (wrap : ∀ {d n args ls e hb v ha}, n ∈ names →
      (Engine.World.ofProgram p).prepare n args = .ok (ls, e) →
      OpenCore.EvalExpr (.ofProgram p) (target d) ls e hb v ha →
      target (d + 1) n args hb v ha)
    (k : Nat)
    (sameEnums : p.enums = q.enums) (checkedProgram : typecheck q = .ok ())
    (closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q n args b v a)
    (reflect : ∀ n args b v a, calls n args b v a → b.Good q.enums →
      (∀ arg ∈ args, arg.Good q.enums) → target k n args b v a)
    (tree : Tree F) (locals : Environment F Nat)
    (before : Heap F) (result : SourceValue F) (after : Heap F)
    (safe : tree.Safe p names) {type : Aiur.Ty}
    (checked : tree.checkTypes q (environmentTypes locals) = some type)
    (evaluated : OpenCore.EvalExpr (.ofProgram q) calls locals tree.target before result after)
    (heapGood : before.Good q.enums) (localsGood : locals.Good q.enums) :
    OpenCore.EvalExpr (.ofProgram p) (target (k + tree.expandDepth)) locals tree.source before result after := by
  have sub (child : Tree F) (smaller : sizeOf child < sizeOf tree)
      (ls : Environment F Nat) (b : Heap F) (v : SourceValue F) (a : Heap F)
      (safe : child.Safe p names) {t : Aiur.Ty}
      (checked : child.checkTypes q (environmentTypes ls) = some t)
      (ev : OpenCore.EvalExpr (.ofProgram q) calls ls child.target b v a)
      (hg : b.Good q.enums) (lg : ls.Good q.enums) :
      OpenCore.EvalExpr (.ofProgram p) (target (k + child.expandDepth)) ls child.source b v a :=
    soundExprGuarded mono wrap k sameEnums checkedProgram closed reflect child ls b v a safe checked ev hg lg
  have children (es : List (Tree F)) (bound : Nat) (hbound : ∀ e ∈ es, e.expandDepth ≤ bound)
      (smaller : ∀ e ∈ es, sizeOf e < sizeOf tree)
      (safe : ∀ e ∈ es, e.Safe p names) {types : List Aiur.Ty}
      (typed : es.mapM (Tree.checkTypes q (environmentTypes locals)) = some types)
      {b : Heap F} {values : List (SourceValue F)} {a : Heap F}
      (ev : OpenCore.EvalArgs (.ofProgram q) calls locals (es.map Tree.target) b values a)
      (hg : b.Good q.enums) :
      OpenCore.EvalArgs (.ofProgram p) (target (k + bound)) locals (es.map Tree.source) b values a ∧
        values.map Value.type = types ∧ (∀ v ∈ values, v.Good q.enums) ∧ a.Good q.enums := by
    induction es generalizing b values types with
    | nil =>
        cases ev
        have same : ([] : List Aiur.Ty) = types := Option.some.inj typed
        subst types
        exact ⟨.nil,rfl,by simp,hg⟩
    | cons e es ih =>
        cases ev with
        | cons head tail =>
            simp only [List.mapM_cons, bind, Option.bind] at typed
            obtain ⟨t, ht, rest⟩ := Option.bind_eq_some_iff.mp typed
            obtain ⟨ts, hts, last⟩ := Option.bind_eq_some_iff.mp rest
            cases Option.some.inj last
            have info := Tree.typed checkedProgram closed head hg localsGood ht
            obtain ⟨rest, shape, good, last⟩ := ih
              (fun x hx => hbound x (by simp [hx]))
              (fun x hx => smaller x (by simp [hx]))
              (fun x hx => safe x (by simp [hx])) hts tail info.2.2
            have hhead := (sub e (smaller e (by simp)) locals _ _ _ (safe e (by simp)) ht head hg localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (hbound e (by simp)) k) _ _ _ _ _ h)
            exact ⟨.cons hhead rest,
              by simp only [List.map_cons,info.1,shape],
              by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro info.2.1 good,last⟩
  have inferred := Tree.checkTypes_infer checked
  rw [Tree.checkTypes.eq_def] at checked
  simp only [inferred, Except.toOption, Bind.bind, Option.bind] at checked
  obtain ⟨checkedUnit, checks, _⟩ := Option.map_eq_some_iff.mp checked
  cases checkedUnit
  cases tree with
  | literal x =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source]
      rw [Tree.target] at evaluated; cases evaluated; exact .literal
  | var n =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source]
      rw [Tree.target] at evaluated; cases evaluated with | var found => exact .var found
  | tuple es =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      cases evaluated with
      | tuple items =>
          obtain ⟨_,mapped,_⟩ := Option.map_eq_some_iff.mp checks
          exact .tuple ((children es (maxNatList (es.map Tree.expandDepth))
            (fun e he => le_maxNatList (List.mem_map.mpr ⟨e, he, rfl⟩))
            (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
            safe mapped items heapGood).1)
  | construct _ _ es =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      cases evaluated with
      | construct items =>
          obtain ⟨_,mapped,_⟩ := Option.map_eq_some_iff.mp checks
          exact .construct ((children es (maxNatList (es.map Tree.expandDepth))
            (fun e he => le_maxNatList (List.mem_map.mpr ⟨e, he, rfl⟩))
            (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
            safe mapped items heapGood).1)
  | project child i =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      obtain ⟨_,typed,_⟩ := Option.map_eq_some_iff.mp checks
      cases evaluated with
      | project ev operation =>
          exact .project (sub child (by simp_wf; try omega) locals _ _ _ safe typed ev heapGood localsGood) operation
  | store child =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      obtain ⟨_,typed,_⟩ := Option.map_eq_some_iff.mp checks
      cases evaluated with
      | store ev =>
          exact .store (sub child (by simp_wf; try omega) locals _ _ _ safe typed ev heapGood localsGood)
  | load child =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      obtain ⟨_,typed,_⟩ := Option.map_eq_some_iff.mp checks
      cases evaluated with
      | load ev operation =>
          exact .load (sub child (by simp_wf; try omega) locals _ _ _ safe typed ev heapGood localsGood) operation
  | hint _ child channel =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      obtain ⟨_,typed,_⟩ := Option.map_eq_some_iff.mp checks
      cases evaluated with
      | hint ev formed =>
          exact .hint (sub child (by simp_wf; try omega) locals _ _ _ safe typed ev heapGood localsGood)
            (by simpa only [Engine.World.ofProgram,sameEnums] using formed)
  | neg child =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      obtain ⟨_,typed,_⟩ := Option.map_eq_some_iff.mp checks
      cases evaluated with
      | neg ev operation =>
          exact .neg (sub child (by simp_wf; try omega) locals _ _ _ safe typed ev heapGood localsGood) operation
  | binary op left right =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      cases evaluated with
      | binary first second operation =>
          obtain ⟨_,leftType,rest⟩ := Option.bind_eq_some_iff.mp checks
          obtain ⟨_,rightType,_⟩ := Option.bind_eq_some_iff.mp rest
          have middleGood := (Tree.typed checkedProgram closed first heapGood localsGood leftType).2.2
          exact .binary
            ((sub left (by simp_wf; omega) locals _ _ _ safe.1 leftType first heapGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_left _ _) k) _ _ _ _ _ h))
            ((sub right (by simp_wf; omega) locals _ _ _ safe.2 rightType second middleGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_right _ _) k) _ _ _ _ _ h))
            operation
  | assertEq op left right =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      cases evaluated with
      | assertEq first second operation =>
          obtain ⟨_,leftType,rest⟩ := Option.bind_eq_some_iff.mp checks
          obtain ⟨_,rightType,_⟩ := Option.bind_eq_some_iff.mp rest
          have middleGood := (Tree.typed checkedProgram closed first heapGood localsGood leftType).2.2
          exact .assertEq
            ((sub left (by simp_wf; omega) locals _ _ _ safe.1 leftType first heapGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_left _ _) k) _ _ _ _ _ h))
            ((sub right (by simp_wf; omega) locals _ _ _ safe.2 rightType second middleGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_right _ _) k) _ _ _ _ _ h))
            operation
  | ptrEq left right =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      cases evaluated with
      | ptrEq first second h1 h2 sound =>
          obtain ⟨_,leftType,rest⟩ := Option.bind_eq_some_iff.mp checks
          obtain ⟨_,rightType,_⟩ := Option.bind_eq_some_iff.mp rest
          have middleGood := (Tree.typed checkedProgram closed first heapGood localsGood leftType).2.2
          exact .ptrEq
            ((sub left (by simp_wf; omega) locals _ _ _ safe.1 leftType first heapGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_left _ _) k) _ _ _ _ _ h))
            ((sub right (by simp_wf; omega) locals _ _ _ safe.2 rightType second middleGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_right _ _) k) _ _ _ _ _ h))
            h1 h2 sound
  | call name es =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      rw [Tree.target] at evaluated
      cases evaluated with
      | call argEval callee =>
          obtain ⟨_, mapped, _⟩ := Option.map_eq_some_iff.mp checks
          obtain ⟨argsEval,_,argsGood,middleGood⟩ := children es (maxNatList (es.map Tree.expandDepth))
            (fun e he => le_maxNatList (List.mem_map.mpr ⟨e, he, rfl⟩))
            (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega) safe.2 mapped argEval heapGood
          exact .call argsEval
            (mono (Nat.le_add_right k _) _ _ _ _ _ (reflect _ _ _ _ _ callee middleGood argsGood))
  | letValue pat value body =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      obtain ⟨inputType,valueType,rest⟩ := Option.bind_eq_some_iff.mp checks
      obtain ⟨bindingTypes,patternType,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,bodyType,_⟩ := Option.bind_eq_some_iff.mp rest
      rw [Tree.target] at evaluated
      cases evaluated with
      | letValue valueEval matched bodyEval =>
          obtain ⟨shape,inputGood,middleGood⟩ := Tree.typed checkedProgram closed valueEval heapGood localsGood valueType
          have bindingShape := patternTypes_bindings (caller := "$inline")
            (by rw [shape]; exact checkPattern_types (except_toOption_some_iff.mp patternType)) inputGood.1 matched
          exact .letValue
            ((sub value (by simp_wf; omega) locals _ _ _ safe.1 valueType valueEval heapGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_left _ _) k) _ _ _ _ _ h))
            matched
            ((sub body (by simp_wf; omega) _ _ _ _ safe.2
              (by simpa only [environmentTypes_append,bindingShape] using bodyType) bodyEval middleGood
              (Environment.good_append.mpr ⟨Pattern.bindings_good inputGood matched,localsGood⟩)).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_right _ _) k) _ _ _ _ _ h))
  | matchValue value arms =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      obtain ⟨inputType,valueType,rest⟩ := Option.bind_eq_some_iff.mp checks
      obtain ⟨_,armsTyped,_⟩ := Option.bind_eq_some_iff.mp rest
      rw [Tree.target] at evaluated
      cases evaluated with
      | matchValue valueEval selected bodyEval =>
          rw [select_map] at selected
          obtain ⟨⟨bs,branch⟩,chosen,same⟩ := Option.map_eq_some_iff.mp selected
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
          obtain ⟨pat,member,matched⟩ := choose_member chosen
          obtain ⟨_,branchTypes⟩ := option_mapM_hasResult armsTyped (pat,branch) member
          obtain ⟨bindingTypes,patType,branchType⟩ := Option.bind_eq_some_iff.mp branchTypes
          obtain ⟨shape,inputGood,middleGood⟩ := Tree.typed checkedProgram closed valueEval heapGood localsGood valueType
          have bindingShape := patternTypes_bindings (caller := "$inline")
            (by rw [shape]; exact checkPattern_types (except_toOption_some_iff.mp patType)) inputGood.1 matched
          have hbranchMem : branch.expandDepth ∈ arms.map (fun a => a.2.expandDepth) :=
            List.mem_map.mpr ⟨(pat, branch), member, rfl⟩
          have hbranchLe : branch.expandDepth ≤ max value.expandDepth (maxNatList (arms.map fun a => a.2.expandDepth)) :=
            (le_maxNatList hbranchMem).trans (Nat.le_max_right _ _)
          exact .matchValue
            ((sub value (by simp_wf; omega) locals _ _ _ safe.1 valueType valueEval heapGood localsGood).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left (Nat.le_max_left _ _) k) _ _ _ _ _ h))
            (by rw [select_map,chosen]; rfl)
            ((sub branch (by simp_wf; have h := List.sizeOf_lt_of_mem member; simp only [Prod.mk.sizeOf_spec] at h; omega)
              _ _ _ _ (safe.2 _ member) (by simpa only [environmentTypes_append,bindingShape] using branchType)
              bodyEval middleGood (Environment.good_append.mpr ⟨Pattern.bindings_good inputGood matched,localsGood⟩)).mapCalls
              (fun _ _ _ _ _ h => mono (Nat.add_le_add_left hbranchLe k) _ _ _ _ _ h))
  | expand f es body =>
      simp only [Tree.Safe] at safe
      simp only [Tree.source, Tree.expandDepth]
      obtain ⟨types,argsTyped,rest⟩ := Option.bind_eq_some_iff.mp checks
      split at rest
      · cases rest
      · rename_i sameTypes
        have sameTypes : types = f.params.map Prod.snd := by simpa using sameTypes
        obtain ⟨_,bodyTyped,_⟩ := Option.bind_eq_some_iff.mp rest
        rw [Tree.target] at evaluated
        cases evaluated with
        | letValue argEval matched bodyEval =>
            cases argEval with
            | tuple items =>
                rename_i values
                obtain ⟨argsEval,shape,argsGood,middleGood⟩ := children es
                  (max (maxNatList (es.map Tree.expandDepth)) (body.expandDepth + 1))
                  (fun e he =>
                    have hmem : e.expandDepth ∈ es.map Tree.expandDepth := List.mem_map.mpr ⟨e, he, rfl⟩
                    (le_maxNatList hmem).trans (Nat.le_max_left _ _))
                  (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega) safe.2.2.2.2.2 argsTyped items heapGood
                have typesEq := shape.trans sameTypes
                have length : (f.params.map Prod.fst).length = values.length := by
                  simpa using (congrArg List.length typesEq).symm
                have matched' := PatternLowering.bindingsList_binders _ _ length
                simp only [List.map_map,Function.comp_def] at matched'
                simp only [Aiur.Pattern.bindings] at matched
                rw [matched'] at matched
                cases Option.some.inj matched
                have params := parameterTypes f.params _ typesEq.symm
                have scope : hasScope (((f.params.map Prod.fst).zip values).map Prod.fst) body.target = true := by
                  rw [List.map_fst_zip (by omega)]; exact safe.2.2.2.1
                have isolated := (isolated_iff scope).mpr bodyEval
                have localGood : Environment.Good q.enums ((f.params.map Prod.fst).zip values) :=
                  fun binding member => argsGood binding.2 (List.of_mem_zip member).2
                have sourceBody := sub body (by simp_wf; omega) _ _ _ _ safe.2.2.2.2.1
                  (by simpa only [params] using bodyTyped) isolated middleGood localGood
                have hprep : (Engine.World.ofProgram p).prepare f.name values =
                    .ok ((f.params.map Prod.fst).zip values, body.source) := by
                  rw [safe.2.2.1]
                  exact prepareCall_of_types safe.1 typesEq.symm
                    (fun arg ha => by simpa only [sameEnums] using (argsGood arg ha).1)
                have hcalled := wrap safe.2.1 hprep sourceBody
                exact .call argsEval
                  (mono (by have := Nat.le_max_right (maxNatList (es.map Tree.expandDepth)) (body.expandDepth + 1); omega)
                    _ _ _ _ _ hcalled)
termination_by sizeOf tree
decreasing_by exact smaller

variable [Field F] [DecidableEq F] {p : Aiur.Program F} {names entries : List String}

/-- A call of the original program that is inlined, or satisfies `ok`. -/
def InlinedOr (names : List String) (ok : Generic.CallRelation F) : Generic.CallRelation F :=
  fun n args b v a => n ∈ names ∨ ok n args b v a

/-- `Prepared.prepare_sound` into the constrained core evaluation of the original program. -/
theorem Prepared.prepare_sound_ok (q : Prepared p names entries)
    {calls ok : Generic.CallRelation F}
    (closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q.program n args b v a)
    (reflect : ∀ n args b v a, calls n args b v a → b.Good q.program.enums →
      (∀ arg ∈ args, arg.Good q.program.enums) →
      Engine.EvalFnOk (.ofProgram p) (InlinedOr names ok) n args b v a)
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {locals : Environment F Nat} {expr : Aiur.Expr F}
    (holds : ok name args before result after)
    (prepared : prepareCall q.program name args = .ok (locals, expr))
    (evaluated : OpenCore.EvalExpr (.ofProgram q.program) calls locals expr before result after)
    (heapGood : before.Good q.program.enums) (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    Engine.EvalFnOk (.ofProgram p) (InlinedOr names ok) name args before result after := by
  rcases q.backward prepared with ⟨f, found, types, formed, rfl, rfl⟩ | ⟨v, prep, rfl, rfl⟩
  · have cert := q.valid.2.1 f (List.mem_of_find?_eq_some found)
    have localsGood : Environment.Good q.program.enums ((f.params.map Prod.fst).zip args) :=
      fun binding member => argsGood binding.2 (List.of_mem_zip member).2
    have body := soundExprGuarded (p := p) (q := q.program)
      (target := fun _ => Engine.EvalFnOk (.ofProgram p) (InlinedOr names ok))
      (fun _ _ _ _ _ _ h => h)
      (fun member prep body => Engine.EvalFnOk.intro (Or.inl member) prep body)
      0 rfl q.valid.1 closed reflect (q.bodies.body f.name) _ _ _ _ cert.2.1
      (by rw [parameterTypes f.params args types]; exact cert.2.2.1) evaluated heapGood localsGood
    rw [cert.1] at body
    exact Engine.EvalFnOk.intro (Or.inr holds) (prepareCall_of_types found types formed) body
  · obtain ⟨rfl, rfl⟩ := Aiur.EvalExpr.constant_result v (evaluated.toProgram closed)
    exact Engine.EvalFnOk.intro (Or.inr holds) prep (OpenCore.constant_evaluates v)

/-- **Mandatory inlining keeps the constraint on retained calls**: a core evaluation of the
expanded program whose every call satisfies `ok` reflects to a core evaluation of the original
program whose every call is inlined or satisfies `ok`. -/
theorem Prepared.sound_ok (q : Prepared p names entries) {ok : Generic.CallRelation F}
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (evaluated : Engine.EvalFnOk (.ofProgram q.program) ok name args before result after)
    (heapGood : before.Good q.program.enums) (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    Engine.EvalFnOk (.ofProgram p) (InlinedOr names ok) name args before result after := by
  let calls : Generic.CallRelation F := fun n args b v a =>
    Aiur.EvalFn q.program n args b v a ∧
      (b.Good q.program.enums → (∀ arg ∈ args, arg.Good q.program.enums) →
        Engine.EvalFnOk (.ofProgram p) (InlinedOr names ok) n args b v a)
  have conclusion : calls name args before result after := evaluated calls
    (fun _ _ _ _ _ _ _ holds prepared body =>
      ⟨Engine.core_iff.mp (.intro prepared (body.mapCalls fun _ _ _ _ _ h =>
          Engine.core_iff.mpr h.1).close),
        fun hg ag => q.prepare_sound_ok (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.2) holds
          prepared body hg ag⟩)
  exact conclusion.2 heapGood argsGood

/-- `Prepared.entry_sound`, with the constraint kept on retained calls. -/
theorem Prepared.entry_sound_ok (q : Prepared p names entries) {ok : Generic.CallRelation F}
    {name : String} (selected : name ∈ entries) {args : List (SourceValue F)} {heap : Heap F}
    {result : SourceValue F}
    (evaluated : Engine.EvalFnOk (.ofProgram q.program) ok name args [] result heap) :
    Engine.EvalFnOk (.ofProgram p) (InlinedOr names ok) name args [] result heap := by
  have entry := (q.valid.2.2 name selected).2
  have core := Engine.core_iff.mp evaluated.toEvalFn
  exact q.sound_ok evaluated (by simp [Heap.Good]) (fun arg member =>
    ⟨(core.publicArguments entry arg member).2,
      Value.pointerNames_of_free (core.public_pointerFree entry arg member)⟩)

end Aiur.Inlining
