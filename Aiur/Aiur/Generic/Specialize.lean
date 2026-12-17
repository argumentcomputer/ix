import Aiur.Generic.Preparation
import Aiur.Generic.Equality
import Aiur.Generic.ValueTyping
import Aiur.Generic.Simulation
import Aiur.Generic.SourceSimulation
import Aiur.Generic.LoweringTypes
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aiur.Generic

def callableNames (p : Aiur.Program α) : List String := p.functions.map (·.name) ++ p.maps.map (·.name)

/-- Every condition is a finite syntactic/type check. In particular this does
not ask a validator to decide semantic equivalence. -/
def Valid [DecidableEq F] (s : Source F) (p : Aiur.Program F) (entries : List String) : Prop :=
  typecheck p = .ok () ∧
  p.tables = s.tables.tables ∧ p.maps = s.tables.maps ∧
  (∀ n ∈ callableNames p, s.compilerFunction? n = p.findFunction? n) ∧
  (∀ d ∈ p.enums, s.program.enum? d.name = some d) ∧
  closedEnums p.enums ∧
  (∀ fn ∈ p.functions, (∀ param ∈ fn.params, knownType p.enums param.2 = true) ∧
    Engine.inScope (callableNames p) (knownType p.enums) fn.body = true) ∧
  (∀ n ∈ entries, n ∈ callableNames p ∧ s.checkEntry n = .ok () ∧ Aiur.checkEntry p n = .ok ())

deriving instance DecidableEq for Aiur.Table

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) (entries : List String) :
    Decidable (Valid s p entries) := by unfold Valid; infer_instance

/-- Every source call in every selected instance is in the finite cache.
This check sees source arrays and pointer patterns; it does not lower a body. -/
def SourceClosed [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Prop :=
  ∀ n ∈ callableNames p, ((s.program.sourceFunction? n).all fun fn =>
    SourceSemantics.inScope (callableNames p) (fun _ => true) fn.types fn.body) = true

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Decidable (SourceClosed s p) := by
  unfold SourceClosed
  infer_instance

/-- Source functions and maps must retain the same lookup priority. This is a
finite syntax check, including for manually constructed `Source` values. -/
def LoweringReady [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Prop :=
  ∀ n ∈ callableNames p,
    (s.program.sourceFunction? n).isSome = (s.compilerFunction? n).isSome

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Decidable (LoweringReady s p) := by
  unfold LoweringReady; infer_instance

def TypedLowering [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Prop :=
  ∀ n ∈ callableNames p, ((s.program.sourceFunction? n).all fun fn =>
    match Preparation.expression s.program (s.program.consts.length + 1) fn.types fn.body with
    | .error _ => false
    | .ok prepared => match ControlLower.function prepared (fn.params.map Prod.fst) with
      | .error _ => false
      | .ok body => (body.checkLowerTypes p [] fn.params).isSome) = true

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Decidable (TypedLowering s p) := by
  unfold TypedLowering; infer_instance

/-- The artifact retains its public entrypoint whitelist. Reachable helpers
are deliberately not made public merely by being present in `program`. -/
structure Specialized [DecidableEq F] (s : Source F) (entries : List String) where
  program : Aiur.Program F
  valid : Valid s program entries
  sourceClosed : SourceClosed s program
  loweringReady : LoweringReady s program
  typedLowering : TypedLowering s program

private theorem findDuplicate_none_nodup {names seen : List String}
    (h : Aiur.findDuplicate names seen = none) :
    names.Nodup ∧ ∀ x ∈ names, x ∉ seen := by
  induction names generalizing seen with
  | nil => exact ⟨List.nodup_nil, by simp⟩
  | cons x xs ih =>
      simp only [Aiur.findDuplicate] at h
      split at h
      · cases h
      · rename_i hnotin
        obtain ⟨hnodup, hrest⟩ := ih h
        refine ⟨List.nodup_cons.mpr ⟨fun hx => hrest x hx (by simp), hnodup⟩, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · simpa using hnotin
        · intro hys
          exact hrest y hmem (by simp [hys])

private theorem core_findFunction?_of_mem {fns : List (Aiur.Function α)}
    (hd : (fns.map (·.name)).Nodup) {fn : Aiur.Function α} (hfn : fn ∈ fns) :
    fns.find? (·.name == fn.name) = some fn := by
  induction fns with
  | nil => cases hfn
  | cons f fs ih =>
      simp only [List.map_cons, List.nodup_cons] at hd
      rcases List.mem_cons.mp hfn with rfl | hmem
      · simp
      · have hne : (f.name == fn.name) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          exact hd.1 (List.mem_map.mpr ⟨fn, hmem, heq.symm⟩)
        simp [List.find?_cons, hne, ih hd.2 hmem]

/-- Fuel for the collectors: the number of function instances specialization may produce, and the
depth of enum instantiation. Exhausting either is an error, never a different program. -/
structure Limits where
  instances : Nat := 16384
  enumDepth : Nat := 4096
  deriving Repr

/-! ## Certified HashMap/HashSet & Parallel Certificate Helpers -/

def strSet (xs : List String) : Std.HashSet String :=
  xs.foldl (fun acc x => acc.insert x) {}

private theorem mem_strSet_foldl (xs : List String) (m : Std.HashSet String) (s : String) :
    (xs.foldl (fun acc x => acc.insert x) m).contains s = (m.contains s || xs.contains s) := by
  induction xs generalizing m with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, List.contains_cons]
      by_cases h : x = s
      · subst h; simp
      · have h1 : (x == s) = false := beq_false_of_ne h
        have h2 : (s == x) = false := beq_false_of_ne (Ne.symm h)
        simp [h1, h2]

theorem strSet_contains (xs : List String) (s : String) :
    (strSet xs).contains s = xs.contains s := by
  simpa [strSet] using mem_strSet_foldl xs {} s

def keyedMap {α : Type} (key : α → String) (xs : List α) : Std.HashMap String α :=
  xs.foldr (fun x acc => acc.insert (key x) x) {}

theorem keyedMap_getElem?_eq {α : Type} (key : α → String) (xs : List α) (s : String) :
    (keyedMap key xs)[s]? = xs.find? (fun x => key x == s) := by
  induction xs with
  | nil => simp [keyedMap]
  | cons x rest ih =>
      simp only [keyedMap, List.foldr_cons, List.find?_cons, Std.HashMap.getElem?_insert]
      by_cases h : key x = s
      · subst h; simp
      · have h1 : (key x == s) = false := beq_false_of_ne h
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem enumSet_contains_eq (decls : Declarations) (n : String) :
    (strSet (decls.map (·.name))).contains n = (decls.findEnum? n).isSome := by
  rw [strSet_contains]
  unfold Declarations.findEnum?
  induction decls with
  | nil => rfl
  | cons d rest ih =>
      simp only [List.map_cons, List.contains_cons, List.find?_cons]
      by_cases h : d.name = n
      · subst h; simp
      · have h1 : (d.name == n) = false := beq_false_of_ne h
        have h2 : (n == d.name) = false := beq_false_of_ne (Ne.symm h)
        simp only [h1, h2, Bool.false_or]
        exact ih

def parAll {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  (xs.map fun x => Task.spawn (prio := .default) fun _ => p x).all (·.get)

theorem parAll_eq_all {α : Type} (p : α → Bool) (xs : List α) :
    parAll p xs = xs.all p := by
  unfold parAll
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.all_cons, ih]
      rfl

def knownTypeSet (enumSet : Std.HashSet String) : Aiur.Ty → Bool
  | .field | .ptr _ => true
  | .tuple ts => (ts.map (knownTypeSet enumSet)).all id
  | .enum n => enumSet.contains n
termination_by t => sizeOf t

theorem knownTypeSet_eq {enumSet : Std.HashSet String} {decls : Declarations}
    (he : ∀ n, enumSet.contains n = (decls.findEnum? n).isSome) (t : Aiur.Ty) :
    knownTypeSet enumSet t = knownType decls t := by
  cases t with
  | field | ptr _ => simp only [knownTypeSet, knownType]
  | enum n => simp only [knownTypeSet, knownType]; exact he n
  | tuple ts =>
      simp only [knownTypeSet, knownType]
      congr 1
      refine List.map_congr_left fun t ht => knownTypeSet_eq he t
termination_by sizeOf t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem ht
  omega

def engineInScopeSet {α : Type} (nameSet : Std.HashSet String) (hintType : Aiur.Ty → Bool) :
    Aiur.Expr α → Bool
  | .literal _ | .var _ => true
  | .tuple xs | .construct _ _ xs => (xs.map (engineInScopeSet nameSet hintType)).all id
  | .call n xs => nameSet.contains n && (xs.map (engineInScopeSet nameSet hintType)).all id
  | .project x _ | .store x | .load x | .neg x => engineInScopeSet nameSet hintType x
  | .hint t x _ => hintType t && engineInScopeSet nameSet hintType x
  | .letValue _ x b | .binary _ x b | .assertEq _ x b | .ptrEq x b =>
      engineInScopeSet nameSet hintType x && engineInScopeSet nameSet hintType b
  | .matchValue x arms =>
      engineInScopeSet nameSet hintType x &&
      (arms.map fun a => engineInScopeSet nameSet hintType a.2).all id
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

theorem engineInScopeSet_eq {α : Type} {nameSet : Std.HashSet String} {names : List String}
    {hintType' hintType : Aiur.Ty → Bool}
    (hn : ∀ s, nameSet.contains s = names.contains s)
    (ht : ∀ t, hintType' t = hintType t) (e : Aiur.Expr α) :
    engineInScopeSet nameSet hintType' e = Engine.inScope names hintType e := by
  cases e with
  | literal _ | var _ => simp only [engineInScopeSet, Engine.inScope]
  | tuple xs | construct _ _ xs =>
      simp only [engineInScopeSet, Engine.inScope]
      congr 1
      refine List.map_congr_left fun x hx => engineInScopeSet_eq hn ht x
  | call n xs =>
      simp only [engineInScopeSet, Engine.inScope]
      rw [hn n]
      congr 2
      refine List.map_congr_left fun x hx => engineInScopeSet_eq hn ht x
  | project x _ | store x | load x | neg x =>
      simp only [engineInScopeSet, Engine.inScope]
      exact engineInScopeSet_eq hn ht x
  | hint t x _ =>
      simp only [engineInScopeSet, Engine.inScope]
      rw [ht t, engineInScopeSet_eq hn ht x]
  | letValue _ x b | binary _ x b | assertEq _ x b | ptrEq x b =>
      simp only [engineInScopeSet, Engine.inScope]
      rw [engineInScopeSet_eq hn ht x, engineInScopeSet_eq hn ht b]
  | matchValue x arms =>
      simp only [engineInScopeSet, Engine.inScope]
      rw [engineInScopeSet_eq hn ht x]
      congr 2
      refine List.map_congr_left fun a ha => engineInScopeSet_eq hn ht a.2
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private def sourceInScopeSet {α : Type} (nameSet : Std.HashSet String) (types : SourceSemantics.Types) :
    Expr α → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .builtin _ xs | .update _ xs | .record _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs =>
      (xs.map (sourceInScopeSet nameSet types)).all id
  | .call n ts xs =>
      nameSet.contains (SourceSemantics.instanceName types n ts) &&
      (xs.map (sourceInScopeSet nameSet types)).all id
  | .member x _ | .control _ x | .project x _ | .index x _ | .slice x _ _ | .repeat x _ | .store x | .load x | .neg x =>
      sourceInScopeSet nameSet types x
  | .hint _ x _ => sourceInScopeSet nameSet types x
  | .letValue _ x b | .binary _ x b =>
      sourceInScopeSet nameSet types x && sourceInScopeSet nameSet types b
  | .matchValue x arms =>
      sourceInScopeSet nameSet types x &&
      (arms.map fun a => sourceInScopeSet nameSet types a.2).all id
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private theorem sourceInScopeSet_eq {α : Type} {nameSet : Std.HashSet String} {names : List String}
    {types : SourceSemantics.Types} (hn : ∀ s, nameSet.contains s = names.contains s)
    (e : Expr α) :
    sourceInScopeSet nameSet types e = SourceSemantics.inScope names (fun _ => true) types e := by
  cases e with
  | literal _ | var _ | global _ _ => simp only [sourceInScopeSet, SourceSemantics.inScope]
  | builtin _ xs | update _ xs | record _ xs | tuple xs | array xs | construct _ _ _ xs | constructAs _ _ _ xs =>
      simp only [sourceInScopeSet, SourceSemantics.inScope]
      congr 1
      refine List.map_congr_left fun x hx => sourceInScopeSet_eq hn x
  | call n ts xs =>
      simp only [sourceInScopeSet, SourceSemantics.inScope]
      rw [hn (SourceSemantics.instanceName types n ts)]
      congr 2
      refine List.map_congr_left fun x hx => sourceInScopeSet_eq hn x
  | member x _ | control _ x | project x _ | index x _ | slice x _ _ | «repeat» x _ | store x | load x | neg x =>
      simp only [sourceInScopeSet, SourceSemantics.inScope]
      exact sourceInScopeSet_eq hn x
  | hint _ x _ =>
      simp only [sourceInScopeSet, SourceSemantics.inScope, Bool.true_and]
      exact sourceInScopeSet_eq hn x
  | letValue _ x b | binary _ x b =>
      simp only [sourceInScopeSet, SourceSemantics.inScope]
      rw [sourceInScopeSet_eq hn x, sourceInScopeSet_eq hn b]
  | matchValue x arms =>
      simp only [sourceInScopeSet, SourceSemantics.inScope]
      rw [sourceInScopeSet_eq hn x]
      congr 2
      refine List.map_congr_left fun a ha => sourceInScopeSet_eq hn a.2
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- Fused single-pass check for one callable `n ∈ callableNames p` verifying
`compilerFunction? = findFunction?`, `SourceClosed`, `LoweringReady`, and
`TypedLowering` with one `Preparation.expression` + `ControlLower.function` run
and O(1) HashMap/HashSet lookups. -/
private def checkCallableOne [DecidableEq F] (s : Source F) (p : Aiur.Program F)
    (srcFnMap : Std.HashMap String (Function F))
    (pFnMap : Std.HashMap String (Aiur.Function F))
    (nameSet : Std.HashSet String) (n : String) : Bool :=
  match Instance.ofSymbol n with
  | .error _ => pFnMap[n]?.isNone
  | .ok key =>
      match srcFnMap[key.name]? with
      | none => pFnMap[n]?.isNone
      | some fn =>
          match arguments fn.typeParams key.types with
          | .error _ => pFnMap[n]?.isNone
          | .ok types =>
              let params := fn.params.map fun (pn, t) => (pn, (t.subst types).toCore)
              if !sourceInScopeSet nameSet types fn.body then false
              else
                match Preparation.expression s.program (s.program.consts.length + 1) types fn.body with
                | .error _ => false
                | .ok prepared =>
                    match ControlLower.function prepared (fn.params.map Prod.fst) with
                    | .error _ => false
                    | .ok body =>
                        if !decide (body.lowerSafe []) then false
                        else
                          let compiled : Aiur.Function F := {
                            name := key.symbol
                            params := params
                            result := (fn.result.subst types).toCore
                            body := body.lower [] }
                          decide (some compiled = pFnMap[n]?) &&
                          (body.checkLowerTypes p [] params).isSome

private theorem checkCallableOne_sound [DecidableEq F] {s : Source F} {p : Aiur.Program F}
    {srcFnMap : Std.HashMap String (Function F)}
    {pFnMap : Std.HashMap String (Aiur.Function F)}
    {nameSet : Std.HashSet String} {n : String}
    (hsrc : ∀ k, srcFnMap[k]? = s.program.findFunction? k)
    (hpfn : ∀ k, pFnMap[k]? = p.findFunction? k)
    (hnames : ∀ k, nameSet.contains k = (callableNames p).contains k)
    (hchk : checkCallableOne s p srcFnMap pFnMap nameSet n = true) :
    s.compilerFunction? n = p.findFunction? n ∧
    ((s.program.sourceFunction? n).all fun fn =>
      SourceSemantics.inScope (callableNames p) (fun _ => true) fn.types fn.body) = true ∧
    (s.program.sourceFunction? n).isSome = (s.compilerFunction? n).isSome ∧
    ((s.program.sourceFunction? n).all fun fn =>
      match Preparation.expression s.program (s.program.consts.length + 1) fn.types fn.body with
      | .error _ => false
      | .ok prepared => match ControlLower.function prepared (fn.params.map Prod.fst) with
        | .error _ => false
        | .ok body => (body.checkLowerTypes p [] fn.params).isSome) = true := by
  unfold checkCallableOne at hchk
  cases hsym : Instance.ofSymbol n with
  | error _ =>
      simp only [hsym, hpfn] at hchk
      have hpnone : p.findFunction? n = none := Option.isNone_iff_eq_none.mp hchk
      simp [Source.compilerFunction?, Program.sourceFunction?, hsym, Except.bind, Except.toOption,
        bind, Option.bind, hpnone]
  | ok key =>
      simp only [hsym, hsrc] at hchk
      cases hfn : s.program.findFunction? key.name with
      | none =>
          simp only [hfn, hpfn] at hchk
          have hpnone : p.findFunction? n = none := Option.isNone_iff_eq_none.mp hchk
          simp [Source.compilerFunction?, Preparation.function, Program.sourceFunction?, hsym, hfn,
            Except.bind, Except.toOption, bind, Option.bind, throw, throwThe, MonadExceptOf.throw, hpnone]
      | some fn =>
          simp only [hfn] at hchk
          cases hargs : arguments fn.typeParams key.types with
          | error _ =>
              simp only [hargs, hpfn] at hchk
              have hpnone : p.findFunction? n = none := Option.isNone_iff_eq_none.mp hchk
              simp [Source.compilerFunction?, Preparation.function, Program.sourceFunction?, hsym, hfn,
                hargs, Except.bind, Except.toOption, bind, Option.bind, hpnone]
          | ok types =>
              simp only [hargs] at hchk
              cases hsc : sourceInScopeSet nameSet types fn.body with
              | false => simp [hsc] at hchk
              | true =>
                  simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                  cases hprep : Preparation.expression s.program (s.program.consts.length + 1) types fn.body with
                  | error _ => simp [hprep] at hchk
                  | ok prepared =>
                      simp only [hprep] at hchk
                      cases hctrl : ControlLower.function prepared (fn.params.map Prod.fst) with
                      | error _ => simp [hctrl] at hchk
                      | ok body =>
                          simp only [hctrl] at hchk
                          cases hsafe : decide (body.lowerSafe []) with
                          | false => simp [hsafe] at hchk
                          | true =>
                              simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                Bool.and_eq_true, decide_eq_true_eq, hpfn] at hchk
                              obtain ⟨hcompEq, hclt⟩ := hchk
                              have hsrcFn : s.program.sourceFunction? n =
                                  some { types, params := fn.params.map fun (pn, t) => (pn, (t.subst types).toCore),
                                         body := fn.body } := by
                                simp [Program.sourceFunction?, hsym, hfn, hargs, Except.toOption,
                                  bind, Option.bind, pure]
                              have hcompFn : s.compilerFunction? n =
                                  some { name := key.symbol
                                         params := fn.params.map fun (pn, t) => (pn, (t.subst types).toCore)
                                         result := (fn.result.subst types).toCore
                                         body := body.lower [] } := by
                                simp [Source.compilerFunction?, Preparation.function, hsym, hfn, hargs,
                                  hprep, hctrl, hsafe, Except.bind, Except.toOption, bind, pure, Except.pure]
                              have hparamNames :
                                  (fn.params.map fun (pn, t) => (pn, (t.subst types).toCore)).map Prod.fst =
                                  fn.params.map Prod.fst := by
                                rw [List.map_map]
                                exact List.map_congr_left fun ⟨_, _⟩ _ => rfl
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · rw [hcompFn, hcompEq]
                              · simp only [hsrcFn, Option.all_some]
                                rw [← sourceInScopeSet_eq hnames]; exact hsc
                              · simp [hsrcFn, hcompFn]
                              · simp only [hsrcFn, Option.all_some, hprep, hparamNames, hctrl]
                                exact hclt

private def checkCoreFnOne (nameSet enumSet : Std.HashSet String) (fn : Aiur.Function F) : Bool :=
  fn.params.all (fun param => knownTypeSet enumSet param.2) &&
  engineInScopeSet nameSet (knownTypeSet enumSet) fn.body

private theorem checkCoreFnOne_sound {p : Aiur.Program F} {nameSet enumSet : Std.HashSet String}
    {fn : Aiur.Function F}
    (hnames : ∀ k, nameSet.contains k = (callableNames p).contains k)
    (henums : ∀ k, enumSet.contains k = (p.enums.findEnum? k).isSome)
    (hchk : checkCoreFnOne nameSet enumSet fn = true) :
    (∀ param ∈ fn.params, knownType p.enums param.2 = true) ∧
    Engine.inScope (callableNames p) (knownType p.enums) fn.body = true := by
  unfold checkCoreFnOne at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  refine ⟨fun param hp => ?_, ?_⟩
  · rw [← knownTypeSet_eq henums]; exact hchk.1 param hp
  · rw [← engineInScopeSet_eq hnames (knownTypeSet_eq henums)]; exact hchk.2

private structure Collect (F : Type) where
  functionsRev : List (Aiur.Function F) := []
  seen : Std.HashSet String := {}
  remaining : Nat

private def visit [DecidableEq F] (s : Source F)
    (srcFnMap : Std.HashMap String (Function F))
    (mapSet : Std.HashSet String) :
    Nat → List Instance → String → StateT (Collect F) (Except String) Unit
  | 0, _, _ => throw "function dependency depth limit exceeded"
  | fuel + 1, path, name => do
      let key ← liftM (Instance.ofSymbol name)
      match srcFnMap[key.name]? with
      | some srcFn =>
          if !key.types.all Ty.concrete then throw "cannot specialize an abstract type argument"
          if let some ancestor := path.find? (·.name == key.name) then
            if ancestor != key then throw s!"recursive call to '{key.name}' changes type arguments"
            return
          if (← get).seen.contains name then return
          let types ← liftM (arguments srcFn.typeParams key.types)
          let prepared ← liftM (Preparation.expression s.program (s.program.consts.length + 1) types srcFn.body)
          let body ← liftM (ControlLower.function prepared (srcFn.params.map Prod.fst))
          if !decide (body.lowerSafe []) then throw "lowering failed its syntax and temporary-scope checks"
          let fn : Aiur.Function F := {
            name := key.symbol
            params := srcFn.params.map fun (pn, type) => (pn, (type.subst types).toCore)
            result := (srcFn.result.subst types).toCore
            body := body.lower [] }
          let state : Collect F ← get
          if state.remaining == 0 then throw "function instance limit exceeded"
          set ({ functionsRev := fn :: state.functionsRev
                 seen := state.seen.insert name
                 remaining := state.remaining - 1 } : Collect F)
          let dependencies := (sourceCalls types srcFn.body).map Instance.symbol ++ coreCalls fn.body
          let mut uniqDeps : List String := []
          let mut depSet : Std.HashSet String := {}
          for callee in dependencies do
            if !depSet.contains callee then
              depSet := depSet.insert callee
              uniqDeps := callee :: uniqDeps
          for callee in uniqDeps.reverse do visit s srcFnMap mapSet fuel (key :: path) callee
      | none =>
          if !key.types.isEmpty || !mapSet.contains key.name then
            throw s!"unknown function or map '{key.name}'"

/-- Fast O(V+E) reachability check for polymorphic recursion: groups functions by
base name and runs HashSet-backed BFS only for base names with ≥ 2 distinct
instantiations. For monomorphic programs this completes in O(N). -/
private def reachableFast (adj : Std.HashMap String (List String)) :
    Nat → Std.HashSet String → List String → Std.HashSet String
  | 0, seen, _ => seen
  | fuel + 1, seen, pending =>
      if pending.isEmpty then seen
      else
        let (seen', next) := pending.foldl (init := (seen, ([] : List String))) fun (s, acc) n =>
          if s.contains n then (s, acc)
          else
            let s' := s.insert n
            let acc' := (adj[n]?.getD []).foldl (fun a c => if s'.contains c then a else c :: a) acc
            (s', acc')
        reachableFast adj fuel seen' next

private def checkRecursion (p : Aiur.Program F) : Except String Unit := do
  let mut instMap : Std.HashMap String Instance := {}
  let mut byBase : Std.HashMap String (List Instance) := {}
  for fn in p.functions do
    let key ← Instance.ofSymbol fn.name
    instMap := instMap.insert fn.name key
    let prev := byBase[key.name]?.getD []
    if !prev.contains key then
      byBase := byBase.insert key.name (key :: prev)
  let hasPoly := byBase.fold (init := false) fun acc _ ks => acc || ks.length ≥ 2
  if !hasPoly then return ()
  let mut adj : Std.HashMap String (List String) := {}
  for fn in p.functions do
    adj := adj.insert fn.name (coreCalls fn.body)
  for fn in p.functions do
    let start ← Instance.ofSymbol fn.name
    if (byBase[start.name]?.getD []).length ≥ 2 then
      let reach := reachableFast adj (p.functions.length + 2) {} (adj[fn.name]?.getD [])
      for name in reach.toList do
        let key ← match instMap[name]? with
          | some k => pure k
          | none => Instance.ofSymbol name
        if key.name == start.name && key != start then
          throw s!"recursive path revisits '{key.name}' with different type arguments"

private def specializeWithTypecheck [DecidableEq F]
    (check : Aiur.Program F → Except CheckError Unit)
    (hcheck : ∀ p, check p = typecheck p)
    (s : Source F) (entries : List String) (limits : Limits := {}) :
    Except String (Specialized s entries) := do
  for name in entries do s.checkEntry name
  let srcFnMap := keyedMap (·.name) s.program.functions
  let mapSet := strSet (s.program.maps.map (·.name))
  let (_, collected) ← (entries.forM (visit s srcFnMap mapSet (s.program.functions.length + 2) [])).run
    { remaining := limits.instances }
  let collectedFns := collected.functionsRev.reverse
  let names := collectedFns.flatMap fun fn =>
    ((fn.params.map Prod.snd ++ [fn.result]).flatMap coreTypeNames) ++ coreExprNames fn.body
  let enums ← collectEnums s.program [] limits.enumDepth [] (names ++ s.tables.enums.map (·.name))
  let p : Aiur.Program F := { s.tables with functions := collectedFns, enums }
  checkRecursion p
  -- Recheck after instantiation: enum layouts, pointer-free inputs, maps, and
  -- ordinary typing all belong to the existing core checker.
  match htc' : check p with
  | .error e => throw (toString e)
  | .ok () =>
      have htc : typecheck p = .ok () := by rw [← hcheck p]; exact htc'
      let cNames := callableNames p
      let pFnMap := keyedMap (·.name) p.functions
      let nameSet := strSet cNames
      let enumSet := strSet (p.enums.map (·.name))
      have hsrc : ∀ k, srcFnMap[k]? = s.program.findFunction? k := fun k =>
        keyedMap_getElem?_eq (·.name) s.program.functions k
      have hpfn : ∀ k, pFnMap[k]? = p.findFunction? k := fun k =>
        keyedMap_getElem?_eq (·.name) p.functions k
      have hnames : ∀ k, nameSet.contains k = cNames.contains k := fun k =>
        strSet_contains cNames k
      have henums : ∀ k, enumSet.contains k = (p.enums.findEnum? k).isSome := fun k =>
        enumSet_contains_eq p.enums k
      if hcall : parAll (checkCallableOne s p srcFnMap pFnMap nameSet) cNames = true then
        if hcore : parAll (checkCoreFnOne nameSet enumSet) p.functions = true then
          if henum : parAll (fun d => decide (s.program.enum? d.name = some d)) p.enums = true then
            if hclosed : p.enums.all (fun d => d.constructors.all fun c => c.fields.all (knownTypeSet enumSet)) = true then
              if hent : ∀ n ∈ entries, n ∈ cNames ∧ s.checkEntry n = .ok () ∧ Aiur.checkEntry p n = .ok () then
                have hcallAll : ∀ n ∈ cNames, checkCallableOne s p srcFnMap pFnMap nameSet n = true := by
                  rw [parAll_eq_all, List.all_eq_true] at hcall; exact hcall
                have hcoreAll : ∀ fn ∈ p.functions, checkCoreFnOne nameSet enumSet fn = true := by
                  rw [parAll_eq_all, List.all_eq_true] at hcore; exact hcore
                have henumAll : ∀ d ∈ p.enums, s.program.enum? d.name = some d := by
                  rw [parAll_eq_all, List.all_eq_true] at henum
                  intro d hd; exact of_decide_eq_true (henum d hd)
                have hclosedProp : closedEnums p.enums := by
                  simp only [List.all_eq_true] at hclosed
                  intro d hd c hc t ht
                  rw [← knownTypeSet_eq henums]
                  exact hclosed d hd c hc t ht
                have valid : Valid s p entries :=
                  ⟨htc, rfl, rfl,
                   fun n hn => (checkCallableOne_sound hsrc hpfn hnames (hcallAll n hn)).1,
                   henumAll,
                   hclosedProp,
                   fun fn hfn => checkCoreFnOne_sound hnames henums (hcoreAll fn hfn),
                   hent⟩
                have closed : SourceClosed s p :=
                  fun n hn => (checkCallableOne_sound hsrc hpfn hnames (hcallAll n hn)).2.1
                have ready : LoweringReady s p :=
                  fun n hn => (checkCallableOne_sound hsrc hpfn hnames (hcallAll n hn)).2.2.1
                have typed : TypedLowering s p :=
                  fun n hn => (checkCallableOne_sound hsrc hpfn hnames (hcallAll n hn)).2.2.2
                return ⟨p, valid, closed, ready, typed⟩
              else throw "specialization failed its structural certificate check"
            else throw "specialization failed its structural certificate check"
          else throw "specialization failed its structural certificate check"
        else throw "specialization failed its structural certificate check"
      else throw "specialization failed its structural certificate check"

def specialize [DecidableEq F] (s : Source F) (entries : List String) (limits : Limits := {}) :
    Except String (Specialized s entries) :=
  specializeWithTypecheck typecheck (fun _ => rfl) s entries limits

/-- `specialize` using an `O(N)` keyed table-row uniqueness check (`typecheckWithKey key`). -/
def specializeWithKey [DecidableEq F] (key : F → Nat) (s : Source F) (entries : List String)
    (limits : Limits := {}) : Except String (Specialized s entries) :=
  specializeWithTypecheck (typecheckWithKey key) (typecheckWithKey_eq key) s entries limits

private theorem specializeWithTypecheck_eq [DecidableEq F]
    (check : Aiur.Program F → Except CheckError Unit)
    (hcheck : ∀ p, check p = typecheck p)
    (s : Source F) (entries : List String) (limits : Limits) :
    specializeWithTypecheck check hcheck s entries limits =
      specializeWithTypecheck typecheck (fun _ => rfl) s entries limits := by
  have hfun : check = typecheck := funext hcheck
  subst hfun
  rfl

theorem specializeWithKey_eq [DecidableEq F] (key : F → Nat) (s : Source F)
    (entries : List String) (limits : Limits := {}) :
    specializeWithKey key s entries limits = specialize s entries limits :=
  specializeWithTypecheck_eq (typecheckWithKey key) (typecheckWithKey_eq key) s entries limits

def Specialized.checkEntry [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) (name : String) : Except String Unit :=
  if name ∈ entries then (Aiur.checkEntry q.program name).mapError reprStr
  else .error s!"'{name}' is not a selected entrypoint"

theorem Specialized.checkEntry_iff [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) : q.checkEntry name = .ok () ↔ name ∈ entries := by
  by_cases selected : name ∈ entries
  · have entry := (q.valid.2.2.2.2.2.2.2 name selected).2.2
    simp [Specialized.checkEntry, selected, entry, Except.mapError]
  · simp [Specialized.checkEntry, selected]

def Specialized.coreRun [Field F] [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) (name : String) (args : List (SourceValue F)) (fuel : Nat := 1000)
    (hints : HintProvider F q.program.enums := HintProvider.unavailable) : Except String (SourceValue F × Heap F) := do
  q.checkEntry name
  (Aiur.run q.program name args fuel hints).mapError reprStr

/-- A finite cache of source bodies paired with their concrete type environments.
Array operations and pointer patterns remain present in these bodies. -/
def Specialized.instances [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) : List (String × Option (SourceFunction F)) :=
  (callableNames q.program).map fun n => (n, s.program.sourceFunction? n)

def Specialized.world [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) : SourceSemantics.World F :=
  let cache := q.instances
  sourceWorld s fun n => (cache.find? (·.1 == n)).bind Prod.snd

def Specialized.run [Field F] [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) (name : String) (args : List (SourceValue F)) (fuel : Nat := 1000)
    (hints : s.HintProvider := SourceSemantics.unavailable) : Except String (SourceValue F × Heap F) := do
  q.checkEntry name
  let (types, locals, body) ← (q.world.prepare name args).mapError reprStr
  (SourceSemantics.evalFunctionWith q.world hints types locals fuel body []).mapError reprStr

def Specialized.EvalCall [Field F] [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) (name : String) (args : List (SourceValue F)) (result : SourceValue F) : Prop :=
  q.checkEntry name = .ok () ∧ ∃ heap, SourceSemantics.EvalFn q.world name args [] result heap

end Aiur.Generic
