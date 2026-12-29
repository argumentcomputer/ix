import Aiur.Inlining.Soundness
import Aiur.Generic.CoreCallInduction
import Aiur.Generic.Specialize
import Aiur.InputTypes
import Aiur.TableChecking

namespace Aiur.Inlining
open Generic

abbrev Bodies (F : Type) := List (String × Tree F)
def Bodies.body (bodies : Bodies F) (name : String) : Tree F :=
  ((bodies.find? (·.1 == name)).map Prod.snd).getD (.tuple [])
def Bodies.function (bodies : Bodies F) (f : Aiur.Function F) : Aiur.Function F :=
  { f with body := (bodies.body f.name).target }
def Bodies.program (bodies : Bodies F) (p : Aiur.Program F) (names : List String) : Aiur.Program F :=
  { p with functions := (p.functions.filter (fun f => !names.contains f.name)).map bodies.function }

/-- The certificate contains only decidable checks of finite syntax. -/
def Bodies.Valid [DecidableEq F] (b : Bodies F) (p : Aiur.Program F) (names entries : List String) : Prop :=
  let q := b.program p names
  typecheck q = .ok () ∧
  (∀ f ∈ p.functions,
    (b.body f.name).source = f.body ∧ (b.body f.name).Safe p names ∧
    (b.body f.name).checkTypes q f.params = some f.result ∧
    Engine.inScope (callableNames q) (knownType q.enums) (b.body f.name).target = true) ∧
  (∀ n ∈ entries, n ∉ names ∧ Aiur.checkEntry q n = .ok ())

instance [DecidableEq F] (b : Bodies F) (p : Aiur.Program F) (names entries : List String) :
    Decidable (b.Valid p names entries) := by unfold Bodies.Valid; infer_instance

structure Prepared [DecidableEq F] (p : Aiur.Program F) (names entries : List String) where
  bodies : Bodies F
  checked : typecheck p = .ok ()
  valid : bodies.Valid p names entries

def Prepared.program [DecidableEq F] {p : Aiur.Program F} {names entries : List String}
    (q : Prepared p names entries) : Aiur.Program F := q.bodies.program p names

/-! ## Certified Fast Inlining & Linear Tree Type Certificate -/

private def expandFast (pFnMap : Std.HashMap String (Aiur.Function F))
    (inlineSet : Std.HashSet String) (depth : Nat) (expr : Aiur.Expr F) : Except String (Tree F) := do
  match expr with
  | .literal x => return .literal x
  | .var n => return .var n
  | .tuple xs => return .tuple (← xs.mapM (expandFast pFnMap inlineSet depth))
  | .construct n c xs => return .construct n c (← xs.mapM (expandFast pFnMap inlineSet depth))
  | .project x i => return .project (← expandFast pFnMap inlineSet depth x) i
  | .store x => return .store (← expandFast pFnMap inlineSet depth x)
  | .load x => return .load (← expandFast pFnMap inlineSet depth x)
  | .hint t x channel => return .hint t (← expandFast pFnMap inlineSet depth x) channel
  | .neg x => return .neg (← expandFast pFnMap inlineSet depth x)
  | .binary op x y => return .binary op (← expandFast pFnMap inlineSet depth x) (← expandFast pFnMap inlineSet depth y)
  | .assertEq op x y => return .assertEq op (← expandFast pFnMap inlineSet depth x) (← expandFast pFnMap inlineSet depth y)
  | .ptrEq x y => return .ptrEq (← expandFast pFnMap inlineSet depth x) (← expandFast pFnMap inlineSet depth y)
  | .letValue pat x b => return .letValue pat (← expandFast pFnMap inlineSet depth x) (← expandFast pFnMap inlineSet depth b)
  | .matchValue x arms =>
      let value ← expandFast pFnMap inlineSet depth x
      let branches ← arms.mapM fun a => return (a.1, ← expandFast pFnMap inlineSet depth a.2)
      return .matchValue value branches
  | .call n xs =>
      let args ← xs.mapM (expandFast pFnMap inlineSet depth)
      if !inlineSet.contains n then return .call n args
      let some callee := pFnMap[n]? | throw s!"unknown inline function '{n}'"
      match depth with
      | 0 => throw s!"inline cycle through '{n}'"
      | depth + 1 => return .expand callee args (← expandFast pFnMap inlineSet depth callee.body)
termination_by (depth, sizeOf expr)
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private def treeSafeFast [DecidableEq F] (pFnMap : Std.HashMap String (Aiur.Function F))
    (inlineSet : Std.HashSet String) : Tree F → Bool
  | .literal _ | .var _ => true
  | .tuple xs | .construct _ _ xs => (xs.map (treeSafeFast pFnMap inlineSet)).all id
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x => treeSafeFast pFnMap inlineSet x
  | .binary _ x y | .assertEq _ x y | .ptrEq x y | .letValue _ x y =>
      treeSafeFast pFnMap inlineSet x && treeSafeFast pFnMap inlineSet y
  | .call n xs => !inlineSet.contains n && (xs.map (treeSafeFast pFnMap inlineSet)).all id
  | .expand f xs b =>
      decide (pFnMap[f.name]? = some f) && inlineSet.contains f.name &&
      decide (b.source = f.body) && hasScope (f.params.map Prod.fst) b.target &&
      treeSafeFast pFnMap inlineSet b && (xs.map (treeSafeFast pFnMap inlineSet)).all id
  | .matchValue x arms =>
      treeSafeFast pFnMap inlineSet x && (arms.map fun a => treeSafeFast pFnMap inlineSet a.2).all id
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private theorem treeSafeFast_eq [DecidableEq F] {p : Aiur.Program F} {names : List String}
    {pFnMap : Std.HashMap String (Aiur.Function F)} {inlineSet : Std.HashSet String}
    (hfn : ∀ k, pFnMap[k]? = p.findFunction? k)
    (hnm : ∀ k, inlineSet.contains k = names.contains k)
    (t : Tree F) :
    treeSafeFast pFnMap inlineSet t = t.safe p names := by
  cases t with
  | literal _ | var _ => simp only [treeSafeFast, Tree.safe]
  | tuple xs | construct _ _ xs =>
      simp only [treeSafeFast, Tree.safe]
      congr 1
      refine List.map_congr_left fun x hx => treeSafeFast_eq hfn hnm x
  | project x _ | store x | load x | hint _ x _ | neg x =>
      simp only [treeSafeFast, Tree.safe]
      exact treeSafeFast_eq hfn hnm x
  | binary _ x y | assertEq _ x y | ptrEq x y | letValue _ x y =>
      simp only [treeSafeFast, Tree.safe]
      rw [treeSafeFast_eq hfn hnm x, treeSafeFast_eq hfn hnm y]
  | call n xs =>
      simp only [treeSafeFast, Tree.safe, hnm n]
      have hnot : (!names.contains n) = decide (n ∉ names) := by
        by_cases h : n ∈ names <;> simp [h]
      rw [hnot]
      congr 2
      refine List.map_congr_left fun x hx => treeSafeFast_eq hfn hnm x
  | expand f xs b =>
      simp only [treeSafeFast, Tree.safe, hfn f.name, hnm f.name]
      have hmem : names.contains f.name = decide (f.name ∈ names) := by
        by_cases h : f.name ∈ names <;> simp [h]
      rw [hmem, treeSafeFast_eq hfn hnm b]
      congr 2
      refine List.map_congr_left fun x hx => treeSafeFast_eq hfn hnm x
  | matchValue x arms =>
      simp only [treeSafeFast, Tree.safe]
      rw [treeSafeFast_eq hfn hnm x]
      congr 2
      refine List.map_congr_left fun a ha => treeSafeFast_eq hfn hnm a.2
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private theorem forIn_zip_self_ok {α ε : Type} (xs : List α)
    (f : α × α → PUnit → Except ε (ForInStep PUnit))
    (hf : ∀ a, f (a, a) () = .ok (.yield ())) :
    forIn (xs.zip xs) PUnit.unit f = .ok () := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.zip_cons_cons, List.forIn_cons, hf, bind, Except.bind, pure, Except.pure]
      exact ih

private theorem except_toOption_eq_some {ε α : Type} {e : Except ε α} {a : α}
    (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => cases h
  | ok v => cases h; rfl

mutual
  /-- Single-pass O(S) bottom-up type verifier for `Tree F` with O(1) `sigMap`
  lookups, avoiding `Tree.checkTypes`'s quadratic re-inference of every subtree. -/
  private def checkTypesLinear (q : Aiur.Program F) (sigMap : Std.HashMap String Signature)
      (locals : List (String × Aiur.Ty)) (tree : Tree F) : Option Aiur.Ty :=
    match tree with
    | .literal _ => some .field
    | .var n => (locals.find? (·.1 == n)).map Prod.snd
    | .tuple xs => (checkTypesLinearList q sigMap locals xs).map .tuple
    | .construct n c xs => do
        let defn ← q.enums.findConstructor? n c
        if xs.length != defn.fields.length then none
        let ts ← checkTypesLinearList q sigMap locals xs
        if ts != defn.fields then none
        some (.enum n)
    | .project x i => do
        let .tuple ts ← checkTypesLinear q sigMap locals x | none
        ts[i]?
    | .letValue p x b => do
        let tx ← checkTypesLinear q sigMap locals x
        let bs ← (checkPattern q.enums "$inline" p tx).toOption
        checkTypesLinear q sigMap (bs ++ locals) b
    | .store x => (checkTypesLinear q sigMap locals x).map .ptr
    | .load x => do
        let .ptr t ← checkTypesLinear q sigMap locals x | none
        some t
    | .hint t x _ => do
        let tk ← checkTypesLinear q sigMap locals x
        if !tk.pointerFree q.enums then none
        (checkHintType q.enums "$inline" t).toOption
    | .neg x => do
        let .field ← checkTypesLinear q sigMap locals x | none
        some .field
    | .binary _ x y => do
        let .field ← checkTypesLinear q sigMap locals x | none
        let .field ← checkTypesLinear q sigMap locals y | none
        some .field
    | .assertEq _ x y => do
        let tx ← checkTypesLinear q sigMap locals x
        let ty ← checkTypesLinear q sigMap locals y
        if tx != ty || !tx.pointerFree q.enums then none
        some (.tuple [])
    | .ptrEq x y => do
        let .ptr tx ← checkTypesLinear q sigMap locals x | none
        let ty ← checkTypesLinear q sigMap locals y
        if ty != .ptr tx then none
        some .field
    | .call n xs => do
        let fn ← sigMap[n]?
        if fn.params.length != xs.length then none
        let ts ← checkTypesLinearList q sigMap locals xs
        if ts != fn.params.map Prod.snd then none
        some fn.result
    | .expand f xs b => do
        let ts ← checkTypesLinearList q sigMap locals xs
        if ts != f.params.map Prod.snd then none
        let _ ← checkTypesLinear q sigMap f.params b
        (inferTypeFast q sigMap "$inline" locals (Tree.expand f xs b).target).toOption
    | .matchValue x arms => do
        let tx ← checkTypesLinear q sigMap locals x
        match arms with
        | [] => none
        | (pat, body) :: rest => do
            let bs ← (checkPattern q.enums "$inline" pat tx).toOption
            let res ← checkTypesLinear q sigMap (bs ++ locals) body
            let _ ← checkTypesLinearArms q sigMap locals tx res rest
            some res
  termination_by sizeOf tree

  private def checkTypesLinearList (q : Aiur.Program F) (sigMap : Std.HashMap String Signature)
      (locals : List (String × Aiur.Ty)) (trees : List (Tree F)) : Option (List Aiur.Ty) :=
    match trees with
    | [] => some []
    | t :: rest => do
        let ty ← checkTypesLinear q sigMap locals t
        let tys ← checkTypesLinearList q sigMap locals rest
        some (ty :: tys)
  termination_by sizeOf trees

  private def checkTypesLinearArms (q : Aiur.Program F) (sigMap : Std.HashMap String Signature)
      (locals : List (String × Aiur.Ty)) (scrutinee res : Aiur.Ty)
      (arms : List (Aiur.Pattern F × Tree F)) : Option (List Aiur.Ty) :=
    match arms with
    | [] => some []
    | (pat, body) :: rest => do
        let bs ← (checkPattern q.enums "$inline" pat scrutinee).toOption
        let r ← checkTypesLinear q sigMap (bs ++ locals) body
        if r != res then none
        let rs ← checkTypesLinearArms q sigMap locals scrutinee res rest
        some (r :: rs)
  termination_by sizeOf arms
end

mutual
  private theorem checkTypesLinear_sound {q : Aiur.Program F} {sigMap : Std.HashMap String Signature}
      (hsig : ∀ k, sigMap[k]? = q.findSignature? k)
      (locals : List (String × Aiur.Ty)) (tree : Tree F) {ty : Aiur.Ty}
      (h : checkTypesLinear q sigMap locals tree = some ty) :
      inferType q "$inline" locals tree.target = .ok ty ∧ tree.checkTypes q locals = some ty := by
    cases tree with
    | literal v =>
        simp only [checkTypesLinear, Option.some.injEq] at h
        subst h
        simp [Tree.target, Tree.checkTypes, inferType, pure, Except.pure, Except.toOption]
    | var n =>
        simp only [checkTypesLinear] at h
        cases hloc : locals.find? (·.1 == n) with
        | none => simp [hloc] at h
        | some p =>
            rcases p with ⟨k, t⟩
            simp only [hloc, Option.map_some, Option.some.injEq] at h
            subst h
            simp [Tree.target, Tree.checkTypes, inferType, hloc, pure, Except.pure, Except.toOption]
    | tuple xs =>
        simp only [checkTypesLinear] at h
        cases hxs : checkTypesLinearList q sigMap locals xs with
        | none => simp [hxs] at h
        | some ts =>
            simp only [hxs, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hinf, hchk⟩ := checkTypesLinearList_sound hsig locals xs hxs
            have hinfT : inferType q "$inline" locals (Tree.tuple xs).target = .ok (.tuple ts) := by
              simp [Tree.target, inferType, hinf, bind, Except.bind, pure, Except.pure]
            exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchk, Except.toOption]⟩
    | construct n c xs =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hdef : q.enums.findConstructor? n c with
        | none => simp [hdef] at h
        | some defn =>
            simp only [hdef] at h
            by_cases hlen : (xs.length != defn.fields.length) = true
            · simp [hlen] at h
            · simp [hlen] at h
              cases hxs : checkTypesLinearList q sigMap locals xs with
              | none => simp [hxs] at h
              | some ts =>
                  simp [hxs] at h
                  rcases h with ⟨htsEq, rfl⟩
                  subst htsEq
                  obtain ⟨hinf, hchk⟩ := checkTypesLinearList_sound hsig locals xs hxs
                  have hlen' : xs.length = defn.fields.length := by simpa using hlen
                  have hinfT : inferType q "$inline" locals (Tree.construct n c xs).target = .ok (.enum n) := by
                    simp only [Tree.target, inferType, hdef, List.length_map, hlen', bne_self_eq_false,
                      Bool.false_eq_true, ↓reduceIte, hinf, bind, Except.bind, pure, Except.pure]
                    rw [forIn_zip_self_ok _ _ (fun a => by simp [requireType])]
                  exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchk, Except.toOption]⟩
    | project x i =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases tx with
            | field | ptr _ | enum _ => simp at h
            | tuple ts =>
                obtain ⟨hinf, hchk⟩ := checkTypesLinear_sound hsig locals x hx
                have hinfT : inferType q "$inline" locals (Tree.project x i).target = .ok ty := by
                  simp [Tree.target, inferType, hinf, h, bind, Except.bind, pure, Except.pure]
                exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchk, Except.toOption]⟩
    | letValue p x b =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases hpat : (checkPattern q.enums "$inline" p tx).toOption with
            | none => simp [hpat] at h
            | some bs =>
                simp only [hpat] at h
                obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                obtain ⟨hinfB, hchkB⟩ := checkTypesLinear_sound hsig (bs ++ locals) b h
                have hpatOk := except_toOption_eq_some hpat
                have hinfT : inferType q "$inline" locals (Tree.letValue p x b).target = .ok ty := by
                  simp [Tree.target, inferType, hinfX, hpatOk, hinfB, bind, Except.bind]
                exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, hpatOk, hchkB, Except.toOption]⟩
    | store x =>
        simp only [checkTypesLinear] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
            have hinfT : inferType q "$inline" locals (Tree.store x).target = .ok (.ptr tx) := by
              simp [Tree.target, inferType, hinfX, bind, Except.bind, pure, Except.pure]
            exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, Except.toOption]⟩
    | load x =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases tx with
            | field | tuple _ | enum _ => simp at h
            | ptr t =>
                simp only [Option.some.injEq] at h
                subst h
                obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                have hinfT : inferType q "$inline" locals (Tree.load x).target = .ok t := by
                  simp [Tree.target, inferType, hinfX, bind, Except.bind, pure, Except.pure]
                exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, Except.toOption]⟩
    | hint t x ch =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tk =>
            simp only [hx] at h
            cases hpf : tk.pointerFree q.enums with
            | false => simp [hpf] at h
            | true =>
                simp only [hpf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                have hhtOk := except_toOption_eq_some h
                obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                have hinfT : inferType q "$inline" locals (Tree.hint t x ch).target = .ok ty := by
                  simp [Tree.target, inferType, hinfX, requirePointerFree, hpf, hhtOk, bind, Except.bind]
                exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, Except.toOption]⟩
    | neg x =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases tx with
            | ptr _ | tuple _ | enum _ => simp at h
            | field =>
                simp only [Option.some.injEq] at h
                subst h
                obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                have hinfT : inferType q "$inline" locals (Tree.neg x).target = .ok .field := by
                  simp [Tree.target, inferType, hinfX, requireType, bind, Except.bind, pure, Except.pure]
                exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, Except.toOption]⟩
    | binary op x y =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases tx with
            | ptr _ | tuple _ | enum _ => simp at h
            | field =>
                cases hy : checkTypesLinear q sigMap locals y with
                | none => simp [hy] at h
                | some ty' =>
                    simp only [hy] at h
                    cases ty' with
                    | ptr _ | tuple _ | enum _ => simp at h
                    | field =>
                        simp only [Option.some.injEq] at h
                        subst h
                        obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                        obtain ⟨hinfY, hchkY⟩ := checkTypesLinear_sound hsig locals y hy
                        have hinfT : inferType q "$inline" locals (Tree.binary op x y).target = .ok .field := by
                          simp [Tree.target, inferType, hinfX, hinfY, requireType, bind, Except.bind, pure, Except.pure]
                        exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, hchkY, Except.toOption]⟩
    | assertEq op x y =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases hy : checkTypesLinear q sigMap locals y with
            | none => simp [hy] at h
            | some ty' =>
                simp only [hy] at h
                by_cases hcond : ((tx != ty') || !tx.pointerFree q.enums) = true
                · simp [hcond] at h
                · simp [hcond] at h
                  subst h
                  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or, not_ne_iff] at hcond
                  obtain ⟨rfl, hpf⟩ := hcond
                  have hpfTrue : tx.pointerFree q.enums = true := by
                    cases h : tx.pointerFree q.enums <;> simp_all
                  obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                  obtain ⟨hinfY, hchkY⟩ := checkTypesLinear_sound hsig locals y hy
                  have hinfT : inferType q "$inline" locals (Tree.assertEq op x y).target = .ok (.tuple []) := by
                    simp [Tree.target, inferType, hinfX, hinfY, requireType, hpfTrue,
                      bind, Except.bind, pure, Except.pure]
                  exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, hchkY, Except.toOption]⟩
    | ptrEq x y =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases tx with
            | field | tuple _ | enum _ => simp at h
            | ptr t =>
                cases hy : checkTypesLinear q sigMap locals y with
                | none => simp [hy] at h
                | some ty' =>
                    simp only [hy] at h
                    by_cases hne : (ty' != .ptr t) = true
                    · simp [hne] at h
                    · simp [hne] at h
                      subst h
                      have htyEq : ty' = .ptr t := by simpa using hne
                      subst htyEq
                      obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                      obtain ⟨hinfY, hchkY⟩ := checkTypesLinear_sound hsig locals y hy
                      have hinfT : inferType q "$inline" locals (Tree.ptrEq x y).target = .ok .field := by
                        simp [Tree.target, inferType, hinfX, hinfY, requireType,
                          bind, Except.bind, pure, Except.pure]
                      exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchkX, hchkY, Except.toOption]⟩
    | call n xs =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hfn : sigMap[n]? with
        | none => simp [hfn] at h
        | some fn =>
            simp only [hfn] at h
            by_cases hlen : (fn.params.length != xs.length) = true
            · simp [hlen] at h
            · simp [hlen] at h
              cases hxs : checkTypesLinearList q sigMap locals xs with
              | none => simp [hxs] at h
              | some ts =>
                  simp [hxs] at h
                  rcases h with ⟨htsEq, rfl⟩
                  obtain ⟨hinf, hchk⟩ := checkTypesLinearList_sound hsig locals xs hxs
                  have hfnQ : q.findSignature? n = some fn := by rw [← hsig n, hfn]
                  have hlen' : fn.params.length = xs.length := by simpa using hlen
                  have hinfT : inferType q "$inline" locals (Tree.call n xs).target = .ok fn.result := by
                    simp only [Tree.target, inferType, hfnQ, List.length_map, hlen', bne_self_eq_false,
                      Bool.false_eq_true, ↓reduceIte, hinf, htsEq, bind, Except.bind, pure, Except.pure]
                    rw [forIn_zip_self_ok _ _ (fun a => by simp [requireType])]
                  exact ⟨hinfT, by simp [Tree.checkTypes, hinfT, hchk, Except.toOption]⟩
    | expand f xs b =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hxs : checkTypesLinearList q sigMap locals xs with
        | none => simp [hxs] at h
        | some ts =>
            simp only [hxs] at h
            by_cases hts : (ts != f.params.map Prod.snd) = true
            · simp [hts] at h
            · simp only [hts, ↓reduceIte] at h
              cases hb : checkTypesLinear q sigMap f.params b with
              | none => simp [hb] at h
              | some tb =>
                  simp only [hb] at h
                  have htsEq : ts = f.params.map Prod.snd := by simpa using hts
                  obtain ⟨_, hchkXs⟩ := checkTypesLinearList_sound hsig locals xs hxs
                  obtain ⟨_, hchkB⟩ := checkTypesLinear_sound hsig f.params b hb
                  have hinfFast := except_toOption_eq_some h
                  rw [inferTypeFast_eq hsig] at hinfFast
                  refine ⟨hinfFast, ?_⟩
                  simp [Tree.checkTypes, hinfFast, hchkXs, htsEq, hchkB, Except.toOption]
    | matchValue x arms =>
        simp only [checkTypesLinear, bind, Option.bind] at h
        cases hx : checkTypesLinear q sigMap locals x with
        | none => simp [hx] at h
        | some tx =>
            simp only [hx] at h
            cases arms with
            | nil => simp at h
            | cons arm rest =>
                cases arm with
                | mk pat body =>
                    cases hpat : (checkPattern q.enums "$inline" pat tx).toOption with
                    | none => simp [hpat] at h
                    | some bs =>
                        simp only [hpat] at h
                        cases hbody : checkTypesLinear q sigMap (bs ++ locals) body with
                        | none => simp [hbody] at h
                        | some res =>
                            simp only [hbody] at h
                            cases hrest : checkTypesLinearArms q sigMap locals tx res rest with
                            | none => simp [hrest] at h
                            | some rts =>
                                simp only [hrest, Option.some.injEq] at h
                                subst h
                                obtain ⟨hinfX, hchkX⟩ := checkTypesLinear_sound hsig locals x hx
                                obtain ⟨hinfB, hchkB⟩ := checkTypesLinear_sound hsig (bs ++ locals) body hbody
                                obtain ⟨hinfR, hchkR⟩ := checkTypesLinearArms_sound hsig locals tx res rest hrest
                                have hpatOk := except_toOption_eq_some hpat
                                have hinfT : inferType q "$inline" locals (Tree.matchValue x ((pat, body) :: rest)).target = .ok res := by
                                  simp [Tree.target, inferType, hinfX, hpatOk, hinfB, hinfR,
                                    bind, Except.bind, pure, Except.pure]
                                have hchkArms : (((pat, body) :: rest).mapM fun (a : Aiur.Pattern F × Tree F) => do
                                    let bs ← (checkPattern q.enums "$inline" a.1 tx).toOption
                                    a.2.checkTypes q (bs ++ locals)) = some (res :: rts) := by
                                  rw [List.mapM_cons, hchkR]
                                  simp only [hpat, hchkB, bind, Option.bind, pure]
                                refine ⟨hinfT, ?_⟩
                                have hto : (Except.ok res : Except CheckError Aiur.Ty).toOption = some res := rfl
                                unfold Tree.checkTypes
                                rw [hinfT, hto]
                                change Option.map (fun _ => res) (Option.bind (x.checkTypes q locals) fun tx' =>
                                  Option.bind (((pat, body) :: rest).mapM fun (a : Aiur.Pattern F × Tree F) => do
                                    let bs ← (checkPattern q.enums "$inline" a.1 tx').toOption
                                    a.2.checkTypes q (bs ++ locals)) fun _ => some ()) = some res
                                rw [hchkX, Option.bind_some, hchkArms]
                                rfl
  termination_by sizeOf tree

  private theorem checkTypesLinearList_sound {q : Aiur.Program F} {sigMap : Std.HashMap String Signature}
      (hsig : ∀ k, sigMap[k]? = q.findSignature? k)
      (locals : List (String × Aiur.Ty)) (trees : List (Tree F)) {ts : List Aiur.Ty}
      (h : checkTypesLinearList q sigMap locals trees = some ts) :
      inferTypes q "$inline" locals (trees.map Tree.target) = .ok ts ∧
      trees.mapM (Tree.checkTypes q locals) = some ts := by
    cases trees with
    | nil =>
        simp only [checkTypesLinearList, Option.some.injEq] at h
        subst h
        simp [inferTypes, pure, Except.pure]
    | cons t rest =>
        simp only [checkTypesLinearList, bind, Option.bind] at h
        cases ht : checkTypesLinear q sigMap locals t with
        | none => simp [ht] at h
        | some ty =>
            simp only [ht] at h
            cases hrest : checkTypesLinearList q sigMap locals rest with
            | none => simp [hrest] at h
            | some tys =>
                simp only [hrest, Option.some.injEq] at h
                subst h
                obtain ⟨hinfT, hchkT⟩ := checkTypesLinear_sound hsig locals t ht
                obtain ⟨hinfR, hchkR⟩ := checkTypesLinearList_sound hsig locals rest hrest
                exact ⟨by simp [inferTypes, hinfT, hinfR, bind, Except.bind, pure, Except.pure],
                  by simp [hchkT, hchkR, bind, Option.bind]⟩
  termination_by sizeOf trees

  private theorem checkTypesLinearArms_sound {q : Aiur.Program F} {sigMap : Std.HashMap String Signature}
      (hsig : ∀ k, sigMap[k]? = q.findSignature? k)
      (locals : List (String × Aiur.Ty)) (scrutinee res : Aiur.Ty)
      (arms : List (Aiur.Pattern F × Tree F)) {rts : List Aiur.Ty}
      (h : checkTypesLinearArms q sigMap locals scrutinee res arms = some rts) :
      checkArms q "$inline" locals scrutinee res (arms.map fun a => (a.1, a.2.target)) = .ok () ∧
      (arms.mapM fun (a : Aiur.Pattern F × Tree F) => do
        let bs ← (checkPattern q.enums "$inline" a.1 scrutinee).toOption
        a.2.checkTypes q (bs ++ locals)) = some rts := by
    cases arms with
    | nil =>
        simp only [checkTypesLinearArms, Option.some.injEq] at h
        subst h
        simp [checkArms, pure, Except.pure]
    | cons arm rest =>
        cases arm with
        | mk pat body =>
            simp only [checkTypesLinearArms, bind, Option.bind] at h
            cases hpat : (checkPattern q.enums "$inline" pat scrutinee).toOption with
            | none => simp [hpat] at h
            | some bs =>
                simp only [hpat] at h
                cases hbody : checkTypesLinear q sigMap (bs ++ locals) body with
                | none => simp [hbody] at h
                | some r =>
                    simp only [hbody] at h
                    by_cases hne : (r != res) = true
                    · simp [hne] at h
                    · simp [hne] at h
                      cases hrest : checkTypesLinearArms q sigMap locals scrutinee res rest with
                      | none => simp [hrest] at h
                      | some rs =>
                          simp [hrest] at h
                          subst h
                          have hrEq : r = res := by simpa using hne
                          subst hrEq
                          obtain ⟨hinfB, hchkB⟩ := checkTypesLinear_sound hsig (bs ++ locals) body hbody
                          obtain ⟨hinfR, hchkR⟩ := checkTypesLinearArms_sound hsig locals scrutinee r rest hrest
                          have hpatOk := except_toOption_eq_some hpat
                          exact ⟨by simp [checkArms, hpatOk, hinfB, requireType, hinfR,
                              bind, Except.bind, pure, Except.pure],
                            by rw [List.mapM_cons, hchkR]; simp only [hpat, hchkB, bind, Option.bind, pure]⟩
  termination_by sizeOf arms
end

private def checkBodyOne [DecidableEq F] (q : Aiur.Program F)
    (pFnMap : Std.HashMap String (Aiur.Function F))
    (inlineSet : Std.HashSet String)
    (bodiesMap : Std.HashMap String (String × Tree F))
    (qSigMap : Std.HashMap String Signature)
    (qNameSet qEnumSet : Std.HashSet String)
    (f : Aiur.Function F) : Bool :=
  let t := ((bodiesMap[f.name]?).map Prod.snd).getD (.tuple [])
  decide (t.source = f.body) &&
  treeSafeFast pFnMap inlineSet t &&
  decide (checkTypesLinear q qSigMap f.params t = some f.result) &&
  engineInScopeSet qNameSet (knownTypeSet qEnumSet) t.target

private theorem checkBodyOne_sound [DecidableEq F] {p q : Aiur.Program F} {names : List String}
    {bodies : Bodies F}
    {pFnMap : Std.HashMap String (Aiur.Function F)}
    {inlineSet : Std.HashSet String}
    {bodiesMap : Std.HashMap String (String × Tree F)}
    {qSigMap : Std.HashMap String Signature}
    {qNameSet qEnumSet : Std.HashSet String}
    (hpfn : ∀ k, pFnMap[k]? = p.findFunction? k)
    (hinline : ∀ k, inlineSet.contains k = names.contains k)
    (hbody : ∀ n, ((bodiesMap[n]?).map Prod.snd).getD (.tuple []) = bodies.body n)
    (hqsig : ∀ k, qSigMap[k]? = q.findSignature? k)
    (hqnames : ∀ k, qNameSet.contains k = (callableNames q).contains k)
    (hqenums : ∀ k, qEnumSet.contains k = (q.enums.findEnum? k).isSome)
    {f : Aiur.Function F}
    (hchk : checkBodyOne q pFnMap inlineSet bodiesMap qSigMap qNameSet qEnumSet f = true) :
    (bodies.body f.name).source = f.body ∧ (bodies.body f.name).Safe p names ∧
    (bodies.body f.name).checkTypes q f.params = some f.result ∧
    Engine.inScope (callableNames q) (knownType q.enums) (bodies.body f.name).target = true := by
  unfold checkBodyOne at hchk
  simp only [hbody, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hsrc, hsafe⟩, hty⟩, hscope⟩ := hchk
  refine ⟨hsrc, ?_, ?_, ?_⟩
  · rw [treeSafeFast_eq hpfn hinline] at hsafe
    exact (Tree.safe_iff p names _).mp hsafe
  · exact (checkTypesLinear_sound hqsig f.params _ hty).2
  · rw [← engineInScopeSet_eq hqnames (knownTypeSet_eq hqenums)]
    exact hscope

/-- Certified inlining reusing an already-proved `typecheck p = .ok ()` without
re-checking tables or re-typechecking unchanged declarations. -/
@[nospecialize] def prepareChecked [DecidableEq F] (p : Aiur.Program F) (checked : typecheck p = .ok ())
    (names entries : List String) : Except String (Prepared p names entries) := do
  let inlineSet := strSet names
  for n in entries do
    if inlineSet.contains n then throw s!"inline function '{n}' cannot be an entrypoint"
  let pFnMap := keyedMap (·.name) p.functions
  let tasks := p.functions.map fun f =>
    Task.spawn (prio := .default) fun _ => do
      let tree ← expandFast pFnMap inlineSet (p.functions.length + 1) f.body
      return (f.name, tree)
  let bodies : Bodies F ← tasks.mapM (·.get)
  let bodiesMap := keyedMap Prod.fst bodies
  let q : Aiur.Program F :=
    { p with functions := (p.functions.filter (fun f => !inlineSet.contains f.name)).map fun f =>
        { f with body := (((bodiesMap[f.name]?).map Prod.snd).getD (.tuple [])).target } }
  have hpfn : ∀ k, pFnMap[k]? = p.findFunction? k := keyedMap_getElem?_eq (·.name) p.functions
  have hinline : ∀ k, inlineSet.contains k = names.contains k := strSet_contains names
  have hbody : ∀ n, ((bodiesMap[n]?).map Prod.snd).getD (.tuple []) = bodies.body n := fun n => by
    unfold Bodies.body; rw [keyedMap_getElem?_eq]
  have hq : q = bodies.program p names := by
    unfold Bodies.program Bodies.function
    dsimp only [q]
    congr 1
    have hfilt : (p.functions.filter fun f => !inlineSet.contains f.name) =
        (p.functions.filter fun f => !names.contains f.name) := by
      congr 1; funext f; rw [hinline]
    rw [hfilt]
    refine List.map_congr_left fun f _ => ?_
    rw [hbody]
  match hdup : findDuplicate (q.functions.map (·.name) ++ q.maps.map (·.name)) [] with
  | some dup => throw (toString (CheckError.duplicateFunction dup))
  | none =>
      let qSigMap := signatureMap q
      match hfns : parFor (checkFunctionFast q qSigMap) q.functions with
      | .error e => throw (toString e)
      | .ok () =>
          have htcQ : typecheck q = .ok () :=
            typecheck_of_same_tables checked rfl rfl rfl hdup hfns
          let cNames := callableNames q
          let qNameSet := strSet cNames
          let qEnumSet := strSet (q.enums.map (·.name))
          have hqsig : ∀ k, qSigMap[k]? = q.findSignature? k := signatureMap_getElem?_eq q
          have hqnames : ∀ k, qNameSet.contains k = cNames.contains k := strSet_contains cNames
          have hqenums : ∀ k, qEnumSet.contains k = (q.enums.findEnum? k).isSome := enumSet_contains_eq q.enums
          if hbodies : parAll (checkBodyOne q pFnMap inlineSet bodiesMap qSigMap qNameSet qEnumSet) p.functions = true then
            if hent : ∀ n ∈ entries, n ∉ names ∧ Aiur.checkEntry q n = .ok () then
              have hbodiesAll : ∀ f ∈ p.functions,
                  checkBodyOne q pFnMap inlineSet bodiesMap qSigMap qNameSet qEnumSet f = true := by
                rw [parAll_eq_all, List.all_eq_true] at hbodies; exact hbodies
              have valid : bodies.Valid p names entries := by
                unfold Bodies.Valid
                rw [← hq]
                exact ⟨htcQ,
                  fun f hf => checkBodyOne_sound hpfn hinline hbody hqsig hqnames hqenums (hbodiesAll f hf),
                  hent⟩
              return ⟨bodies, checked, valid⟩
            else throw "inlining failed its structural certificate check"
          else throw "inlining failed its structural certificate check"

@[nospecialize] def prepare [DecidableEq F] (p : Aiur.Program F) (names entries : List String) :
    Except String (Prepared p names entries) := do
  if checked : typecheck p = .ok () then
    prepareChecked p checked names entries
  else throw "inlining requires a typechecked program"

@[simp] theorem Prepared.enums [DecidableEq F] {p : Aiur.Program F} (q : Prepared p names entries) : q.program.enums = p.enums := rfl

theorem Prepared.program_ptrEqFree [DecidableEq F] {p : Aiur.Program F}
    (q : Prepared p names entries) (hp : p.ptrEqFree = true) : q.program.ptrEqFree = true := by
  simp only [Prepared.program, Bodies.program, Aiur.Program.ptrEqFree, List.map_map,
    List.all_map, List.all_eq_true, Function.comp_def, id_eq, List.mem_filter, Bodies.function]
  intro f ⟨hf, _⟩
  have hfbody : f.body.ptrEqFree = true := by
    simp only [Aiur.Program.ptrEqFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hp
    exact hp f hf
  obtain ⟨hsrc, hsafe, _, _⟩ := q.valid.2.1 f hf
  exact Tree.target_ptrEqFree hp (q.bodies.body f.name) hsafe (hsrc.symm ▸ hfbody)

theorem Bodies.findFunction (b : Bodies F) (p : Aiur.Program F) (names : List String) (n : String) :
    (b.program p names).findFunction? n =
      if n ∈ names then none else (p.findFunction? n).map b.function := by
  simp only [Bodies.program,Aiur.Program.findFunction?,List.find?_map,List.find?_filter,
    Function.comp_def,Bodies.function]
  by_cases member : n ∈ names
  · rw [if_pos member]
    have absent : p.functions.find? (fun f => decide ((!names.contains f.name) = true ∧ (f.name == n) = true)) = none := by
      apply List.find?_eq_none.mpr
      intro f _
      by_cases named : f.name = n <;> simp [named,member]
    rw [absent]
    rfl
  · rw [if_neg member]
    have predicate : (fun f : Aiur.Function F => decide ((!names.contains f.name) = true ∧ (f.name == n) = true)) =
        (fun f => f.name == n) := by
      funext f
      by_cases named : f.name = n <;> simp [named,member]
    rw [predicate]

theorem function_name {p : Aiur.Program F} (found : p.findFunction? n = some f) : f.name = n := by
  simpa [Aiur.Program.findFunction?] using List.find?_some found

def constantTree : Constant F → Tree F
  | .field x => .literal x
  | .ptr _ a => nomatch a
  | .tuple xs => .tuple (xs.map constantTree)
  | .construct n c xs => .construct n c (xs.map constantTree)
termination_by v => sizeOf v

theorem constantTree_source (v : Constant F) : (constantTree v).source = v.toExpr := by
  cases v with
  | field => simp [constantTree,Tree.source,Constant.toExpr]
  | ptr _ a => exact Empty.elim a
  | tuple xs | construct n c xs =>
      simp only [constantTree,Tree.source,Constant.toExpr,List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => constantTree_source x
termination_by sizeOf v

theorem constantTree_target (v : Constant F) : (constantTree v).target = v.toExpr := by
  cases v with
  | field => simp [constantTree,Tree.target,Constant.toExpr]
  | ptr _ a => exact Empty.elim a
  | tuple xs | construct n c xs =>
      simp only [constantTree,Tree.target,Constant.toExpr,List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => constantTree_target x
termination_by sizeOf v

theorem constantTree_safe (v : Constant F) : (constantTree v).Safe p names := by
  cases v with
  | field => simp [constantTree,Tree.Safe]
  | ptr _ a => exact Empty.elim a
  | tuple xs | construct n c xs =>
      simp only [constantTree,Tree.Safe,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
      intro x hx
      exact constantTree_safe x
termination_by sizeOf v

theorem constant_scope (v : Constant F) : Engine.inScope names hintType v.toExpr = true := by
  cases v with
  | field => simp [Constant.toExpr,Engine.inScope]
  | ptr _ a => exact Empty.elim a
  | tuple xs | construct n c xs =>
      simp only [Constant.toExpr,Engine.inScope,List.all_map,List.all_eq_true,Function.comp_def,id_eq]
      intro x hx
      exact constant_scope x
termination_by sizeOf v

variable [Field F] [DecidableEq F] {p : Aiur.Program F} {names entries : List String}

omit [Field F] in
@[simp] theorem Prepared.lookupMap (q : Prepared p names entries) (n : String) (args : List (SourceValue F)) :
    lookupMap q.program n args = lookupMap p n args := rfl

omit [Field F] in
theorem Prepared.forward (q : Prepared p names entries) : ForwardCalls p q.program names := by
  intro n retained args ls body prepared
  rcases prepareCall_spec prepared with ⟨f,found,types,formed,rfl,rfl⟩ | ⟨v,absent,looked,rfl,rfl⟩
  · have named := function_name found
    have cert := q.valid.2.1 f (List.mem_of_find?_eq_some found)
    refine ⟨q.bodies.body f.name,cert.1,cert.2.1,?_⟩
    have found' : q.program.findFunction? n = some (q.bodies.function f) := by
      simp only [Prepared.program,Bodies.findFunction,if_neg retained,found,Option.map_some]
    exact prepareCall_of_types found' types formed
  · refine ⟨constantTree v,constantTree_source v,constantTree_safe v,?_⟩
    rw [constantTree_target]
    exact prepareCall_map (by simp [Prepared.program,Bodies.findFunction,absent]) (by simpa using looked)

theorem Prepared.complete (q : Prepared p names entries) (retained : name ∉ names)
    (evaluated : Aiur.EvalFn p name args before result after) :
    Aiur.EvalFn q.program name args before result after := by
  cases Engine.core_iff.mpr evaluated with
  | intro prepared body =>
      obtain ⟨tree,source,safe,prepared'⟩ := q.forward name retained _ _ _ prepared
      exact .intro prepared' ((completeExpr (p := p) (q := q.program) rfl q.forward body tree source safe).toCore)

omit [Field F] in
/-- Retained target functions have the original calling convention and the
certified expanded body. Static maps are unchanged. -/
theorem Prepared.backward (q : Prepared p names entries) {args : List (SourceValue F)}
    (prepared : prepareCall q.program n args = .ok (ls,expr)) :
    (∃ f, p.findFunction? n = some f ∧
      f.params.map Prod.snd = args.map Value.type ∧
      (∀ arg ∈ args, arg.wellFormed p.enums = true) ∧
      ls = (f.params.map Prod.fst).zip args ∧ expr = (q.bodies.body f.name).target) ∨
    (∃ v : Constant F, prepareCall p n args = .ok ([],v.toExpr) ∧ ls = [] ∧ expr = v.toExpr) := by
  rcases prepareCall_spec prepared with ⟨g,found,types,formed,rfl,rfl⟩ | ⟨v,absent,looked,rfl,rfl⟩
  · left
    rw [Prepared.program,Bodies.findFunction] at found
    split at found
    · cases found
    · obtain ⟨f,original,rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨f,original,types,formed,rfl,rfl⟩
  · right
    have original : p.findFunction? n = none := by
      obtain ⟨m,key,found,_⟩ := lookupMap_spec looked
      have named : m.name = n := by simpa [Aiur.Program.findMap?] using List.find?_some found
      rw [← named]
      exact map_function_absent q.checked (List.mem_of_find?_eq_some found)
    exact ⟨v,prepareCall_map original (by simpa using looked),rfl,rfl⟩

omit [Field F] in
theorem Prepared.closed (q : Prepared p names entries) :
    ∀ n ∈ callableNames q.program, ∀ args ls e,
      (Engine.World.ofProgram q.program).prepare n args = .ok (ls,e) →
      Engine.inScope (callableNames q.program) (knownType q.program.enums) e = true := by
  intro n _ args ls e prepared
  rcases q.backward prepared with ⟨f,found,_,_,_,rfl⟩ | ⟨v,_,_,rfl⟩
  · exact (q.valid.2.1 f (List.mem_of_find?_eq_some found)).2.2.2
  · exact constant_scope v

theorem Prepared.prepare_sound (q : Prepared p names entries) {calls : Generic.CallRelation F}
    (closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q.program n args b v a)
    (reflect : ∀ n args b v a, calls n args b v a → b.Good q.program.enums →
      (∀ arg ∈ args, arg.Good q.program.enums) → Aiur.EvalFn p n args b v a)
    (prepared : prepareCall q.program name args = .ok (locals,expr))
    (evaluated : OpenCore.EvalExpr (.ofProgram q.program) calls locals expr before result after)
    (heapGood : before.Good q.program.enums) (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    Aiur.EvalFn p name args before result after := by
  rcases q.backward prepared with ⟨f,found,types,formed,rfl,rfl⟩ | ⟨v,prep,rfl,rfl⟩
  · have cert := q.valid.2.1 f (List.mem_of_find?_eq_some found)
    have localsGood : Environment.Good q.program.enums ((f.params.map Prod.fst).zip args) :=
      fun binding member => argsGood binding.2 (List.of_mem_zip member).2
    have body := soundExpr (p := p) (q := q.program) rfl q.valid.1 closed reflect (q.bodies.body f.name) _ _ _ _ cert.2.1
      (by rw [parameterTypes f.params args types]; exact cert.2.2.1) evaluated heapGood localsGood
    rw [cert.1] at body
    exact .intro (prepareCall_of_types found types formed) body.close.toCore
  · obtain ⟨rfl,rfl⟩ := Aiur.EvalExpr.constant_result v (evaluated.toProgram closed)
    exact .intro prep v.evaluates

theorem Prepared.sound (q : Prepared p names entries)
    (reachable : name ∈ callableNames q.program)
    (evaluated : Aiur.EvalFn q.program name args before result after)
    (heapGood : before.Good q.program.enums) (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    Aiur.EvalFn p name args before result after := by
  let calls : Generic.CallRelation F := fun n args b v a =>
    Aiur.EvalFn q.program n args b v a ∧
      (b.Good q.program.enums → (∀ arg ∈ args, arg.Good q.program.enums) → Aiur.EvalFn p n args b v a)
  have lifted := Engine.core_iff.mpr evaluated
  have conclusion : calls name args before result after := lifted.openCalls q.closed
    (fun n _ args ls e b v a prepared body ev =>
      ⟨.intro prepared body.toCore, fun hg ag => q.prepare_sound
        (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.2) prepared ev hg ag⟩) reachable
  exact conclusion.2 heapGood argsGood

theorem Prepared.entry_sound (q : Prepared p names entries) (selected : name ∈ entries)
    (evaluated : Aiur.EvalFn q.program name args [] result heap) :
    Aiur.EvalFn p name args [] result heap := by
  have entry := (q.valid.2.2 name selected).2
  have reachable : name ∈ callableNames q.program := by
    obtain ⟨signature,found,_⟩ := (checkEntry_ok q.program name).mp entry
    unfold Aiur.Program.findSignature? at found
    cases fn : q.program.findFunction? name with
    | some f => exact List.mem_append_left _ (List.mem_map.mpr
        ⟨f,List.mem_of_find?_eq_some fn,function_name fn⟩)
    | none =>
        simp only [fn] at found
        obtain ⟨m,fm,_⟩ := Option.map_eq_some_iff.mp found
        have named : m.name = name := by simpa [Aiur.Program.findMap?] using List.find?_some fm
        exact List.mem_append_right _ (List.mem_map.mpr ⟨m,List.mem_of_find?_eq_some fm,named⟩)
  exact q.sound reachable evaluated (by simp [Heap.Good]) (fun arg member =>
    ⟨(evaluated.publicArguments entry arg member).2,
      Value.pointerNames_of_free (evaluated.public_pointerFree entry arg member)⟩)

/-- Mandatory expansion preserves exactly the selected entry evaluations,
including allocations and nondeterministic choices. -/
theorem Prepared.entry_iff (q : Prepared p names entries) (selected : name ∈ entries) :
    Aiur.EvalFn p name args [] result heap ↔ Aiur.EvalFn q.program name args [] result heap :=
  ⟨q.complete (q.valid.2.2 name selected).1,q.entry_sound selected⟩

omit [Field F] in
/-- Maximum inline expansion depth across all functions of `p` in this inlining certificate. -/
def Prepared.maxExpandDepth (q : Prepared p names entries) : Nat :=
  maxNatList (p.functions.map fun f => (q.bodies.body f.name).expandDepth)

omit [Field F] in
theorem Prepared.expandDepth_le (q : Prepared p names entries)
    {f : Aiur.Function F} (hf : f ∈ p.functions) :
    (q.bodies.body f.name).expandDepth ≤ q.maxExpandDepth :=
  le_maxNatList (List.mem_map.mpr ⟨f, hf, rfl⟩)

omit [Field F] in
theorem Prepared.maxExpandDepth_eq_zero_of_nil (q : Prepared p [] entries) :
    q.maxExpandDepth = 0 := by
  apply maxNatList_eq_zero
  intro d hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
  exact Tree.expandDepth_eq_zero_of_safe_nil _ (q.valid.2.1 f hf).2.1

theorem Prepared.prepare_sound_bounded (q : Prepared p names entries) {calls : Generic.CallRelation F}
    (k : Nat)
    (closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q.program n args b v a)
    (reflect : ∀ n args b v a, calls n args b v a → b.Good q.program.enums →
      (∀ arg ∈ args, arg.Good q.program.enums) → OpenCore.CoreCallBound p k n args b v a)
    (prepared : prepareCall q.program name args = .ok (locals, expr))
    (evaluated : OpenCore.EvalExpr (.ofProgram q.program) calls locals expr before result after)
    (heapGood : before.Good q.program.enums) (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    OpenCore.CoreEvalFnN p (k + q.maxExpandDepth) name args before result after := by
  rcases q.backward prepared with ⟨f, found, types, formed, rfl, rfl⟩ | ⟨v, prep, rfl, rfl⟩
  · have hfMem : f ∈ p.functions := List.mem_of_find?_eq_some found
    have cert := q.valid.2.1 f hfMem
    have localsGood : Environment.Good q.program.enums ((f.params.map Prod.fst).zip args) :=
      fun binding member => argsGood binding.2 (List.of_mem_zip member).2
    have body := soundExpr_bounded (p := p) (q := q.program) k rfl q.valid.1 closed reflect
      (q.bodies.body f.name) _ _ _ _ cert.2.1
      (by rw [parameterTypes f.params args types]; exact cert.2.2.1) evaluated heapGood localsGood
    rw [cert.1] at body
    have body' : OpenCore.EvalExpr (.ofProgram p) (OpenCore.CoreCallBound p (k + q.maxExpandDepth))
        ((f.params.map Prod.fst).zip args) f.body before result after :=
      body.mapCalls (fun _ _ _ _ _ h =>
        OpenCore.CoreCallBound.mono (Nat.add_le_add_left (q.expandDepth_le hfMem) k) h)
    have hprep : (Engine.World.ofProgram p).prepare name args =
        .ok ((f.params.map Prod.fst).zip args, f.body) :=
      prepareCall_of_types found types formed
    cases hk : k + q.maxExpandDepth with
    | zero =>
        rw [hk] at body'
        exact ⟨_, _, hprep, body'⟩
    | succ _ =>
        rw [hk] at body'
        exact ⟨_, _, hprep, body'⟩
  · obtain ⟨rfl, rfl⟩ := Aiur.EvalExpr.constant_result v (evaluated.toProgram closed)
    have h0 : OpenCore.CoreEvalFnN p 0 name args after v.toValue after :=
      ⟨[], v.toExpr, prep, OpenCore.constant_evaluates v⟩
    exact h0.mono (Nat.zero_le _)

theorem Prepared.sound_bounded (q : Prepared p names entries) :
    ∀ {d name args before result after},
      OpenCore.CoreEvalFnN q.program d name args before result after →
      before.Good q.program.enums → (∀ arg ∈ args, arg.Good q.program.enums) →
      OpenCore.CoreEvalFnN p (d * (q.maxExpandDepth + 1) + q.maxExpandDepth)
        name args before result after
  | 0, _, _, _, _, _, ⟨_, _, prep, body⟩, hg, ag => by
      simpa using q.prepare_sound_bounded 0
        (fun _ _ _ _ _ h => False.elim h)
        (fun _ _ _ _ _ h _ _ => False.elim h)
        prep body hg ag
  | d + 1, _, _, _, _, _, ⟨_, _, prep, body⟩, hg, ag => by
      have hstep := q.prepare_sound_bounded (d * (q.maxExpandDepth + 1) + q.maxExpandDepth + 1)
        (fun _ _ _ _ _ h => Engine.core_iff.mp h.toEngineEvalFn)
        (fun _ _ _ _ _ h hb ha => q.sound_bounded h hb ha)
        prep body hg ag
      have heq : d * (q.maxExpandDepth + 1) + q.maxExpandDepth + 1 + q.maxExpandDepth =
          (d + 1) * (q.maxExpandDepth + 1) + q.maxExpandDepth := by
        rw [Nat.succ_mul]
        omega
      rwa [heq] at hstep

theorem Prepared.entry_sound_bounded (q : Prepared p names entries) (selected : name ∈ entries)
    {d : Nat} (evaluated : OpenCore.CoreEvalFnN q.program d name args [] result heap) :
    OpenCore.CoreEvalFnN p (d * (q.maxExpandDepth + 1) + q.maxExpandDepth)
      name args [] result heap := by
  have entry := (q.valid.2.2 name selected).2
  have full := Engine.core_iff.mp evaluated.toEngineEvalFn
  exact q.sound_bounded evaluated (by simp [Heap.Good]) (fun arg member =>
    ⟨(full.publicArguments entry arg member).2,
      Value.pointerNames_of_free (full.public_pointerFree entry arg member)⟩)

end Aiur.Inlining
