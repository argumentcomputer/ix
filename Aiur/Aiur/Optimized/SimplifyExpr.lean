import Aiur.TypecheckFacts
import Aiur.Semantics.Guard
import Std.Data.HashMap

/-!
# Certified Expression Simplification (`U1`, `U2`, `U3`)

Bottom-up AST peephole pass applied inside `Optimized.Compiler.function` (and its
O(1)-indexed companion `functionFast` and `Trace.Compiler.function`/`functionFast`):

- **`U1` (Single-arm & leading-irrefutable match elision):**
  Rewrites `.matchValue scrut [(pat, body)]` (and `(pat, body) :: rest` when `pat` is
  irrefutable and `rest` is hint-free) to `.letValue pat scrut body`, avoiding choice
  selector and fresh copy-column allocation on single-constructor projections.
- **`U2` (Fallthrough arm collapse):**
  Collapses `M ≥ 2` binding-free, hint-free constructor arms with identical `body` in an
  exhaustive enum match (or `≥ 1` redundant constructor arms before an existing `.wildcard`)
  into `kept ++ [(.wildcard, defBody)]`.
- **`U3` (General tag-order-independent case-of-case):**
  Fuses both direct `.matchValue (.matchValue x inner) outer` and ANF
  `.letValue (.bind b) (.matchValue x inner) (.matchValue (.var b) outer)` whenever every
  inner arm has a binding-free pattern and constant body resolving to a binding-free outer
  arm (without referencing `b`, duplicating non-constant bodies, or reordering hints).

All three transformations preserve `inferType`, `ROMEvalExprWith` (both soundness and
completeness), and arbitrary `CallGuard`s (`pullbackGuard`), with zero changes to
`IxCCAiur` proofs or `Execution.Bytecode` hint ordinals.
-/

namespace Aiur.Optimized
namespace SimplifyExpr

/-! ## 1. Syntactic Helpers & Lawful BEq -/

private theorem binOp_eq_of_beq {a b : BinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem assertion_eq_of_beq {a b : Assertion} (h : (a == b) = true) : a = b := by
  rcases a with ⟨m₁, r₁⟩
  rcases b with ⟨m₂, r₂⟩
  change ((m₁ == m₂) && (r₁ == r₂)) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

mutual
  theorem pattern_eq_of_beq [BEq α] [LawfulBEq α] {p₁ p₂ : Pattern α}
      (h : (p₁ == p₂) = true) : p₁ = p₂ := by
    cases p₁ <;> cases p₂ <;> simp [BEq.beq, Pattern.beq] at h
    · exact congrArg Pattern.literal h
    · rfl
    · exact congrArg Pattern.bind h
    · exact congrArg Pattern.tuple (patternList_eq_of_beq h)
    · rcases h with ⟨⟨rfl, rfl⟩, hargs⟩
      exact congrArg (Pattern.construct _ _) (patternList_eq_of_beq hargs)
  termination_by sizeOf p₁

  theorem patternList_eq_of_beq [BEq α] [LawfulBEq α] {ps₁ ps₂ : List (Pattern α)}
      (h : Pattern.listBeq ps₁ ps₂ = true) : ps₁ = ps₂ := by
    cases ps₁ <;> cases ps₂ <;> simp [Pattern.listBeq] at h
    · rfl
    · exact congrArg₂ List.cons (pattern_eq_of_beq h.1) (patternList_eq_of_beq h.2)
  termination_by sizeOf ps₁
end

mutual
  theorem expr_eq_of_beq [BEq α] [LawfulBEq α] {e₁ e₂ : Expr α}
      (h : (e₁ == e₂) = true) : e₁ = e₂ := by
    cases e₁ <;> cases e₂ <;> simp [BEq.beq, Expr.beq] at h
    · exact congrArg Expr.literal h
    · exact congrArg Expr.var h
    · exact congrArg Expr.tuple (exprList_eq_of_beq h)
    · rcases h with ⟨⟨rfl, rfl⟩, hargs⟩
      exact congrArg (Expr.construct _ _) (exprList_eq_of_beq hargs)
    · exact congrArg₂ Expr.project (expr_eq_of_beq h.1) h.2
    · rw [pattern_eq_of_beq h.1.1, expr_eq_of_beq h.1.2, expr_eq_of_beq h.2]
    · exact congrArg Expr.store (expr_eq_of_beq h)
    · exact congrArg Expr.load (expr_eq_of_beq h)
    · rcases h with ⟨⟨rfl, hkey⟩, rfl⟩
      exact congrArg (fun k => Expr.hint _ k _) (expr_eq_of_beq hkey)
    · exact congrArg Expr.neg (expr_eq_of_beq h)
    · rw [binOp_eq_of_beq h.1.1, expr_eq_of_beq h.1.2, expr_eq_of_beq h.2]
    · rw [assertion_eq_of_beq h.1.1, expr_eq_of_beq h.1.2, expr_eq_of_beq h.2]
    · exact congrArg₂ Expr.ptrEq (expr_eq_of_beq h.1) (expr_eq_of_beq h.2)
    · rcases h with ⟨rfl, hargs⟩
      exact congrArg (Expr.call _) (exprList_eq_of_beq hargs)
    · exact congrArg₂ Expr.matchValue (expr_eq_of_beq h.1) (exprArms_eq_of_beq h.2)
  termination_by sizeOf e₁

  theorem exprList_eq_of_beq [BEq α] [LawfulBEq α] {es₁ es₂ : List (Expr α)}
      (h : Expr.listBeq es₁ es₂ = true) : es₁ = es₂ := by
    cases es₁ <;> cases es₂ <;> simp [Expr.listBeq] at h
    · rfl
    · exact congrArg₂ List.cons (expr_eq_of_beq h.1) (exprList_eq_of_beq h.2)
  termination_by sizeOf es₁

  theorem exprArms_eq_of_beq [BEq α] [LawfulBEq α] {as₁ as₂ : List (Pattern α × Expr α)}
      (h : Expr.armsBeq as₁ as₂ = true) : as₁ = as₂ := by
    match as₁, as₂ with
    | [], [] => rfl
    | [], _ :: _ => simp [Expr.armsBeq] at h
    | _ :: _, [] => simp [Expr.armsBeq] at h
    | (p₁, b₁) :: rest₁, (p₂, b₂) :: rest₂ =>
        simp [Expr.armsBeq] at h
        exact congrArg₂ List.cons
          (Prod.ext (pattern_eq_of_beq h.1.1) (expr_eq_of_beq h.1.2))
          (exprArms_eq_of_beq h.2)
  termination_by sizeOf as₁
end

/-- Parametrized irrefutability check supporting both `Declarations.findEnum?` and
`Std.HashMap` lookup. -/
def irrefutableWith (findEnum : String → Option EnumDecl) : Pattern α → Bool
  | .literal _ => false
  | .wildcard | .bind _ => true
  | .tuple items => (items.map (irrefutableWith findEnum)).all id
  | .construct name ctor args =>
      match findEnum name with
      | some ⟨_, [only]⟩ => only.name == ctor && (args.map (irrefutableWith findEnum)).all id
      | _ => false
termination_by pat => sizeOf pat

theorem irrefutableWith_findEnum (decls : Declarations) (pat : Pattern α) :
    irrefutableWith decls.findEnum? pat = pat.irrefutable decls := by
  match pat with
  | .literal _ | .wildcard | .bind _ => simp [irrefutableWith, Pattern.irrefutable]
  | .tuple items =>
      simp only [irrefutableWith, Pattern.irrefutable]
      congr 1
      exact List.map_congr_left fun p _ => irrefutableWith_findEnum decls p
  | .construct name ctor args =>
      simp only [irrefutableWith, Pattern.irrefutable]
      cases decls.findEnum? name with
      | none => rfl
      | some decl =>
          cases decl with
          | mk _ ctors =>
              cases ctors with
              | nil => rfl
              | cons only rest =>
                  cases rest with
                  | nil =>
                      apply congrArg (only.name == ctor && ·)
                      apply congrArg (fun (xs : List Bool) => xs.all id)
                      exact List.map_congr_left fun p _ => irrefutableWith_findEnum decls p
                  | cons _ _ => rfl
termination_by sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    omega

mutual
  /-- Whether an expression contains any `.hint` node. -/
  def hasHint : Expr α → Bool
    | .hint _ _ _ => true
    | .literal _ | .var _ => false
    | .tuple items | .construct _ _ items | .call _ items => hasHintList items
    | .project v _ | .store v | .load v | .neg v => hasHint v
    | .letValue _ v b | .binary _ v b | .assertEq _ v b | .ptrEq v b => hasHint v || hasHint b
    | .matchValue s arms => hasHint s || hasHintArms arms
  termination_by e => sizeOf e

  def hasHintList : List (Expr α) → Bool
    | [] => false
    | e :: es => hasHint e || hasHintList es
  termination_by es => sizeOf es

  def hasHintArms : List (Pattern α × Expr α) → Bool
    | [] => false
    | (_, b) :: rest => hasHint b || hasHintArms rest
  termination_by arms => sizeOf arms
end

mutual
  /-- True iff `pat` contains no `.bind` sub-patterns. -/
  def patBindingsFree : Pattern α → Bool
    | .bind _ => false
    | .wildcard | .literal _ => true
    | .tuple ps | .construct _ _ ps => patBindingsFreeList ps
  termination_by p => sizeOf p

  def patBindingsFreeList : List (Pattern α) → Bool
    | [] => true
    | p :: ps => patBindingsFree p && patBindingsFreeList ps
  termination_by ps => sizeOf ps
end

mutual
  theorem patBindingsFree_bindings [DecidableEq F] {pat : Pattern F} {val : Value F A}
      {bs : Environment F A} (hfree : patBindingsFree pat = true)
      (hmatch : pat.bindings val = some bs) : bs = [] := by
    cases pat with
    | wildcard => simp only [Pattern.bindings, Option.some.injEq] at hmatch; exact hmatch.symm
    | bind => simp [patBindingsFree] at hfree
    | literal x =>
        cases val with
        | field y =>
            simp only [Pattern.bindings] at hmatch
            split at hmatch
            · exact (Option.some.inj hmatch).symm
            · cases hmatch
        | tuple | ptr | construct => simp [Pattern.bindings] at hmatch
    | tuple ps =>
        cases val with
        | tuple vs =>
            exact patBindingsFreeList_bindings (by simpa [patBindingsFree] using hfree)
              (by simpa [Pattern.bindings] using hmatch)
        | field | ptr | construct => simp [Pattern.bindings] at hmatch
    | construct e c ps =>
        cases val with
        | construct e' c' vs =>
            simp only [Pattern.bindings] at hmatch
            split at hmatch
            · exact patBindingsFreeList_bindings (by simpa [patBindingsFree] using hfree) hmatch
            · cases hmatch
        | field | ptr | tuple => simp [Pattern.bindings] at hmatch
  termination_by sizeOf pat

  theorem patBindingsFreeList_bindings [DecidableEq F] {ps : List (Pattern F)}
      {vs : List (Value F A)} {bs : Environment F A}
      (hfree : patBindingsFreeList ps = true)
      (hmatch : Pattern.bindingsList ps vs = some bs) : bs = [] := by
    cases ps with
    | nil =>
        cases vs with
        | nil => simp only [Pattern.bindingsList, Option.some.injEq] at hmatch; exact hmatch.symm
        | cons => simp [Pattern.bindingsList] at hmatch
    | cons p ps =>
        cases vs with
        | nil => simp [Pattern.bindingsList] at hmatch
        | cons v vs =>
            simp only [patBindingsFreeList, Bool.and_eq_true] at hfree
            simp only [Pattern.bindingsList] at hmatch
            obtain ⟨b₁, h₁, rest⟩ := Option.bind_eq_some_iff.mp hmatch
            obtain ⟨b₂, h₂, hret⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq] at hret
            have hb₁ := patBindingsFree_bindings hfree.1 h₁
            have hb₂ := patBindingsFreeList_bindings hfree.2 h₂
            subst hb₁; subst hb₂; exact hret.symm
  termination_by sizeOf ps
end

mutual
  theorem patBindingsFree_patternTypes {decls : Declarations} {caller : String}
      {pat : Pattern α} {ty : Ty} {bs : List (String × Ty)}
      (hfree : patBindingsFree pat = true)
      (ht : patternTypes decls caller pat ty = .ok bs) : bs = [] := by
    cases pat with
    | wildcard => simp only [patternTypes, except_pure_ok] at ht; exact ht.symm
    | bind => simp [patBindingsFree] at hfree
    | literal _ =>
        simp only [patternTypes] at ht
        obtain ⟨_, _, hret⟩ := except_bind_ok.mp ht
        exact (except_pure_ok.mp hret).symm
    | tuple ps =>
        cases ty with
        | tuple ts =>
            simp only [patternTypes] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindingsFreeList_patternTypes (by simpa [patBindingsFree] using hfree) ht
        | field | ptr | enum => simp [patternTypes] at ht
    | construct e c ps =>
        simp only [patternTypes] at ht
        obtain ⟨_, _, ht⟩ := except_bind_ok.mp ht
        cases hfc : decls.findConstructor? e c with
        | none => simp [hfc] at ht
        | some defn =>
            simp only [hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindingsFreeList_patternTypes (by simpa [patBindingsFree] using hfree) ht
  termination_by sizeOf pat

  theorem patBindingsFreeList_patternTypes {decls : Declarations} {caller : String}
      {ps : List (Pattern α)} {ts : List Ty} {bs : List (String × Ty)}
      (hfree : patBindingsFreeList ps = true)
      (ht : patternTypesList decls caller ps ts = .ok bs) : bs = [] := by
    cases ps with
    | nil =>
        cases ts with
        | nil => simp only [patternTypesList, except_pure_ok] at ht; exact ht.symm
        | cons => simp [patternTypesList] at ht
    | cons p ps =>
        cases ts with
        | nil => simp [patternTypesList] at ht
        | cons t ts =>
            simp only [patBindingsFreeList, Bool.and_eq_true] at hfree
            simp only [patternTypesList] at ht
            obtain ⟨b₁, h₁, rest⟩ := except_bind_ok.mp ht
            obtain ⟨b₂, h₂, hret⟩ := except_bind_ok.mp rest
            obtain rfl := except_pure_ok.mp hret
            have hb₁ := patBindingsFree_patternTypes hfree.1 h₁
            have hb₂ := patBindingsFreeList_patternTypes hfree.2 h₂
            simp [hb₁, hb₂]
  termination_by sizeOf ps
end

mutual
  /-- Whether `pat` binds `name`. -/
  def patBindsName (name : String) : Pattern α → Bool
    | .bind n => n == name
    | .wildcard | .literal _ => false
    | .tuple ps | .construct _ _ ps => patBindsNameList name ps
  termination_by p => sizeOf p

  def patBindsNameList (name : String) : List (Pattern α) → Bool
    | [] => false
    | p :: ps => patBindsName name p || patBindsNameList name ps
  termination_by ps => sizeOf ps
end

mutual
  theorem patBindsName_of_patBindingsFree (name : String) {pat : Pattern α}
      (hfree : patBindingsFree pat = true) : patBindsName name pat = false := by
    cases pat with
    | wildcard | literal _ => simp [patBindsName]
    | bind => simp [patBindingsFree] at hfree
    | tuple ps | construct _ _ ps =>
        simpa [patBindsName] using
          patBindsNameList_of_patBindingsFree name (by simpa [patBindingsFree] using hfree)
  termination_by sizeOf pat

  theorem patBindsNameList_of_patBindingsFree (name : String) {ps : List (Pattern α)}
      (hfree : patBindingsFreeList ps = true) : patBindsNameList name ps = false := by
    cases ps with
    | nil => simp [patBindsNameList]
    | cons p ps =>
        simp only [patBindingsFreeList, Bool.and_eq_true] at hfree
        simp [patBindsNameList, patBindsName_of_patBindingsFree name hfree.1,
          patBindsNameList_of_patBindingsFree name hfree.2]
  termination_by sizeOf ps
end

mutual
  theorem patBindsName_mem_bindings [DecidableEq F] {name : String} {pat : Pattern F}
      {val : Value F A} {bs : Environment F A}
      (hmatch : pat.bindings val = some bs) (hbinds : patBindsName name pat = true) :
      (bs.find? (·.1 == name)).isSome = true := by
    cases pat with
    | wildcard => simp [patBindsName] at hbinds
    | literal _ => simp [patBindsName] at hbinds
    | bind n =>
        simp only [patBindsName, beq_iff_eq] at hbinds
        subst hbinds
        simp only [Pattern.bindings, Option.some.injEq] at hmatch
        subst hmatch
        simp
    | tuple ps =>
        cases val with
        | tuple vs =>
            exact patBindsNameList_mem_bindings (by simpa [Pattern.bindings] using hmatch)
              (by simpa [patBindsName] using hbinds)
        | field | ptr | construct => simp [Pattern.bindings] at hmatch
    | construct e c ps =>
        cases val with
        | construct e' c' vs =>
            simp only [Pattern.bindings] at hmatch
            split at hmatch
            · exact patBindsNameList_mem_bindings hmatch (by simpa [patBindsName] using hbinds)
            · cases hmatch
        | field | ptr | tuple => simp [Pattern.bindings] at hmatch
  termination_by sizeOf pat

  theorem patBindsNameList_mem_bindings [DecidableEq F] {name : String} {ps : List (Pattern F)}
      {vs : List (Value F A)} {bs : Environment F A}
      (hmatch : Pattern.bindingsList ps vs = some bs)
      (hbinds : patBindsNameList name ps = true) :
      (bs.find? (·.1 == name)).isSome = true := by
    cases ps with
    | nil => simp [patBindsNameList] at hbinds
    | cons p ps =>
        cases vs with
        | nil => simp [Pattern.bindingsList] at hmatch
        | cons v vs =>
            simp only [patBindsNameList, Bool.or_eq_true] at hbinds
            simp only [Pattern.bindingsList] at hmatch
            obtain ⟨b₁, h₁, rest⟩ := Option.bind_eq_some_iff.mp hmatch
            obtain ⟨b₂, h₂, hret⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq] at hret
            subst hret
            rw [List.find?_append]
            rcases hbinds with hp | hps
            · have hm := patBindsName_mem_bindings h₁ hp
              cases hf : b₁.find? (·.1 == name) <;> simp [hf] at hm ⊢
            · have hm := patBindsNameList_mem_bindings h₂ hps
              cases hf : b₁.find? (·.1 == name) with
              | some _ => simp
              | none => simpa using hm
  termination_by sizeOf ps
end

mutual
  theorem patBindsName_mem_patternTypes {decls : Declarations} {caller name : String}
      {pat : Pattern α} {ty : Ty} {bs : List (String × Ty)}
      (ht : patternTypes decls caller pat ty = .ok bs) (hbinds : patBindsName name pat = true) :
      (bs.find? (·.1 == name)).isSome = true := by
    cases pat with
    | wildcard | literal _ => simp [patBindsName] at hbinds
    | bind n =>
        simp only [patBindsName, beq_iff_eq] at hbinds
        subst hbinds
        simp only [patternTypes, except_pure_ok] at ht
        subst ht
        simp
    | tuple ps =>
        cases ty with
        | tuple ts =>
            simp only [patternTypes] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindsNameList_mem_patternTypes ht (by simpa [patBindsName] using hbinds)
        | field | ptr | enum => simp [patternTypes] at ht
    | construct e c ps =>
        simp only [patternTypes] at ht
        obtain ⟨_, _, ht⟩ := except_bind_ok.mp ht
        cases hfc : decls.findConstructor? e c with
        | none => simp [hfc] at ht
        | some defn =>
            simp only [hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              exact patBindsNameList_mem_patternTypes ht (by simpa [patBindsName] using hbinds)
  termination_by sizeOf pat

  theorem patBindsNameList_mem_patternTypes {decls : Declarations} {caller name : String}
      {ps : List (Pattern α)} {ts : List Ty} {bs : List (String × Ty)}
      (ht : patternTypesList decls caller ps ts = .ok bs)
      (hbinds : patBindsNameList name ps = true) :
      (bs.find? (·.1 == name)).isSome = true := by
    cases ps with
    | nil => simp [patBindsNameList] at hbinds
    | cons p ps =>
        cases ts with
        | nil => simp [patternTypesList] at ht
        | cons t ts =>
            simp only [patBindsNameList, Bool.or_eq_true] at hbinds
            simp only [patternTypesList] at ht
            obtain ⟨b₁, h₁, rest⟩ := except_bind_ok.mp ht
            obtain ⟨b₂, h₂, hret⟩ := except_bind_ok.mp rest
            obtain rfl := except_pure_ok.mp hret
            rw [List.find?_append]
            rcases hbinds with hp | hps
            · have hm := patBindsName_mem_patternTypes h₁ hp
              cases hf : b₁.find? (·.1 == name) <;> simp [hf] at hm ⊢
            · have hm := patBindsNameList_mem_patternTypes h₂ hps
              cases hf : b₁.find? (·.1 == name) with
              | some _ => simp
              | none => simpa using hm
  termination_by sizeOf ps
end

mutual
  /-- Whether `name` occurs free in `expr`. -/
  def mentionsVar (name : String) : Expr α → Bool
    | .literal _ => false
    | .var x => x == name
    | .tuple items | .construct _ _ items | .call _ items => mentionsVarList name items
    | .project v _ | .store v | .load v | .neg v | .hint _ v _ => mentionsVar name v
    | .binary _ l r | .assertEq _ l r | .ptrEq l r =>
        mentionsVar name l || mentionsVar name r
    | .letValue pat val body =>
        mentionsVar name val || (!patBindsName name pat && mentionsVar name body)
    | .matchValue scrut arms =>
        mentionsVar name scrut || mentionsVarArms name arms
  termination_by e => sizeOf e

  def mentionsVarList (name : String) : List (Expr α) → Bool
    | [] => false
    | e :: es => mentionsVar name e || mentionsVarList name es
  termination_by es => sizeOf es

  def mentionsVarArms (name : String) : List (Pattern α × Expr α) → Bool
    | [] => false
    | (pat, body) :: rest =>
        (!patBindsName name pat && mentionsVar name body) || mentionsVarArms name rest
  termination_by arms => sizeOf arms
end

theorem mentionsVarArms_of_mem {name : String} {pat : Pattern α} {body : Expr α}
    {arms : List (Pattern α × Expr α)} (hmem : (pat, body) ∈ arms)
    (hnb : patBindsName name pat = false) (hm : mentionsVar name body = true) :
    mentionsVarArms name arms = true := by
  induction arms with
  | nil => cases hmem
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [mentionsVarArms, Bool.or_eq_true]
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        exact Or.inl (by simp [hnb, hm])
      · exact Or.inr (ih htail)

theorem mentionsVarList_of_mem {name : String} {e : Expr α} {es : List (Expr α)}
    (hmem : e ∈ es) (hm : mentionsVar name e = true) : mentionsVarList name es = true := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [mentionsVarList, Bool.or_eq_true]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact Or.inl hm
      · exact Or.inr (ih htail)

/-! ## 2. Environment Congruence -/

/-- Two environments agree on every free variable of `expr`. -/
def EnvAgreeOn {β : Type} (expr : Expr α) (env₁ env₂ : List (String × β)) : Prop :=
  ∀ name, mentionsVar name expr = true → env₁.find? (·.1 == name) = env₂.find? (·.1 == name)

def EnvAgreeOnList {β : Type} (exprs : List (Expr α)) (env₁ env₂ : List (String × β)) : Prop :=
  ∀ name, mentionsVarList name exprs = true → env₁.find? (·.1 == name) = env₂.find? (·.1 == name)

def EnvAgreeOnArms {β : Type} (arms : List (Pattern α × Expr α))
    (env₁ env₂ : List (String × β)) : Prop :=
  ∀ name, mentionsVarArms name arms = true → env₁.find? (·.1 == name) = env₂.find? (·.1 == name)

theorem EnvAgreeOn.refl {β : Type} (expr : Expr α) (env : List (String × β)) :
    EnvAgreeOn expr env env := fun _ _ => rfl

theorem EnvAgreeOn.symm {β : Type} {expr : Expr α} {env₁ env₂ : List (String × β)}
    (h : EnvAgreeOn expr env₁ env₂) : EnvAgreeOn expr env₂ env₁ :=
  fun n hm => (h n hm).symm

theorem EnvAgreeOn.trans {β : Type} {expr : Expr α} {env₁ env₂ env₃ : List (String × β)}
    (h₁ : EnvAgreeOn expr env₁ env₂) (h₂ : EnvAgreeOn expr env₂ env₃) :
    EnvAgreeOn expr env₁ env₃ :=
  fun n hm => (h₁ n hm).trans (h₂ n hm)

theorem EnvAgreeOn.cons_of_not_mentions {β : Type} {expr : Expr α} {name : String} {v : β}
    {env : List (String × β)} (h : mentionsVar name expr = false) :
    EnvAgreeOn expr env ((name, v) :: env) := by
  intro x hx
  have hne : (name == x) = false := by
    cases hbeq : (name == x) with
    | false => rfl
    | true =>
        have heq : name = x := beq_iff_eq.mp hbeq
        subst heq
        rw [h] at hx
        cases hx
  simp [List.find?_cons, hne]

theorem EnvAgreeOn.environmentTypes {expr : Expr F} {env₁ env₂ : Environment F}
    (h : EnvAgreeOn expr env₁ env₂) :
    EnvAgreeOn expr (Aiur.environmentTypes env₁) (Aiur.environmentTypes env₂) := by
  intro name hm
  simp only [Aiur.environmentTypes, List.find?_map, Function.comp_def]
  rw [h name hm]

private theorem envAgreeOn_append_of_bindings [DecidableEq F] {pat : Pattern F} {body : Expr F}
    {val : Value F A} {bs env₁ env₂ : Environment F A}
    (hmatch : pat.bindings val = some bs)
    (hparent : ∀ name, patBindsName name pat = false → mentionsVar name body = true →
      env₁.find? (·.1 == name) = env₂.find? (·.1 == name)) :
    EnvAgreeOn body (bs ++ env₁) (bs ++ env₂) := by
  intro name hm
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == name) with
  | some q => simp
  | none =>
      have hnb : patBindsName name pat = false := by
        cases hbn : patBindsName name pat with
        | false => rfl
        | true =>
            have his := patBindsName_mem_bindings hmatch hbn
            simp [hf] at his
      simp [hparent name hnb hm]

private theorem envAgreeOn_append_of_patternTypes {decls : Declarations} {caller : String}
    {pat : Pattern α} {body : Expr α} {ty : Ty} {bs env₁ env₂ : List (String × Ty)}
    (ht : patternTypes decls caller pat ty = .ok bs)
    (hparent : ∀ name, patBindsName name pat = false → mentionsVar name body = true →
      env₁.find? (·.1 == name) = env₂.find? (·.1 == name)) :
    EnvAgreeOn body (bs ++ env₁) (bs ++ env₂) := by
  intro name hm
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == name) with
  | some q => simp
  | none =>
      have hnb : patBindsName name pat = false := by
        cases hbn : patBindsName name pat with
        | false => rfl
        | true =>
            have his := patBindsName_mem_patternTypes ht hbn
            simp [hf] at his
      simp [hparent name hnb hm]

mutual
  theorem inferType_env_congr {program : Program α} {caller : String}
      {locals₁ locals₂ : List (String × Ty)} {expr : Expr α}
      (h : EnvAgreeOn expr locals₁ locals₂) :
      inferType program caller locals₁ expr = inferType program caller locals₂ expr := by
    cases expr with
    | literal _ => simp [inferType]
    | var name =>
        have hfind := h name (by simp [mentionsVar])
        simp [inferType, hfind]
    | tuple items =>
        simp only [inferType]
        rw [inferTypes_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | construct e c args =>
        simp only [inferType]
        cases program.enums.findConstructor? e c with
        | none => rfl
        | some defn =>
            dsimp only
            rw [inferTypes_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | project v idx =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | letValue pat val body =>
        simp only [inferType]
        have hval := inferType_env_congr (program := program) (caller := caller) (expr := val)
          (fun n hn => h n (by simp [mentionsVar, hn]))
        rw [hval]
        cases inferType program caller locals₂ val with
        | error _ => rfl
        | ok vty =>
            simp only [bind, Except.bind]
            cases hcp : checkPattern program.enums caller pat vty with
            | error _ => rfl
            | ok bs =>
                apply inferType_env_congr
                exact envAgreeOn_append_of_patternTypes (checkPattern_types hcp) fun n hnb hmb =>
                  h n (by simp [mentionsVar, hnb, hmb])
    | store v =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | load p =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | hint ty key ch =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | neg v =>
        simp only [inferType]
        rw [inferType_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | binary op l r =>
        simp only [inferType]
        rw [inferType_env_congr (expr := l) (fun n hn => h n (by simp [mentionsVar, hn])),
          inferType_env_congr (expr := r) (fun n hn => h n (by simp [mentionsVar, hn]))]
    | assertEq a l r =>
        simp only [inferType]
        rw [inferType_env_congr (expr := l) (fun n hn => h n (by simp [mentionsVar, hn])),
          inferType_env_congr (expr := r) (fun n hn => h n (by simp [mentionsVar, hn]))]
    | ptrEq l r =>
        simp only [inferType]
        rw [inferType_env_congr (expr := l) (fun n hn => h n (by simp [mentionsVar, hn])),
          inferType_env_congr (expr := r) (fun n hn => h n (by simp [mentionsVar, hn]))]
    | call name args =>
        simp only [inferType]
        cases program.findSignature? name with
        | none => rfl
        | some sig =>
            dsimp only
            rw [inferTypes_env_congr (fun n hn => h n (by simpa [mentionsVar] using hn))]
    | matchValue scrut arms =>
        simp only [inferType]
        rw [inferType_env_congr (expr := scrut) (fun n hn => h n (by simp [mentionsVar, hn]))]
        cases arms with
        | nil => cases inferType program caller locals₂ scrut <;> rfl
        | cons arm rest =>
            cases arm with
            | mk pat body =>
                cases inferType program caller locals₂ scrut with
                | error _ => rfl
                | ok sty =>
                    simp only [bind, Except.bind]
                    cases hcp : checkPattern program.enums caller pat sty with
                    | error _ => rfl
                    | ok bs =>
                        dsimp only
                        have hbody := inferType_env_congr (program := program) (caller := caller)
                          (expr := body)
                          (envAgreeOn_append_of_patternTypes (checkPattern_types hcp) fun n hnb hmb =>
                            h n (by simp [mentionsVar, mentionsVarArms, hnb, hmb]))
                        rw [hbody]
                        cases inferType program caller (bs ++ locals₂) body with
                        | error _ => rfl
                        | ok rty =>
                            dsimp only
                            have hrest := checkArms_env_congr (program := program) (caller := caller)
                              (scrutinee := sty) (result := rty) (arms := rest)
                              (fun n hn => h n (by simp [mentionsVar, mentionsVarArms, hn]))
                            rw [hrest]
  termination_by sizeOf expr

  theorem inferTypes_env_congr {program : Program α} {caller : String}
      {locals₁ locals₂ : List (String × Ty)} {exprs : List (Expr α)}
      (h : EnvAgreeOnList exprs locals₁ locals₂) :
      inferTypes program caller locals₁ exprs = inferTypes program caller locals₂ exprs := by
    cases exprs with
    | nil => simp [inferTypes]
    | cons e es =>
        simp only [inferTypes]
        rw [inferType_env_congr (expr := e) (fun n hn => h n (by simp [mentionsVarList, hn])),
          inferTypes_env_congr (exprs := es) (fun n hn => h n (by simp [mentionsVarList, hn]))]
  termination_by sizeOf exprs

  theorem checkArms_env_congr {program : Program α} {caller : String}
      {locals₁ locals₂ : List (String × Ty)} {scrutinee result : Ty}
      {arms : List (Pattern α × Expr α)}
      (h : EnvAgreeOnArms arms locals₁ locals₂) :
      checkArms program caller locals₁ scrutinee result arms =
        checkArms program caller locals₂ scrutinee result arms := by
    cases arms with
    | nil => simp [checkArms]
    | cons arm rest =>
        cases arm with
        | mk pat body =>
            simp only [checkArms]
            cases hcp : checkPattern program.enums caller pat scrutinee with
            | error _ => rfl
            | ok bs =>
                simp only [bind, Except.bind]
                have hbody := inferType_env_congr (program := program) (caller := caller) (expr := body)
                  (envAgreeOn_append_of_patternTypes (checkPattern_types hcp) fun n hnb hmb =>
                    h n (by simp [mentionsVarArms, hnb, hmb]))
                rw [hbody]
                cases inferType program caller (bs ++ locals₂) body with
                | error _ => rfl
                | ok bty =>
                    dsimp only
                    cases requireType caller result bty with
                    | error _ => rfl
                    | ok _ =>
                        dsimp only
                        exact checkArms_env_congr (arms := rest)
                          (fun n hn => h n (by simp [mentionsVarArms, hn]))
  termination_by sizeOf arms
end

private theorem eval_env_congr_aux [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {calls : CallRelation F} {env₁ : Environment F} {expr : Expr F} {res : Value F}
    (heval : ROMEvalExprWith decls rom calls env₁ expr res) :
    ∀ target, EnvAgreeOn expr env₁ target →
      ROMEvalExprWith decls rom calls target expr res := by
  induction heval using ROMEvalExprWith.rec
    (motive_2 := fun env₁ exprs values _ => ∀ target, EnvAgreeOnList exprs env₁ target →
      ROMEvalArgsWith decls rom calls target exprs values) with
  | literal => intro _ _; exact .literal
  | @var name _ _ lookup =>
      intro target hagree'
      have hfind := hagree' name (by simp [mentionsVar])
      exact .var (hfind ▸ lookup)
  | tuple _ ih =>
      intro target hagree'
      exact .tuple (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn)))
  | construct _ ih =>
      intro target hagree'
      exact .construct (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn)))
  | project _ hproj ih =>
      intro target hagree'
      exact .project (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hproj
  | letValue _ hmatch _ valIH bodyIH =>
      intro target hagree'
      refine .letValue (valIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hmatch ?_
      exact bodyIH _ (envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
        hagree' n (by simp [mentionsVar, hnb, hmb]))
  | store _ hcell ih =>
      intro target hagree'
      exact .store (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hcell
  | load _ hcell hty ih =>
      intro target hagree'
      exact .load (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hcell hty
  | hint _ hty ih =>
      intro target hagree'
      exact .hint (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hty
  | neg _ hop ih =>
      intro target hagree'
      exact .neg (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hop
  | assertEq _ _ hop lIH rIH =>
      intro target hagree'
      exact .assertEq (lIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
        (rIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hop
  | ptrEq _ _ lIH rIH =>
      intro target hagree'
      exact .ptrEq (lIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
        (rIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
  | binary _ _ hop lIH rIH =>
      intro target hagree'
      exact .binary (lIH target (fun n hn => hagree' n (by simp [mentionsVar, hn])))
        (rIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hop
  | call _ hcallee ih =>
      intro target hagree'
      exact .call (ih target (fun n hn => hagree' n (by simpa [mentionsVar] using hn))) hcallee
  | @matchValue env₁ scrut input arms bindings body result _ hsel _ scrutIH bodyIH =>
      intro target hagree'
      refine .matchValue (scrutIH target (fun n hn => hagree' n (by simp [mentionsVar, hn]))) hsel ?_
      have hselected : ∃ pat, (pat, body) ∈ arms ∧ pat.bindings input = some bindings := by
        clear scrutIH bodyIH hagree'
        induction arms with
        | nil => simp [selectArm] at hsel
        | cons a rest ih =>
            rcases a with ⟨p, b⟩
            cases hm : p.bindings input with
            | some bs =>
                simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                rcases hsel with ⟨rfl, rfl⟩
                exact ⟨p, List.mem_cons_self, hm⟩
            | none =>
                obtain ⟨p', hmem, hm'⟩ := ih (by simpa [selectArm, hm] using hsel)
                exact ⟨p', List.mem_cons_of_mem _ hmem, hm'⟩
      obtain ⟨pat, hmem, hmatch⟩ := hselected
      exact bodyIH _ (envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
        hagree' n (by simp [mentionsVar, mentionsVarArms_of_mem hmem hnb hmb]))
  | nil => exact .nil
  | cons _ _ hIH tIH =>
      rename_i target hagree'
      exact .cons (hIH target (fun n hn => hagree' n (by simp [mentionsVarList, hn])))
        (tIH target (fun n hn => hagree' n (by simp [mentionsVarList, hn])))

theorem eval_env_congr [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {calls : CallRelation F} {env₁ env₂ : Environment F} {expr : Expr F} {res : Value F}
    (heval : ROMEvalExprWith decls rom calls env₁ expr res)
    (hagree : EnvAgreeOn expr env₁ env₂) :
    ROMEvalExprWith decls rom calls env₂ expr res :=
  eval_env_congr_aux heval env₂ hagree

/-! ## 3. Irrefutable Pattern Matching -/

mutual
  theorem irrefutable_bindings_some [DecidableEq F] {decls : Declarations} {caller : String}
      {pat : Pattern F} {val : Value F A} {tys : List (String × Ty)}
      (hpat : patternTypes decls caller pat val.type = .ok tys)
      (hformed : val.wellFormed decls = true)
      (hirref : pat.irrefutable decls = true) :
      ∃ bs, pat.bindings val = some bs := by
    cases pat with
    | wildcard => exact ⟨[], by simp [Pattern.bindings]⟩
    | bind name => exact ⟨[(name, val)], by simp [Pattern.bindings]⟩
    | literal _ => simp [Pattern.irrefutable] at hirref
    | tuple pats =>
        cases val with
        | field | ptr | construct => simp [patternTypes, Value.type] at hpat
        | tuple vals =>
            simp only [patternTypes, Value.type] at hpat
            split at hpat
            · cases hpat
            · simp only [pure_bind] at hpat
              have hps : ∀ p ∈ pats, p.irrefutable decls = true := by
                simpa [Pattern.irrefutable] using hirref
              simpa [Pattern.bindings] using irrefutable_bindingsList_some hpat
                ((Value.wellFormed_tuple _ _).mp hformed) hps
    | construct name ctor pats =>
        cases val with
        | field | ptr | tuple =>
            simp [patternTypes, Value.type, requireType, bind, Except.bind] at hpat
        | construct actual actualCtor vals =>
            by_cases hname : name = actual
            · subst hname
              obtain ⟨defn, hfc, hfields, hvalsFormed⟩ := (Value.wellFormed_construct _ _ _ _).mp hformed
              simp only [Pattern.irrefutable] at hirref
              cases hfe : decls.findEnum? name with
              | none => simp [hfe] at hirref
              | some edecl =>
                  rcases edecl with ⟨ename, ctors⟩
                  cases ctors with
                  | nil => simp [hfe] at hirref
                  | cons only rest =>
                      cases rest with
                      | cons _ _ => simp [hfe] at hirref
                      | nil =>
                          simp only [hfe, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                            List.mem_map, forall_exists_index, and_imp,
                            forall_apply_eq_imp_iff₂, id_eq] at hirref
                          rcases hirref with ⟨honly, hps⟩
                          simp only [Declarations.findConstructor?, hfe, Option.bind_some,
                            List.find?_cons, List.find?_nil] at hfc
                          cases hact : (only.name == actualCtor) with
                          | false => simp [hact] at hfc
                          | true =>
                              simp [hact] at hfc
                              subst hfc
                              have hctorEq : ctor = actualCtor :=
                                honly.symm.trans (beq_iff_eq.mp hact)
                              subst hctorEq
                              have hfc' : decls.findConstructor? name ctor = some only := by
                                simp [Declarations.findConstructor?, hfe, hact]
                              simp only [patternTypes, Value.type, requireType, ↓reduceIte,
                                pure_bind, bind, Except.bind, pure, Except.pure, hfc'] at hpat
                              split at hpat
                              · cases hpat
                              · rw [← hfields] at hpat
                                obtain ⟨bs, hbs⟩ := irrefutable_bindingsList_some hpat hvalsFormed hps
                                exact ⟨bs, by simp [Pattern.bindings, hbs]⟩
            · simp [patternTypes, Value.type, requireType, hname, bind, Except.bind] at hpat
  termination_by sizeOf pat

  theorem irrefutable_bindingsList_some [DecidableEq F] {decls : Declarations} {caller : String}
      {pats : List (Pattern F)} {vals : List (Value F A)} {tys : List (String × Ty)}
      (hpat : patternTypesList decls caller pats (vals.map Value.type) = .ok tys)
      (hformed : ∀ v ∈ vals, v.wellFormed decls = true)
      (hirref : ∀ p ∈ pats, p.irrefutable decls = true) :
      ∃ bs, Pattern.bindingsList pats vals = some bs := by
    cases pats with
    | nil =>
        cases vals with
        | nil => exact ⟨[], by simp [Pattern.bindingsList]⟩
        | cons => simp [patternTypesList] at hpat
    | cons p ps =>
        cases vals with
        | nil => simp [patternTypesList] at hpat
        | cons v vs =>
            simp only [patternTypesList, List.map_cons] at hpat
            obtain ⟨_, hp, rest⟩ := except_bind_ok.mp hpat
            obtain ⟨_, hps, _⟩ := except_bind_ok.mp rest
            obtain ⟨b₁, hb₁⟩ := irrefutable_bindings_some hp (hformed v List.mem_cons_self)
              (hirref p List.mem_cons_self)
            obtain ⟨b₂, hb₂⟩ := irrefutable_bindingsList_some hps
              (fun u hu => hformed u (List.mem_cons_of_mem _ hu))
              (fun q hq => hirref q (List.mem_cons_of_mem _ hq))
            exact ⟨b₁ ++ b₂, by simp [Pattern.bindingsList, hb₁, hb₂]⟩
  termination_by sizeOf pats
end

/-! ## 4. Constant Expressions (`U3` Helper) -/

mutual
  def exprToConstValue : Expr F → Option (Value F)
    | .literal v => some (.field v)
    | .tuple items => (exprListToConstValues items).map Value.tuple
    | .construct e c args => (exprListToConstValues args).map (Value.construct e c)
    | _ => none
  termination_by e => sizeOf e

  def exprListToConstValues : List (Expr F) → Option (List (Value F))
    | [] => some []
    | e :: es => do
        let v ← exprToConstValue e
        let vs ← exprListToConstValues es
        return v :: vs
  termination_by es => sizeOf es
end

mutual
  theorem exprToConstValue_eval [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
      {calls : CallRelation F} {env : Environment F} {e : Expr F} {v : Value F}
      (h : exprToConstValue e = some v) : ROMEvalExprWith decls rom calls env e v := by
    cases e with
    | literal x =>
        simp only [exprToConstValue, Option.some.injEq] at h
        subst h
        exact .literal
    | tuple items =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        exact .tuple (exprListToConstValues_eval hvs)
    | construct e c args =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        exact .construct (exprListToConstValues_eval hvs)
    | var | project | letValue | store | load | hint | neg | binary | assertEq | ptrEq | call |
      matchValue => simp [exprToConstValue] at h
  termination_by sizeOf e

  theorem exprListToConstValues_eval [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
      {calls : CallRelation F} {env : Environment F} {es : List (Expr F)} {vs : List (Value F)}
      (h : exprListToConstValues es = some vs) : ROMEvalArgsWith decls rom calls env es vs := by
    cases es with
    | nil =>
        simp only [exprListToConstValues, Option.some.injEq] at h
        subst h
        exact .nil
    | cons e es =>
        simp only [exprListToConstValues] at h
        obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, hret⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Option.pure_def, Option.some.injEq] at hret
        subst hret
        exact .cons (exprToConstValue_eval hv) (exprListToConstValues_eval hvs)
  termination_by sizeOf es
end

mutual
  theorem exprToConstValue_eval_det [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
      {calls : CallRelation F} {env : Environment F} {e : Expr F} {v w : Value F}
      (h : exprToConstValue e = some v) (heval : ROMEvalExprWith decls rom calls env e w) :
      w = v := by
    cases e with
    | literal x =>
        simp only [exprToConstValue, Option.some.injEq] at h
        cases heval
        exact h
    | tuple items =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        cases heval with
        | tuple hargs => exact congrArg Value.tuple (exprListToConstValues_eval_det hvs hargs)
    | construct e c args =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        cases heval with
        | construct hargs =>
            exact congrArg (Value.construct e c) (exprListToConstValues_eval_det hvs hargs)
    | var | project | letValue | store | load | hint | neg | binary | assertEq | ptrEq | call |
      matchValue => simp [exprToConstValue] at h
  termination_by sizeOf e

  theorem exprListToConstValues_eval_det [Field F] [DecidableEq F] {decls : Declarations}
      {rom : ROM F} {calls : CallRelation F} {env : Environment F}
      {es : List (Expr F)} {vs ws : List (Value F)}
      (h : exprListToConstValues es = some vs) (heval : ROMEvalArgsWith decls rom calls env es ws) :
      ws = vs := by
    cases es with
    | nil =>
        simp only [exprListToConstValues, Option.some.injEq] at h
        cases heval
        exact h
    | cons e es =>
        simp only [exprListToConstValues] at h
        obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, hret⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Option.pure_def, Option.some.injEq] at hret
        subst hret
        cases heval with
        | cons hhead htail =>
            exact congrArg₂ List.cons (exprToConstValue_eval_det hv hhead)
              (exprListToConstValues_eval_det hvs htail)
  termination_by sizeOf es
end

mutual
  theorem exprToConstValue_no_var (name : String) {e : Expr F} {v : Value F}
      (h : exprToConstValue e = some v) : mentionsVar name e = false := by
    cases e with
    | literal _ => simp [mentionsVar]
    | tuple items =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, _⟩ := h
        simpa [mentionsVar] using exprListToConstValues_no_var name hvs
    | construct _ _ args =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, _⟩ := h
        simpa [mentionsVar] using exprListToConstValues_no_var name hvs
    | var | project | letValue | store | load | hint | neg | binary | assertEq | ptrEq | call |
      matchValue => simp [exprToConstValue] at h
  termination_by sizeOf e

  theorem exprListToConstValues_no_var (name : String) {es : List (Expr F)} {vs : List (Value F)}
      (h : exprListToConstValues es = some vs) : mentionsVarList name es = false := by
    cases es with
    | nil => simp [mentionsVarList]
    | cons e es =>
        simp only [exprListToConstValues] at h
        obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, _⟩ := Option.bind_eq_some_iff.mp rest
        simp [mentionsVarList, exprToConstValue_no_var name hv,
          exprListToConstValues_no_var name hvs]
  termination_by sizeOf es
end

mutual
  theorem exprToConstValue_wellTyped {program : Program F} {caller : String}
      {locals : List (String × Ty)} {e : Expr F} {v : Value F} {ty : Ty}
      (h : exprToConstValue e = some v) (ht : inferType program caller locals e = .ok ty) :
      v.type = ty ∧ v.wellFormed program.enums = true := by
    cases e with
    | literal x =>
        simp only [exprToConstValue, Option.some.injEq] at h
        subst h
        simp only [inferType, except_pure_ok] at ht
        subst ht
        exact ⟨by simp [Value.type], by simp⟩
    | tuple items =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        simp only [inferType] at ht
        obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp ht
        obtain rfl := except_pure_ok.mp hret
        obtain ⟨hshape, hwf⟩ := exprListToConstValues_wellTyped hvs hts
        exact ⟨by simp [Value.type, hshape], (Value.wellFormed_tuple _ _).mpr hwf⟩
    | construct ename ctor args =>
        simp only [exprToConstValue, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        cases hfc : program.enums.findConstructor? ename ctor with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · rename_i harity
              simp only [pure_bind] at ht
              obtain ⟨ts, hts, rest⟩ := except_bind_ok.mp ht
              obtain ⟨finished, hreq, hret⟩ := except_bind_ok.mp rest
              cases finished
              obtain rfl := except_pure_ok.mp hret
              obtain ⟨hshape, hwf⟩ := exprListToConstValues_wellTyped hvs hts
              have hlen : defn.fields.length = ts.length := by
                have := inferTypes_length hts
                have : args.length = defn.fields.length := by simpa using harity
                omega
              have hcomb := congrArg (fun r : Except CheckError PUnit => r >>= fun _ =>
                (pure () : Except CheckError Unit)) hreq
              have hteq := requireTypes_ok (caller := caller) hlen
                (by simpa only [bind, Except.bind, pure, Except.pure] using hcomb)
              refine ⟨by simp [Value.type], (Value.wellFormed_construct _ _ _ _).mpr ?_⟩
              exact ⟨defn, hfc, hshape.trans hteq.symm, hwf⟩
    | var | project | letValue | store | load | hint | neg | binary | assertEq | ptrEq | call |
      matchValue => simp [exprToConstValue] at h
  termination_by sizeOf e

  theorem exprListToConstValues_wellTyped {program : Program F} {caller : String}
      {locals : List (String × Ty)} {es : List (Expr F)} {vs : List (Value F)} {ts : List Ty}
      (h : exprListToConstValues es = some vs)
      (ht : inferTypes program caller locals es = .ok ts) :
      vs.map Value.type = ts ∧ ∀ v ∈ vs, v.wellFormed program.enums = true := by
    cases es with
    | nil =>
        simp only [exprListToConstValues, Option.some.injEq] at h
        subst h
        simp only [inferTypes, except_pure_ok] at ht
        subst ht
        exact ⟨rfl, by simp⟩
    | cons e es =>
        simp only [exprListToConstValues] at h
        obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hvs, hret⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Option.pure_def, Option.some.injEq] at hret
        subst hret
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, htrest⟩ := except_bind_ok.mp ht
        obtain ⟨ts', ht₂, htret⟩ := except_bind_ok.mp htrest
        obtain rfl := except_pure_ok.mp htret
        obtain ⟨hvty, hvwf⟩ := exprToConstValue_wellTyped hv ht₁
        obtain ⟨hvsty, hvswf⟩ := exprListToConstValues_wellTyped hvs ht₂
        refine ⟨by simp [hvty, hvsty], ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hvwf
        · exact hvswf u hu'
  termination_by sizeOf es
end

/-! ## 5. `U1`: Single-Arm & Leading-Irrefutable Match Elision -/

def simplifySingleArmWith (findEnum : String → Option EnumDecl) (scrutinee : Expr F)
    (arms : List (Pattern F × Expr F)) : Expr F :=
  match arms with
  | [(pat, body)] => .letValue pat scrutinee body
  | (pat, body) :: rest =>
      if irrefutableWith findEnum pat && rest.all (fun a => !hasHint a.2) then
        .letValue pat scrutinee body
      else
        .matchValue scrutinee ((pat, body) :: rest)
  | [] => .matchValue scrutinee []

private theorem simplifySingleArm_inferType {program : Program F} {caller : String}
    {locals : List (String × Ty)} {scrutinee : Expr F} {arms : List (Pattern F × Expr F)} {ty : Ty}
    (ht : inferType program caller locals (.matchValue scrutinee arms) = .ok ty) :
    inferType program caller locals (simplifySingleArmWith program.enums.findEnum? scrutinee arms) =
      .ok ty := by
  cases arms with
  | nil => exact ht
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      simp only [inferType] at ht
      obtain ⟨sty, hscrut, hrest⟩ := except_bind_ok.mp ht
      obtain ⟨bs, hcp, hrest⟩ := except_bind_ok.mp hrest
      obtain ⟨rty, hbody, hrest⟩ := except_bind_ok.mp hrest
      obtain ⟨⟨⟩, hca, hret⟩ := except_bind_ok.mp hrest
      obtain rfl := except_pure_ok.mp hret
      have hlet : inferType program caller locals (.letValue pat scrutinee body) = .ok rty := by
        simp [inferType, hscrut, hcp, hbody, bind, Except.bind, pure, Except.pure]
      cases rest with
      | nil => exact hlet
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith]
          split
          · exact hlet
          · simp [inferType, hscrut, hcp, hbody, hca, bind, Except.bind, pure, Except.pure]

private theorem simplifySingleArm_sound [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrutinee : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrutinee arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env
      (simplifySingleArmWith program.enums.findEnum? scrutinee arms) res) :
    ROMEvalExprWith program.enums rom calls env (.matchValue scrutinee arms) res := by
  cases arms with
  | nil => exact heval
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      cases rest with
      | nil =>
          simp only [simplifySingleArmWith] at heval
          cases heval with
          | letValue hscrut hmatch hbody =>
              exact .matchValue hscrut (by simp [selectArm, hmatch]) hbody
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith] at heval
          split at heval
          · cases heval with
            | letValue hscrut hmatch hbody =>
                exact .matchValue hscrut (by simp [selectArm, hmatch]) hbody
          · exact heval

private theorem simplifySingleArm_complete [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrutinee : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrutinee arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env (.matchValue scrutinee arms) res) :
    ROMEvalExprWith program.enums rom calls env
      (simplifySingleArmWith program.enums.findEnum? scrutinee arms) res := by
  cases arms with
  | nil => exact heval
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      cases rest with
      | nil =>
          cases heval with
          | @matchValue _ _ input _ _ _ _ hscrut hsel hbody =>
              cases hm : pat.bindings input with
              | none => simp [selectArm, hm] at hsel
              | some bs =>
                  simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                  rcases hsel with ⟨rfl, rfl⟩
                  exact .letValue hscrut hm hbody
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith]
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            have hirref : pat.irrefutable program.enums = true := by
              rw [← irrefutableWith_findEnum]; exact hcond.1
            simp only [inferType] at ht
            obtain ⟨sty, hscrutT, hrestT⟩ := except_bind_ok.mp ht
            obtain ⟨bsT, hcp, _⟩ := except_bind_ok.mp hrestT
            cases heval with
            | matchValue hscrut hsel hbody =>
                obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
                obtain ⟨bs, hm⟩ := irrefutable_bindings_some
                  (by rw [hvty]; exact checkPattern_types hcp) hvwf hirref
                simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                rcases hsel with ⟨rfl, rfl⟩
                exact .letValue hscrut hm hbody
          · exact heval

private theorem simplifySingleArm_mentionsVar_scrut {decls : Declarations} {scrut : Expr F}
    {arms : List (Pattern F × Expr F)} {name : String}
    (hm : mentionsVar name scrut = true) :
    mentionsVar name (simplifySingleArmWith decls.findEnum? scrut arms) = true := by
  cases arms with
  | nil => simp [simplifySingleArmWith, mentionsVar, hm]
  | cons a rest =>
      rcases a with ⟨p, b⟩
      cases rest with
      | nil => simp [simplifySingleArmWith, mentionsVar, hm]
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith]
          split <;> simp [mentionsVar, hm]

private theorem simplifySingleArm_reaches [Field F] [DecidableEq F] {decls : Declarations}
    {rom : ROM F} {calls : CallRelation F} {scrut : Expr F} {arms : List (Pattern F × Expr F)}
    {env env' : Environment F} {sub : Expr F}
    (hr : Reaches decls rom calls env (simplifySingleArmWith decls.findEnum? scrut arms) env' sub) :
    Reaches decls rom calls env (.matchValue scrut arms) env' sub ∧
    (∀ env₁ env₂ : Environment F,
      EnvAgreeOn (simplifySingleArmWith decls.findEnum? scrut arms) env₁ env₂ →
      (sub = scrut ∧ env' = env ∧ EnvAgreeOn scrut env₁ env₂) ∨
      (∃ pat : Pattern F, ∃ bs vx, ROMEvalExprWith decls rom calls env scrut vx ∧
        selectArm vx arms = some (bs, sub) ∧ pat.bindings vx = some bs ∧
        env' = bs ++ env ∧
        EnvAgreeOn sub (bs ++ env₁) (bs ++ env₂))) := by
  cases arms with
  | nil =>
      cases hr with
      | matchScrutinee =>
          exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
            ha n (by simp [simplifySingleArmWith, mentionsVar, hn])⟩⟩
      | matchArm _ hsel => simp [selectArm] at hsel
  | cons a rest =>
      rcases a with ⟨pat, body⟩
      cases rest with
      | nil =>
          simp only [simplifySingleArmWith] at hr ⊢
          cases hr with
          | letValue =>
              exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
                ha n (by simp [mentionsVar, hn])⟩⟩
          | letBody hscrut hmatch =>
              refine ⟨.matchArm hscrut (by simp [selectArm, hmatch]), fun env₁ env₂ ha => Or.inr ?_⟩
              exact ⟨pat, _, _, hscrut, by simp [selectArm, hmatch], hmatch, rfl,
                envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
                  ha n (by simp [mentionsVar, hnb, hmb])⟩
      | cons a₂ rest' =>
          simp only [simplifySingleArmWith] at hr ⊢
          split at hr
          · rename_i hcond
            simp only [hcond, ↓reduceIte]
            cases hr with
            | letValue =>
                exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
                  ha n (by simp [mentionsVar, hn])⟩⟩
            | letBody hscrut hmatch =>
                refine ⟨.matchArm hscrut (by simp [selectArm, hmatch]),
                  fun env₁ env₂ ha => Or.inr ?_⟩
                exact ⟨pat, _, _, hscrut, by simp [selectArm, hmatch], hmatch, rfl,
                  envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
                    ha n (by simp [mentionsVar, hnb, hmb])⟩
          · rename_i hcond
            simp only [hcond, ↓reduceIte]
            cases hr with
            | matchScrutinee =>
                exact ⟨.matchScrutinee, fun _ _ ha => Or.inl ⟨rfl, rfl, fun n hn =>
                  ha n (by simp [mentionsVar, hn])⟩⟩
            | matchArm hscrut hsel =>
                rename_i bs vx
                refine ⟨.matchArm hscrut hsel, fun env₁ env₂ ha => Or.inr ?_⟩
                have hfound : ∃ p, (p, sub) ∈ (pat, body) :: a₂ :: rest' ∧ p.bindings vx = some bs := by
                  generalize hL : ((pat, body) :: a₂ :: rest') = L at hsel ⊢
                  clear hL hcond ha hscrut
                  induction L with
                  | nil => simp [selectArm] at hsel
                  | cons x xs ih =>
                      rcases x with ⟨px, bx⟩
                      cases hm : px.bindings vx with
                      | some bs' =>
                          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
                          rcases hsel with ⟨rfl, rfl⟩
                          exact ⟨px, List.mem_cons_self, hm⟩
                      | none =>
                          obtain ⟨p', hmem, hm'⟩ := ih (by simpa [selectArm, hm] using hsel)
                          exact ⟨p', List.mem_cons_of_mem _ hmem, hm'⟩
                obtain ⟨p, hmem, hmatch⟩ := hfound
                exact ⟨p, bs, vx, hscrut, hsel, hmatch, rfl,
                  envAgreeOn_append_of_bindings hmatch fun n hnb hmb =>
                    ha n (by simp [mentionsVar, mentionsVarArms_of_mem hmem hnb hmb])⟩

/-! ## 6. `U2`: Fallthrough Constructor Arm Collapse -/

/-- Split a nonempty list into `(init, last)`. -/
private def splitLast? : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLast? (y :: rest) with
      | some (init, last) => some (x :: init, last)
      | none => none

private theorem splitLast?_spec {xs init : List α} {last : α}
    (h : splitLast? xs = some (init, last)) : xs = init ++ [last] := by
  match xs with
  | [] => simp [splitLast?] at h
  | [x] =>
      simp only [splitLast?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | x :: y :: rest =>
      simp only [splitLast?] at h
      cases hs : splitLast? (y :: rest) with
      | none => simp [hs] at h
      | some p =>
          rcases p with ⟨i, l⟩
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [splitLast?_spec hs]

/-- Extract constructor names for a list of arms matching the same enum `enumName`,
requiring pairwise distinct constructor names. -/
private def distinctEnumArmCtors (enumName : String) :
    List (Pattern F × Expr F) → List String → Option (List String)
  | [], seen => some seen
  | (.construct e c _, _) :: rest, seen =>
      if e == enumName && !seen.contains c then
        distinctEnumArmCtors enumName rest (c :: seen)
      else none
  | _, _ => none

private theorem distinctEnumArmCtors_spec {enumName : String} {arms : List (Pattern F × Expr F)}
    {seen out : List String} (h : distinctEnumArmCtors enumName arms seen = some out) :
    (∀ arm ∈ arms, ∃ c pats, arm.1 = .construct enumName c pats ∧ c ∉ seen) ∧
    (arms.map fun a => match a.1 with | .construct _ c _ => c | _ => "").Nodup ∧
    ∀ c, c ∈ out ↔ c ∈ seen ∨ ∃ pats b, (.construct enumName c pats, b) ∈ arms := by
  induction arms generalizing seen with
  | nil =>
      simp only [distinctEnumArmCtors, Option.some.injEq] at h
      subst h
      exact ⟨by simp, List.nodup_nil, by simp⟩
  | cons arm rest ih =>
      rcases arm with ⟨pat, body⟩
      cases pat with
      | wildcard | bind _ | literal _ | tuple _ => simp [distinctEnumArmCtors] at h
      | construct e c pats =>
          simp only [distinctEnumArmCtors] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
            rcases hcond with ⟨rfl, hnotBool⟩
            have hnot : c ∉ seen := by
              intro hm
              have : seen.contains c = true := List.contains_iff_mem.mpr hm
              rw [this] at hnotBool
              cases hnotBool
            obtain ⟨hall, hnodup, hout⟩ := ih h
            refine ⟨?_, ?_, ?_⟩
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact ⟨c, pats, rfl, hnot⟩
              · obtain ⟨c', ps', hp', hns'⟩ := hall a ha'
                exact ⟨c', ps', hp', fun hm => hns' (List.mem_cons_of_mem _ hm)⟩
            · simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, hnodup⟩
              intro hmem
              obtain ⟨a, ha, hca⟩ := List.mem_map.mp hmem
              obtain ⟨c', ps', hp', hns'⟩ := hall a ha
              rw [hp'] at hca
              simp only at hca
              subst hca
              exact hns' List.mem_cons_self
            · intro x
              rw [hout x]
              constructor
              · rintro (hxs | ⟨ps, b, hmem⟩)
                · rcases List.mem_cons.mp hxs with rfl | hxs'
                  · exact Or.inr ⟨pats, body, List.mem_cons_self⟩
                  · exact Or.inl hxs'
                · exact Or.inr ⟨ps, b, List.mem_cons_of_mem _ hmem⟩
              · rintro (hxs | ⟨ps, b, hmem⟩)
                · exact Or.inl (List.mem_cons_of_mem _ hxs)
                · rcases List.mem_cons.mp hmem with hhead | htail
                  · cases hhead; exact Or.inl List.mem_cons_self
                  · exact Or.inr ⟨ps, b, htail⟩
          · cases h

private def allSubpatsIrref (findEnum : String → Option EnumDecl) :
    List (Pattern F × Expr F) → Bool
  | [] => true
  | (.construct _ _ pats, _) :: rest =>
      pats.all (irrefutableWith findEnum) && allSubpatsIrref findEnum rest
  | _ => false

private theorem allSubpatsIrref_spec {decls : Declarations} {arms : List (Pattern F × Expr F)}
    (h : allSubpatsIrref decls.findEnum? arms = true) :
    ∀ e c pats b, (.construct e c pats, b) ∈ arms → ∀ p ∈ pats, p.irrefutable decls = true := by
  induction arms with
  | nil => intro _ _ _ _ hm; cases hm
  | cons a rest ih =>
      rcases a with ⟨pat, body⟩
      cases pat with
      | wildcard | bind _ | literal _ | tuple _ => simp [allSubpatsIrref] at h
      | construct e' c' pats' =>
          simp only [allSubpatsIrref, Bool.and_eq_true, List.all_eq_true] at h
          intro e c pats b hm
          rcases List.mem_cons.mp hm with hhead | htail
          · cases hhead
            intro p hp
            rw [← irrefutableWith_findEnum]
            exact h.1 p hp
          · exact ih h.2 e c pats b htail

/-- Pick the most frequent eligible (binding-free, hint-free) body among `arms`, returning
`(body, count)` when at least one eligible arm exists. -/
private def pickBestFallthroughBody [DecidableEq F]
    (arms : List (Pattern F × Expr F)) : Option (Expr F × Nat) :=
  let eligible := arms.filter fun (p, b) => patBindingsFree p && !hasHint b
  eligible.foldl (init := none) fun best (_, candidate) =>
    let count := (eligible.filter fun (_, b) => b == candidate).length
    match best with
    | none => some (candidate, count)
    | some (_, bestCount) => if count > bestCount then some (candidate, count) else best

private theorem pickBestFallthroughBody_mem [DecidableEq F] {arms : List (Pattern F × Expr F)}
    {body : Expr F} {count : Nat}
    (h : pickBestFallthroughBody arms = some (body, count)) :
    ∃ p, (p, body) ∈ arms ∧ patBindingsFree p = true ∧ hasHint body = false := by
  unfold pickBestFallthroughBody at h
  set eligible := arms.filter fun (p, b) => patBindingsFree p && !hasHint b
  have hfold : ∀ (xs : List (Pattern F × Expr F)) (init : Option (Expr F × Nat)),
      (∀ b c, init = some (b, c) → ∃ p, (p, b) ∈ eligible) →
      (∀ x ∈ xs, x ∈ eligible) →
      ∀ b c, xs.foldl (init := init) (fun best (_, candidate) =>
        let cnt := (eligible.filter fun (_, b) => b == candidate).length
        match best with
        | none => some (candidate, cnt)
        | some (_, bestCount) => if cnt > bestCount then some (candidate, cnt) else best) =
        some (b, c) →
      ∃ p, (p, b) ∈ eligible := by
    intro xs
    induction xs with
    | nil =>
        intro init hinit _ b c hres
        exact hinit b c hres
    | cons x xs ih =>
        intro init hinit hsub b c hres
        rcases x with ⟨px, bx⟩
        simp only [List.foldl_cons] at hres
        apply ih _ _ (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) b c hres
        intro b' c' hnext
        cases init with
        | none =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hnext
            rcases hnext with ⟨rfl, _⟩
            exact ⟨px, hsub (px, bx) List.mem_cons_self⟩
        | some pinit =>
            rcases pinit with ⟨bi, ci⟩
            dsimp only at hnext
            split at hnext
            · simp only [Option.some.injEq, Prod.mk.injEq] at hnext
              rcases hnext with ⟨rfl, _⟩
              exact ⟨px, hsub (px, bx) List.mem_cons_self⟩
            · exact hinit b' c' hnext
  obtain ⟨p, hp⟩ := hfold eligible none (by intro _ _ hc; cases hc) (fun _ hx => hx) body count h
  simp only [eligible, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact ⟨p, hp.1, hp.2.1, hp.2.2⟩

private def collapseCaseA [DecidableEq F] (prefixArms : List (Pattern F × Expr F))
    (defBody : Expr F) (origArms : List (Pattern F × Expr F)) : List (Pattern F × Expr F) :=
  match prefixArms with
  | (.construct enumName _ _, _) :: _ =>
      match distinctEnumArmCtors enumName prefixArms [] with
      | some _ =>
          let kept := prefixArms.filter fun (p, b) =>
            !(patBindingsFree p && b == defBody && !hasHint b)
          if kept.length < prefixArms.length then kept ++ [(.wildcard, defBody)] else origArms
      | none => origArms
  | _ => origArms

private def collapseCaseB [DecidableEq F] (findEnum : String → Option EnumDecl)
    (arms : List (Pattern F × Expr F)) : List (Pattern F × Expr F) :=
  match arms with
  | (.construct enumName _ _, _) :: _ =>
      match findEnum enumName, distinctEnumArmCtors enumName arms [] with
      | some enumDecl, some seenCtors =>
          if enumDecl.constructors.length ≥ 2 &&
              allSubpatsIrref findEnum arms &&
              enumDecl.constructors.all (fun c => seenCtors.contains c.name) then
            match pickBestFallthroughBody arms with
            | some (defBody, count) =>
                if count ≥ 2 then
                  let kept := arms.filter fun (p, b) =>
                    !(patBindingsFree p && b == defBody && !hasHint b)
                  kept ++ [(.wildcard, defBody)]
                else arms
            | none => arms
          else arms
      | _, _ => arms
  | _ => arms

/-- `U2`: Collapse redundant binding-free, hint-free constructor arms with identical bodies into
a single trailing `.wildcard` arm. Handles both matches already ending in `.wildcard` (Case A)
and exhaustive constructor matches without a `.wildcard` (Case B). -/
def collapseFallthroughArmsWith [DecidableEq F] (findEnum : String → Option EnumDecl)
    (arms : List (Pattern F × Expr F)) : List (Pattern F × Expr F) :=
  match splitLast? arms with
  | some (prefixArms, (.wildcard, defBody)) => collapseCaseA prefixArms defBody arms
  | _ => collapseCaseB findEnum arms

/-! ### `U2` Proofs -/

private theorem selectArm_distinct_ctor_hit [DecidableEq F] {enumName c : String}
    {pats : List (Pattern F)} {body : Expr F} {args : List (Value F)} {bs : Environment F}
    {as tail : List (Pattern F × Expr F)}
    (hall : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps')
    (hnodup : (as.map fun a => match a.1 with | .construct _ c' _ => c' | _ => "").Nodup)
    (hmem : (.construct enumName c pats, body) ∈ as)
    (hmatch : Pattern.bindingsList pats args = some bs) :
    selectArm (.construct enumName c args) (as ++ tail) = some (bs, body) := by
  induction as with
  | nil => cases hmem
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl⟩ := hall (p, b) List.mem_cons_self
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.cons_append, selectArm]
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        simp [Pattern.bindings, hmatch]
      · have hne : c' ≠ c := by
          intro heq
          subst c'
          exact hnodup.1 (List.mem_map.mpr ⟨(.construct enumName c pats, body), htail, rfl⟩)
        have hnone : (Pattern.construct enumName c' ps').bindings (.construct enumName c args) =
            none := by
          simp [Pattern.bindings, hne]
        rw [hnone]
        exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnodup.2 htail

private theorem selectArm_distinct_ctor_miss [DecidableEq F] {enumName c : String}
    {args : List (Value F)} {as tail : List (Pattern F × Expr F)}
    (hmiss : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps' ∧ c' ≠ c) :
    selectArm (.construct enumName c args) (as ++ tail) =
      selectArm (.construct enumName c args) tail := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl, hne⟩ := hmiss (p, b) List.mem_cons_self
      simp only [List.cons_append, selectArm, Pattern.bindings, hne, and_false, ↓reduceIte]
      exact ih (fun x hx => hmiss x (List.mem_cons_of_mem _ hx))

private theorem selectArm_non_construct_skip [DecidableEq F] {enumName : String}
    {v : Value F} {as tail : List (Pattern F × Expr F)}
    (hall : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps')
    (hnot : ∀ c args, v ≠ .construct enumName c args) :
    selectArm v (as ++ tail) = selectArm v tail := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl⟩ := hall (p, b) List.mem_cons_self
      have hnone : (Pattern.construct enumName c' ps').bindings v = none := by
        cases v with
        | field | tuple | ptr => simp [Pattern.bindings]
        | construct e c args =>
            simp only [Pattern.bindings]
            have hne : ¬(enumName = e ∧ c' = c) := by
              rintro ⟨he, hc⟩
              subst he; subst hc
              exact hnot c' args rfl
            simp [hne]
      simp only [List.cons_append, selectArm, hnone]
      exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem selectArm_distinct_ctor_fail [DecidableEq F] {enumName c : String}
    {pats : List (Pattern F)} {body : Expr F} {args : List (Value F)}
    {as tail : List (Pattern F × Expr F)}
    (hall : ∀ a ∈ as, ∃ c' ps', a.1 = .construct enumName c' ps')
    (hnodup : (as.map fun a => match a.1 with | .construct _ c' _ => c' | _ => "").Nodup)
    (hmem : (.construct enumName c pats, body) ∈ as)
    (hfail : Pattern.bindingsList pats args = none) :
    selectArm (.construct enumName c args) (as ++ tail) =
      selectArm (.construct enumName c args) tail := by
  induction as with
  | nil => cases hmem
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨c', ps', rfl⟩ := hall (p, b) List.mem_cons_self
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.cons_append, selectArm]
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        simp only [Pattern.bindings, and_self, ↓reduceIte, hfail]
        apply selectArm_distinct_ctor_miss
        intro x hx
        obtain ⟨cx, px, hpx⟩ := hall x (List.mem_cons_of_mem _ hx)
        refine ⟨cx, px, hpx, ?_⟩
        intro heq
        subst cx
        exact hnodup.1 (List.mem_map.mpr ⟨x, hx, by simp [hpx]⟩)
      · have hne : c' ≠ c := by
          intro heq; subst c'
          exact hnodup.1 (List.mem_map.mpr ⟨(.construct enumName c pats, body), htail, rfl⟩)
        simp only [Pattern.bindings, hne, and_false, ↓reduceIte]
        exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnodup.2 htail

private theorem nodup_map_filter {α β : Type} {f : α → β} {p : α → Bool} {xs : List α}
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      simp only [List.filter_cons]
      split
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hm
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
        exact h.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hfy⟩)
      · exact ih h.2

private theorem checkArms_mem {program : Program F} {caller : String}
    {locals : List (String × Ty)} {sty rty : Ty} {arms : List (Pattern F × Expr F)}
    (h : checkArms program caller locals sty rty arms = .ok ()) :
    ∀ pat body, (pat, body) ∈ arms →
      ∃ bs, checkPattern program.enums caller pat sty = .ok bs ∧
        inferType program caller (bs ++ locals) body = .ok rty := by
  induction arms with
  | nil => intro _ _ hm; cases hm
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [checkArms] at h
      obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp h
      obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
      obtain ⟨⟨⟩, hreq, hrest⟩ := except_bind_ok.mp h2
      have hbt := requireType_ok hreq
      subst hbt
      intro pat body hm
      rcases List.mem_cons.mp hm with hhead | htail
      · cases hhead; exact ⟨bs, hcp, hb⟩
      · exact ih hrest pat body htail

private theorem checkArms_of_forall {program : Program F} {caller : String}
    {locals : List (String × Ty)} {sty rty : Ty} {arms : List (Pattern F × Expr F)}
    (h : ∀ pat body, (pat, body) ∈ arms →
      ∃ bs, checkPattern program.enums caller pat sty = .ok bs ∧
        inferType program caller (bs ++ locals) body = .ok rty) :
    checkArms program caller locals sty rty arms = .ok () := by
  induction arms with
  | nil => simp [checkArms, pure, Except.pure]
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      obtain ⟨bs, hcp, hb⟩ := h p b List.mem_cons_self
      have hrest := ih (fun pat body hm => h pat body (List.mem_cons_of_mem _ hm))
      simp [checkArms, hcp, hb, requireType, hrest, bind, Except.bind, pure, Except.pure]

private theorem matchValue_inferType_iff {program : Program F} {caller : String}
    {locals : List (String × Ty)} {scrut : Expr F} {arms : List (Pattern F × Expr F)} {rty : Ty} :
    inferType program caller locals (.matchValue scrut arms) = .ok rty ↔
      arms ≠ [] ∧ ∃ sty, inferType program caller locals scrut = .ok sty ∧
        checkArms program caller locals sty rty arms = .ok () := by
  constructor
  · intro h
    simp only [inferType] at h
    obtain ⟨sty, hscrut, hrest⟩ := except_bind_ok.mp h
    cases arms with
    | nil => simp at hrest
    | cons a rest =>
        rcases a with ⟨p, b⟩
        obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp hrest
        obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
        obtain ⟨⟨⟩, hca, hret⟩ := except_bind_ok.mp h2
        obtain rfl := except_pure_ok.mp hret
        exact ⟨List.cons_ne_nil _ _, sty, hscrut,
          by simp [checkArms, hcp, hb, requireType, hca, bind, Except.bind, pure, Except.pure]⟩
  · rintro ⟨hne, sty, hscrut, hca⟩
    cases arms with
    | nil => exact absurd rfl hne
    | cons a rest =>
        rcases a with ⟨p, b⟩
        simp only [checkArms] at hca
        obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp hca
        obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
        obtain ⟨⟨⟩, hreq, hrest⟩ := except_bind_ok.mp h2
        have hbt := requireType_ok hreq
        subst hbt
        simp [inferType, hscrut, hcp, hb, hrest, bind, Except.bind, pure, Except.pure]

private theorem collapseCaseA_checkArms [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {sty rty : Ty}
    {prefixArms arms : List (Pattern F × Expr F)} {defBody : Expr F}
    (harmeq : arms = prefixArms ++ [(.wildcard, defBody)]) (hne : arms ≠ [])
    (hca : checkArms program caller locals sty rty arms = .ok ()) :
    collapseCaseA prefixArms defBody arms ≠ [] ∧
    checkArms program caller locals sty rty (collapseCaseA prefixArms defBody arms) = .ok () := by
  have hall := checkArms_mem hca
  unfold collapseCaseA
  cases prefixArms with
  | nil => exact ⟨hne, hca⟩
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => exact ⟨hne, hca⟩
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hd : distinctEnumArmCtors enumName ((.construct enumName c₀ ps₀, b₀) :: rest₀) [] with
          | none => exact ⟨hne, hca⟩
          | some seen =>
              dsimp only
              split
              · refine ⟨by simp, checkArms_of_forall ?_⟩
                intro pat body hmem
                rcases List.mem_append.mp hmem with hkept | hwild
                · exact hall pat body
                    (by rw [harmeq]; exact List.mem_append_left _ (List.mem_filter.mp hkept).1)
                · simp only [List.mem_singleton, Prod.mk.injEq] at hwild
                  rcases hwild with ⟨rfl, rfl⟩
                  exact hall .wildcard body (by rw [harmeq]; simp)
              · exact ⟨hne, hca⟩

private theorem collapseCaseB_checkArms [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {sty rty : Ty}
    {arms : List (Pattern F × Expr F)} (hne : arms ≠ [])
    (hca : checkArms program caller locals sty rty arms = .ok ()) :
    collapseCaseB program.enums.findEnum? arms ≠ [] ∧
    checkArms program caller locals sty rty (collapseCaseB program.enums.findEnum? arms) = .ok () := by
  have hall := checkArms_mem hca
  unfold collapseCaseB
  cases arms with
  | nil => exact ⟨hne, hca⟩
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => exact ⟨hne, hca⟩
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hfe : program.enums.findEnum? enumName with
          | none => exact ⟨hne, hca⟩
          | some edecl =>
              cases hd : distinctEnumArmCtors enumName ((.construct enumName c₀ ps₀, b₀) :: rest₀) [] with
              | none => exact ⟨hne, hca⟩
              | some seen =>
                  dsimp only
                  split
                  · cases hpick : pickBestFallthroughBody ((.construct enumName c₀ ps₀, b₀) :: rest₀) with
                    | none => exact ⟨hne, hca⟩
                    | some best =>
                        rcases best with ⟨defBody, count⟩
                        dsimp only
                        split
                        · obtain ⟨pDef, hDefMem, hDefFree, _⟩ :=
                            pickBestFallthroughBody_mem hpick
                          obtain ⟨bsDef, hcpDef, hbDef⟩ := hall pDef defBody hDefMem
                          have hbsDef : bsDef = [] :=
                            patBindingsFree_patternTypes hDefFree (checkPattern_types hcpDef)
                          subst hbsDef
                          refine ⟨by simp, checkArms_of_forall ?_⟩
                          intro pat body hmem
                          rcases List.mem_append.mp hmem with hkept | hwild
                          · exact hall pat body (List.mem_filter.mp hkept).1
                          · simp only [List.mem_singleton, Prod.mk.injEq] at hwild
                            rcases hwild with ⟨rfl, rfl⟩
                            exact ⟨[], by simp [checkPattern, patternTypes, findDuplicate,
                              bind, Except.bind, pure, Except.pure], hbDef⟩
                        · exact ⟨hne, hca⟩
                  · exact ⟨hne, hca⟩

private theorem collapseFallthroughArms_checkArms [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {sty rty : Ty}
    {arms : List (Pattern F × Expr F)} (hne : arms ≠ [])
    (hca : checkArms program caller locals sty rty arms = .ok ()) :
    collapseFallthroughArmsWith program.enums.findEnum? arms ≠ [] ∧
    checkArms program caller locals sty rty
      (collapseFallthroughArmsWith program.enums.findEnum? arms) = .ok () := by
  unfold collapseFallthroughArmsWith
  cases hs : splitLast? arms with
  | none => exact collapseCaseB_checkArms hne hca
  | some pair =>
      rcases pair with ⟨prefixArms, lastPat, defBody⟩
      cases lastPat with
      | wildcard => exact collapseCaseA_checkArms (splitLast?_spec hs) hne hca
      | bind _ | literal _ | tuple _ | construct _ _ _ => exact collapseCaseB_checkArms hne hca

private theorem collapseFallthroughArms_inferType [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {scrut : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty}
    (ht : inferType program caller locals (.matchValue scrut arms) = .ok ty) :
    inferType program caller locals
      (.matchValue scrut (collapseFallthroughArmsWith program.enums.findEnum? arms)) = .ok ty := by
  obtain ⟨hne, sty, hscrut, hca⟩ := matchValue_inferType_iff.mp ht
  obtain ⟨hne', hca'⟩ := collapseFallthroughArms_checkArms hne hca
  exact matchValue_inferType_iff.mpr ⟨hne', sty, hscrut, hca'⟩

private theorem collapseCaseA_selectArm_eq [DecidableEq F]
    {prefixArms arms : List (Pattern F × Expr F)} {defBody : Expr F} {v : Value F}
    (harmeq : arms = prefixArms ++ [(.wildcard, defBody)]) :
    selectArm v (collapseCaseA prefixArms defBody arms) = selectArm v arms := by
  unfold collapseCaseA
  cases prefixArms with
  | nil => rfl
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => rfl
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hd : distinctEnumArmCtors enumName ((.construct enumName c₀ ps₀, b₀) :: rest₀) [] with
          | none => rfl
          | some seen =>
              dsimp only
              split
              · rename_i hlen
                set pref := (Pattern.construct enumName c₀ ps₀, b₀) :: rest₀
                set pred : Pattern F × Expr F → Bool :=
                  fun (p, b) => !(patBindingsFree p && b == defBody && !hasHint b)
                obtain ⟨hall0, hnodup, hseen⟩ := distinctEnumArmCtors_spec hd
                have hall : ∀ a ∈ pref, ∃ c' ps', a.1 = .construct enumName c' ps' :=
                  fun a ha => let ⟨c', ps', hp, _⟩ := hall0 a ha; ⟨c', ps', hp⟩
                rw [harmeq]
                cases v with
                | field | tuple | ptr =>
                    rw [selectArm_non_construct_skip (fun a ha => hall a (List.mem_filter.mp ha).1)
                        (by intro _ _ h; cases h),
                      selectArm_non_construct_skip hall (by intro _ _ h; cases h)]
                | construct e_v c_v args_v =>
                    by_cases heq : e_v = enumName
                    · subst heq
                      by_cases hmem : ∃ ps_v body_v, (.construct e_v c_v ps_v, body_v) ∈ pref
                      · obtain ⟨ps_v, body_v, hArmMem⟩ := hmem
                        cases hkeep : pred (.construct e_v c_v ps_v, body_v) with
                        | true =>
                            have hkeptMem : (.construct e_v c_v ps_v, body_v) ∈ pref.filter pred :=
                              List.mem_filter.mpr ⟨hArmMem, hkeep⟩
                            cases hm : Pattern.bindingsList ps_v args_v with
                            | some bs =>
                                rw [selectArm_distinct_ctor_hit
                                    (fun a ha => hall a (List.mem_filter.mp ha).1)
                                    (nodup_map_filter hnodup) hkeptMem hm,
                                  selectArm_distinct_ctor_hit hall hnodup hArmMem hm]
                            | none =>
                                rw [selectArm_distinct_ctor_fail
                                    (fun a ha => hall a (List.mem_filter.mp ha).1)
                                    (nodup_map_filter hnodup) hkeptMem hm,
                                  selectArm_distinct_ctor_fail hall hnodup hArmMem hm]
                        | false =>
                            simp only [pred, Bool.not_eq_false', Bool.and_eq_true,
                              Bool.not_eq_true'] at hkeep
                            have hfree := hkeep.1.1
                            have hbodyEq : body_v = defBody := expr_eq_of_beq hkeep.1.2
                            subst body_v
                            have hmiss : ∀ a ∈ pref.filter pred,
                                ∃ c' ps', a.1 = .construct e_v c' ps' ∧ c' ≠ c_v := by
                              intro a ha
                              obtain ⟨haMem, haPred⟩ := List.mem_filter.mp ha
                              obtain ⟨c', ps', hpa⟩ := hall a haMem
                              refine ⟨c', ps', hpa, ?_⟩
                              intro hce
                              subst c'
                              have hsame : a = (.construct e_v c_v ps_v, defBody) := by
                                clear hd harmeq hlen hseen hall0 hfree hkeep haPred ha
                                generalize hL : pref = L at hall hnodup haMem hArmMem
                                clear hL pref
                                induction L with
                                | nil => cases haMem
                                | cons x xs ih =>
                                    simp only [List.map_cons, List.nodup_cons] at hnodup
                                    rcases List.mem_cons.mp haMem with rfl | ha' <;>
                                      rcases List.mem_cons.mp hArmMem with h1 | h2
                                    · exact h1.symm
                                    · exfalso
                                      exact hnodup.1 (List.mem_map.mpr
                                        ⟨(.construct e_v c_v ps_v, defBody), h2, by simp [hpa]⟩)
                                    · exfalso; subst h1
                                      exact hnodup.1 (List.mem_map.mpr ⟨a, ha', by simp [hpa]⟩)
                                    · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hnodup.2 ha' h2
                              rw [hsame] at haPred
                              simp [pred, hfree, hkeep.1.2, hkeep.2] at haPred
                            rw [selectArm_distinct_ctor_miss hmiss]
                            cases hm : Pattern.bindingsList ps_v args_v with
                            | some bs =>
                                have hbsNil : bs = [] :=
                                  patBindingsFree_bindings (val := .construct e_v c_v args_v) hfree
                                    (by simp [Pattern.bindings, hm])
                                subst hbsNil
                                rw [selectArm_distinct_ctor_hit hall hnodup hArmMem hm]
                                simp [selectArm, Pattern.bindings]
                            | none =>
                                rw [selectArm_distinct_ctor_fail hall hnodup hArmMem hm]
                      · have hmissPref : ∀ a ∈ pref, ∃ c' ps', a.1 = .construct e_v c' ps' ∧ c' ≠ c_v := by
                          intro a ha
                          obtain ⟨c', ps', hpa⟩ := hall a ha
                          refine ⟨c', ps', hpa, ?_⟩
                          intro hce; subst c'
                          rcases a with ⟨pa, ba⟩
                          dsimp only at hpa; subst hpa
                          exact hmem ⟨ps', ba, ha⟩
                        rw [selectArm_distinct_ctor_miss (fun a ha => hmissPref a (List.mem_filter.mp ha).1),
                          selectArm_distinct_ctor_miss hmissPref]
                    · rw [selectArm_non_construct_skip (fun a ha => hall a (List.mem_filter.mp ha).1)
                          (by intro _ _ h; cases h; exact heq rfl),
                        selectArm_non_construct_skip hall (by intro _ _ h; cases h; exact heq rfl)]
              · rfl

private theorem collapseCaseB_selectArm_eq [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {rty : Ty}
    {arms : List (Pattern F × Expr F)} {v : Value F}
    (hca : checkArms program caller locals v.type rty arms = .ok ())
    (hwf : v.wellFormed program.enums = true) :
    selectArm v (collapseCaseB program.enums.findEnum? arms) = selectArm v arms := by
  unfold collapseCaseB
  cases arms with
  | nil => rfl
  | cons a₀ rest₀ =>
      rcases a₀ with ⟨p₀, b₀⟩
      cases p₀ with
      | wildcard | bind _ | literal _ | tuple _ => rfl
      | construct enumName c₀ ps₀ =>
          dsimp only
          cases hfe : program.enums.findEnum? enumName with
          | none => rfl
          | some edecl =>
              set allArms := (Pattern.construct enumName c₀ ps₀, b₀) :: rest₀
              cases hd : distinctEnumArmCtors enumName allArms [] with
              | none => rfl
              | some seen =>
                  dsimp only
                  split
                  · rename_i hcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    cases hpick : pickBestFallthroughBody allArms with
                    | none => rfl
                    | some best =>
                        rcases best with ⟨defBody, count⟩
                        dsimp only
                        split
                        · obtain ⟨hall0, hnodup, hseen⟩ := distinctEnumArmCtors_spec hd
                          have hall : ∀ a ∈ allArms, ∃ c' ps', a.1 = .construct enumName c' ps' :=
                            fun a ha => let ⟨c', ps', hp, _⟩ := hall0 a ha; ⟨c', ps', hp⟩
                          have hmem0 : (.construct enumName c₀ ps₀, b₀) ∈ allArms := List.mem_cons_self
                          obtain ⟨bs₀, hcp₀, _⟩ := checkArms_mem hca _ _ hmem0
                          have hpt₀ := checkPattern_types hcp₀
                          simp only [patternTypes] at hpt₀
                          obtain ⟨_, hreq₀, _⟩ := except_bind_ok.mp hpt₀
                          have hvty : v.type = .enum enumName := (requireType_ok hreq₀).symm
                          cases v with
                          | field | tuple | ptr => simp [Value.type] at hvty
                          | construct e_v c_v args_v =>
                              simp only [Value.type, Ty.enum.injEq] at hvty
                              subst e_v
                              obtain ⟨cdecl, hfc, hfields, hargsWF⟩ :=
                                (Value.wellFormed_construct _ _ _ _).mp hwf
                              simp only [Declarations.findConstructor?, hfe, Option.bind_some] at hfc
                              have hcdeclMem : cdecl ∈ edecl.constructors := List.mem_of_find?_eq_some hfc
                              have hcdeclName : cdecl.name = c_v := by simpa using List.find?_some hfc
                              have hcInSeen : c_v ∈ seen := by
                                simp only [List.all_eq_true] at hcond
                                rw [← hcdeclName]
                                exact List.contains_iff_mem.mp (hcond.2 cdecl hcdeclMem)
                              have hExArm : ∃ ps_v body_v, (.construct enumName c_v ps_v, body_v) ∈ allArms := by
                                rcases (hseen c_v).mp hcInSeen with hnil | hfound
                                · cases hnil
                                · exact hfound
                              obtain ⟨ps_v, body_v, hArmMem⟩ := hExArm
                              obtain ⟨bsT, hcpv, _⟩ := checkArms_mem hca _ _ hArmMem
                              have hptv := checkPattern_types hcpv
                              have hfc' : program.enums.findConstructor? enumName c_v = some cdecl := by
                                simp [Declarations.findConstructor?, hfe, hfc]
                              simp only [patternTypes, Value.type, requireType, ↓reduceIte,
                                bind, Except.bind, pure, Except.pure, hfc'] at hptv
                              split at hptv
                              · cases hptv
                              · rw [← hfields] at hptv
                                obtain ⟨bs, hbs⟩ := irrefutable_bindingsList_some hptv hargsWF
                                  (allSubpatsIrref_spec hcond.1.2 enumName c_v ps_v body_v hArmMem)
                                have horig : selectArm (.construct enumName c_v args_v) allArms =
                                    some (bs, body_v) := by
                                  simpa only [List.append_nil] using
                                    selectArm_distinct_ctor_hit (tail := []) hall hnodup hArmMem hbs
                                rw [horig]
                                set pred : Pattern F × Expr F → Bool :=
                                  fun (p, b) => !(patBindingsFree p && b == defBody && !hasHint b)
                                cases hkeep : pred (.construct enumName c_v ps_v, body_v) with
                                | true =>
                                    have hkeptMem : (.construct enumName c_v ps_v, body_v) ∈
                                        allArms.filter pred :=
                                      List.mem_filter.mpr ⟨hArmMem, hkeep⟩
                                    exact selectArm_distinct_ctor_hit
                                      (fun a ha => hall a (List.mem_filter.mp ha).1)
                                      (nodup_map_filter hnodup) hkeptMem hbs
                                | false =>
                                    simp only [pred, Bool.not_eq_false', Bool.and_eq_true,
                                      Bool.not_eq_true'] at hkeep
                                    have hfree : patBindingsFree (.construct enumName c_v ps_v) = true :=
                                      hkeep.1.1
                                    have hbodyEq : body_v = defBody := expr_eq_of_beq hkeep.1.2
                                    have hbsNil : bs = [] :=
                                      patBindingsFree_bindings (val := .construct enumName c_v args_v)
                                        hfree (by simp [Pattern.bindings, hbs])
                                    subst body_v; subst hbsNil
                                    have hmiss : ∀ a ∈ allArms.filter pred,
                                        ∃ c' ps', a.1 = .construct enumName c' ps' ∧ c' ≠ c_v := by
                                      intro a ha
                                      obtain ⟨haMem, haPred⟩ := List.mem_filter.mp ha
                                      obtain ⟨c', ps', hpa⟩ := hall a haMem
                                      refine ⟨c', ps', hpa, ?_⟩
                                      intro heq
                                      subst c'
                                      have hsame : a = (.construct enumName c_v ps_v, defBody) := by
                                        clear hca hwf hfe hd hcond hpick hcp₀ hpt₀ hfc hfields hargsWF
                                          hcpv hptv hbs horig hfree hkeep haPred hall0 hseen ha hmem0
                                        generalize hL : allArms = L at hall hnodup haMem hArmMem
                                        clear hL allArms
                                        induction L with
                                        | nil => cases haMem
                                        | cons x xs ih =>
                                            simp only [List.map_cons, List.nodup_cons] at hnodup
                                            rcases List.mem_cons.mp haMem with rfl | ha' <;>
                                              rcases List.mem_cons.mp hArmMem with h1 | h2
                                            · exact h1.symm
                                            · exfalso
                                              exact hnodup.1 (List.mem_map.mpr
                                                ⟨(.construct enumName c_v ps_v, defBody), h2, by simp [hpa]⟩)
                                            · exfalso; subst h1
                                              exact hnodup.1 (List.mem_map.mpr ⟨a, ha', by simp [hpa]⟩)
                                            · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hnodup.2 ha' h2
                                      rw [hsame] at haPred
                                      simp [pred, hfree, hkeep.1.2, hkeep.2] at haPred
                                    rw [selectArm_distinct_ctor_miss hmiss]
                                    simp [selectArm, Pattern.bindings]
                        · rfl
                  · rfl

/-- Core semantic equivalence of `U2`: for any well-formed value `v` of the scrutinee's checked
type, `selectArm v (collapseFallthroughArmsWith ... arms) = selectArm v arms`. -/
private theorem collapseFallthroughArms_selectArm_eq [DecidableEq F] {program : Program F}
    {caller : String} {locals : List (String × Ty)} {rty : Ty}
    {arms : List (Pattern F × Expr F)} {v : Value F}
    (hca : checkArms program caller locals v.type rty arms = .ok ())
    (hwf : v.wellFormed program.enums = true) :
    selectArm v (collapseFallthroughArmsWith program.enums.findEnum? arms) = selectArm v arms := by
  unfold collapseFallthroughArmsWith
  cases hs : splitLast? arms with
  | none => exact collapseCaseB_selectArm_eq hca hwf
  | some pair =>
      rcases pair with ⟨prefixArms, lastPat, defBody⟩
      cases lastPat with
      | wildcard => exact collapseCaseA_selectArm_eq (splitLast?_spec hs)
      | bind _ | literal _ | tuple _ | construct _ _ _ => exact collapseCaseB_selectArm_eq hca hwf

/-! ## 7. `U3`: Tag-Order-Independent Case-of-Case Fusion -/

/-- Like `selectArm`, also returning the 0-based index of the matched arm. -/
def selectArmIdx [DecidableEq F] (v : Value F) :
    List (Pattern F × Expr F) → Nat → Option (Nat × Environment F × Expr F)
  | [], _ => none
  | (pat, body) :: rest, idx =>
      match pat.bindings v with
      | some bs => some (idx, bs, body)
      | none => selectArmIdx v rest (idx + 1)

private theorem selectArmIdx_sound [DecidableEq F] {v : Value F}
    {arms : List (Pattern F × Expr F)} {k idx : Nat} {bs : Environment F} {body : Expr F}
    (h : selectArmIdx v arms k = some (idx, bs, body)) :
    selectArm v arms = some (bs, body) := by
  induction arms generalizing k with
  | nil => simp [selectArmIdx] at h
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [selectArmIdx] at h
      cases hm : p.bindings v with
      | some bs' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          simp [selectArm, hm]
      | none =>
          simp only [hm] at h
          simp only [selectArm, hm]
          exact ih h

private def hasDupNat : List Nat → List Nat → Bool
  | [], _ => false
  | x :: xs, seen => if seen.contains x then true else hasDupNat xs (x :: seen)

private def fuseOneArm [DecidableEq F] (elimVar? : Option String)
    (outerArms : List (Pattern F × Expr F)) (arm : Pattern F × Expr F) :
    Option (Pattern F × Nat × Expr F) :=
  let (pat, body) := arm
  if !patBindingsFree pat then none
  else
    match exprToConstValue body with
    | none => none
    | some v =>
        match selectArmIdx v outerArms 0 with
        | none => none
        | some (idx, bs, outerBody) =>
            if !bs.isEmpty then none
            else
              match elimVar? with
              | some b => if mentionsVar b outerBody then none else some (pat, idx, outerBody)
              | none => some (pat, idx, outerBody)

/-- Attempt to fuse `innerArms` into `outerArms` (optionally eliminating ANF binder `elimVar?`). -/
def fuseArms [DecidableEq F] (elimVar? : Option String)
    (innerArms outerArms : List (Pattern F × Expr F)) :
    Option (List (Pattern F × Expr F)) :=
  if innerArms.isEmpty then none
  else
    match innerArms.mapM (fuseOneArm elimVar? outerArms) with
    | none => none
    | some resolved =>
        let nonConstIdxs := resolved.filterMap fun (_, idx, b) =>
          if (exprToConstValue b).isSome then none else some idx
        if hasDupNat nonConstIdxs [] then none
        else
          let outerHintIdxs := outerArms.zipIdx.filterMap fun ((_, b), i) =>
            if hasHint b then some i else none
          let fusedHintIdxs := resolved.filterMap fun (_, idx, b) =>
            if hasHint b then some idx else none
          if fusedHintIdxs != outerHintIdxs then none
          else some (resolved.map fun (pat, _, outerBody) => (pat, outerBody))

private def FuseArmRel [DecidableEq F] (elimVar? : Option String)
    (outerArms : List (Pattern F × Expr F))
    (inArm outArm : Pattern F × Expr F) : Prop :=
  inArm.1 = outArm.1 ∧
  patBindingsFree inArm.1 = true ∧
  ∃ v, exprToConstValue inArm.2 = some v ∧
    selectArm v outerArms = some ([], outArm.2) ∧
    ∀ b, elimVar? = some b → mentionsVar b outArm.2 = false

private theorem fuseOneArm_spec [DecidableEq F] {elimVar? : Option String}
    {outerArms : List (Pattern F × Expr F)} {arm : Pattern F × Expr F}
    {pat : Pattern F} {idx : Nat} {outerBody : Expr F}
    (h : fuseOneArm elimVar? outerArms arm = some (pat, idx, outerBody)) :
    FuseArmRel elimVar? outerArms arm (pat, outerBody) := by
  rcases arm with ⟨p, body⟩
  unfold fuseOneArm at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hpf
    have hfree : patBindingsFree p = true := by simpa using hpf
    cases hv : exprToConstValue body with
    | none => simp [hv] at h
    | some v =>
        simp only [hv] at h
        cases hsel : selectArmIdx v outerArms 0 with
        | none => simp [hsel] at h
        | some triple =>
            rcases triple with ⟨idx', bs, ob⟩
            simp only [hsel] at h
            split at h
            · cases h
            · rename_i hbsEmpty
              have hbsNil : bs = [] := by cases bs <;> simp_all
              subst hbsNil
              have hsel' := selectArmIdx_sound hsel
              cases elimVar? with
              | none =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact ⟨rfl, hfree, v, hv, hsel', by intro _ hc; cases hc⟩
              | some b =>
                  dsimp only at h
                  split at h
                  · cases h
                  · rename_i hnm
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    refine ⟨rfl, hfree, v, hv, hsel', ?_⟩
                    intro b' hb'
                    cases hb'
                    simpa using hnm

private theorem fuseArms_spec [DecidableEq F] {elimVar? : Option String}
    {innerArms outerArms fusedArms : List (Pattern F × Expr F)}
    (h : fuseArms elimVar? innerArms outerArms = some fusedArms) :
    innerArms ≠ [] ∧ List.Forall₂ (FuseArmRel elimVar? outerArms) innerArms fusedArms := by
  unfold fuseArms at h
  split at h
  · cases h
  · rename_i hne
    have hne' : innerArms ≠ [] := by cases innerArms <;> simp_all
    cases hres : innerArms.mapM (fuseOneArm elimVar? outerArms) with
    | none => simp [hres] at h
    | some resolved =>
        simp only [hres] at h
        split at h
        · cases h
        · rename_i hdup
          split at h
          · cases h
          · rename_i hhint
            simp only [Option.some.injEq] at h
            subst fusedArms
            refine ⟨hne', ?_⟩
            clear hne hne' hdup hhint
            induction innerArms generalizing resolved with
            | nil =>
                simp only [List.mapM_nil] at hres
                cases hres
                exact .nil
            | cons arm rest ih =>
                simp only [List.mapM_cons, bind, Option.bind] at hres
                cases h1 : fuseOneArm elimVar? outerArms arm with
                | none => simp [h1] at hres
                | some hd =>
                    simp only [h1] at hres
                    cases h2 : rest.mapM (fuseOneArm elimVar? outerArms) with
                    | none => simp [h2] at hres
                    | some tl =>
                        simp only [h2] at hres
                        cases hres
                        rcases hd with ⟨p', idx, outBody⟩
                        exact .cons (fuseOneArm_spec h1) (ih tl h2)

private theorem selectArm_of_fuseRel_fwd [DecidableEq F] {elimVar? : Option String}
    {outerArms innerArms fusedArms : List (Pattern F × Expr F)} {vx : Value F}
    {bs : Environment F} {outBody : Expr F}
    (hrel : List.Forall₂ (FuseArmRel elimVar? outerArms) innerArms fusedArms)
    (hsel : selectArm vx fusedArms = some (bs, outBody)) :
    bs = [] ∧ ∃ inBody v,
      selectArm vx innerArms = some ([], inBody) ∧
      exprToConstValue inBody = some v ∧
      selectArm v outerArms = some ([], outBody) ∧
      ∀ b, elimVar? = some b → mentionsVar b outBody = false := by
  induction hrel with
  | nil => simp [selectArm] at hsel
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases outArm with ⟨p₂, b₂⟩
      rcases hhead with ⟨hpEq, hfree, v, hv, houter, hnm⟩
      dsimp only at hpEq hfree hv houter hnm
      subst hpEq
      cases hm : p₁.bindings vx with
      | some bs' =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          have hbsNil := patBindingsFree_bindings hfree hm
          subst hbsNil
          exact ⟨rfl, b₁, v, by simp [selectArm, hm], hv, houter, hnm⟩
      | none =>
          obtain ⟨rfl, inBody, v', hselIn, hv', houter', hnm'⟩ :=
            ih (by simpa [selectArm, hm] using hsel)
          exact ⟨rfl, inBody, v', by simp [selectArm, hm, hselIn], hv', houter', hnm'⟩

private theorem selectArm_of_fuseRel_bwd [DecidableEq F] {elimVar? : Option String}
    {outerArms innerArms fusedArms : List (Pattern F × Expr F)} {vx : Value F}
    {bs : Environment F} {inBody : Expr F}
    (hrel : List.Forall₂ (FuseArmRel elimVar? outerArms) innerArms fusedArms)
    (hsel : selectArm vx innerArms = some (bs, inBody)) :
    bs = [] ∧ ∃ outBody v,
      selectArm vx fusedArms = some ([], outBody) ∧
      exprToConstValue inBody = some v ∧
      selectArm v outerArms = some ([], outBody) ∧
      ∀ b, elimVar? = some b → mentionsVar b outBody = false := by
  induction hrel with
  | nil => simp [selectArm] at hsel
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases outArm with ⟨p₂, b₂⟩
      rcases hhead with ⟨hpEq, hfree, v, hv, houter, hnm⟩
      dsimp only at hpEq hfree hv houter hnm
      subst hpEq
      cases hm : p₁.bindings vx with
      | some bs' =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          have hbsNil := patBindingsFree_bindings hfree hm
          subst hbsNil
          exact ⟨rfl, b₂, v, by simp [selectArm, hm], hv, houter, hnm⟩
      | none =>
          obtain ⟨rfl, outBody, v', hselOut, hv', houter', hnm'⟩ :=
            ih (by simpa [selectArm, hm] using hsel)
          exact ⟨rfl, outBody, v', by simp [selectArm, hm, hselOut], hv', houter', hnm'⟩

private theorem fuseArms_checkArms [DecidableEq F] {program : Program F} {caller : String}
    {locals : List (String × Ty)} {xTy bTy resTy : Ty}
    {elimVar? : Option String} {innerArms outerArms fusedArms : List (Pattern F × Expr F)}
    (hrel : List.Forall₂ (FuseArmRel elimVar? outerArms) innerArms fusedArms)
    (hIn : checkArms program caller locals xTy bTy innerArms = .ok ())
    (hOut : match elimVar? with
      | none => checkArms program caller locals bTy resTy outerArms = .ok ()
      | some b => checkArms program caller ((b, bTy) :: locals) bTy resTy outerArms = .ok ()) :
    checkArms program caller locals xTy resTy fusedArms = .ok () := by
  have hOut' : (elimVar? = none → checkArms program caller locals bTy resTy outerArms = .ok ()) ∧
      (∀ b, elimVar? = some b → checkArms program caller ((b, bTy) :: locals) bTy resTy outerArms = .ok ()) := by
    cases elimVar? with
    | none => exact ⟨fun _ => hOut, fun _ hc => by cases hc⟩
    | some b => exact ⟨(fun hc => by cases hc), fun b' hb => by cases hb; exact hOut⟩
  clear hOut
  induction hrel with
  | nil => simp [checkArms, pure, Except.pure]
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases outArm with ⟨p₂, b₂⟩
      rcases hhead with ⟨hpEq, hfree, v, hv, houter, hnm⟩
      dsimp only at hpEq hfree hv houter hnm
      subst hpEq
      simp only [checkArms] at hIn
      obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp hIn
      obtain ⟨bt, hb₁, h2⟩ := except_bind_ok.mp h1
      obtain ⟨⟨⟩, hreq, hInRest⟩ := except_bind_ok.mp h2
      have hbt := requireType_ok hreq
      subst hbt
      have hbsNil : bs = [] := patBindingsFree_patternTypes hfree (checkPattern_types hcp)
      subst hbsNil
      simp only [List.nil_append] at hb₁
      obtain ⟨hvty, hvwf⟩ := exprToConstValue_wellTyped hv hb₁
      have houtBody : inferType program caller locals b₂ = .ok resTy := by
        cases hEl : elimVar? with
        | none =>
            have hselT := checkArms_selected (by rw [hvty]; exact hOut'.1 hEl) hvwf houter
            simpa [environmentTypes] using hselT
        | some b =>
            have hselT := checkArms_selected (by rw [hvty]; exact hOut'.2 b hEl) hvwf houter
            simp only [environmentTypes, List.map_nil, List.nil_append] at hselT
            rw [inferType_env_congr (EnvAgreeOn.cons_of_not_mentions (hnm b hEl))]
            exact hselT
      have hrest := ih hInRest
      simp [checkArms, hcp, houtBody, requireType, hrest, bind, Except.bind, pure, Except.pure]

private theorem mentionsVarArms_of_fuseRel_const [DecidableEq F] {elimVar? : Option String}
    {outerArms innerArms fusedArms : List (Pattern F × Expr F)} {name : String}
    (hrel : List.Forall₂ (FuseArmRel elimVar? outerArms) innerArms fusedArms) :
    mentionsVarArms name innerArms = false := by
  induction hrel with
  | nil => simp [mentionsVarArms]
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases hhead with ⟨_, _, v, hv, _, _⟩
      dsimp only at hv
      simp [mentionsVarArms, exprToConstValue_no_var name hv, ih]

/-! ## 8. Top-Level Bottom-Up Pass (`simplifyWith`, `simplify`, `simplifyFast`) -/

def simplifyMatchWith [DecidableEq F] (findEnum : String → Option EnumDecl)
    (scrutinee : Expr F) (arms : List (Pattern F × Expr F)) : Expr F :=
  let (scrut1, arms1) :=
    match scrutinee with
    | .matchValue x innerArms =>
        match fuseArms none innerArms arms with
        | some fused => (x, fused)
        | none => (scrutinee, arms)
    | _ => (scrutinee, arms)
  let arms2 := collapseFallthroughArmsWith findEnum arms1
  simplifySingleArmWith findEnum scrut1 arms2

def simplifyLetWith [DecidableEq F] (findEnum : String → Option EnumDecl)
    (pat : Pattern F) (val body : Expr F) : Expr F :=
  match pat, val, body with
  | .bind b, .matchValue x innerArms, .matchValue (.var b') outerArms =>
      if b == b' then
        match fuseArms (some b) innerArms outerArms with
        | some fused =>
            simplifySingleArmWith findEnum x (collapseFallthroughArmsWith findEnum fused)
        | none => .letValue pat val body
      else .letValue pat val body
  | _, _, _ => .letValue pat val body

mutual
  def simplifyWith [DecidableEq F] (findEnum : String → Option EnumDecl) : Expr F → Expr F
    | .literal v => .literal v
    | .var name => .var name
    | .tuple items => .tuple (simplifyListWith findEnum items)
    | .construct e c args => .construct e c (simplifyListWith findEnum args)
    | .project val idx => .project (simplifyWith findEnum val) idx
    | .letValue pat val body =>
        simplifyLetWith findEnum pat (simplifyWith findEnum val) (simplifyWith findEnum body)
    | .store val => .store (simplifyWith findEnum val)
    | .load ptr => .load (simplifyWith findEnum ptr)
    | .hint ty key ch => .hint ty (simplifyWith findEnum key) ch
    | .neg val => .neg (simplifyWith findEnum val)
    | .binary op l r => .binary op (simplifyWith findEnum l) (simplifyWith findEnum r)
    | .assertEq a l r => .assertEq a (simplifyWith findEnum l) (simplifyWith findEnum r)
    | .ptrEq l r => .ptrEq (simplifyWith findEnum l) (simplifyWith findEnum r)
    | .call name args => .call name (simplifyListWith findEnum args)
    | .matchValue scrut arms =>
        simplifyMatchWith findEnum (simplifyWith findEnum scrut) (simplifyArmsWith findEnum arms)
  termination_by expr => sizeOf expr

  def simplifyListWith [DecidableEq F] (findEnum : String → Option EnumDecl) :
      List (Expr F) → List (Expr F)
    | [] => []
    | e :: es => simplifyWith findEnum e :: simplifyListWith findEnum es
  termination_by exprs => sizeOf exprs

  def simplifyArmsWith [DecidableEq F] (findEnum : String → Option EnumDecl) :
      List (Pattern F × Expr F) → List (Pattern F × Expr F)
    | [] => []
    | (p, b) :: rest => (p, simplifyWith findEnum b) :: simplifyArmsWith findEnum rest
  termination_by arms => sizeOf arms
end

/-- Certified expression simplification (`U1 + U2 + U3`). -/
def simplify [DecidableEq F] (decls : Declarations) (expr : Expr F) : Expr F :=
  simplifyWith decls.findEnum? expr

/-- O(1)-indexed companion expression simplification using `enumMap`. -/
def simplifyFast [DecidableEq F] (enumMap : Std.HashMap String EnumDecl) (expr : Expr F) : Expr F :=
  simplifyWith (fun name => enumMap[name]?) expr

theorem simplifyFast_eq [DecidableEq F] {decls : Declarations}
    {enumMap : Std.HashMap String EnumDecl}
    (henum : ∀ name, enumMap[name]? = decls.findEnum? name) (expr : Expr F) :
    simplifyFast enumMap expr = simplify decls expr := by
  unfold simplifyFast simplify
  rw [show (fun name => enumMap[name]?) = decls.findEnum? from funext henum]

/-! ## 9. Type Preservation (`simplify_inferType`) -/

private theorem simplifyMatch_inferType [DecidableEq F] {program : Program F} {caller : String}
    {locals : List (String × Ty)} {scrut : Expr F} {arms : List (Pattern F × Expr F)} {ty : Ty}
    (ht : inferType program caller locals (.matchValue scrut arms) = .ok ty) :
    inferType program caller locals
      (simplifyMatchWith program.enums.findEnum? scrut arms) = .ok ty := by
  unfold simplifyMatchWith
  dsimp only
  cases scrut with
  | matchValue x innerArms =>
      dsimp only
      cases hf : fuseArms none innerArms arms with
      | none =>
          apply simplifySingleArm_inferType
          apply collapseFallthroughArms_inferType
          exact ht
      | some fused =>
          apply simplifySingleArm_inferType
          apply collapseFallthroughArms_inferType
          obtain ⟨_, bTy, hscrutT, hOutCa⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrutT
          obtain ⟨_, hrel⟩ := fuseArms_spec hf
          have hFusedNe : fused ≠ [] := by
            cases hrel with
            | nil => exact absurd rfl hInNe
            | cons => exact List.cons_ne_nil _ _
          exact matchValue_inferType_iff.mpr
            ⟨hFusedNe, xTy, hxT, fuseArms_checkArms hrel hInCa hOutCa⟩
  | literal | var | tuple | construct | project | letValue | store | load | hint | neg | binary |
    assertEq | ptrEq | call =>
      apply simplifySingleArm_inferType
      apply collapseFallthroughArms_inferType
      exact ht

private theorem simplifyLet_inferType [DecidableEq F] {program : Program F} {caller : String}
    {locals : List (String × Ty)} {pat : Pattern F} {val body : Expr F} {ty : Ty}
    (ht : inferType program caller locals (.letValue pat val body) = .ok ty) :
    inferType program caller locals
      (simplifyLetWith program.enums.findEnum? pat val body) = .ok ty := by
  unfold simplifyLetWith
  cases pat with
  | bind b =>
      cases val with
      | matchValue x innerArms =>
          cases body with
          | matchValue scrutOut outerArms =>
              cases scrutOut with
              | var b' =>
                  dsimp only
                  split
                  · rename_i hbeq
                    have hbEq : b = b' := beq_iff_eq.mp hbeq
                    subst hbEq
                    cases hf : fuseArms (some b) innerArms outerArms with
                    | none => exact ht
                    | some fused =>
                        apply simplifySingleArm_inferType
                        apply collapseFallthroughArms_inferType
                        unfold inferType at ht
                        obtain ⟨bTy, hvalT, hrest⟩ := except_bind_ok.mp ht
                        obtain ⟨bs, hcp, hbodyT⟩ := except_bind_ok.mp hrest
                        have hbsEq : bs = [(b, bTy)] := by
                          simpa [checkPattern, patternTypes, findDuplicate,
                            bind, Except.bind, pure, Except.pure] using hcp.symm
                        subst hbsEq
                        simp only [List.cons_append, List.nil_append] at hbodyT
                        obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hvalT
                        obtain ⟨_, bTy', hvarT, hOutCa⟩ := matchValue_inferType_iff.mp hbodyT
                        have hbTyEq : bTy = bTy' := by
                          simpa [inferType, pure, Except.pure] using hvarT
                        subst hbTyEq
                        obtain ⟨_, hrel⟩ := fuseArms_spec hf
                        have hFusedNe : fused ≠ [] := by
                          cases hrel with
                          | nil => exact absurd rfl hInNe
                          | cons => exact List.cons_ne_nil _ _
                        exact matchValue_inferType_iff.mpr
                          ⟨hFusedNe, xTy, hxT, fuseArms_checkArms hrel hInCa hOutCa⟩
                  · exact ht
              | literal | tuple | construct | project | letValue | store | load | hint | neg |
                binary | assertEq | ptrEq | call | matchValue => exact ht
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call => exact ht
      | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
        binary | assertEq | ptrEq | call => exact ht
  | wildcard | literal _ | tuple _ | construct _ _ _ => exact ht

mutual
  theorem simplify_inferType [DecidableEq F] {program : Program F} {caller : String}
      {locals : List (String × Ty)} {expr : Expr F} {ty : Ty}
      (ht : inferType program caller locals expr = .ok ty) :
      inferType program caller locals (simplify program.enums expr) = .ok ty := by
    cases expr with
    | literal _ | var _ => simpa [simplify, simplifyWith] using ht
    | tuple items =>
        simp only [inferType] at ht
        obtain ⟨ts, hts, hret⟩ := except_bind_ok.mp ht
        obtain rfl := except_pure_ok.mp hret
        simp only [simplify, simplifyWith]
        unfold inferType
        simp [simplifyList_inferTypes hts, bind, Except.bind, pure, Except.pure]
    | construct e c args =>
        cases hfc : program.enums.findConstructor? e c with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · rename_i harity
              simp only [pure_bind] at ht
              obtain ⟨ts, hts, rest⟩ := except_bind_ok.mp ht
              have hlen : (simplifyListWith program.enums.findEnum? args).length = args.length :=
                simplifyList_length args
              have hts' := simplifyList_inferTypes hts
              simp only [simplify, simplifyWith]
              unfold inferType
              simpa [hfc, hlen, harity, hts', bind, Except.bind, pure, Except.pure] using rest
    | project v idx =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? v) = .ok vt :=
          simplify_inferType hv
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hv', bind, Except.bind] using hrest
    | letValue pat val body =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        obtain ⟨bs, hcp, hb⟩ := except_bind_ok.mp hrest
        simp only [simplify, simplifyWith]
        apply simplifyLet_inferType
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? val) = .ok vt :=
          simplify_inferType hv
        have hb' : inferType program caller (bs ++ locals) (simplifyWith program.enums.findEnum? body) = .ok ty :=
          simplify_inferType hb
        unfold inferType
        simp [hv', hcp, hb', bind, Except.bind]
    | store v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hret⟩ := except_bind_ok.mp ht
        obtain rfl := except_pure_ok.mp hret
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? v) = .ok vt :=
          simplify_inferType hv
        simp only [simplify, simplifyWith]
        unfold inferType
        simp [hv', bind, Except.bind, pure, Except.pure]
    | load p =>
        simp only [inferType] at ht
        obtain ⟨pt, hp, hrest⟩ := except_bind_ok.mp ht
        have hp' : inferType program caller locals (simplifyWith program.enums.findEnum? p) = .ok pt :=
          simplify_inferType hp
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hp', bind, Except.bind] using hrest
    | hint ty' key ch =>
        simp only [inferType] at ht
        obtain ⟨kt, hk, hrest⟩ := except_bind_ok.mp ht
        have hk' : inferType program caller locals (simplifyWith program.enums.findEnum? key) = .ok kt :=
          simplify_inferType hk
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hk', bind, Except.bind] using hrest
    | neg v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        have hv' : inferType program caller locals (simplifyWith program.enums.findEnum? v) = .ok vt :=
          simplify_inferType hv
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hv', bind, Except.bind] using hrest
    | binary op l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨⟨⟩, hrl, h2⟩ := except_bind_ok.mp h1
        obtain ⟨rt, hr, h3⟩ := except_bind_ok.mp h2
        have hl' : inferType program caller locals (simplifyWith program.enums.findEnum? l) = .ok lt :=
          simplify_inferType hl
        have hr' : inferType program caller locals (simplifyWith program.enums.findEnum? r) = .ok rt :=
          simplify_inferType hr
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hl', hrl, hr', bind, Except.bind] using h3
    | assertEq a l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨rt, hr, h2⟩ := except_bind_ok.mp h1
        have hl' : inferType program caller locals (simplifyWith program.enums.findEnum? l) = .ok lt :=
          simplify_inferType hl
        have hr' : inferType program caller locals (simplifyWith program.enums.findEnum? r) = .ok rt :=
          simplify_inferType hr
        simp only [simplify, simplifyWith]
        unfold inferType
        simpa [hl', hr', bind, Except.bind] using h2
    | ptrEq l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        cases lt with
        | field | tuple _ | enum _ => simp at h1
        | ptr target =>
            obtain ⟨rt, hr, h2⟩ := except_bind_ok.mp h1
            have hl' : inferType program caller locals (simplifyWith program.enums.findEnum? l) = .ok (.ptr target) :=
              simplify_inferType hl
            have hr' : inferType program caller locals (simplifyWith program.enums.findEnum? r) = .ok rt :=
              simplify_inferType hr
            simp only [simplify, simplifyWith]
            unfold inferType
            simpa [hl', hr', bind, Except.bind] using h2
    | call name args =>
        cases hfs : program.findSignature? name with
        | none => simp [inferType, hfs] at ht
        | some sig =>
            simp only [inferType, hfs] at ht
            split at ht
            · cases ht
            · rename_i harity
              simp only [pure_bind] at ht
              obtain ⟨ts, hts, rest⟩ := except_bind_ok.mp ht
              have hlen : (simplifyListWith program.enums.findEnum? args).length = args.length :=
                simplifyList_length args
              have hts' := simplifyList_inferTypes hts
              simp only [simplify, simplifyWith]
              unfold inferType
              simpa [hfs, hlen, harity, hts', bind, Except.bind, pure, Except.pure] using rest
    | matchValue scrut arms =>
        obtain ⟨hne, sty, hscrut, hca⟩ := matchValue_inferType_iff.mp ht
        simp only [simplify, simplifyWith]
        apply simplifyMatch_inferType
        have hne' : simplifyArmsWith program.enums.findEnum? arms ≠ [] := by
          cases arms with
          | nil => exact absurd rfl hne
          | cons a rest => rcases a with ⟨p, b⟩; simp [simplifyArmsWith]
        exact matchValue_inferType_iff.mpr
          ⟨hne', sty, simplify_inferType hscrut, simplifyArms_checkArms hca⟩
  termination_by sizeOf expr

  theorem simplifyList_inferTypes [DecidableEq F] {program : Program F} {caller : String}
      {locals : List (String × Ty)} {exprs : List (Expr F)} {tys : List Ty}
      (ht : inferTypes program caller locals exprs = .ok tys) :
      inferTypes program caller locals (simplifyListWith program.enums.findEnum? exprs) = .ok tys := by
    cases exprs with
    | nil => simpa [simplifyListWith] using ht
    | cons e es =>
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
        obtain ⟨ts, ht₂, hret⟩ := except_bind_ok.mp h1
        obtain rfl := except_pure_ok.mp hret
        have he' : inferType program caller locals (simplifyWith program.enums.findEnum? e) = .ok t :=
          simplify_inferType ht₁
        have hes' := simplifyList_inferTypes ht₂
        simp only [simplifyListWith]
        unfold inferTypes
        simp [he', hes', bind, Except.bind, pure, Except.pure]
  termination_by sizeOf exprs

  theorem simplifyArms_checkArms [DecidableEq F] {program : Program F} {caller : String}
      {locals : List (String × Ty)} {sty rty : Ty} {arms : List (Pattern F × Expr F)}
      (ht : checkArms program caller locals sty rty arms = .ok ()) :
      checkArms program caller locals sty rty (simplifyArmsWith program.enums.findEnum? arms) =
        .ok () := by
    match arms with
    | [] => simpa [simplifyArmsWith] using ht
    | (p, b) :: rest =>
        simp only [checkArms] at ht
        obtain ⟨bs, hcp, h1⟩ := except_bind_ok.mp ht
        obtain ⟨bt, hb, h2⟩ := except_bind_ok.mp h1
        obtain ⟨⟨⟩, hreq, hrest⟩ := except_bind_ok.mp h2
        have hb' : inferType program caller (bs ++ locals) (simplifyWith program.enums.findEnum? b) = .ok bt :=
          simplify_inferType hb
        have hrest' := simplifyArms_checkArms hrest
        simp only [simplifyArmsWith]
        unfold checkArms
        simp [hcp, hb', hreq, hrest', bind, Except.bind, pure, Except.pure]
  termination_by sizeOf arms

  private theorem simplifyList_length [DecidableEq F] {findEnum : String → Option EnumDecl}
      (exprs : List (Expr F)) : (simplifyListWith findEnum exprs).length = exprs.length := by
    cases exprs with
    | nil => simp [simplifyListWith]
    | cons e es => simp [simplifyListWith, simplifyList_length es]
  termination_by sizeOf exprs
end

/-! ## 10. Evaluation Soundness (`simplify_sound`) & Completeness (`simplify_complete`) -/

private theorem selectArm_simplifyArms_fwd [DecidableEq F] {findEnum : String → Option EnumDecl}
    {v : Value F} {arms : List (Pattern F × Expr F)} {bs : Environment F} {body' : Expr F}
    (hsel : selectArm v (simplifyArmsWith findEnum arms) = some (bs, body')) :
    ∃ body, selectArm v arms = some (bs, body) ∧ body' = simplifyWith findEnum body := by
  induction arms with
  | nil => simp [simplifyArmsWith, selectArm] at hsel
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [simplifyArmsWith, selectArm] at hsel ⊢
      cases hm : p.bindings v with
      | some bs' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨b, rfl, rfl⟩
      | none =>
          simp only [hm] at hsel
          exact ih hsel

private theorem selectArm_simplifyArms_bwd [DecidableEq F] {findEnum : String → Option EnumDecl}
    {v : Value F} {arms : List (Pattern F × Expr F)} {bs : Environment F} {body : Expr F}
    (hsel : selectArm v arms = some (bs, body)) :
    selectArm v (simplifyArmsWith findEnum arms) = some (bs, simplifyWith findEnum body) := by
  induction arms with
  | nil => simp [selectArm] at hsel
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      simp only [simplifyArmsWith, selectArm] at hsel ⊢
      cases hm : p.bindings v with
      | some bs' =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          rfl
      | none =>
          simp only [hm] at hsel
          exact ih hsel

private theorem simplifyMatch_sound_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrut : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrut arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env
      (simplifyMatchWith program.enums.findEnum? scrut arms) res) :
    ROMEvalExprWith program.enums rom calls env (.matchValue scrut arms) res := by
  unfold simplifyMatchWith at heval
  dsimp only at heval
  cases scrut with
  | matchValue x innerArms =>
      cases hf : fuseArms none innerArms arms with
      | none =>
          simp only [hf] at heval
          have h1 := simplifySingleArm_sound htypedCalls hrom henv
            (collapseFallthroughArms_inferType ht) heval
          cases h1 with
          | matchValue hscrut hsel hbody =>
              obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
              obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
              rw [collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
              exact .matchValue hscrut hsel hbody
      | some fused =>
          simp only [hf] at heval
          obtain ⟨_, bTy, hscrutT, hOutCa⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrutT
          obtain ⟨_, hrel⟩ := fuseArms_spec hf
          have hFusedNe : fused ≠ [] := by
            cases hrel with
            | nil => exact absurd rfl hInNe
            | cons => exact List.cons_ne_nil _ _
          have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
          have hFusedT : inferType program caller (environmentTypes env) (.matchValue x fused) =
              .ok ty := matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
          have h1 := simplifySingleArm_sound htypedCalls hrom henv
            (collapseFallthroughArms_inferType hFusedT) heval
          cases h1 with
          | matchValue hxEval hselCol hbody =>
              obtain ⟨hvxty, hvxwf⟩ := hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
              rw [collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact hFusedCa) hvxwf] at hselCol
              obtain ⟨rfl, inBody, v, hselIn, hv, hselOut, _⟩ := selectArm_of_fuseRel_fwd hrel hselCol
              have hInner : ROMEvalExprWith program.enums rom calls env (.matchValue x innerArms) v :=
                .matchValue hxEval hselIn (exprToConstValue_eval hv)
              exact .matchValue hInner hselOut hbody
  | literal | var | tuple | construct | project | letValue | store | load | hint | neg | binary |
    assertEq | ptrEq | call =>
      have h1 := simplifySingleArm_sound htypedCalls hrom henv
        (collapseFallthroughArms_inferType ht) heval
      cases h1 with
      | matchValue hscrut hsel hbody =>
          obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
          rw [collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
          exact .matchValue hscrut hsel hbody

private theorem simplifyMatch_complete_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {scrut : Expr F}
    {arms : List (Pattern F × Expr F)} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.matchValue scrut arms) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env (.matchValue scrut arms) res) :
    ROMEvalExprWith program.enums rom calls env
      (simplifyMatchWith program.enums.findEnum? scrut arms) res := by
  unfold simplifyMatchWith
  dsimp only
  cases scrut with
  | matchValue x innerArms =>
      cases hf : fuseArms none innerArms arms with
      | none =>
          simp only [hf]
          apply simplifySingleArm_complete htypedCalls hrom henv
            (collapseFallthroughArms_inferType ht)
          cases heval with
          | matchValue hscrut hsel hbody =>
              obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
              obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
              rw [← collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
              exact .matchValue hscrut hsel hbody
      | some fused =>
          simp only [hf]
          obtain ⟨_, bTy, hscrutT, hOutCa⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrutT
          obtain ⟨_, hrel⟩ := fuseArms_spec hf
          have hFusedNe : fused ≠ [] := by
            cases hrel with
            | nil => exact absurd rfl hInNe
            | cons => exact List.cons_ne_nil _ _
          have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
          have hFusedT : inferType program caller (environmentTypes env) (.matchValue x fused) =
              .ok ty := matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
          apply simplifySingleArm_complete htypedCalls hrom henv
            (collapseFallthroughArms_inferType hFusedT)
          cases heval with
          | matchValue hInner hselOut hbody =>
              cases hInner with
              | matchValue hxEval hselIn hcEval =>
                  obtain ⟨rfl, outBody, v, hselFused, hv, hselOut', _⟩ :=
                    selectArm_of_fuseRel_bwd hrel hselIn
                  have hveq := exprToConstValue_eval_det hv hcEval
                  subst hveq
                  rw [hselOut'] at hselOut
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselOut
                  rcases hselOut with ⟨rfl, rfl⟩
                  obtain ⟨hvxty, hvxwf⟩ := hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
                  rw [← collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact hFusedCa) hvxwf]
                    at hselFused
                  exact .matchValue hxEval hselFused hbody
  | literal | var | tuple | construct | project | letValue | store | load | hint | neg | binary |
    assertEq | ptrEq | call =>
      apply simplifySingleArm_complete htypedCalls hrom henv (collapseFallthroughArms_inferType ht)
      cases heval with
      | matchValue hscrut hsel hbody =>
          obtain ⟨_, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
          obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
          rw [← collapseFallthroughArms_selectArm_eq (by rw [hvty]; exact hca) hvwf] at hsel
          exact .matchValue hscrut hsel hbody

private theorem simplifyLet_sound_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {pat : Pattern F} {val body : Expr F}
    {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.letValue pat val body) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env
      (simplifyLetWith program.enums.findEnum? pat val body) res) :
    ROMEvalExprWith program.enums rom calls env (.letValue pat val body) res := by
  unfold simplifyLetWith at heval
  cases pat with
  | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
  | bind b =>
      cases val with
      | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
        binary | assertEq | ptrEq | call => exact heval
      | matchValue x innerArms =>
          cases body with
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call => exact heval
          | matchValue scrutOut outerArms =>
              cases scrutOut with
              | literal | tuple | construct | project | letValue | store | load | hint | neg |
                binary | assertEq | ptrEq | call | matchValue => exact heval
              | var b' =>
                  dsimp only at heval
                  split at heval
                  · rename_i hbeq
                    have hbEq : b = b' := beq_iff_eq.mp hbeq
                    subst hbEq
                    cases hf : fuseArms (some b) innerArms outerArms with
                    | none => simp only [hf] at heval; exact heval
                    | some fused =>
                        simp only [hf] at heval
                        unfold inferType at ht
                        obtain ⟨bTy, hvalT, hrest⟩ := except_bind_ok.mp ht
                        obtain ⟨bs, hcp, hbodyT⟩ := except_bind_ok.mp hrest
                        have hbsEq : bs = [(b, bTy)] := by
                          simpa [checkPattern, patternTypes, findDuplicate,
                            bind, Except.bind, pure, Except.pure] using hcp.symm
                        subst hbsEq
                        simp only [List.cons_append, List.nil_append] at hbodyT
                        obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hvalT
                        obtain ⟨_, bTy', hvarT, hOutCa⟩ := matchValue_inferType_iff.mp hbodyT
                        have hbTyEq : bTy = bTy' := by
                          simpa [inferType, pure, Except.pure] using hvarT
                        subst hbTyEq
                        obtain ⟨_, hrel⟩ := fuseArms_spec hf
                        have hFusedNe : fused ≠ [] := by
                          cases hrel with
                          | nil => exact absurd rfl hInNe
                          | cons => exact List.cons_ne_nil _ _
                        have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
                        have hFusedT : inferType program caller (environmentTypes env)
                            (.matchValue x fused) = .ok ty :=
                          matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
                        have h1 := simplifySingleArm_sound htypedCalls hrom henv
                          (collapseFallthroughArms_inferType hFusedT) heval
                        cases h1 with
                        | matchValue hxEval hselCol hbodyEval =>
                            obtain ⟨hvxty, hvxwf⟩ := hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
                            rw [collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact hFusedCa) hvxwf]
                              at hselCol
                            obtain ⟨rfl, inBody, v, hselIn, hv, hselOut, hnm⟩ :=
                              selectArm_of_fuseRel_fwd hrel hselCol
                            have hInner : ROMEvalExprWith program.enums rom calls env
                                (.matchValue x innerArms) v :=
                              .matchValue hxEval hselIn (exprToConstValue_eval hv)
                            have hbodyEval' : ROMEvalExprWith program.enums rom calls
                                ((b, v) :: env) _ res :=
                              eval_env_congr hbodyEval (EnvAgreeOn.cons_of_not_mentions (hnm b rfl))
                            exact .letValue (bindings := [(b, v)]) hInner
                              (by simp [Pattern.bindings])
                              (.matchValue (.var (by simp)) hselOut (by simpa using hbodyEval'))
                  · exact heval

private theorem simplifyLet_complete_step [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {env : Environment F} {caller : String} {pat : Pattern F} {val body : Expr F}
    {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) (.letValue pat val body) = .ok ty)
    (heval : ROMEvalExprWith program.enums rom calls env (.letValue pat val body) res) :
    ROMEvalExprWith program.enums rom calls env
      (simplifyLetWith program.enums.findEnum? pat val body) res := by
  unfold simplifyLetWith
  cases pat with
  | wildcard | literal _ | tuple _ | construct _ _ _ => exact heval
  | bind b =>
      cases val with
      | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
        binary | assertEq | ptrEq | call => exact heval
      | matchValue x innerArms =>
          cases body with
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call => exact heval
          | matchValue scrutOut outerArms =>
              cases scrutOut with
              | literal | tuple | construct | project | letValue | store | load | hint | neg |
                binary | assertEq | ptrEq | call | matchValue => exact heval
              | var b' =>
                  dsimp only
                  split
                  · rename_i hbeq
                    have hbEq : b = b' := beq_iff_eq.mp hbeq
                    subst hbEq
                    cases hf : fuseArms (some b) innerArms outerArms with
                    | none => exact heval
                    | some fused =>
                        unfold inferType at ht
                        obtain ⟨bTy, hvalT, hrest⟩ := except_bind_ok.mp ht
                        obtain ⟨bs, hcp, hbodyT⟩ := except_bind_ok.mp hrest
                        have hbsEq : bs = [(b, bTy)] := by
                          simpa [checkPattern, patternTypes, findDuplicate,
                            bind, Except.bind, pure, Except.pure] using hcp.symm
                        subst hbsEq
                        simp only [List.cons_append, List.nil_append] at hbodyT
                        obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hvalT
                        obtain ⟨_, bTy', hvarT, hOutCa⟩ := matchValue_inferType_iff.mp hbodyT
                        have hbTyEq : bTy = bTy' := by
                          simpa [inferType, pure, Except.pure] using hvarT
                        subst hbTyEq
                        obtain ⟨_, hrel⟩ := fuseArms_spec hf
                        have hFusedNe : fused ≠ [] := by
                          cases hrel with
                          | nil => exact absurd rfl hInNe
                          | cons => exact List.cons_ne_nil _ _
                        have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
                        have hFusedT : inferType program caller (environmentTypes env)
                            (.matchValue x fused) = .ok ty :=
                          matchValue_inferType_iff.mpr ⟨hFusedNe, xTy, hxT, hFusedCa⟩
                        apply simplifySingleArm_complete htypedCalls hrom henv
                          (collapseFallthroughArms_inferType hFusedT)
                        cases heval with
                        | letValue hInner hBind hOuter =>
                            simp only [Pattern.bindings, Option.some.injEq] at hBind
                            subst hBind
                            cases hInner with
                            | matchValue hxEval hselIn hcEval =>
                                obtain ⟨rfl, outBody, v, hselFused, hv, hselOut', hnm⟩ :=
                                  selectArm_of_fuseRel_bwd hrel hselIn
                                have hveq := exprToConstValue_eval_det hv hcEval
                                subst hveq
                                cases hOuter with
                                | matchValue hVar hselOut hBodyEval =>
                                    cases hVar with
                                    | var hlookup =>
                                        simp only [List.cons_append, List.nil_append,
                                          List.find?_cons, beq_self_eq_true, Option.some.injEq,
                                          Prod.mk.injEq] at hlookup
                                        rcases hlookup with ⟨_, rfl⟩
                                        rw [hselOut'] at hselOut
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hselOut
                                        rcases hselOut with ⟨rfl, rfl⟩
                                        have hBodyEval' : ROMEvalExprWith program.enums rom calls
                                            env outBody res :=
                                          eval_env_congr hBodyEval
                                            (EnvAgreeOn.cons_of_not_mentions (hnm b rfl)).symm
                                        obtain ⟨hvxty, hvxwf⟩ :=
                                          hxEval.wellTyped htypedCalls hrom henv caller xTy hxT
                                        rw [← collapseFallthroughArms_selectArm_eq
                                          (by rw [hvxty]; exact hFusedCa) hvxwf] at hselFused
                                        exact .matchValue hxEval hselFused hBodyEval'
                  · exact heval

mutual
  /-- Soundness of `simplify`: any evaluation of `simplify decls expr` produces an evaluation
  of `expr` in `env`. -/
  theorem simplify_sound [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {expr : Expr F} {env : Environment F} {caller : String} {ty : Ty} {res : Value F}
      (henv : env.WellFormed program.enums)
      (ht : inferType program caller (environmentTypes env) expr = .ok ty)
      (heval : ROMEvalExprWith program.enums rom calls env (simplify program.enums expr) res) :
      ROMEvalExprWith program.enums rom calls env expr res := by
    cases expr with
    | literal _ | var _ => simpa [simplify, simplifyWith] using heval
    | tuple items =>
        simp only [inferType] at ht
        obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | tuple hargs => exact .tuple (simplifyList_sound htypedCalls hrom henv hts hargs)
    | construct e c args =>
        cases hfc : program.enums.findConstructor? e c with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at heval
              cases heval with
              | construct hargs => exact .construct (simplifyList_sound htypedCalls hrom henv hts hargs)
    | project v idx =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | project hval hproj => exact .project (simplify_sound htypedCalls hrom henv hv hval) hproj
    | letValue pat val body =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        obtain ⟨bs, hcp, hb⟩ := except_bind_ok.mp hrest
        have hletT : inferType program caller (environmentTypes env)
            (.letValue pat (simplify program.enums val) (simplify program.enums body)) = .ok ty := by
          simp [inferType, simplify_inferType hv, hcp, simplify_inferType hb,
            bind, Except.bind, pure, Except.pure]
        simp only [simplify, simplifyWith] at heval
        have hstep := simplifyLet_sound_step htypedCalls hrom henv hletT heval
        cases hstep with
        | letValue hval' hmatch hbody' =>
            have hval := simplify_sound htypedCalls hrom henv hv hval'
            obtain ⟨hvty, hvwf⟩ := hval.wellTyped htypedCalls hrom henv caller vt hv
            have hbsTys := patternTypes_bindings (caller := caller)
              (by rw [hvty]; exact checkPattern_types hcp) hvwf hmatch
            have hbody := simplify_sound htypedCalls hrom
              (Environment.wellFormed_append.mpr ⟨Pattern.bindings_wellFormed hvwf hmatch, henv⟩)
              (by simpa only [environmentTypes_append, hbsTys] using hb) hbody'
            exact .letValue hval hmatch hbody
    | store v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | store hval hcell => exact .store (simplify_sound htypedCalls hrom henv hv hval) hcell
    | load p =>
        simp only [inferType] at ht
        obtain ⟨pt, hp, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | load hptr hcell hty => exact .load (simplify_sound htypedCalls hrom henv hp hptr) hcell hty
    | hint ty' key ch =>
        simp only [inferType] at ht
        obtain ⟨kt, hk, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | hint hkey hty => exact .hint (simplify_sound htypedCalls hrom henv hk hkey) hty
    | neg v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | neg hval hop => exact .neg (simplify_sound htypedCalls hrom henv hv hval) hop
    | binary op l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨_, _, h2⟩ := except_bind_ok.mp h1
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h2
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | binary hl' hr' hop =>
            exact .binary (simplify_sound htypedCalls hrom henv hl hl')
              (simplify_sound htypedCalls hrom henv hr hr') hop
    | assertEq a l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
        simp only [simplify, simplifyWith] at heval
        cases heval with
        | assertEq hl' hr' hop =>
            exact .assertEq (simplify_sound htypedCalls hrom henv hl hl')
              (simplify_sound htypedCalls hrom henv hr hr') hop
    | ptrEq l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        cases lt with
        | field | tuple _ | enum _ => simp at h1
        | ptr target =>
            obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
            simp only [simplify, simplifyWith] at heval
            cases heval with
            | ptrEq hl' hr' =>
                exact .ptrEq (simplify_sound htypedCalls hrom henv hl hl')
                  (simplify_sound htypedCalls hrom henv hr hr')
    | call name args =>
        cases hfs : program.findSignature? name with
        | none => simp [inferType, hfs] at ht
        | some sig =>
            simp only [inferType, hfs] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith] at heval
              cases heval with
              | call hargs hcallee =>
                  exact .call (simplifyList_sound htypedCalls hrom henv hts hargs) hcallee
    | matchValue scrut arms =>
        obtain ⟨hne, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
        have hne' : simplifyArmsWith program.enums.findEnum? arms ≠ [] := by
          cases arms with
          | nil => exact absurd rfl hne
          | cons a rest => rcases a with ⟨p, b⟩; simp [simplifyArmsWith]
        have hmidT : inferType program caller (environmentTypes env)
            (.matchValue (simplify program.enums scrut)
              (simplifyArmsWith program.enums.findEnum? arms)) = .ok ty :=
          matchValue_inferType_iff.mpr
            ⟨hne', sty, simplify_inferType hscrutT, simplifyArms_checkArms hca⟩
        simp only [simplify, simplifyWith] at heval
        have hstep := simplifyMatch_sound_step htypedCalls hrom henv hmidT heval
        cases hstep with
        | matchValue hscrut' hsel' hbody' =>
            have hscrut := simplify_sound htypedCalls hrom henv hscrutT hscrut'
            obtain ⟨body, hsel, rfl⟩ := selectArm_simplifyArms_fwd hsel'
            obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
            have hbodyT := checkArms_selected (by rw [hvty]; exact hca) hvwf hsel
            have hwfExt := Environment.wellFormed_append.mpr ⟨selectArm_wellFormed hvwf hsel, henv⟩
            have hbody := simplifyArms_body_sound htypedCalls hrom hwfExt hbodyT hsel hbody'
            exact .matchValue hscrut hsel hbody
  termination_by sizeOf expr

  theorem simplifyList_sound [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {exprs : List (Expr F)} {env : Environment F} {caller : String} {tys : List Ty}
      {vals : List (Value F)}
      (henv : env.WellFormed program.enums)
      (ht : inferTypes program caller (environmentTypes env) exprs = .ok tys)
      (heval : ROMEvalArgsWith program.enums rom calls env
        (simplifyListWith program.enums.findEnum? exprs) vals) :
      ROMEvalArgsWith program.enums rom calls env exprs vals := by
    cases exprs with
    | nil => simp only [simplifyListWith] at heval; cases heval; exact .nil
    | cons e es =>
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
        obtain ⟨ts, ht₂, _⟩ := except_bind_ok.mp h1
        simp only [simplifyListWith] at heval
        cases heval with
        | cons hhead htail =>
            exact .cons (simplify_sound htypedCalls hrom henv ht₁ hhead)
              (simplifyList_sound htypedCalls hrom henv ht₂ htail)
  termination_by sizeOf exprs

  private theorem simplifyArms_body_sound [Field F] [DecidableEq F] {program : Program F}
      {rom : ROM F} {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {arms : List (Pattern F × Expr F)} {v : Value F} {bs env : Environment F}
      {body : Expr F} {caller : String} {ty : Ty} {res : Value F}
      (henv : (bs ++ env).WellFormed program.enums)
      (ht : inferType program caller (environmentTypes bs ++ environmentTypes env) body = .ok ty)
      (hsel : selectArm v arms = some (bs, body))
      (heval : ROMEvalExprWith program.enums rom calls (bs ++ env)
        (simplify program.enums body) res) :
      ROMEvalExprWith program.enums rom calls (bs ++ env) body res := by
    match arms with
    | [] => simp [selectArm] at hsel
    | (p, b) :: rest =>
        cases hm : p.bindings v with
        | some bs' =>
            simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
            rcases hsel with ⟨rfl, rfl⟩
            exact simplify_sound htypedCalls hrom henv (by simpa [environmentTypes_append] using ht)
              heval
        | none =>
            exact simplifyArms_body_sound htypedCalls hrom henv ht
              (by simpa [selectArm, hm] using hsel) heval
  termination_by sizeOf arms
end

mutual
  /-- Completeness of `simplify`: any evaluation of `expr` produces an evaluation of
  `simplify decls expr` in `env`. -/
  theorem simplify_complete [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {expr : Expr F} {env : Environment F} {caller : String} {ty : Ty} {res : Value F}
      (henv : env.WellFormed program.enums)
      (ht : inferType program caller (environmentTypes env) expr = .ok ty)
      (heval : ROMEvalExprWith program.enums rom calls env expr res) :
      ROMEvalExprWith program.enums rom calls env (simplify program.enums expr) res := by
    cases expr with
    | literal _ | var _ => simpa [simplify, simplifyWith] using heval
    | tuple items =>
        simp only [inferType] at ht
        obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | tuple hargs => exact .tuple (simplifyList_complete htypedCalls hrom henv hts hargs)
    | construct e c args =>
        cases hfc : program.enums.findConstructor? e c with
        | none => simp [inferType, hfc] at ht
        | some defn =>
            simp only [inferType, hfc] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith]
              cases heval with
              | construct hargs =>
                  exact .construct (simplifyList_complete htypedCalls hrom henv hts hargs)
    | project v idx =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | project hval hproj =>
            exact .project (simplify_complete htypedCalls hrom henv hv hval) hproj
    | letValue pat val body =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
        obtain ⟨bs, hcp, hb⟩ := except_bind_ok.mp hrest
        have hletT : inferType program caller (environmentTypes env)
            (.letValue pat (simplify program.enums val) (simplify program.enums body)) = .ok ty := by
          simp [inferType, simplify_inferType hv, hcp, simplify_inferType hb,
            bind, Except.bind, pure, Except.pure]
        simp only [simplify, simplifyWith]
        apply simplifyLet_complete_step htypedCalls hrom henv hletT
        cases heval with
        | letValue hval hmatch hbody =>
            have hval' := simplify_complete htypedCalls hrom henv hv hval
            obtain ⟨hvty, hvwf⟩ := hval.wellTyped htypedCalls hrom henv caller vt hv
            have hbsTys := patternTypes_bindings (caller := caller)
              (by rw [hvty]; exact checkPattern_types hcp) hvwf hmatch
            have hbody' := simplify_complete htypedCalls hrom
              (Environment.wellFormed_append.mpr ⟨Pattern.bindings_wellFormed hvwf hmatch, henv⟩)
              (by simpa only [environmentTypes_append, hbsTys] using hb) hbody
            exact .letValue hval' hmatch hbody'
    | store v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | store hval hcell => exact .store (simplify_complete htypedCalls hrom henv hv hval) hcell
    | load p =>
        simp only [inferType] at ht
        obtain ⟨pt, hp, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | load hptr hcell hty =>
            exact .load (simplify_complete htypedCalls hrom henv hp hptr) hcell hty
    | hint ty' key ch =>
        simp only [inferType] at ht
        obtain ⟨kt, hk, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | hint hkey hty => exact .hint (simplify_complete htypedCalls hrom henv hk hkey) hty
    | neg v =>
        simp only [inferType] at ht
        obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
        simp only [simplify, simplifyWith]
        cases heval with
        | neg hval hop => exact .neg (simplify_complete htypedCalls hrom henv hv hval) hop
    | binary op l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨_, _, h2⟩ := except_bind_ok.mp h1
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h2
        simp only [simplify, simplifyWith]
        cases heval with
        | binary hl' hr' hop =>
            exact .binary (simplify_complete htypedCalls hrom henv hl hl')
              (simplify_complete htypedCalls hrom henv hr hr') hop
    | assertEq a l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
        simp only [simplify, simplifyWith]
        cases heval with
        | assertEq hl' hr' hop =>
            exact .assertEq (simplify_complete htypedCalls hrom henv hl hl')
              (simplify_complete htypedCalls hrom henv hr hr') hop
    | ptrEq l r =>
        simp only [inferType] at ht
        obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
        cases lt with
        | field | tuple _ | enum _ => simp at h1
        | ptr target =>
            obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
            simp only [simplify, simplifyWith]
            cases heval with
            | ptrEq hl' hr' =>
                exact .ptrEq (simplify_complete htypedCalls hrom henv hl hl')
                  (simplify_complete htypedCalls hrom henv hr hr')
    | call name args =>
        cases hfs : program.findSignature? name with
        | none => simp [inferType, hfs] at ht
        | some sig =>
            simp only [inferType, hfs] at ht
            split at ht
            · cases ht
            · simp only [pure_bind] at ht
              obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
              simp only [simplify, simplifyWith]
              cases heval with
              | call hargs hcallee =>
                  exact .call (simplifyList_complete htypedCalls hrom henv hts hargs) hcallee
    | matchValue scrut arms =>
        obtain ⟨hne, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
        have hne' : simplifyArmsWith program.enums.findEnum? arms ≠ [] := by
          cases arms with
          | nil => exact absurd rfl hne
          | cons a rest => rcases a with ⟨p, b⟩; simp [simplifyArmsWith]
        have hmidT : inferType program caller (environmentTypes env)
            (.matchValue (simplify program.enums scrut)
              (simplifyArmsWith program.enums.findEnum? arms)) = .ok ty :=
          matchValue_inferType_iff.mpr
            ⟨hne', sty, simplify_inferType hscrutT, simplifyArms_checkArms hca⟩
        simp only [simplify, simplifyWith]
        apply simplifyMatch_complete_step htypedCalls hrom henv hmidT
        cases heval with
        | matchValue hscrut hsel hbody =>
            have hscrut' := simplify_complete htypedCalls hrom henv hscrutT hscrut
            obtain ⟨hvty, hvwf⟩ := hscrut.wellTyped htypedCalls hrom henv caller sty hscrutT
            have hbodyT := checkArms_selected (by rw [hvty]; exact hca) hvwf hsel
            have hwfExt := Environment.wellFormed_append.mpr ⟨selectArm_wellFormed hvwf hsel, henv⟩
            have hbody' := simplifyArms_body_complete htypedCalls hrom hwfExt hbodyT hsel hbody
            exact .matchValue hscrut' (selectArm_simplifyArms_bwd hsel) hbody'
  termination_by sizeOf expr

  theorem simplifyList_complete [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
      {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {exprs : List (Expr F)} {env : Environment F} {caller : String} {tys : List Ty}
      {vals : List (Value F)}
      (henv : env.WellFormed program.enums)
      (ht : inferTypes program caller (environmentTypes env) exprs = .ok tys)
      (heval : ROMEvalArgsWith program.enums rom calls env exprs vals) :
      ROMEvalArgsWith program.enums rom calls env
        (simplifyListWith program.enums.findEnum? exprs) vals := by
    cases exprs with
    | nil => simp only [simplifyListWith]; cases heval; exact .nil
    | cons e es =>
        simp only [inferTypes] at ht
        obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
        obtain ⟨ts, ht₂, _⟩ := except_bind_ok.mp h1
        simp only [simplifyListWith]
        cases heval with
        | cons hhead htail =>
            exact .cons (simplify_complete htypedCalls hrom henv ht₁ hhead)
              (simplifyList_complete htypedCalls hrom henv ht₂ htail)
  termination_by sizeOf exprs

  private theorem simplifyArms_body_complete [Field F] [DecidableEq F] {program : Program F}
      {rom : ROM F} {calls : CallRelation F}
      (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
      {arms : List (Pattern F × Expr F)} {v : Value F} {bs env : Environment F}
      {body : Expr F} {caller : String} {ty : Ty} {res : Value F}
      (henv : (bs ++ env).WellFormed program.enums)
      (ht : inferType program caller (environmentTypes bs ++ environmentTypes env) body = .ok ty)
      (hsel : selectArm v arms = some (bs, body))
      (heval : ROMEvalExprWith program.enums rom calls (bs ++ env) body res) :
      ROMEvalExprWith program.enums rom calls (bs ++ env)
        (simplify program.enums body) res := by
    match arms with
    | [] => simp [selectArm] at hsel
    | (p, b) :: rest =>
        cases hm : p.bindings v with
        | some bs' =>
            simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
            rcases hsel with ⟨rfl, rfl⟩
            exact simplify_complete htypedCalls hrom henv
              (by simpa [environmentTypes_append] using ht) heval
        | none =>
            exact simplifyArms_body_complete htypedCalls hrom henv ht
              (by simpa [selectArm, hm] using hsel) heval
  termination_by sizeOf arms
end

/-! ## 11. `CallGuard` Pullback (`pullbackGuard`) & Guard Strengthening -/

private theorem evalArgs_mapCalls [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {c₁ c₂ : CallRelation F} (hsub : ∀ n a r, c₁ n a r → c₂ n a r)
    {env : Environment F} {args : List (Expr F)} {vals : List (Value F)}
    (hargs : ROMEvalArgsWith decls rom c₁ env args vals) :
    ROMEvalArgsWith decls rom c₂ env args vals := by
  match hargs with
  | .nil => exact .nil
  | .cons hd tl => exact .cons (hd.mapCalls hsub) (evalArgs_mapCalls hsub tl)

/-- Restricting a `CallGuard` to a sub-relation `c₁ ⊆ c₂` preserves `holds` and `allowed`. -/
def strengthenGuard [Field F] [DecidableEq F] {decls : Declarations} {rom : ROM F}
    {c₁ c₂ : CallRelation F} (hsub : ∀ n a r, c₁ n a r → c₂ n a r)
    (guard : CallGuard decls rom c₂) : CallGuard decls rom c₁ where
  holds := guard.holds
  allowed := guard.allowed
  sub := fun h r => by
    apply guard.sub h
    cases r with
    | tuple m => exact .tuple m
    | construct m => exact .construct m
    | project => exact .project
    | letValue => exact .letValue
    | letBody ev hm => exact .letBody (ev.mapCalls hsub) hm
    | store => exact .store
    | load => exact .load
    | hint => exact .hint
    | neg => exact .neg
    | binaryLeft => exact .binaryLeft
    | binaryRight => exact .binaryRight
    | assertEqLeft => exact .assertEqLeft
    | assertEqRight => exact .assertEqRight
    | ptrEqLeft => exact .ptrEqLeft
    | ptrEqRight => exact .ptrEqRight
    | callArg m => exact .callArg m
    | matchScrutinee => exact .matchScrutinee
    | matchArm ev hs => exact .matchArm (ev.mapCalls hsub) hs
  call := fun h hargs => guard.call h (evalArgs_mapCalls hsub hargs)

/-- Predicate held by the pulled-back `CallGuard` across `simplify`. -/
def PullbackHolds [Field F] [DecidableEq F] (program : Program F) (rom : ROM F)
    (calls : CallRelation F) (guard : CallGuard program.enums rom calls)
    (env' : Environment F) (expr' : Expr F) : Prop :=
  ∃ env expr caller ty,
    guard.holds env expr ∧
    env.WellFormed program.enums ∧
    inferType program caller (environmentTypes env) expr = .ok ty ∧
    EnvAgreeOn expr' env' env ∧
    expr' = simplify program.enums expr

private theorem simplifySingleArmWith_ne_call {findEnum : String → Option EnumDecl}
    {scrut : Expr F} {arms : List (Pattern F × Expr F)} {name : String} {args' : List (Expr F)}
    (h : simplifySingleArmWith findEnum scrut arms = .call name args') : False := by
  unfold simplifySingleArmWith at h
  cases arms with
  | nil => cases h
  | cons a rest =>
      rcases a with ⟨p, b⟩
      cases rest with
      | nil => cases h
      | cons a₂ rest' =>
          dsimp only at h
          split at h <;> cases h

private theorem simplifyWith_eq_call [DecidableEq F] {findEnum : String → Option EnumDecl}
    {expr : Expr F} {name : String} {args' : List (Expr F)}
    (h : simplifyWith findEnum expr = .call name args') :
    ∃ args, expr = .call name args ∧ args' = simplifyListWith findEnum args := by
  cases expr with
  | call n as =>
      simp only [simplifyWith, Expr.call.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨as, rfl, rfl⟩
  | letValue pat val body =>
      simp only [simplifyWith, simplifyLetWith] at h
      split at h
      · split at h
        · split at h
          · exact False.elim (simplifySingleArmWith_ne_call h)
          · cases h
        · cases h
      · cases h
  | matchValue scrut arms =>
      simp only [simplifyWith, simplifyMatchWith] at h
      exact False.elim (simplifySingleArmWith_ne_call h)
  | literal | var | tuple | construct | project | store | load | hint | neg | binary |
    assertEq | ptrEq => simp [simplifyWith] at h

private theorem simplifyList_mem_of_mem [DecidableEq F] {findEnum : String → Option EnumDecl}
    {es : List (Expr F)} {sub' : Expr F}
    (h : sub' ∈ simplifyListWith findEnum es) :
    ∃ sub ∈ es, sub' = simplifyWith findEnum sub := by
  induction es with
  | nil => simp [simplifyListWith] at h
  | cons e rest ih =>
      simp only [simplifyListWith, List.mem_cons] at h
      rcases h with rfl | h'
      · exact ⟨e, List.mem_cons_self, rfl⟩
      · obtain ⟨sub, hmem, heq⟩ := ih h'
        exact ⟨sub, List.mem_cons_of_mem _ hmem, heq⟩

private theorem inferTypes_mem {program : Program F} {caller : String}
    {locals : List (String × Ty)} {es : List (Expr F)} {ts : List Ty}
    (ht : inferTypes program caller locals es = .ok ts) {e : Expr F} (hmem : e ∈ es) :
    ∃ t, inferType program caller locals e = .ok t := by
  induction es generalizing ts with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [inferTypes] at ht
      obtain ⟨t, hx, h1⟩ := except_bind_ok.mp ht
      obtain ⟨ts', hxs, _⟩ := except_bind_ok.mp h1
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨t, hx⟩
      · exact ih hxs hmem'

private theorem simplify_sound_agree [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {expr : Expr F} {env' env : Environment F} {caller : String} {ty : Ty} {res : Value F}
    (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) expr = .ok ty)
    (hagree : EnvAgreeOn (simplify program.enums expr) env' env)
    (heval : ROMEvalExprWith program.enums rom calls env' (simplify program.enums expr) res) :
    ROMEvalExprWith program.enums rom calls env expr res :=
  simplify_sound htypedCalls hrom henv ht (eval_env_congr heval hagree)

private theorem simplifyList_sound_agree [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    {exprs : List (Expr F)} {env' env : Environment F} {caller : String} {tys : List Ty}
    {vals : List (Value F)}
    (henv : env.WellFormed program.enums)
    (ht : inferTypes program caller (environmentTypes env) exprs = .ok tys)
    (hagree : EnvAgreeOnList (simplifyListWith program.enums.findEnum? exprs) env' env)
    (heval : ROMEvalArgsWith program.enums rom calls env'
      (simplifyListWith program.enums.findEnum? exprs) vals) :
    ROMEvalArgsWith program.enums rom calls env exprs vals := by
  induction exprs generalizing tys vals with
  | nil => simp only [simplifyListWith] at heval; cases heval; exact .nil
  | cons e es ih =>
      simp only [inferTypes] at ht
      obtain ⟨t, ht₁, h1⟩ := except_bind_ok.mp ht
      obtain ⟨ts, ht₂, _⟩ := except_bind_ok.mp h1
      simp only [simplifyListWith] at heval
      cases heval with
      | cons hd tl =>
          exact .cons
            (simplify_sound_agree htypedCalls hrom henv ht₁
              (fun n hn => hagree n (by
                simp only [simplify] at hn
                simp [simplifyListWith, mentionsVarList, hn])) hd)
            (ih ht₂
              (fun n hn => hagree n (by simp [simplifyListWith, mentionsVarList, hn])) tl)

private theorem selectArm_arm_mem [DecidableEq F] {arms : List (Pattern F × Expr F)}
    {v : Value F} {bs : Environment F} {body : Expr F}
    (hsel : selectArm v arms = some (bs, body)) :
    ∃ p, (p, body) ∈ arms ∧ p.bindings v = some bs := by
  induction arms with
  | nil => simp [selectArm] at hsel
  | cons a rest ih =>
      rcases a with ⟨p, b⟩
      cases hm : p.bindings v with
      | some bs' =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨p, List.mem_cons_self, hm⟩
      | none =>
          obtain ⟨p', hmem, hm'⟩ := ih (by simpa [selectArm, hm] using hsel)
          exact ⟨p', List.mem_cons_of_mem _ hmem, hm'⟩

private theorem sizeOf_lt_of_selectArm [DecidableEq F] {arms : List (Pattern F × Expr F)}
    {v : Value F} {bs : Environment F} {body : Expr F}
    (hsel : selectArm v arms = some (bs, body)) :
    sizeOf body < sizeOf arms := by
  obtain ⟨p, hmem, _⟩ := selectArm_arm_mem hsel
  have h1 := List.sizeOf_lt_of_mem hmem
  simp only [Prod.mk.sizeOf_spec] at h1
  omega

/-- Key induction step for `pullbackGuard`: any 1-step `Reaches` on `simplify decls expr`
lifts to `PullbackHolds` (handling arbitrarily nested `U3`/`U2`/`U1` via recursion on
`sizeOf expr`). -/
private theorem pullbackHolds_sub [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls) :
    ∀ (expr : Expr F) {env env' env'' : Environment F} {caller : String} {ty : Ty} {sub' : Expr F},
      guard.holds env expr →
      env.WellFormed program.enums →
      inferType program caller (environmentTypes env) expr = .ok ty →
      EnvAgreeOn (simplify program.enums expr) env' env →
      Reaches program.enums rom calls env' (simplify program.enums expr) env'' sub' →
      PullbackHolds program rom calls guard env'' sub'
  | expr, env, env', env'', caller, ty, sub', hguard, henv, ht, hagree, hreach => by
      cases expr with
      | literal _ | var _ => simp only [simplify, simplifyWith] at hreach; cases hreach
      | tuple items =>
          simp only [inferType] at ht
          obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | tuple hmem =>
              obtain ⟨sub, hsubMem, rfl⟩ := simplifyList_mem_of_mem hmem
              obtain ⟨subTy, hsubT⟩ := inferTypes_mem hts hsubMem
              exact ⟨env, sub, caller, subTy, guard.sub hguard (.tuple hsubMem), henv, hsubT,
                fun n hn => hagree n (by
                  simp only [simplify, simplifyWith, mentionsVar]
                  exact mentionsVarList_of_mem hmem hn), rfl⟩
      | construct e c args =>
          cases hfc : program.enums.findConstructor? e c with
          | none => simp [inferType, hfc] at ht
          | some defn =>
              simp only [inferType, hfc] at ht
              split at ht
              · cases ht
              · simp only [pure_bind] at ht
                obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
                simp only [simplify, simplifyWith] at hreach
                cases hreach with
                | construct hmem =>
                    obtain ⟨sub, hsubMem, rfl⟩ := simplifyList_mem_of_mem hmem
                    obtain ⟨subTy, hsubT⟩ := inferTypes_mem hts hsubMem
                    exact ⟨env, sub, caller, subTy, guard.sub hguard (.construct hsubMem), henv,
                      hsubT, fun n hn => hagree n (by
                        simp only [simplify, simplifyWith, mentionsVar]
                        exact mentionsVarList_of_mem hmem hn), rfl⟩
      | project v idx =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | project =>
              exact ⟨env, v, caller, vt, guard.sub hguard .project, henv, hv,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | store v =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | store =>
              exact ⟨env, v, caller, vt, guard.sub hguard .store, henv, hv,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | load p =>
          simp only [inferType] at ht
          obtain ⟨pt, hp, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | load =>
              exact ⟨env, p, caller, pt, guard.sub hguard .load, henv, hp,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | hint ty' key ch =>
          simp only [inferType] at ht
          obtain ⟨kt, hk, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | hint =>
              exact ⟨env, key, caller, kt, guard.sub hguard .hint, henv, hk,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | neg v =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, _⟩ := except_bind_ok.mp ht
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | neg =>
              exact ⟨env, v, caller, vt, guard.sub hguard .neg, henv, hv,
                fun n hn => hagree n (by simpa [simplify, simplifyWith, mentionsVar] using hn), rfl⟩
      | binary op l r =>
          simp only [inferType] at ht
          obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
          obtain ⟨_, _, h2⟩ := except_bind_ok.mp h1
          obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h2
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | binaryLeft =>
              exact ⟨env, l, caller, lt, guard.sub hguard .binaryLeft, henv, hl,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
          | binaryRight =>
              exact ⟨env, r, caller, rt, guard.sub hguard .binaryRight, henv, hr,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
      | assertEq a l r =>
          simp only [inferType] at ht
          obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
          obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
          simp only [simplify, simplifyWith] at hreach
          cases hreach with
          | assertEqLeft =>
              exact ⟨env, l, caller, lt, guard.sub hguard .assertEqLeft, henv, hl,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
          | assertEqRight =>
              exact ⟨env, r, caller, rt, guard.sub hguard .assertEqRight, henv, hr,
                fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
      | ptrEq l r =>
          simp only [inferType] at ht
          obtain ⟨lt, hl, h1⟩ := except_bind_ok.mp ht
          cases lt with
          | field | tuple _ | enum _ => simp at h1
          | ptr target =>
              obtain ⟨rt, hr, _⟩ := except_bind_ok.mp h1
              simp only [simplify, simplifyWith] at hreach
              cases hreach with
              | ptrEqLeft =>
                  exact ⟨env, l, caller, .ptr target, guard.sub hguard .ptrEqLeft, henv, hl,
                    fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
              | ptrEqRight =>
                  exact ⟨env, r, caller, rt, guard.sub hguard .ptrEqRight, henv, hr,
                    fun n hn => hagree n (by simp [simplify, simplifyWith, mentionsVar, hn]), rfl⟩
      | call name args =>
          cases hfs : program.findSignature? name with
          | none => simp [inferType, hfs] at ht
          | some sig =>
              simp only [inferType, hfs] at ht
              split at ht
              · cases ht
              · simp only [pure_bind] at ht
                obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
                simp only [simplify, simplifyWith] at hreach
                cases hreach with
                | callArg hmem =>
                    obtain ⟨sub, hsubMem, rfl⟩ := simplifyList_mem_of_mem hmem
                    obtain ⟨subTy, hsubT⟩ := inferTypes_mem hts hsubMem
                    exact ⟨env, sub, caller, subTy, guard.sub hguard (.callArg hsubMem), henv,
                      hsubT, fun n hn => hagree n (by
                        simp only [simplify, simplifyWith, mentionsVar]
                        exact mentionsVarList_of_mem hmem hn), rfl⟩
      | letValue pat val body =>
          simp only [inferType] at ht
          obtain ⟨vt, hv, hrest⟩ := except_bind_ok.mp ht
          obtain ⟨bsT, hcp, hb⟩ := except_bind_ok.mp hrest
          have hval1T := simplify_inferType hv
          have hbody1T := simplify_inferType hb
          -- Helper for the unmodified `.letValue pat (simplify val) (simplify body)` case:
          have hplain : Reaches program.enums rom calls env'
              (.letValue pat (simplify program.enums val) (simplify program.enums body)) env'' sub' →
              EnvAgreeOn (.letValue pat (simplify program.enums val) (simplify program.enums body))
                env' env →
              PullbackHolds program rom calls guard env'' sub' := by
            intro hr ha
            cases hr with
            | letValue =>
                exact ⟨env, val, caller, vt, guard.sub hguard .letValue, henv, hv,
                  fun n hn => ha n (by simp [mentionsVar, hn]), rfl⟩
            | letBody hval1 hmatch =>
                have hval0 := simplify_sound_agree htypedCalls hrom henv hv
                  (fun n hn => ha n (by simp [mentionsVar, hn])) hval1
                obtain ⟨hvty, hvwf⟩ := hval0.wellTyped htypedCalls hrom henv caller vt hv
                have hbsTys := patternTypes_bindings (caller := caller)
                  (by rw [hvty]; exact checkPattern_types hcp) hvwf hmatch
                exact ⟨_ ++ env, body, caller, ty, guard.sub hguard (.letBody hval0 hmatch),
                  Environment.wellFormed_append.mpr ⟨Pattern.bindings_wellFormed hvwf hmatch, henv⟩,
                  by simpa only [environmentTypes_append, hbsTys] using hb,
                  envAgreeOn_append_of_bindings hmatch (fun n hnb hmb =>
                    ha n (by simp [mentionsVar, hnb, hmb])), rfl⟩
          simp only [simplify, simplifyWith, simplifyLetWith] at hagree hreach
          cases pat with
          | wildcard | literal _ | tuple _ | construct _ _ _ => exact hplain hreach hagree
          | bind b =>
              cases hvalEq : simplifyWith program.enums.findEnum? val with
              | literal | var | tuple | construct | project | letValue | store | load | hint |
                neg | binary | assertEq | ptrEq | call =>
                  rw [hvalEq] at hagree hreach
                  exact hplain (by simpa [simplify, hvalEq] using hreach)
                    (by simpa [simplify, hvalEq] using hagree)
              | matchValue x₁ innerArms₁ =>
                  cases hbodyEq : simplifyWith program.enums.findEnum? body with
                  | literal | var | tuple | construct | project | letValue | store | load | hint |
                    neg | binary | assertEq | ptrEq | call =>
                      rw [hvalEq, hbodyEq] at hagree hreach
                      exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                        (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                  | matchValue scrutOut outerArms₁ =>
                      cases scrutOut with
                      | literal | tuple | construct | project | letValue | store | load | hint |
                        neg | binary | assertEq | ptrEq | call | matchValue =>
                          rw [hvalEq, hbodyEq] at hagree hreach
                          exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                            (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                      | var b' =>
                          rw [hvalEq, hbodyEq] at hagree hreach
                          dsimp only at hagree hreach
                          split at hagree
                          · rename_i hbeq
                            simp only [hbeq, ↓reduceIte] at hreach
                            have hbEq : b = b' := beq_iff_eq.mp hbeq
                            subst hbEq
                            cases hf : fuseArms (some b) innerArms₁ outerArms₁ with
                            | none =>
                                simp only [hf] at hagree hreach
                                exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                                  (by simpa [simplify, hvalEq, hbodyEq] using hagree)
                            | some fused =>
                                simp only [hf] at hagree hreach
                                -- Typing of `val₁` and `body₁`:
                                have hbsEq : bsT = [(b, vt)] := by
                                  simpa [checkPattern, patternTypes, findDuplicate,
                                    bind, Except.bind, pure, Except.pure] using hcp.symm
                                subst hbsEq
                                simp only [List.cons_append, List.nil_append] at hb hbody1T
                                rw [simplify, hvalEq] at hval1T
                                rw [simplify, hbodyEq] at hbody1T
                                obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hval1T
                                obtain ⟨_, bTy', hvarT, hOutCa⟩ := matchValue_inferType_iff.mp hbody1T
                                have hbTyEq : vt = bTy' := by
                                  simpa [inferType, pure, Except.pure] using hvarT
                                subst hbTyEq
                                obtain ⟨_, hrel⟩ := fuseArms_spec hf
                                have hFusedCa := fuseArms_checkArms hrel hInCa hOutCa
                                -- Analyze `hreach` through `simplifySingleArm` + `collapseFallthroughArms`:
                                obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hreach
                                rcases hcases env' env hagree with
                                  ⟨rfl, rfl, hagreeX⟩ | ⟨pKept, bs, vx, hxEval, hselCol, _, rfl, hagreeSub⟩
                                · -- Subcase 1: stepped into `x₁`! Recurse on `val` (`sizeOf val < sizeOf expr`).
                                  have hagreeVal : EnvAgreeOn (simplify program.enums val) env'' env := by
                                    intro n hn
                                    rw [simplify, hvalEq] at hn
                                    simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                                      Bool.or_false] at hn
                                    exact hagreeX n hn
                                  exact pullbackHolds_sub htypedCalls hrom guard val
                                    (guard.sub hguard .letValue) henv hv hagreeVal
                                    (by rw [simplify, hvalEq]; exact .matchScrutinee)
                                · -- Subcase 2: stepped into an arm body `sub'` of `outerArms₁`!
                                  have hagreeX : EnvAgreeOn x₁ env' env := fun n hn =>
                                    hagree n (simplifySingleArm_mentionsVar_scrut hn)
                                  have hagreeVal : EnvAgreeOn (simplify program.enums val) env' env := by
                                    intro n hn
                                    rw [simplify, hvalEq] at hn
                                    simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                                      Bool.or_false] at hn
                                    exact hagreeX n hn
                                  have hxEvalEnv := eval_env_congr hxEval hagreeX
                                  obtain ⟨hvxty, hvxwf⟩ :=
                                    hxEvalEnv.wellTyped htypedCalls hrom henv caller xTy hxT
                                  rw [collapseFallthroughArms_selectArm_eq
                                    (by rw [hvxty]; exact hFusedCa) hvxwf] at hselCol
                                  obtain ⟨rfl, inBody, v, hselIn, hvConst, hselOut, hnm⟩ :=
                                    selectArm_of_fuseRel_fwd hrel hselCol
                                  have hval1Eval : ROMEvalExprWith program.enums rom calls env'
                                      (simplify program.enums val) v := by
                                    rw [simplify, hvalEq]
                                    exact .matchValue hxEval hselIn (exprToConstValue_eval hvConst)
                                  have hval0Eval :=
                                    simplify_sound_agree htypedCalls hrom henv hv hagreeVal hval1Eval
                                  obtain ⟨hvty, hvwf⟩ :=
                                    hval0Eval.wellTyped htypedCalls hrom henv caller vt hv
                                  -- Recurse on `body` with `env_both = (b, v) :: env` and `EnvAgreeOn.refl`!
                                  have hrec := pullbackHolds_sub htypedCalls hrom guard body
                                    (env := (b, v) :: env) (env' := (b, v) :: env)
                                    (guard.sub hguard
                                      (.letBody (bindings := [(b, v)]) hval0Eval (by simp [Pattern.bindings])))
                                    (by
                                      intro p hp
                                      rcases List.mem_cons.mp hp with rfl | hp'
                                      · exact hvwf
                                      · exact henv p hp')
                                    (by simpa [environmentTypes, hvty] using hb)
                                    (EnvAgreeOn.refl (simplify program.enums body) ((b, v) :: env))
                                    (by
                                      rw [simplify, hbodyEq]
                                      exact Reaches.matchArm (bindings := []) (.var (by simp)) hselOut)
                                  obtain ⟨env₁, expr₁, c₁, t₁, hg₁, hwf₁, ht₁, ha₁, heq₁⟩ := hrec
                                  -- Chain `EnvAgreeOn`: `env' → env → (b, v) :: env → env₁`.
                                  have haChain : EnvAgreeOn sub' ([] ++ env') env₁ := by
                                    have h1 : EnvAgreeOn sub' env' env := by simpa using hagreeSub
                                    have h2 : EnvAgreeOn sub' env ((b, v) :: env) :=
                                      EnvAgreeOn.cons_of_not_mentions (hnm b rfl)
                                    simpa using (h1.trans h2).trans ha₁
                                  exact ⟨env₁, expr₁, c₁, t₁, hg₁, hwf₁, ht₁, haChain, heq₁⟩
                          · rename_i hbeq
                            simp only [hbeq, ↓reduceIte] at hreach
                            exact hplain (by simpa [simplify, hvalEq, hbodyEq] using hreach)
                              (by simpa [simplify, hvalEq, hbodyEq] using hagree)
      | matchValue scrut arms =>
          obtain ⟨hne, sty, hscrutT, hca⟩ := matchValue_inferType_iff.mp ht
          have hscrut1T := simplify_inferType hscrutT
          have harms1Ca := simplifyArms_checkArms hca
          -- Helper when direct `U3` did NOT fire:
          have hnoFuse :
              EnvAgreeOn (simplifySingleArmWith program.enums.findEnum?
                (simplify program.enums scrut)
                (collapseFallthroughArmsWith program.enums.findEnum?
                  (simplifyArmsWith program.enums.findEnum? arms))) env' env →
              Reaches program.enums rom calls env'
                (simplifySingleArmWith program.enums.findEnum?
                  (simplify program.enums scrut)
                  (collapseFallthroughArmsWith program.enums.findEnum?
                    (simplifyArmsWith program.enums.findEnum? arms))) env'' sub' →
              PullbackHolds program rom calls guard env'' sub' := by
            intro ha hr
            obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hr
            rcases hcases env' env ha with
              ⟨rfl, rfl, hagreeScrut⟩ | ⟨pKept, bs, vx, hscrut1Eval, hselCol, _, rfl, hagreeSub⟩
            · exact ⟨env, scrut, caller, sty, guard.sub hguard .matchScrutinee, henv, hscrutT,
                hagreeScrut, rfl⟩
            · have hagreeScrut : EnvAgreeOn (simplify program.enums scrut) env' env := fun n hn =>
                ha n (simplifySingleArm_mentionsVar_scrut hn)
              have hscrut0Eval :=
                simplify_sound_agree htypedCalls hrom henv hscrutT hagreeScrut hscrut1Eval
              obtain ⟨hvxty, hvxwf⟩ :=
                hscrut0Eval.wellTyped htypedCalls hrom henv caller sty hscrutT
              rw [collapseFallthroughArms_selectArm_eq (by rw [hvxty]; exact harms1Ca) hvxwf]
                at hselCol
              obtain ⟨body₀, hsel0, rfl⟩ := selectArm_simplifyArms_fwd hselCol
              have hbody0T := checkArms_selected (by rw [hvxty]; exact hca) hvxwf hsel0
              exact ⟨bs ++ env, body₀, caller, ty,
                guard.sub hguard (.matchArm hscrut0Eval hsel0),
                Environment.wellFormed_append.mpr ⟨selectArm_wellFormed hvxwf hsel0, henv⟩,
                by simpa only [environmentTypes_append] using hbody0T, hagreeSub, rfl⟩
          simp only [simplify, simplifyWith, simplifyMatchWith] at hagree hreach
          cases hscrutEq : simplifyWith program.enums.findEnum? scrut with
          | literal | var | tuple | construct | project | letValue | store | load | hint | neg |
            binary | assertEq | ptrEq | call =>
              rw [hscrutEq] at hagree hreach
              exact hnoFuse (by simpa [simplify, hscrutEq] using hagree)
                (by simpa [simplify, hscrutEq] using hreach)
          | matchValue x₁ innerArms₁ =>
              rw [hscrutEq] at hagree hreach
              dsimp only at hagree hreach
              cases hf : fuseArms none innerArms₁ (simplifyArmsWith program.enums.findEnum? arms) with
              | none =>
                  simp only [hf] at hagree hreach
                  exact hnoFuse (by simpa [simplify, hscrutEq] using hagree)
                    (by simpa [simplify, hscrutEq] using hreach)
              | some fused =>
                  simp only [hf] at hagree hreach
                  rw [simplify, hscrutEq] at hscrut1T
                  obtain ⟨hInNe, xTy, hxT, hInCa⟩ := matchValue_inferType_iff.mp hscrut1T
                  obtain ⟨_, hrel⟩ := fuseArms_spec hf
                  have hFusedCa := fuseArms_checkArms hrel hInCa harms1Ca
                  obtain ⟨_, hcases⟩ := simplifySingleArm_reaches hreach
                  rcases hcases env' env hagree with
                    ⟨rfl, rfl, hagreeX⟩ | ⟨pKept, bs, vx, hxEval, hselCol, _, rfl, hagreeSub⟩
                  · -- Subcase 1: stepped into `x₁`! Recurse on `scrut` (`sizeOf scrut < sizeOf expr`).
                    have hagreeScrut : EnvAgreeOn (simplify program.enums scrut) env'' env := by
                      intro n hn
                      rw [simplify, hscrutEq] at hn
                      simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                        Bool.or_false] at hn
                      exact hagreeX n hn
                    exact pullbackHolds_sub htypedCalls hrom guard scrut
                      (guard.sub hguard .matchScrutinee) henv hscrutT hagreeScrut
                      (by rw [simplify, hscrutEq]; exact .matchScrutinee)
                  · -- Subcase 2: stepped into an arm body `sub'` of `arms`!
                    have hagreeX : EnvAgreeOn x₁ env' env := fun n hn =>
                      hagree n (simplifySingleArm_mentionsVar_scrut hn)
                    have hagreeScrut : EnvAgreeOn (simplify program.enums scrut) env' env := by
                      intro n hn
                      rw [simplify, hscrutEq] at hn
                      simp only [mentionsVar, mentionsVarArms_of_fuseRel_const hrel,
                        Bool.or_false] at hn
                      exact hagreeX n hn
                    have hxEvalEnv := eval_env_congr hxEval hagreeX
                    obtain ⟨hvxty, hvxwf⟩ :=
                      hxEvalEnv.wellTyped htypedCalls hrom henv caller xTy hxT
                    rw [collapseFallthroughArms_selectArm_eq
                      (by rw [hvxty]; exact hFusedCa) hvxwf] at hselCol
                    obtain ⟨rfl, inBody, v, hselIn, hvConst, hselOut, _⟩ :=
                      selectArm_of_fuseRel_fwd hrel hselCol
                    have hscrut1Eval : ROMEvalExprWith program.enums rom calls env'
                        (simplify program.enums scrut) v := by
                      rw [simplify, hscrutEq]
                      exact .matchValue hxEval hselIn (exprToConstValue_eval hvConst)
                    have hscrut0Eval :=
                      simplify_sound_agree htypedCalls hrom henv hscrutT hagreeScrut hscrut1Eval
                    obtain ⟨hvty, hvwf⟩ :=
                      hscrut0Eval.wellTyped htypedCalls hrom henv caller sty hscrutT
                    obtain ⟨body₀, hsel0, rfl⟩ := selectArm_simplifyArms_fwd hselOut
                    have hbody0T := checkArms_selected (by rw [hvty]; exact hca) hvwf hsel0
                    exact ⟨[] ++ env, body₀, caller, ty,
                      guard.sub hguard (.matchArm hscrut0Eval hsel0),
                      by simpa using henv,
                      by simpa only [environmentTypes_append] using hbody0T, hagreeSub, rfl⟩
termination_by expr => sizeOf expr

/-- Pull a `CallGuard` on the original source program back across `simplify`, preserving
`allowed` identically. -/
def pullbackGuard [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls) :
    CallGuard program.enums rom calls where
  holds := PullbackHolds program rom calls guard
  allowed := guard.allowed
  sub := fun ⟨env, expr, caller, ty, hguard, henv, ht, hagree, heq⟩ hreach => by
    subst heq
    exact pullbackHolds_sub htypedCalls hrom guard expr hguard henv ht hagree hreach
  call := fun {env' name args' values} ⟨env, expr, caller, ty, hguard, henv, ht, hagree, heq⟩ hargs => by
    obtain ⟨origArgs, rfl, hargsEq⟩ := simplifyWith_eq_call heq.symm
    cases hfs : program.findSignature? name with
    | none => simp [inferType, hfs] at ht
    | some sig =>
        simp only [inferType, hfs] at ht
        split at ht
        · cases ht
        · simp only [pure_bind] at ht
          obtain ⟨ts, hts, _⟩ := except_bind_ok.mp ht
          have hagreeList : EnvAgreeOnList (simplifyListWith program.enums.findEnum? origArgs) env' env := by
            intro n hn
            apply hagree n
            rw [heq]
            simpa [simplify, simplifyWith, mentionsVar, hargsEq] using hn
          have hargsOrig := simplifyList_sound_agree htypedCalls hrom henv hts hagreeList
            (hargsEq ▸ hargs)
          exact guard.call hguard hargsOrig

theorem pullbackGuard_holds [Field F] [DecidableEq F] {program : Program F} {rom : ROM F}
    {calls : CallRelation F}
    (htypedCalls : CallsTyped program calls) (hrom : rom.WellFormed program.enums)
    (guard : CallGuard program.enums rom calls)
    {env : Environment F} {expr : Expr F} {caller : String} {ty : Ty}
    (hguard : guard.holds env expr) (henv : env.WellFormed program.enums)
    (ht : inferType program caller (environmentTypes env) expr = .ok ty) :
    (pullbackGuard htypedCalls hrom guard).holds env (simplify program.enums expr) :=
  ⟨env, expr, caller, ty, hguard, henv, ht, EnvAgreeOn.refl _ env, rfl⟩

/-! ## 10. Structural `@[simp]` Reduction Lemmas -/

private theorem simplifyListWith_eq_map [DecidableEq F] (findEnum : String → Option EnumDecl)
    (es : List (Expr F)) :
    simplifyListWith findEnum es = es.map (simplifyWith findEnum) := by
  induction es with
  | nil => simp [simplifyListWith]
  | cons e rest ih => simp [simplifyListWith, ih]

private theorem simplifyArmsWith_eq_map [DecidableEq F] (findEnum : String → Option EnumDecl)
    (arms : List (Pattern F × Expr F)) :
    simplifyArmsWith findEnum arms = arms.map (fun (p, b) => (p, simplifyWith findEnum b)) := by
  induction arms with
  | nil => simp [simplifyArmsWith]
  | cons arm rest ih =>
      rcases arm with ⟨p, b⟩
      simp [simplifyArmsWith, ih]

@[simp] theorem simplify_literal [DecidableEq F] (decls : Declarations) (v : F) :
    simplify decls (.literal v) = .literal v := by simp [simplify, simplifyWith]
@[simp] theorem simplify_var [DecidableEq F] (decls : Declarations) (n : String) :
    simplify (F := F) decls (.var n) = .var n := by simp [simplify, simplifyWith]
@[simp] theorem simplify_tuple [DecidableEq F] (decls : Declarations) (es : List (Expr F)) :
    simplify decls (.tuple es) = .tuple (es.map (simplify decls)) := by
  simp [simplify, simplifyWith, simplifyListWith_eq_map]
@[simp] theorem simplify_construct [DecidableEq F] (decls : Declarations) (nm ctor : String)
    (args : List (Expr F)) :
    simplify decls (.construct nm ctor args) = .construct nm ctor (args.map (simplify decls)) := by
  simp [simplify, simplifyWith, simplifyListWith_eq_map]
@[simp] theorem simplify_project [DecidableEq F] (decls : Declarations) (e : Expr F) (i : Nat) :
    simplify decls (.project e i) = .project (simplify decls e) i := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_store [DecidableEq F] (decls : Declarations) (e : Expr F) :
    simplify decls (.store e) = .store (simplify decls e) := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_load [DecidableEq F] (decls : Declarations) (e : Expr F) :
    simplify decls (.load e) = .load (simplify decls e) := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_hint [DecidableEq F] (decls : Declarations) (ty : Ty) (key : Expr F)
    (ch : String) :
    simplify decls (.hint ty key ch) = .hint ty (simplify decls key) ch := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_neg [DecidableEq F] (decls : Declarations) (e : Expr F) :
    simplify decls (.neg e) = .neg (simplify decls e) := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_binary [DecidableEq F] (decls : Declarations) (op : BinOp) (l r : Expr F) :
    simplify decls (.binary op l r) = .binary op (simplify decls l) (simplify decls r) := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_assertEq [DecidableEq F] (decls : Declarations) (a : Assertion) (l r : Expr F) :
    simplify decls (.assertEq a l r) = .assertEq a (simplify decls l) (simplify decls r) := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_ptrEq [DecidableEq F] (decls : Declarations) (l r : Expr F) :
    simplify decls (.ptrEq l r) = .ptrEq (simplify decls l) (simplify decls r) := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_call [DecidableEq F] (decls : Declarations) (nm : String)
    (args : List (Expr F)) :
    simplify decls (.call nm args) = .call nm (args.map (simplify decls)) := by
  simp [simplify, simplifyWith, simplifyListWith_eq_map]
@[simp] theorem simplify_letValue [DecidableEq F] (decls : Declarations) (pat : Pattern F)
    (val body : Expr F) :
    simplify decls (.letValue pat val body) =
      simplifyLetWith decls.findEnum? pat (simplify decls val) (simplify decls body) := by
  simp [simplify, simplifyWith]
@[simp] theorem simplify_matchValue [DecidableEq F] (decls : Declarations) (scrut : Expr F)
    (arms : List (Pattern F × Expr F)) :
    simplify decls (.matchValue scrut arms) =
      simplifyMatchWith decls.findEnum? (simplify decls scrut)
        (arms.map fun (p, b) => (p, simplify decls b)) := by
  simp [simplify, simplifyWith, simplifyArmsWith_eq_map]

@[simp] theorem simplifyLetWith_wildcard [DecidableEq F] (f : String → Option EnumDecl)
    (val body : Expr F) :
    simplifyLetWith f .wildcard val body = .letValue .wildcard val body := rfl
@[simp] theorem simplifyLetWith_literal [DecidableEq F] (f : String → Option EnumDecl)
    (v : F) (val body : Expr F) :
    simplifyLetWith f (.literal v) val body = .letValue (.literal v) val body := rfl
@[simp] theorem simplifyLetWith_tuple [DecidableEq F] (f : String → Option EnumDecl)
    (ps : List (Pattern F)) (val body : Expr F) :
    simplifyLetWith f (.tuple ps) val body = .letValue (.tuple ps) val body := rfl
@[simp] theorem simplifyLetWith_construct [DecidableEq F] (f : String → Option EnumDecl)
    (nm ctor : String) (ps : List (Pattern F)) (val body : Expr F) :
    simplifyLetWith f (.construct nm ctor ps) val body =
      .letValue (.construct nm ctor ps) val body := rfl
@[simp] theorem simplifyLetWith_bind_store [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (e body : Expr F) :
    simplifyLetWith f (.bind b) (.store e) body = .letValue (.bind b) (.store e) body := rfl
@[simp] theorem simplifyLetWith_bind_letValue [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (p : Pattern F) (v k body : Expr F) :
    simplifyLetWith f (.bind b) (.letValue p v k) body =
      .letValue (.bind b) (.letValue p v k) body := rfl
@[simp] theorem simplifyLetWith_bind_call [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (nm : String) (args : List (Expr F)) (body : Expr F) :
    simplifyLetWith f (.bind b) (.call nm args) body =
      .letValue (.bind b) (.call nm args) body := rfl
@[simp] theorem simplifyLetWith_bind_literal [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (v : F) (body : Expr F) :
    simplifyLetWith f (.bind b) (.literal v) body = .letValue (.bind b) (.literal v) body := rfl
@[simp] theorem simplifyLetWith_bind_var [DecidableEq F] (f : String → Option EnumDecl)
    (b n : String) (body : Expr F) :
    simplifyLetWith f (.bind b) (.var n) body = .letValue (.bind b) (.var n) body := rfl
@[simp] theorem simplifyLetWith_bind_tuple [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (es : List (Expr F)) (body : Expr F) :
    simplifyLetWith f (.bind b) (.tuple es) body = .letValue (.bind b) (.tuple es) body := rfl
@[simp] theorem simplifyLetWith_bind_construct [DecidableEq F] (f : String → Option EnumDecl)
    (b nm ctor : String) (args : List (Expr F)) (body : Expr F) :
    simplifyLetWith f (.bind b) (.construct nm ctor args) body =
      .letValue (.bind b) (.construct nm ctor args) body := rfl
@[simp] theorem simplifyLetWith_bind_load [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (e body : Expr F) :
    simplifyLetWith f (.bind b) (.load e) body = .letValue (.bind b) (.load e) body := rfl
@[simp] theorem simplifyLetWith_bind_binary [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (op : BinOp) (l r body : Expr F) :
    simplifyLetWith f (.bind b) (.binary op l r) body =
      .letValue (.bind b) (.binary op l r) body := rfl
@[simp] theorem simplifyLetWith_bind_ptrEq [DecidableEq F] (f : String → Option EnumDecl)
    (b : String) (l r body : Expr F) :
    simplifyLetWith f (.bind b) (.ptrEq l r) body = .letValue (.bind b) (.ptrEq l r) body := rfl

@[simp] theorem simplifyMatchWith_letValue_literal_wildcard [DecidableEq F]
    (f : String → Option EnumDecl) (p : Pattern F) (v k : Expr F) (l : F) (b₁ b₂ : Expr F) :
    simplifyMatchWith f (.letValue p v k) [(.literal l, b₁), (.wildcard, b₂)] =
      .matchValue (.letValue p v k) [(.literal l, b₁), (.wildcard, b₂)] := by
  simp [simplifyMatchWith, collapseFallthroughArmsWith, splitLast?, collapseCaseA,
    simplifySingleArmWith, irrefutableWith]

end SimplifyExpr
end Aiur.Optimized
