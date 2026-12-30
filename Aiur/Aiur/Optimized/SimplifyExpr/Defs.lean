import Aiur.Runtime
import Std.Data.HashMap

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
  theorem patBindsName_false_find?_none [DecidableEq F] {name : String} {pat : Pattern F}
      {val : Value F A} {bs : Environment F A}
      (hmatch : pat.bindings val = some bs) (hnb : patBindsName name pat = false) :
      bs.find? (·.1 == name) = none := by
    cases pat with
    | wildcard =>
        simp only [Pattern.bindings, Option.some.injEq] at hmatch
        subst hmatch; rfl
    | literal _ =>
        cases val with
        | field _ =>
            simp only [Pattern.bindings] at hmatch
            split at hmatch
            · simp only [Option.some.injEq] at hmatch; subst hmatch; rfl
            · cases hmatch
        | ptr | tuple | construct => simp [Pattern.bindings] at hmatch
    | bind n =>
        simp only [patBindsName] at hnb
        simp only [Pattern.bindings, Option.some.injEq] at hmatch
        subst hmatch
        simp [hnb]
    | tuple ps =>
        cases val with
        | tuple vs =>
            exact patBindsNameList_false_find?_none (by simpa [Pattern.bindings] using hmatch)
              (by simpa [patBindsName] using hnb)
        | field | ptr | construct => simp [Pattern.bindings] at hmatch
    | construct e c ps =>
        cases val with
        | construct e' c' vs =>
            simp only [Pattern.bindings] at hmatch
            split at hmatch
            · exact patBindsNameList_false_find?_none hmatch (by simpa [patBindsName] using hnb)
            · cases hmatch
        | field | ptr | tuple => simp [Pattern.bindings] at hmatch
  termination_by sizeOf pat

  theorem patBindsNameList_false_find?_none [DecidableEq F] {name : String} {ps : List (Pattern F)}
      {vs : List (Value F A)} {bs : Environment F A}
      (hmatch : Pattern.bindingsList ps vs = some bs)
      (hnb : patBindsNameList name ps = false) :
      bs.find? (·.1 == name) = none := by
    cases ps with
    | nil =>
        cases vs with
        | nil => simp only [Pattern.bindingsList, Option.some.injEq] at hmatch; subst hmatch; rfl
        | cons _ _ => simp [Pattern.bindingsList] at hmatch
    | cons p ps =>
        cases vs with
        | nil => simp [Pattern.bindingsList] at hmatch
        | cons v vs =>
            simp only [patBindsNameList, Bool.or_eq_false_iff] at hnb
            simp only [Pattern.bindingsList] at hmatch
            obtain ⟨b₁, h₁, rest⟩ := Option.bind_eq_some_iff.mp hmatch
            obtain ⟨b₂, h₂, hret⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq] at hret
            subst hret
            rw [List.find?_append, patBindsName_false_find?_none h₁ hnb.1,
              patBindsNameList_false_find?_none h₂ hnb.2]
            rfl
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
  simp [hne]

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

theorem simplifySingleArm_mentionsVar_scrut {decls : Declarations} {scrut : Expr F}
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

/-! ## 6. `U2`: Fallthrough Constructor Arm Collapse -/

/-- Split a nonempty list into `(init, last)`. -/
def splitLast? : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLast? (y :: rest) with
      | some (init, last) => some (x :: init, last)
      | none => none

theorem splitLast?_spec {xs init : List α} {last : α}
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
def distinctEnumArmCtors (enumName : String) :
    List (Pattern F × Expr F) → List String → Option (List String)
  | [], seen => some seen
  | (.construct e c _, _) :: rest, seen =>
      if e == enumName && !seen.contains c then
        distinctEnumArmCtors enumName rest (c :: seen)
      else none
  | _, _ => none

theorem distinctEnumArmCtors_spec {enumName : String} {arms : List (Pattern F × Expr F)}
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

def allSubpatsIrref (findEnum : String → Option EnumDecl) :
    List (Pattern F × Expr F) → Bool
  | [] => true
  | (.construct _ _ pats, _) :: rest =>
      pats.all (irrefutableWith findEnum) && allSubpatsIrref findEnum rest
  | _ => false

theorem allSubpatsIrref_spec {decls : Declarations} {arms : List (Pattern F × Expr F)}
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
def pickBestFallthroughBody [DecidableEq F]
    (arms : List (Pattern F × Expr F)) : Option (Expr F × Nat) :=
  let eligible := arms.filter fun (p, b) => patBindingsFree p && !hasHint b
  eligible.foldl (init := none) fun best (_, candidate) =>
    let count := (eligible.filter fun (_, b) => b == candidate).length
    match best with
    | none => some (candidate, count)
    | some (_, bestCount) => if count > bestCount then some (candidate, count) else best

theorem pickBestFallthroughBody_mem [DecidableEq F] {arms : List (Pattern F × Expr F)}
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

def collapseCaseA [DecidableEq F] (prefixArms : List (Pattern F × Expr F))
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

def collapseCaseB [DecidableEq F] (findEnum : String → Option EnumDecl)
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

def FuseArmRel [DecidableEq F] (elimVar? : Option String)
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

theorem fuseArms_spec [DecidableEq F] {elimVar? : Option String}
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

theorem selectArm_of_fuseRel_fwd [DecidableEq F] {elimVar? : Option String}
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

theorem selectArm_of_fuseRel_bwd [DecidableEq F] {elimVar? : Option String}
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

theorem mentionsVarArms_of_fuseRel_const [DecidableEq F] {elimVar? : Option String}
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

/-! ## 7b. `U3b`: 3-Tuple Tag Case-of-Case Fusion (for `IxVMIO::stream_step` & Inlined Tag Tuples) -/

mutual
  /-- Whether no variable bound by `pat` (other than `b` and `r`, which are re-bound)
  occurs free in `body`. -/
  def patNoCapture (b r : String) (body : Expr α) : Pattern α → Bool
    | .wildcard | .literal _ => true
    | .bind v => v == b || v == r || !mentionsVar v body
    | .tuple ps | .construct _ _ ps => patListNoCapture b r body ps
  termination_by p => sizeOf p

  def patListNoCapture (b r : String) (body : Expr α) : List (Pattern α) → Bool
    | [] => true
    | p :: ps => patNoCapture b r body p && patListNoCapture b r body ps
  termination_by ps => sizeOf ps
end

mutual
  theorem patNoCapture_not_binds {b r name : String} {body : Expr α} {pat : Pattern α}
      (hnc : patNoCapture b r body pat = true)
      (hnb : name ≠ b) (hnr : name ≠ r) (hm : mentionsVar name body = true) :
      patBindsName name pat = false := by
    cases pat with
    | wildcard | literal _ => simp [patBindsName]
    | bind v =>
        simp only [patNoCapture, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnc
        simp only [patBindsName]
        cases hveq : (v == name) with
        | false => rfl
        | true =>
            have hv : v = name := beq_iff_eq.mp hveq
            subst hv
            rcases hnc with (rfl | rfl) | hnm
            · exact absurd rfl hnb
            · exact absurd rfl hnr
            · rw [hnm] at hm; cases hm
    | tuple ps | construct _ _ ps =>
        simpa [patBindsName] using
          patListNoCapture_not_binds (by simpa [patNoCapture] using hnc) hnb hnr hm
  termination_by sizeOf pat

  theorem patListNoCapture_not_binds {b r name : String} {body : Expr α} {ps : List (Pattern α)}
      (hnc : patListNoCapture b r body ps = true)
      (hnb : name ≠ b) (hnr : name ≠ r) (hm : mentionsVar name body = true) :
      patBindsNameList name ps = false := by
    cases ps with
    | nil => simp [patBindsNameList]
    | cons p rest =>
        simp only [patListNoCapture, Bool.and_eq_true] at hnc
        simp [patBindsNameList, patNoCapture_not_binds hnc.1 hnb hnr hm,
          patListNoCapture_not_binds hnc.2 hnb hnr hm]
  termination_by sizeOf ps
end

private def fuseOneTuple3Arm [DecidableEq F] (h b r : String)
    (outerArms : List (Pattern F × Expr F)) (arm : Pattern F × Expr F) :
    Option (Pattern F × Nat × Expr F) :=
  let (pat, body) := arm
  match body with
  | .tuple [eTag, e1, e2] =>
      match exprToConstValue eTag with
      | none => none
      | some v =>
          match selectArmIdx v outerArms 0 with
          | none => none
          | some (idx, bs, outerBody) =>
              if !bs.isEmpty || mentionsVar h outerBody || !patNoCapture b r outerBody pat then
                none
              else
                some (pat, idx, .letValue (.tuple [.bind b, .bind r]) (.tuple [e1, e2]) outerBody)
  | _ => none

/-- Attempt to fuse a 3-tuple tag-returning inner match into an outer match on the tag `h`,
eliminating the tag column and double-match while keeping bindings `(b, r)` scoped to each arm. -/
def fuseTuple3Arms [DecidableEq F] (h b r : String)
    (innerArms outerArms : List (Pattern F × Expr F)) :
    Option (List (Pattern F × Expr F)) :=
  if innerArms.isEmpty || h == b || h == r || b == r then none
  else
    match innerArms.mapM (fuseOneTuple3Arm h b r outerArms) with
    | none => none
    | some resolved =>
        let nonConstIdxs := resolved.filterMap fun (_, idx, body) =>
          match body with
          | .letValue _ _ ob => if (exprToConstValue ob).isSome then none else some idx
          | _ => some idx
        if hasDupNat nonConstIdxs [] then none
        else
          let outerHintIdxs := outerArms.zipIdx.filterMap fun ((_, ob), i) =>
            if hasHint ob then some i else none
          let fusedHintIdxs := resolved.filterMap fun (_, idx, body) =>
            match body with
            | .letValue _ _ ob => if hasHint ob then some idx else none
            | _ => none
          if fusedHintIdxs != outerHintIdxs then none
          else some (resolved.map fun (pat, _, newBody) => (pat, newBody))

def FuseTuple3Rel [DecidableEq F] (h b r : String)
    (outerArms : List (Pattern F × Expr F))
    (inArm outArm : Pattern F × Expr F) : Prop :=
  inArm.1 = outArm.1 ∧
  ∃ eTag e1 e2 v outerBody,
    inArm.2 = .tuple [eTag, e1, e2] ∧
    outArm.2 = .letValue (.tuple [.bind b, .bind r]) (.tuple [e1, e2]) outerBody ∧
    exprToConstValue eTag = some v ∧
    selectArm v outerArms = some ([], outerBody) ∧
    mentionsVar h outerBody = false ∧
    patNoCapture b r outerBody inArm.1 = true

private theorem fuseOneTuple3Arm_spec [DecidableEq F] {h b r : String}
    {outerArms : List (Pattern F × Expr F)} {arm : Pattern F × Expr F}
    {pat : Pattern F} {idx : Nat} {newBody : Expr F}
    (hf : fuseOneTuple3Arm h b r outerArms arm = some (pat, idx, newBody)) :
    FuseTuple3Rel h b r outerArms arm (pat, newBody) := by
  rcases arm with ⟨p, body⟩
  unfold fuseOneTuple3Arm at hf
  dsimp only at hf
  cases body with
  | tuple items =>
      cases items with
      | nil => cases hf
      | cons eTag t1 =>
          cases t1 with
          | nil => cases hf
          | cons e1 t2 =>
              cases t2 with
              | nil => cases hf
              | cons e2 t3 =>
                  cases t3 with
                  | cons _ _ => cases hf
                  | nil =>
                      cases hv : exprToConstValue eTag with
                      | none => simp [hv] at hf
                      | some v =>
                          simp only [hv] at hf
                          cases hsel : selectArmIdx v outerArms 0 with
                          | none => simp [hsel] at hf
                          | some triple =>
                              rcases triple with ⟨idx', bs, ob⟩
                              simp only [hsel] at hf
                              split at hf
                              · cases hf
                              · rename_i hcond
                                simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
                                rcases hcond with ⟨⟨hbs, hnm⟩, hnc⟩
                                have hbsNil : bs = [] := by
                                  cases bs with
                                  | nil => rfl
                                  | cons _ _ => simp at hbs
                                subst hbsNil
                                have hnmF : mentionsVar h ob = false :=
                                  Bool.eq_false_iff.mpr hnm
                                have hncT : patNoCapture b r ob p = true := by
                                  cases hnc0 : patNoCapture b r ob p with
                                  | true => rfl
                                  | false => exact absurd hnc0 hnc
                                simp only [Option.some.injEq, Prod.mk.injEq] at hf
                                rcases hf with ⟨rfl, rfl, rfl⟩
                                exact ⟨rfl, eTag, e1, e2, v, ob, rfl, rfl, hv,
                                  selectArmIdx_sound hsel, hnmF, hncT⟩
  | literal _ | var _ | construct _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _ | neg _ | binary _ _ _ | assertEq _ _ _ | ptrEq _ _ | call _ _ | matchValue _ _ => simp at hf

theorem fuseTuple3Arms_spec [DecidableEq F] {h b r : String}
    {innerArms outerArms fusedArms : List (Pattern F × Expr F)}
    (hf : fuseTuple3Arms h b r innerArms outerArms = some fusedArms) :
    innerArms ≠ [] ∧ h ≠ b ∧ h ≠ r ∧ b ≠ r ∧
      List.Forall₂ (FuseTuple3Rel h b r outerArms) innerArms fusedArms := by
  unfold fuseTuple3Arms at hf
  split at hf
  · cases hf
  · rename_i hcond
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcond
    rcases hcond with ⟨⟨⟨hne, hhb⟩, hhr⟩, hbr⟩
    have hne' : innerArms ≠ [] := by cases innerArms <;> simp_all
    cases hres : innerArms.mapM (fuseOneTuple3Arm h b r outerArms) with
    | none => simp [hres] at hf
    | some resolved =>
        simp only [hres] at hf
        split at hf
        · cases hf
        · rename_i hdup
          split at hf
          · cases hf
          · rename_i hhint
            simp only [Option.some.injEq] at hf
            subst fusedArms
            refine ⟨hne', hhb, hhr, hbr, ?_⟩
            clear hne hne' hhb hhr hbr hdup hhint
            induction innerArms generalizing resolved with
            | nil =>
                simp only [List.mapM_nil] at hres
                cases hres
                exact .nil
            | cons arm rest ih =>
                simp only [List.mapM_cons, bind, Option.bind] at hres
                cases h1 : fuseOneTuple3Arm h b r outerArms arm with
                | none => simp [h1] at hres
                | some hd =>
                    simp only [h1] at hres
                    cases h2 : rest.mapM (fuseOneTuple3Arm h b r outerArms) with
                    | none => simp [h2] at hres
                    | some tl =>
                        simp only [h2] at hres
                        cases hres
                        rcases hd with ⟨p', idx, nb⟩
                        exact .cons (fuseOneTuple3Arm_spec h1) (ih tl h2)

theorem selectArm_of_fuseTuple3Rel_fwd [DecidableEq F] {h b r : String}
    {outerArms innerArms fusedArms : List (Pattern F × Expr F)} {vx : Value F}
    {bs : Environment F} {newBody : Expr F}
    (hrel : List.Forall₂ (FuseTuple3Rel h b r outerArms) innerArms fusedArms)
    (hsel : selectArm vx fusedArms = some (bs, newBody)) :
    ∃ p eTag e1 e2 v outerBody,
      newBody = .letValue (.tuple [.bind b, .bind r]) (.tuple [e1, e2]) outerBody ∧
      p.bindings vx = some bs ∧
      selectArm vx innerArms = some (bs, .tuple [eTag, e1, e2]) ∧
      exprToConstValue eTag = some v ∧
      selectArm v outerArms = some ([], outerBody) ∧
      mentionsVar h outerBody = false ∧
      patNoCapture b r outerBody p = true := by
  induction hrel with
  | nil => simp [selectArm] at hsel
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases outArm with ⟨p₂, b₂⟩
      rcases hhead with ⟨hpEq, eTag, e1, e2, v, outerBody, hb1, hb2, hv, houter, hnm, hnc⟩
      dsimp only at hpEq hb1 hb2 hv houter hnm hnc
      subst hpEq hb1 hb2
      cases hm : p₁.bindings vx with
      | some bs' =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨p₁, eTag, e1, e2, v, outerBody, rfl, hm, by simp [selectArm, hm], hv, houter, hnm, hnc⟩
      | none =>
          obtain ⟨p, eTag', e1', e2', v', ob', hnb, hpm, hselIn, hv', houter', hnm', hnc'⟩ :=
            ih (by simpa [selectArm, hm] using hsel)
          exact ⟨p, eTag', e1', e2', v', ob', hnb, hpm, by simp [selectArm, hm, hselIn],
            hv', houter', hnm', hnc'⟩

theorem selectArm_of_fuseTuple3Rel_bwd [DecidableEq F] {h b r : String}
    {outerArms innerArms fusedArms : List (Pattern F × Expr F)} {vx : Value F}
    {bs : Environment F} {inBody : Expr F}
    (hrel : List.Forall₂ (FuseTuple3Rel h b r outerArms) innerArms fusedArms)
    (hsel : selectArm vx innerArms = some (bs, inBody)) :
    ∃ p eTag e1 e2 v outerBody,
      inBody = .tuple [eTag, e1, e2] ∧
      p.bindings vx = some bs ∧
      selectArm vx fusedArms =
        some (bs, .letValue (.tuple [.bind b, .bind r]) (.tuple [e1, e2]) outerBody) ∧
      exprToConstValue eTag = some v ∧
      selectArm v outerArms = some ([], outerBody) ∧
      mentionsVar h outerBody = false ∧
      patNoCapture b r outerBody p = true := by
  induction hrel with
  | nil => simp [selectArm] at hsel
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases outArm with ⟨p₂, b₂⟩
      rcases hhead with ⟨hpEq, eTag, e1, e2, v, outerBody, hb1, hb2, hv, houter, hnm, hnc⟩
      dsimp only at hpEq hb1 hb2 hv houter hnm hnc
      subst hpEq hb1 hb2
      cases hm : p₁.bindings vx with
      | some bs' =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact ⟨p₁, eTag, e1, e2, v, outerBody, rfl, hm, by simp [selectArm, hm], hv, houter, hnm, hnc⟩
      | none =>
          obtain ⟨p, eTag', e1', e2', v', ob', hib, hpm, hselOut, hv', houter', hnm', hnc'⟩ :=
            ih (by simpa [selectArm, hm] using hsel)
          exact ⟨p, eTag', e1', e2', v', ob', hib, hpm, by simp [selectArm, hm, hselOut],
            hv', houter', hnm', hnc'⟩

theorem mentionsVarArms_of_fuseTuple3Rel [DecidableEq F] {h b r : String}
    {outerArms innerArms fusedArms : List (Pattern F × Expr F)} {name : String}
    (hrel : List.Forall₂ (FuseTuple3Rel h b r outerArms) innerArms fusedArms)
    (hm : mentionsVarArms name innerArms = true) :
    mentionsVarArms name fusedArms = true := by
  induction hrel with
  | nil => simp [mentionsVarArms] at hm
  | @cons inArm outArm inRest outRest hhead htail ih =>
      rcases inArm with ⟨p₁, b₁⟩
      rcases outArm with ⟨p₂, b₂⟩
      rcases hhead with ⟨hpEq, eTag, e1, e2, v, outerBody, hb1, hb2, hv, _, _, _⟩
      dsimp only at hpEq hb1 hb2 hv
      subst hpEq hb1 hb2
      simp only [mentionsVarArms, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
      rcases hm with ⟨hnb, hmb⟩ | hrest
      · left
        refine ⟨hnb, ?_⟩
        simp only [mentionsVar, mentionsVarList, exprToConstValue_no_var name hv,
          Bool.false_or, Bool.or_false] at hmb ⊢
        simp [hmb]
      · exact Or.inr (ih hrest)

theorem envAgreeOn_tuple3_fused {β : Type} {h b r : String} {outerBody : Expr α}
    {vTag v1 v2 : β} {pbs env : List (String × β)}
    (hhb : h ≠ b) (hhr : h ≠ r) (hbr : b ≠ r)
    (hnm : mentionsVar h outerBody = false)
    (hpbs : ∀ name, name ≠ b → name ≠ r → mentionsVar name outerBody = true →
      pbs.find? (·.1 == name) = none) :
    EnvAgreeOn outerBody
      ((b, v1) :: (r, v2) :: (pbs ++ env))
      ((h, vTag) :: (b, v1) :: (r, v2) :: env) := by
  intro name hm
  by_cases hnb : name = b
  · subst hnb
    have hhb' : (h == name) = false := beq_false_of_ne hhb
    simp [hhb']
  · by_cases hnr : name = r
    · subst hnr
      have hhr' : (h == name) = false := beq_false_of_ne hhr
      have hbr' : (b == name) = false := beq_false_of_ne hbr
      simp [hhr', hbr']
    · have hnh : h ≠ name := by
        intro heq; subst heq; rw [hnm] at hm; cases hm
      have hnh' : (h == name) = false := beq_false_of_ne hnh
      have hnb' : (b == name) = false := beq_false_of_ne (Ne.symm hnb)
      have hnr' : (r == name) = false := beq_false_of_ne (Ne.symm hnr)
      simp only [List.find?_cons, hnh', hnb', hnr', List.find?_append, hpbs name hnb hnr hm]
      rfl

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
  | .tuple [.bind h, .bind b, .bind r], .matchValue x innerArms, .matchValue (.var h') outerArms =>
      if h == h' then
        match fuseTuple3Arms h b r innerArms outerArms with
        | some fused => .matchValue x fused
        | none => .letValue pat val body
      else .letValue pat val body
  | .tuple [.bind h, .bind b, .bind r],
    .letValue (.tuple [.bind s]) (.tuple [arg]) (.matchValue x innerArms),
    .matchValue (.var h') outerArms =>
      if h == h' && s != h && s != b && s != r && !mentionsVar s body then
        match fuseTuple3Arms h b r innerArms outerArms with
        | some fused => .letValue (.tuple [.bind s]) (.tuple [arg]) (.matchValue x fused)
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
@[simp] theorem simplifyLetWith_construct [DecidableEq F] (f : String → Option EnumDecl)
    (nm ctor : String) (ps : List (Pattern F)) (val body : Expr F) :
    simplifyLetWith f (.construct nm ctor ps) val body =
      .letValue (.construct nm ctor ps) val body := rfl
@[simp] theorem simplifyLetWith_tuple_pair [DecidableEq F] (f : String → Option EnumDecl)
    (p₁ p₂ : Pattern F) (val body : Expr F) :
    simplifyLetWith f (.tuple [p₁, p₂]) val body =
      .letValue (.tuple [p₁, p₂]) val body := by
  cases val <;> cases body <;> simp [simplifyLetWith]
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
