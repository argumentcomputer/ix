import Ix.Cert.MultiStarkSource.WorldTransfer

/-! # Reusing verifier calls with extra fixed-key tables

A prepared fixed verifier has additional maps and rows. Only maps in the
call closure can influence a shared call. Check their declarations and
aligned rows, including order and duplicates, and check that the types of their
arguments and results are independent of extra enum declarations.
-/

set_option autoImplicit false

namespace MultiStarkSource.Transfer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

variable {F : Type} [DecidableEq F]

def sameMap (a b : Aiur.Program F) (name : String) : Bool :=
  match a.findMap? name, b.findMap? name with
  | none, none => true
  | some x, some y => decide (x = y) && decide (a.mapRows x = b.mapRows y) &&
      x.params.all (fun p => coreFree p.2) && coreFree x.result
  | _, _ => false

omit [DecidableEq F] in
/-- A value of a type with no enum outside a pointer is well formed, whatever the enums. -/
private theorem static_formed {A : Type} (enums : Declarations) :
    ∀ v : Value F A, coreFree v.type = true → v.wellFormed enums = true
  | .field _, _ => by rw [Value.wellFormed]
  | .ptr _ _, _ => by rw [Value.wellFormed]
  | .construct _ _ _, h => by simp [Value.type, coreFree] at h
  | .tuple xs, h => by
    rw [Value.type] at h
    simp only [coreFree, coreFreeList_iff] at h
    rw [Value.wellFormed, List.all_eq_true]
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact static_formed enums x (h _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
termination_by v => sizeOf v
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hx
  omega

private theorem forIn_same {α β : Type} {l : List α} {init : β}
    {f g : α → β → Except EvalError (ForInStep β)}
    (same : ∀ x ∈ l, ∀ z, f x z = g x z) : forIn l init f = forIn l init g := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, same x (by simp) init]
    have h (z : β) := ih (init := z) (fun y hy => same y (by simp [hy]))
    simp only [h]

theorem lookupMap_eq {a b : Aiur.Program F} {name : String}
    (hm : sameMap a b name = true)
    (args : List (SourceValue F)) : lookupMap a name args = lookupMap b name args := by
  unfold sameMap at hm
  unfold lookupMap
  cases ha : a.findMap? name <;> cases hb : b.findMap? name <;>
    simp only [ha, hb, Bool.and_eq_true, decide_eq_true_eq] at hm
  · rfl
  · contradiction
  · contradiction
  · rename_i m n
    obtain ⟨⟨⟨rfl, rows⟩, argsFree⟩, resultFree⟩ := hm
    have res (v : Constant F) : v.hasType a.enums m.result = v.hasType b.enums m.result := by
      unfold Value.hasType
      by_cases eq : v.type = m.result
      · have hf : coreFree v.type = true := eq.symm ▸ resultFree
        rw [static_formed _ v hf, static_formed _ v hf]
      · simp [eq]
    simp only [res, rows]
    by_cases len : (m.params.length != args.length) = true
    · simp only [len, ↓reduceIte]
      rfl
    simp only [ite_eq_right len]
    congr 1
    funext _
    congr 1
    apply forIn_same
    rintro ⟨p, v⟩ mem z
    have hf := List.all_eq_true.mp argsFree p (List.of_mem_zip mem).1
    by_cases eq : p.2 = v.type
    · have free : coreFree v.type = true := eq ▸ hf
      rw [static_formed _ v free, static_formed _ v free]
    · simp only [ne_eq, eq, not_false_eq_true, ↓reduceIte]
      rfl

private def constructors (e : Generic.EnumDecl) :=
  (e.name, e.typeParams, e.constructors.map fun c => (c.name, c.fields))

private theorem recover (d : Generic.EnumDecl) :
    (constructors d).2.2.map (fun c => Generic.ConstructorDecl.mk c.1 c.2) = d.constructors := by
  simp [constructors, List.map_map, Function.comp_def]

private theorem enum_eq {ds es : List Generic.EnumDecl}
    (h : ds.map constructors = es.map constructors) : ds = es := by
  induction ds generalizing es with
  | nil => simpa using h.symm
  | cons d ds ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨he, ht⟩ := List.cons.inj h
      have hc : d.constructors = e.constructors := by rw [← recover d, ← recover e, he]
      simp only [constructors, Prod.mk.injEq] at he
      have tail := ih ht
      cases d; cases e
      simp_all

omit [DecidableEq F] in
private theorem enum_lookup {a b : Generic.Program F} (h : a.nominals = b.nominals) :
    a.enum? = b.enum? := by
  have r : resolveEnum a = resolveEnum b := by
    funext i
    simp only [resolveEnum, Generic.Program.findEnum?, h]
  funext name
  simp only [Generic.Program.enum?, r]

/-- Check the expression produced by a global, including array-valued
constants such as `UInt64::ONE` in the claim counters. -/
private def checkGlobal (s₁ s₂ : Source F) (S : List String) (fuel : Nat)
    (p : Generic.Pattern F) : Bool :=
  (Consts.toExpr p).toOption.any (chk s₁.world s₂.world S (fun _ => true) fuel [])

/-- The byte-stream reader dispatches lengths one through seven with
pattern alternatives. Check both sides, including the fallback. -/
private def checkPat (a b : World F) (types : Types) : Generic.Pattern F → Bool
  | .orElse l r _ => checkPat a b types l && checkPat a b types r
  | p => patOk a b types p

private theorem checkPat_sound {a b : World F} (ha : 0 < a.constDepth) (hb : 0 < b.constDepth)
    (types : Types) (p : Generic.Pattern F) (h : checkPat a b types p = true) :
    PatAgree a b types p := by
  cases p with
  | orElse l r layout =>
    simp only [checkPat, Bool.and_eq_true] at h
    have hl := checkPat_sound ha hb types l h.1
    have hr := checkPat_sound ha hb types r h.2
    intro heap value
    specialize hl heap value
    specialize hr heap value
    simp only [World.matchPattern] at hl hr ⊢
    simp only [matchPatternWith, hl, hr]
  | _ => exact patOk_sound ha hb h
termination_by sizeOf p

private def checkBody (a b : World F) (S : List String) (k : Generic.Pattern F → Bool)
    (types : Types) (e : Generic.Expr F) : Bool :=
  let test := chkAux a b S (fun _ => true) k types
  match e with
  | .matchValue x arms =>
    test x && arms.all fun arm => checkPat a b types arm.1 && test arm.2
  | _ => test e

private theorem checkBody_sound {a b : World F} {S : List String} {k : Generic.Pattern F → Bool}
    (hk : ∀ p b', k p = true → Consts.toExpr p = .ok b' → Closed a b (· ∈ S) [] b')
    (ht : ∀ T, (fun _ : Aiur.Ty => true) T = true → ∀ c, a.typed T c = b.typed T c)
    (ha : 0 < a.constDepth) (hb : 0 < b.constDepth)
    (types : Types) (e : Generic.Expr F) (h : checkBody a b S k types e = true) :
    Closed a b (· ∈ S) types e := by
  have base := chkAux_sound hk ht ha hb types
  unfold checkBody at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact .matchValue (base _ h.1)
      (fun arm mem => checkPat_sound ha hb types _ (h.2 arm mem).1)
      (fun arm mem => base _ (h.2 arm mem).2)
  · exact base _ h

/-- Compare the actual source enums to support enum-valued function
arguments and hints. Static maps are checked independently, as the key
adds table declarations absent from the reference program. -/
def sharedCalls (s₁ s₂ : Source F) (S : List String) (fuel : Nat := 2) : Bool :=
  decide (s₁.program.nominals.map constructors = s₂.program.nominals.map constructors) &&
    S.all fun name =>
      match s₁.program.sourceFunction? name, s₂.program.sourceFunction? name with
      | some f, some g =>
        decide (f.types = g.types) && decide (f.params = g.params) && f.body == g.body &&
          checkBody s₁.world s₂.world S (checkGlobal s₁ s₂ S fuel) f.types f.body
      | none, none => sameMap s₁.tables s₂.tables name
      | _, _ => false

theorem sharedCalls_agree {s₁ s₂ : Source F} {S : List String} {fuel : Nat}
    (h : sharedCalls s₁ s₂ S fuel = true) : Agree s₁.world s₂.world (· ∈ S) := by
  simp only [sharedCalls, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨decls, hc⟩ := h
  have he := enum_lookup (a := s₁.program) (b := s₂.program) (enum_eq decls)
  constructor
  · intro name hn args
    have h := List.all_eq_true.mp hc name hn
    simp only [Source.world, sourceWorld]
    cases h₁ : s₁.program.sourceFunction? name with
    | none =>
      cases h₂ : s₂.program.sourceFunction? name with
      | none =>
        simp only [h₁, h₂] at h
        rw [lookupMap_eq h]
      | some g => simp [h₁, h₂] at h
    | some f =>
      cases h₂ : s₂.program.sourceFunction? name with
      | none => simp [h₁, h₂] at h
      | some g =>
        simp only [h₁, h₂, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨htypes, hparams⟩, hbody⟩, -⟩ := h
        have hfg : f = g := by
          cases f; cases g
          simp only at htypes hparams hbody
          subst htypes hparams hbody
          rfl
        subst hfg
        rw [he]
  · intro name hn args types locals expr hprep
    have h := List.all_eq_true.mp hc name hn
    cases h₁ : s₁.program.sourceFunction? name with
    | some f =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h₁ hprep
      cases h₂ : s₂.program.sourceFunction? name with
      | none => simp [h₁, h₂] at h
      | some g =>
        simp only [h₁, h₂, Bool.and_eq_true] at h
        have ht : ∀ T, (fun _ : Aiur.Ty => true) T = true →
            ∀ c, s₁.world.typed T c = s₂.world.typed T c := by
          intro T _ c
          simp only [Source.world, sourceWorld, he]
        refine checkBody_sound (k := checkGlobal s₁ s₂ S fuel) ?_ ht
          (source_constDepth s₁) (source_constDepth s₂) _ _ h.2
        intro p b hp hb
        apply chk_sound ht (source_constDepth s₁) (source_constDepth s₂) fuel
        simpa only [checkGlobal, hb, Except.toOption, Option.any] using hp
    | none =>
      simp only [Source.world, sourceWorld, h₁] at hprep
      cases hl : lookupMap s₁.tables name args with
      | error e => simp [hl, bind, Except.bind] at hprep
      | ok row =>
        simp [hl, bind, Except.bind, pure, Except.pure] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact closed_constantExpr row

theorem obs_of_sharedCalls [Field F] {s₁ s₂ : Source F} {S : List String} {fuel : Nat}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (shared : sharedCalls s₁ s₂ S fuel = true) (mem : name ∈ S)
    (obs : ObsFn s₁.world name args h r h' cs) : ObsFn s₂.world name args h r h' cs :=
  ObsFn.transfer (sharedCalls_agree shared) obs mem

/-- info: 'MultiStarkSource.Transfer.obs_of_sharedCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms obs_of_sharedCalls

end MultiStarkSource.Transfer
