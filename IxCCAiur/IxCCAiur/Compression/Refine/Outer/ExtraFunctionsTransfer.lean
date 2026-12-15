import Ix.Cert.MultiStarkSource.WorldTransfer
import IxCCAiur.Compression.Refine.Outer.ConstFunctionsIndependent

/-! # Moving derivations out of a program with extra functions (`Refine.Outer.ExtraFns`)

A prepared program `p₁` that is another prepared program `p₂` with a few more functions appended
(a statement-root wrapper around a verifier) runs every function of `p₂` exactly as `p₂` does,
provided no function of `p₂` calls one of the appended functions. `agree_of_extraFunctions`
proves this as a `MultiStarkSource.Transfer.Agree`, from:

* the two worlds have the same constants, constant depth and hint typing, because a constant's
  elaboration does not read the functions (`ConstIndep.elaborateConst_withFunctions`);
* one evaluated check over the bodies of `p₂` (`exprOk`): no call names an appended function or
  a `$`-headed symbol, and every annotated global is either a byte constant `UInt8::BYTE_k`
  used at type `Field` (a literal, by a check on the declarations, `byteConstsLiteral`) or a
  constant of concrete type whose elaborated body holds only literals and such byte constants
  (`patRank0`).

Unlike the checkers of `Refine.Outer.Transfer` and `StarkShrinkNarrowCompressWrapRefines`, no
table of the program's constants is built: the constants are compared once, as functions. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer.ExtraFns

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStarkSource.Transfer (PatAgree Closed Agree closed_constantExpr)

variable {F : Type} [DecidableEq F]

/-! ## Callee symbols outside a list of functions -/

/-- A callee symbol whose function is none of `excluded`. -/
def NotAmong (excluded : List String) (name : String) : Prop :=
  match (Instance.ofSymbol name).toOption with
  | some key => key.name ∉ excluded
  | none => True

theorem notAmong_instanceName {excluded : List String} {name : String} {types : Types}
    {typeArgs : Option (List Generic.Ty)}
    (hne : name ∉ excluded) (hhead : name.toList.head? ≠ some '$') :
    NotAmong excluded (instanceName types name typeArgs) := by
  unfold NotAmong instanceName
  have hsym := Instance.ofSymbol_symbol ⟨name, (typeArgs.getD []).map (Generic.Ty.subst types)⟩
    (fun _ => hhead)
  rw [hsym]
  simp only [Except.toOption]
  exact hne

/-- A plain symbol (not `$`-headed) that is none of `excluded`. -/
theorem notAmong_plain {excluded : List String} {name : String}
    (hne : name ∉ excluded) (hd : name.toByteArray.data.toList.head? ≠ some 36) :
    NotAmong excluded name := by
  have hd' : name.toList.head? ≠ some '$' := Aiur.Generic.head_ne_of_bytes hd
  have hsym : Instance.ofSymbol name = .ok ⟨name, []⟩ :=
    Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => hd')
  simp [NotAmong, hsym, Except.toOption, hne]

/-! ## Concrete types -/

theorem list_map_congr_id {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_congr_id (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem ty_subst_of_concrete (env : Types) :
    ∀ t : Generic.Ty, t.concrete = true → t.subst env = t
  | .field, _ => by simp [Generic.Ty.subst]
  | .param _, h => by simp [Generic.Ty.concrete, Generic.Ty.parameters] at h
  | .ptr target, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .array target _, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .tuple items, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id fun x hx =>
      ty_subst_of_concrete env x (by simp [Generic.Ty.concrete, h x hx])
  | .named _ args, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id fun x hx =>
      ty_subst_of_concrete env x (by simp [Generic.Ty.concrete, h x hx])
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals have := List.sizeOf_lt_of_mem hx; omega

omit [DecidableEq F] in
theorem mapM_toExpr_all {P : Generic.Pattern F → Prop} {Q : Generic.Expr F → Prop}
    (hstep : ∀ p e, P p → Consts.toExpr p = .ok e → Q e) :
    ∀ {ps : List (Generic.Pattern F)} {es : List (Generic.Expr F)},
      (∀ p ∈ ps, P p) → ps.mapM Consts.toExpr = .ok es → ∀ e ∈ es, Q e
  | [], es, _, hm => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; intro _ h; cases h
  | p :: ps, es, hp, hm => by
    simp only [List.mapM_cons, bind, Except.bind] at hm
    cases h1 : Consts.toExpr p with
    | error _ => simp [h1] at hm
    | ok e1 =>
      rw [h1] at hm
      cases h2 : ps.mapM Consts.toExpr with
      | error _ => simp [h2] at hm
      | ok es2 =>
        rw [h2] at hm; simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
        intro e he
        rcases List.mem_cons.mp he with rfl | he2
        · exact hstep p e (hp p List.mem_cons_self) h1
        · exact mapM_toExpr_all hstep (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h2 e he2


/-! ## Byte constants and constants of rank 0 -/

/-- The symbol starts with `UInt8::BYTE_`. -/
def isByteConst (name : String) : Bool :=
  name.toByteArray.data.toList.take 12 == [85, 73, 110, 116, 56, 58, 58, 66, 89, 84, 69, 95]

/-- A literal pattern. -/
def isLit : Generic.Pattern F → Bool
  | .literal _ => true
  | _ => false

/-- Every declared constant named `UInt8::BYTE_…` is a literal. -/
def byteConstsLiteral (consts : List (Generic.ConstDecl F)) : Bool :=
  consts.all fun d => !isByteConst d.name || isLit d.value

/-- **The byte constants of a world are literals**: at type `Field`, a constant named
`UInt8::BYTE_…` elaborates, if at all, to a literal. -/
def ByteLit (w : World F) : Prop :=
  ∀ name, isByteConst name = true → ∀ pat, w.constant name .field = .ok pat →
    ∃ v : F, pat = .literal v

omit [DecidableEq F] in
/-- A literal constant elaborates at type `Field` to itself. -/
theorem elaborateConst_literal_field (p : Generic.Program F) (name : String) (v : F)
    (hfind : Consts.lookup p.consts name = .ok (.literal v)) :
    elaborateConst p name .field = .ok (.literal v) := by
  unfold elaborateConst
  rw [hfind]
  with_unfolding_all rfl

theorem byteLit_of_consts {s : Source F} (h : byteConstsLiteral s.program.consts = true) :
    ByteLit s.world := by
  intro name hbyte pat hc
  simp only [Source.world, sourceWorld] at hc
  cases hfind : s.program.consts.find? (·.name == name) with
  | none =>
    simp [elaborateConst, Consts.lookup, hfind, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, Except.mapError] at hc
  | some d =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hname : d.name = name := by simpa using List.find?_some hfind
    have hd := List.all_eq_true.mp h d hmem
    rw [hname, hbyte] at hd
    simp only [Bool.not_true, Bool.false_or] at hd
    cases hv : d.value with
    | literal v =>
      have hlook : Consts.lookup s.program.consts name = .ok (.literal v) := by
        simp [Consts.lookup, hfind, hv, pure, Except.pure]
      rw [elaborateConst_literal_field _ _ _ hlook] at hc
      simp only [Except.mapError, Except.ok.injEq] at hc
      exact ⟨v, hc.symm⟩
    | _ => simp [isLit, hv] at hd

mutual
/-- A constant body whose annotated globals are byte constants at type `Field`. -/
def patRank0 : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ | .global _ none | .orElse _ _ _ => true
  | .global name (some type) => isByteConst name && type == .field
  | .load p | .repeat p _ => patRank0 p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    patRank0List ps

/-- `patRank0` on each pattern of a list. -/
def patRank0List : List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => patRank0 p && patRank0List ps
end

omit [DecidableEq F] in
theorem patRank0List_iff {ps : List (Generic.Pattern F)} :
    patRank0List ps = true ↔ ∀ p ∈ ps, patRank0 p = true := by
  induction ps with
  | nil => simp [patRank0List]
  | cons p ps ih =>
    simp only [patRank0List, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- **Two worlds with the same constants and hint typing.** -/
structure SameConsts (w₁ w₂ : World F) : Prop where
  constant : w₁.constant = w₂.constant
  constDepth : w₁.constDepth = w₂.constDepth
  typed : w₁.typed = w₂.typed

theorem SameConsts.patAgree {w₁ w₂ : World F} (hw : SameConsts w₁ w₂) {types : Types}
    {p : Generic.Pattern F} : PatAgree w₁ w₂ types p := by
  intro heap v
  unfold World.matchPattern
  rw [hw.constant, hw.constDepth]

/-- An annotated byte constant at type `Field` is closed. -/
theorem closed_byteGlobal {w₁ w₂ : World F} {S : String → Prop} (hw : SameConsts w₁ w₂)
    (hlit : ByteLit w₂) {types : Types} {name : String} (hbyte : isByteConst name = true) :
    Closed w₁ w₂ S types (.global name (some .field)) := by
  refine .global (by rw [hw.constant]) ?_
  intro pat body hconst hto
  have hf : Generic.Ty.subst types .field = .field := by simp [Generic.Ty.subst]
  rw [hf, hw.constant] at hconst
  obtain ⟨v, rfl⟩ := hlit name hbyte pat hconst
  simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hto
  subst hto
  exact .literal

/-- The expression of a constant body of rank 0 is closed. -/
theorem closed_of_toExpr_rank0 {w₁ w₂ : World F} {S : String → Prop} (hw : SameConsts w₁ w₂)
    (hlit : ByteLit w₂) :
    ∀ (p : Generic.Pattern F) (e : Generic.Expr F),
      patRank0 p = true → Consts.toExpr p = .ok e →
      Closed w₁ w₂ S [] e
  | .literal _, _, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .literal
  | .global name (some ty), _, hp, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [patRank0, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hbyte, rfl⟩ := hp
    exact closed_byteGlobal hw hlit hbyte
  | .global _ none, _, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact .globalNone
  | .load p, _, hp, h => by
    simp only [patRank0] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .store (closed_of_toExpr_rank0 hw hlit p e' hp hpe)
  | .repeat p _, _, hp, h => by
    simp only [patRank0] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .repeat (closed_of_toExpr_rank0 hw hlit p e' hp hpe)
  | .tuple ps, _, hp, h => by
    rw [patRank0, patRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .tuple (mapM_toExpr_all (P := fun q => q ∈ ps ∧ patRank0 q = true)
        (fun q b hq hb => closed_of_toExpr_rank0 hw hlit q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .array ps, _, hp, h => by
    rw [patRank0, patRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .array (mapM_toExpr_all (P := fun q => q ∈ ps ∧ patRank0 q = true)
        (fun q b hq hb => closed_of_toExpr_rank0 hw hlit q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .record _ ps, _, hp, h => by
    rw [patRank0, patRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .record (mapM_toExpr_all (P := fun q => q ∈ ps ∧ patRank0 q = true)
        (fun q b hq hb => closed_of_toExpr_rank0 hw hlit q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .construct ty _ ps, _, hp, h => by
    cases ty with
    | named _ _ =>
      rw [patRank0, patRank0List_iff] at hp
      simp only [Consts.toExpr, bind, Except.bind] at h
      cases hm : ps.mapM Consts.toExpr with
      | error _ => simp [hm] at h
      | ok es =>
        rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact .construct (mapM_toExpr_all (P := fun q => q ∈ ps ∧ patRank0 q = true)
          (fun q b hq hb => closed_of_toExpr_rank0 hw hlit q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
    | _ => simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
  | .constructAs _ _ _ ps, _, hp, h => by
    rw [patRank0, patRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .constructAs (mapM_toExpr_all (P := fun q => q ∈ ps ∧ patRank0 q = true)
        (fun q b hq hb => closed_of_toExpr_rank0 hw hlit q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .orElse .., _, _, h | .wildcard, _, _, h | .bind _, _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hq.1; omega)

/-! ## The body check -/

/-- A call names neither a `$`-headed symbol nor an excluded function. -/
def callOk (excluded : List String) (name : String) : Bool :=
  name.toByteArray.data.toList.head? != some 36 && !(excluded.contains name)

/-- The elaborated body of a constant, if it has one, is of rank 0. -/
def rankOk (w : World F) (name : String) (type : Generic.Ty) : Bool :=
  match w.constant name type with
  | .ok pat => patRank0 pat
  | .error _ => true

/-- An annotated global is a byte constant at type `Field`, or a constant of concrete type
whose elaborated body (if any) is of rank 0. -/
def globalOk (w : World F) (name : String) (type : Generic.Ty) : Bool :=
  (isByteConst name && type == .field) ||
    (!isByteConst name && type.concrete && rankOk w name type)

mutual
/-- **The body check**: calls pass `callOk`, annotated globals pass `globalOk`. -/
def exprOk (w : World F) (excluded : List String) : Generic.Expr F → Bool
  | .literal _ | .var _ | .global _ none => true
  | .global name (some type) => globalOk w name type
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => exprOkList w excluded es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => exprOk w excluded e
  | .letValue _ e b => exprOk w excluded e && exprOk w excluded b
  | .binary _ l r => exprOk w excluded l && exprOk w excluded r
  | .call name _ es => callOk excluded name && exprOkList w excluded es
  | .matchValue e arms => exprOk w excluded e && exprOkArms w excluded arms

/-- `exprOk` on each expression of a list. -/
def exprOkList (w : World F) (excluded : List String) : List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => exprOk w excluded e && exprOkList w excluded es

/-- `exprOk` on each arm's body. -/
def exprOkArms (w : World F) (excluded : List String) :
    List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (_, b) :: arms => exprOk w excluded b && exprOkArms w excluded arms
end

omit [DecidableEq F] in
theorem exprOkList_iff {w : World F} {excluded : List String} {es : List (Generic.Expr F)} :
    exprOkList w excluded es = true ↔ ∀ e ∈ es, exprOk w excluded e = true := by
  induction es with
  | nil => simp [exprOkList]
  | cons e es ih =>
    simp only [exprOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

omit [DecidableEq F] in
theorem exprOkArms_iff {w : World F} {excluded : List String}
    {arms : List (Generic.Pattern F × Generic.Expr F)} :
    exprOkArms w excluded arms = true ↔ ∀ a ∈ arms, exprOk w excluded a.2 = true := by
  induction arms with
  | nil => simp [exprOkArms]
  | cons a arms ih =>
    rcases a with ⟨p, b⟩
    simp only [exprOkArms, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- **A body passing the check is closed** over the symbols outside `excluded`, between two
worlds with the same constants. -/
theorem closed_of_exprOk {w₁ w₂ : World F} {excluded : List String} (hw : SameConsts w₁ w₂)
    (hlit : ByteLit w₂) :
    ∀ {types : Types} {e : Generic.Expr F},
      exprOk w₂ excluded e = true → Closed w₁ w₂ (NotAmong excluded) types e
  | _, .literal _, _ => .literal
  | _, .var _, _ => .var
  | _, .global _ none, _ => .globalNone
  | types, .global name (some ty), h => by
    simp only [exprOk, globalOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hbyte, rfl⟩ | ⟨⟨-, hconc⟩, hm⟩
    · exact closed_byteGlobal hw hlit hbyte
    · have hsub := ty_subst_of_concrete types ty hconc
      refine .global (by rw [hw.constant]) ?_
      intro pat body hconst hto
      rw [hsub, hw.constant] at hconst
      unfold rankOk at hm
      rw [hconst] at hm
      exact closed_of_toExpr_rank0 hw hlit pat body hm hto
  | _, .tuple es, h => .tuple fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp h) e he)
  | _, .array es, h => .array fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp h) e he)
  | _, .repeat e _, h => .repeat (closed_of_exprOk hw hlit h)
  | _, .index e _, h => .index (closed_of_exprOk hw hlit h)
  | _, .slice e _ _, h => .slice (closed_of_exprOk hw hlit h)
  | _, .construct _ _ _ es, h =>
    .construct fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp h) e he)
  | _, .constructAs _ _ _ es, h =>
    .constructAs fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp h) e he)
  | _, .record _ es, h =>
    .record fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp h) e he)
  | _, .member e _, h => .member (closed_of_exprOk hw hlit h)
  | _, .update _ es, h =>
    .update fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp h) e he)
  | _, .builtin _ es, h =>
    .builtin fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp h) e he)
  | _, .project e _, h => .project (closed_of_exprOk hw hlit h)
  | types, .letValue p e b, h => by
    simp only [exprOk, Bool.and_eq_true] at h
    exact .letValue hw.patAgree (closed_of_exprOk hw hlit h.1) (closed_of_exprOk hw hlit h.2)
  | _, .store e, h => .store (closed_of_exprOk hw hlit h)
  | _, .load e, h => .load (closed_of_exprOk hw hlit h)
  | _, .hint _ e _, h => .hint (fun _ => by rw [hw.typed]) (closed_of_exprOk hw hlit h)
  | _, .neg e, h => .neg (closed_of_exprOk hw hlit h)
  | _, .binary _ l r, h => by
    simp only [exprOk, Bool.and_eq_true] at h
    exact .binary (closed_of_exprOk hw hlit h.1) (closed_of_exprOk hw hlit h.2)
  | types, .call name typeArgs es, h => by
    simp only [exprOk, Bool.and_eq_true] at h
    obtain ⟨hcall, hes⟩ := h
    simp only [callOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcall
    obtain ⟨hhead, hnot⟩ := hcall
    have hne : name ∉ excluded :=
      fun hm => Bool.noConfusion (hnot.symm.trans (List.contains_iff_mem.mpr hm))
    exact .call (notAmong_instanceName hne (Aiur.Generic.head_ne_of_bytes hhead))
      fun e he => closed_of_exprOk hw hlit ((exprOkList_iff.mp hes) e he)
  | types, .matchValue e arms, h => by
    simp only [exprOk, Bool.and_eq_true] at h
    exact .matchValue (closed_of_exprOk hw hlit h.1)
      (fun _ _ => hw.patAgree)
      (fun a ha => closed_of_exprOk hw hlit ((exprOkArms_iff.mp h.2) a ha))
  | _, .control _ e, h => .control (closed_of_exprOk hw hlit h)
termination_by _ e _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | (have := List.sizeOf_lt_of_mem he; omega)
    | (have := List.sizeOf_lt_of_mem ha; cases a; simp_all only [Prod.mk.sizeOf_spec]; omega)
    | omega

/-! ## A program with extra functions -/

omit [DecidableEq F] in
/-- A symbol outside the extra functions resolves alike with and without them. -/
theorem sourceFunction?_extra {p : Generic.Program F} {extra : List (Generic.Function F)}
    {name : String} (hn : NotAmong (extra.map (·.name)) name) :
    (ConstIndep.withFunctions p (p.functions ++ extra)).sourceFunction? name =
      p.sourceFunction? name := by
  simp only [Generic.Program.sourceFunction?, bind, Option.bind]
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => rfl
  | some key =>
    simp only [NotAmong, hsym] at hn
    have hfind : (ConstIndep.withFunctions p (p.functions ++ extra)).findFunction? key.name =
        p.findFunction? key.name := by
      simp only [Generic.Program.findFunction?, List.find?_append]
      have hnone : extra.find? (fun f => f.name == key.name) = none := by
        rw [List.find?_eq_none]
        intro f hf hb
        exact hn (List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hb⟩)
      rw [hnone, Option.or_none]
    dsimp only
    rw [hfind]

omit [DecidableEq F] in
/-- The body of a resolved symbol is the body of one of the program's functions. -/
theorem sourceFunction?_body_mem {p : Generic.Program F} {name : String} {sf : SourceFunction F}
    (h : p.sourceFunction? name = some sf) : ∃ f ∈ p.functions, sf.body = f.body := by
  simp only [Generic.Program.sourceFunction?, bind, Option.bind] at h
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => simp [hsym] at h
  | some key =>
    simp only [hsym] at h
    cases hff : p.findFunction? key.name with
    | none => simp [hff] at h
    | some f =>
      simp only [hff] at h
      cases hargs : (arguments f.typeParams key.types).toOption with
      | none => simp [hargs] at h
      | some ts =>
        simp only [hargs, pure, Option.some.injEq] at h
        exact ⟨f, List.mem_of_find?_eq_some hff, by rw [← h]⟩

omit [DecidableEq F] in
theorem enum?_withFunctions (p : Generic.Program F) (fs : List (Generic.Function F)) :
    (ConstIndep.withFunctions p fs).enum? = p.enum? := rfl

/-- **The worlds of a program and of the program with extra functions have the same
constants.** -/
theorem sameConsts_of_extraFunctions {s₁ s₂ : Source F} {fs : List (Generic.Function F)}
    (hp : s₁.program = ConstIndep.withFunctions s₂.program fs) :
    SameConsts s₁.world s₂.world where
  constant := by
    funext name t
    simp only [Source.world, sourceWorld]
    rw [hp, ConstIndep.elaborateConst_withFunctions]
  constDepth := by
    simp only [Source.world, sourceWorld]
    rw [hp]
  typed := by
    funext t v
    simp only [Source.world, sourceWorld]
    rw [hp, enum?_withFunctions]

/-- **A program with extra functions runs the others as the program without them does.**
`s₁`'s program is `s₂`'s with `extra` appended, the static tables are the same, the byte
constants are literals and every function body of `s₂` passes `exprOk` against the names of
`extra`. Then the two worlds agree on every symbol outside `extra`, so
`MultiStarkSource.Transfer.ObsFn.transfer` moves any derivation of such a symbol from `s₁.world`
to `s₂.world` with the same call trace. -/
theorem agree_of_extraFunctions {s₁ s₂ : Source F} {extra : List (Generic.Function F)}
    (hp : s₁.program = ConstIndep.withFunctions s₂.program (s₂.program.functions ++ extra))
    (ht : s₁.tables = s₂.tables)
    (hbyte : byteConstsLiteral s₂.program.consts = true)
    (hbodies : s₂.program.functions.all
      (fun f => exprOk s₂.world (extra.map (·.name)) f.body) = true) :
    Agree s₁.world s₂.world (NotAmong (extra.map (·.name))) := by
  have hw : SameConsts s₁.world s₂.world := sameConsts_of_extraFunctions hp
  have hlit : ByteLit s₂.world := byteLit_of_consts hbyte
  have hfn : ∀ name, NotAmong (extra.map (·.name)) name →
      s₁.program.sourceFunction? name = s₂.program.sourceFunction? name := by
    intro name hn
    rw [hp]
    exact sourceFunction?_extra hn
  refine ⟨?_, ?_⟩
  · intro name hn args
    simp only [Source.world, sourceWorld]
    rw [hfn name hn, ht, hp, enum?_withFunctions]
  · intro name hn args types locals expr hprep
    cases h1 : s₁.program.sourceFunction? name with
    | some sf =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h1 hprep
      rw [hfn name hn] at h1
      obtain ⟨f, hf, hbody⟩ := sourceFunction?_body_mem h1
      rw [hbody]
      exact closed_of_exprOk hw hlit (List.all_eq_true.mp hbodies f hf)
    | none =>
      simp only [Source.world, sourceWorld, h1] at hprep
      cases hl : lookupMap s₁.tables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact closed_constantExpr c

/-- info: 'Refine.Outer.ExtraFns.agree_of_extraFunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agree_of_extraFunctions

end Refine.Outer.ExtraFns
