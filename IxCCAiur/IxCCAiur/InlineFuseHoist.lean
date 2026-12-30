import IxCCAiur.InlineFuseCore
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false
set_option autoImplicit false

/-! # Un-CPS Tail-Call Hoisting Soundness (`IxCCAiur.InlineFuseHoist`)

Proves structural preservation (`HasTy`, `NoLetShadow`, `ExprNoPrefixGe`,
`literalsBounded`, `noInlinableInBoundedCalls`, verbatim identity on
`noInlinableCalls` / `IsFixedHelper`) and exact depth-preserving backward
simulation (`EvalExprN` at depth `D ↦ D`, plus `EvalExpr`) for
`InlineFuse.hoistMatchTailCallM` and `InlineFuse.hoistMatchTailCallsFns`.

Strictly zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn qualified qualifyName qualifyPat qualifyExpr qualifyPatF qualifyExprF)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN)
open IxCC.AiurBackend.InlineFuse

open private qualifyExprF_letValue
  lookup_append_of_not_mem_poly find?_append_of_not_mem_poly
  armsNoPrefixGe_mem from IxCCAiur.InlineFuseCore

section HoistProof

/-! ## Part 1: Pure Structural Specs for `peelLetTailJp`, `peelAllArms`, `classifyHoistVarying` -/

private theorem pureAtomEq_spec {a b : Expr} (h : pureAtomEq a b = true) :
    a = b ∧ ((∃ x, a = .var x) ∨ (∃ n, a = .literal n)) := by
  cases a <;> cases b <;> simp [pureAtomEq] at h
  · exact ⟨congrArg Aiur.Generic.Expr.literal h, Or.inr ⟨_, rfl⟩⟩
  · exact ⟨congrArg Aiur.Generic.Expr.var h, Or.inl ⟨_, rfl⟩⟩

private theorem peelLetTailJp_spec :
    ∀ {e : Expr} {lets : List (Pat × Expr)} {nm : String} {args : List Expr},
      peelLetTailJp e = some (lets, nm, args) →
      e = wrapLets lets (.call nm (some []) args) ∧
      nm.startsWith "j" = true ∧ !args.isEmpty = true
  | .call nm (some []) args, lets, nm', args', h => by
    simp only [peelLetTailJp] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    · cases h
  | .letValue p x b, lets, nm, args, h => by
    simp only [peelLetTailJp] at h
    cases hp : peelLetTailJp b with
    | none => simp [hp] at h
    | some res =>
      rcases res with ⟨lets1, nm1, args1⟩
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hb, hnm, hne⟩ := peelLetTailJp_spec hp
      exact ⟨by simp [wrapLets, hb], hnm, hne⟩
  | .literal _, _, _, _, h | .var _, _, _, _, h | .global _ _, _, _, _, h
  | .control _ _, _, _, _, h | .tuple _, _, _, _, h | .array _, _, _, _, h
  | .construct _ _ _ _, _, _, _, h | .constructAs _ _ _ _, _, _, _, h
  | .record _ _, _, _, _, h | .update _ _, _, _, _, h | .builtin _ _, _, _, _, h
  | .call _ none _, _, _, _, h | .call _ (some (_ :: _)) _, _, _, _, h
  | .repeat _ _, _, _, _, h | .index _ _, _, _, _, h | .slice _ _ _, _, _, _, h
  | .member _ _, _, _, _, h | .project _ _, _, _, _, h | .store _, _, _, _, h
  | .load _, _, _, _, h | .hint _ _ _, _, _, _, h | .neg _, _, _, _, h
  | .binary _ _ _, _, _, _, h | .matchValue _ _, _, _, _, h => by
    simp [peelLetTailJp] at h

private theorem peelAllArmsGo_spec (nm : String) (k : Nat) :
    ∀ {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)},
      peelAllArmsGo nm k arms = some decomps →
      List.Forall₂ (fun arm d =>
        arm.1 = d.1 ∧
        arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧
        d.2.2.length = k) arms decomps
  | [], decomps, h => by
    simp only [peelAllArmsGo, Option.some.injEq] at h; subst h; exact .nil
  | (p, b) :: tl, decomps, h => by
    simp only [peelAllArmsGo] at h
    cases hp : peelLetTailJp b with
    | none => simp [hp] at h
    | some res =>
      rcases res with ⟨lets, nm', args⟩
      simp only [hp] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hlen⟩ := hc
        cases htl : peelAllArmsGo nm' k tl with
        | none => simp [htl] at h
        | some dtl =>
          simp only [htl, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hb, _, _⟩ := peelLetTailJp_spec hp
          exact .cons ⟨rfl, hb, hlen⟩ (peelAllArmsGo_spec nm' k htl)
      · cases h

private theorem peelAllArms_spec {arms : List (Pat × Expr)} {nm : String} {args0 : List Expr}
    {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (h : peelAllArms arms = some (nm, args0, decomps)) :
    nm.startsWith "j" = true ∧
    !args0.isEmpty = true ∧
    (∃ p0 lets0 tl, decomps = (p0, lets0, args0) :: tl) ∧
    List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧
      arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧
      d.2.2.length = args0.length) arms decomps := by
  cases arms with
  | nil => simp [peelAllArms] at h
  | cons a0 rest =>
    cases rest with
    | nil => simp [peelAllArms] at h
    | cons a1 rest2 =>
      rcases a0 with ⟨p0, b0⟩
      rcases a1 with ⟨p1, b1⟩
      simp only [peelAllArms] at h
      cases hp0 : peelLetTailJp b0 with
      | none => simp [hp0] at h
      | some res0 =>
        rcases res0 with ⟨lets0, nm0, args0'⟩
        simp only [hp0] at h
        cases htl : peelAllArmsGo nm0 args0'.length ((p1, b1) :: rest2) with
        | none => simp [htl] at h
        | some dtl =>
          simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hb0, hnm0, hne0⟩ := peelLetTailJp_spec hp0
          exact ⟨hnm0, hne0, ⟨p0, lets0, dtl, rfl⟩,
            .cons ⟨rfl, hb0, rfl⟩ (peelAllArmsGo_spec nm0 args0'.length htl)⟩

private theorem isInvariantHoistArg_spec {a0 : Expr} {k : Nat}
    {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (h : isInvariantHoistArg a0 k decomps = true)
    {p : Pat} {lets : List (Pat × Expr)} {args : List Expr}
    (hmem : (p, lets, args) ∈ decomps) :
    args[k]? = some a0 ∧
    ((∃ x, a0 = .var x ∧ x ∉ armPeeledBoundVars p lets) ∨ (∃ n, a0 = .literal n)) := by
  have hall := List.all_eq_true.mp h (p, lets, args) hmem
  dsimp only at hall
  cases hg : args[k]? with
  | none => simp [hg] at hall
  | some ai =>
    simp only [hg, Bool.and_eq_true] at hall
    obtain ⟨heq, hkind⟩ := pureAtomEq_spec hall.1
    subst heq
    refine ⟨rfl, ?_⟩
    rcases hkind with ⟨x, rfl⟩ | ⟨n, rfl⟩
    · left
      have hnot := hall.2
      simp only [Bool.not_eq_true'] at hnot
      exact ⟨x, rfl, fun hm => by rw [List.contains_iff_mem.mpr hm] at hnot; cases hnot⟩
    · exact Or.inr ⟨n, rfl⟩

private theorem classifyHoistVarying_none {args0 : List Expr}
    {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (h : classifyHoistVarying args0 decomps = some none) :
    ∀ k (hk : k < args0.length), isInvariantHoistArg args0[k] k decomps = true := by
  have hnil : ∀ l : List Nat,
      (match l with | [] => some none | [idx] => some (some idx) | _ => none) = some none →
      l = [] := by
    intro l hl
    cases l with
    | nil => rfl
    | cons _ rest => cases rest <;> simp at hl
  have hemp := hnil _ h
  intro k hk
  by_contra hnot
  have hfalse : isInvariantHoistArg args0[k] k decomps = false := Bool.eq_false_iff.mpr hnot
  have hmemF : k ∈ ([] : List Nat) := by
    rw [← hemp, List.mem_filter]
    exact ⟨List.mem_range.mpr hk, by simp [List.getElem?_eq_getElem hk, hfalse]⟩
  cases hmemF

private theorem classifyHoistVarying_some {args0 : List Expr}
    {decomps : List (Pat × List (Pat × Expr) × List Expr)} {idx : Nat}
    (h : classifyHoistVarying args0 decomps = some (some idx)) :
    idx < args0.length ∧
    ∀ k (hk : k < args0.length), k ≠ idx → isInvariantHoistArg args0[k] k decomps = true := by
  have hsing : ∀ l : List Nat,
      (match l with | [] => some none | [i] => some (some i) | _ => none) = some (some idx) →
      l = [idx] := by
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at hl
      | nil => simp only [Option.some.injEq] at hl; subst hl; rfl
  have hlist := hsing _ h
  have hmemIdx : idx ∈ [idx] := List.mem_cons_self
  rw [← hlist, List.mem_filter] at hmemIdx
  have hlt : idx < args0.length := List.mem_range.mp hmemIdx.1
  refine ⟨hlt, fun k hk hne => ?_⟩
  by_contra hnot
  have hfalse : isInvariantHoistArg args0[k] k decomps = false := Bool.eq_false_iff.mpr hnot
  have hmemF : k ∈ [idx] := by
    rw [← hlist, List.mem_filter]
    exact ⟨List.mem_range.mpr hk, by simp [List.getElem?_eq_getElem hk, hfalse]⟩
  rcases List.mem_cons.mp hmemF with rfl | hnil
  · exact hne rfl
  · cases hnil

private theorem nm_not_bounded_of_startsWith_j {nm : String} (hj : nm.startsWith "j" = true) :
    (nm == "u32_of_field") = false ∧
    (nm == "Prog::u32_of_field") = false ∧
    (nm == "UInt32::from_field") = false := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : (nm == "u32_of_field"); · rfl
    simp only [beq_iff_eq] at h; subst h; simp at hj
  · cases h : (nm == "Prog::u32_of_field"); · rfl
    simp only [beq_iff_eq] at h; subst h; simp at hj
  · cases h : (nm == "UInt32::from_field"); · rfl
    simp only [beq_iff_eq] at h; subst h; simp at hj

/-! ## Part 2: `StateM.run` Unfolding Lemmas -/

private theorem hoistMatchTailCallM_run_literal (n c : Nat) :
    (hoistMatchTailCallM (.literal n)).run c = (.literal n, c) := rfl
private theorem hoistMatchTailCallM_run_var (x : String) (c : Nat) :
    (hoistMatchTailCallM (.var x)).run c = (.var x, c) := rfl
private theorem hoistMatchTailCallM_run_global (nm : String) (ta : Option Lower.Ty) (c : Nat) :
    (hoistMatchTailCallM (.global nm ta)).run c = (.global nm ta, c) := rfl
private theorem hoistMatchTailCallM_run_control (ctrl : Aiur.Generic.Control) (e : Expr) (c : Nat) :
    (hoistMatchTailCallM (.control ctrl e)).run c = (.control ctrl e, c) := rfl
private theorem hoistMatchTailCallM_run_tuple (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.tuple xs)).run c =
      (.tuple ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_array (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.array xs)).run c =
      (.array ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_construct (ty : String) (ta : Option (List Lower.Ty))
    (nm : String) (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.construct ty ta nm xs)).run c =
      (.construct ty ta nm ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_constructAs (ty : List String) (t : Lower.Ty)
    (nm : String) (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.constructAs ty t nm xs)).run c =
      (.constructAs ty t nm ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_record (ty : Aiur.Generic.RecordHead) (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.record ty xs)).run c =
      (.record ty ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_update {ty} (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.update ty xs)).run c =
      (.update ty ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_builtin (op : Builtin) (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.builtin op xs)).run c =
      (.builtin op ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_call (nm : String) (ta : Option (List Lower.Ty))
    (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallM (.call nm ta xs)).run c =
      (.call nm ta ((hoistMatchTailCallListM xs).run c).1, ((hoistMatchTailCallListM xs).run c).2) := rfl
private theorem hoistMatchTailCallM_run_repeat (x : Expr) (n c : Nat) :
    (hoistMatchTailCallM (.repeat x n)).run c =
      (.repeat ((hoistMatchTailCallM x).run c).1 n, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_index (x : Expr) (i c : Nat) :
    (hoistMatchTailCallM (.index x i)).run c =
      (.index ((hoistMatchTailCallM x).run c).1 i, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_slice (x : Expr) (a : Nat) (b : Option Nat) (c : Nat) :
    (hoistMatchTailCallM (.slice x a b)).run c =
      (.slice ((hoistMatchTailCallM x).run c).1 a b, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_member {f} (x : Expr) (c : Nat) :
    (hoistMatchTailCallM (.member x f)).run c =
      (.member ((hoistMatchTailCallM x).run c).1 f, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_project (x : Expr) (i c : Nat) :
    (hoistMatchTailCallM (.project x i)).run c =
      (.project ((hoistMatchTailCallM x).run c).1 i, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_store (x : Expr) (c : Nat) :
    (hoistMatchTailCallM (.store x)).run c =
      (.store ((hoistMatchTailCallM x).run c).1, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_load (x : Expr) (c : Nat) :
    (hoistMatchTailCallM (.load x)).run c =
      (.load ((hoistMatchTailCallM x).run c).1, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_hint (ty : Lower.Ty) (x : Expr) (ch : String) (c : Nat) :
    (hoistMatchTailCallM (.hint ty x ch)).run c =
      (.hint ty ((hoistMatchTailCallM x).run c).1 ch, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_neg (x : Expr) (c : Nat) :
    (hoistMatchTailCallM (.neg x)).run c =
      (.neg ((hoistMatchTailCallM x).run c).1, ((hoistMatchTailCallM x).run c).2) := rfl
private theorem hoistMatchTailCallM_run_binary (op : BinOp) (l r : Expr) (c : Nat) :
    (hoistMatchTailCallM (.binary op l r)).run c =
      (.binary op ((hoistMatchTailCallM l).run c).1
        ((hoistMatchTailCallM r).run ((hoistMatchTailCallM l).run c).2).1,
       ((hoistMatchTailCallM r).run ((hoistMatchTailCallM l).run c).2).2) := rfl
private theorem hoistMatchTailCallM_run_letValue (p : Pat) (v b : Expr) (c : Nat) :
    (hoistMatchTailCallM (.letValue p v b)).run c =
      (.letValue p ((hoistMatchTailCallM v).run c).1
        ((hoistMatchTailCallM b).run ((hoistMatchTailCallM v).run c).2).1,
       ((hoistMatchTailCallM b).run ((hoistMatchTailCallM v).run c).2).2) := rfl
private theorem hoistMatchTailCallListM_run_nil (c : Nat) :
    (hoistMatchTailCallListM []).run c = ([], c) := rfl
private theorem hoistMatchTailCallListM_run_cons (x : Expr) (xs : List Expr) (c : Nat) :
    (hoistMatchTailCallListM (x :: xs)).run c =
      (((hoistMatchTailCallM x).run c).1 ::
        ((hoistMatchTailCallListM xs).run ((hoistMatchTailCallM x).run c).2).1,
       ((hoistMatchTailCallListM xs).run ((hoistMatchTailCallM x).run c).2).2) := rfl
private theorem hoistMatchTailCallArmsM_run_nil (c : Nat) :
    (hoistMatchTailCallArmsM []).run c = ([], c) := rfl
private theorem hoistMatchTailCallArmsM_run_cons (p : Pat) (b : Expr) (rest : List (Pat × Expr)) (c : Nat) :
    (hoistMatchTailCallArmsM ((p, b) :: rest)).run c =
      ((p, ((hoistMatchTailCallM b).run c).1) ::
        ((hoistMatchTailCallArmsM rest).run ((hoistMatchTailCallM b).run c).2).1,
       ((hoistMatchTailCallArmsM rest).run ((hoistMatchTailCallM b).run c).2).2) := rfl

private theorem hoistMatchTailCallM_run_matchValue_cases (scrut : Expr) (arms : List (Pat × Expr)) (c : Nat) :
    let scrut' := ((hoistMatchTailCallM scrut).run c).1
    let c1 := ((hoistMatchTailCallM scrut).run c).2
    let arms' := ((hoistMatchTailCallArmsM arms).run c1).1
    let c2 := ((hoistMatchTailCallArmsM arms).run c1).2
    (hoistMatchTailCallM (.matchValue scrut arms)).run c = (.matchValue scrut' arms', c2) ∨
    (∃ nm args0 decomps idx,
      peelAllArms arms' = some (nm, args0, decomps) ∧
      classifyHoistVarying args0 decomps = some (some idx) ∧
      (hoistMatchTailCallM (.matchValue scrut arms)).run c =
        (.letValue (.bind (inlinePfx c2 ++ "hc"))
          (.matchValue scrut' (decomps.map fun (p, lets, args) => (p, wrapLets lets (args.getD idx (.literal 0)))))
          (.call nm (some []) (args0.set idx (.var (inlinePfx c2 ++ "hc")))),
         c2 + 1)) ∨
    (∃ nm args0 decomps,
      peelAllArms arms' = some (nm, args0, decomps) ∧
      classifyHoistVarying args0 decomps = some none ∧
      (hoistMatchTailCallM (.matchValue scrut arms)).run c =
        (.letValue .wildcard
          (.matchValue scrut' (decomps.map fun (p, lets, _) => (p, wrapLets lets (.literal 0))))
          (.call nm (some []) args0),
         c2)) := by
  dsimp only
  have hbase : (hoistMatchTailCallM (.matchValue scrut arms)).run c =
      let scrut' := ((hoistMatchTailCallM scrut).run c).1
      let c1 := ((hoistMatchTailCallM scrut).run c).2
      let arms' := ((hoistMatchTailCallArmsM arms).run c1).1
      let c2 := ((hoistMatchTailCallArmsM arms).run c1).2
      match peelAllArms arms' with
      | some (nm, args0, decomps) =>
        match classifyHoistVarying args0 decomps with
        | some (some idx) =>
          (.letValue (.bind (inlinePfx c2 ++ "hc"))
            (.matchValue scrut' (decomps.map fun (p, lets, args) => (p, wrapLets lets (args.getD idx (.literal 0)))))
            (.call nm (some []) (args0.set idx (.var (inlinePfx c2 ++ "hc")))),
           c2 + 1)
        | some none =>
          (.letValue .wildcard
            (.matchValue scrut' (decomps.map fun (p, lets, _) => (p, wrapLets lets (.literal 0))))
            (.call nm (some []) args0),
           c2)
        | none => (.matchValue scrut' arms', c2)
      | none => (.matchValue scrut' arms', c2) := by
    dsimp only [StateT.run]
    cases h1 : hoistMatchTailCallM scrut c with | mk s' c1 =>
    cases h2 : hoistMatchTailCallArmsM arms c1 with | mk a' c2 =>
    show ((do
      let scrut' ← hoistMatchTailCallM scrut
      let arms' ← hoistMatchTailCallArmsM arms
      match peelAllArms arms' with
      | some (nm, args0, decomps) =>
        match classifyHoistVarying args0 decomps with
        | some (some idx) =>
          let id ← get
          set (id + 1)
          let v := s!"_i{id}_" ++ "hc"
          let newArms := decomps.map fun (p, lets, args) =>
            (p, wrapLets lets (args.getD idx (.literal 0)))
          return .letValue (.bind v) (.matchValue scrut' newArms)
            (.call nm (some []) (args0.set idx (.var v)))
        | some none =>
          let newArms := decomps.map fun (p, lets, _) =>
            (p, wrapLets lets (.literal 0))
          return .letValue .wildcard (.matchValue scrut' newArms)
            (.call nm (some []) args0)
        | none => return .matchValue scrut' arms'
      | none => return .matchValue scrut' arms') : StateM Nat Expr) c = _
    simp only [bind, StateT.bind, pure, h1, h2]
    cases peelAllArms a' with
    | none => rfl
    | some res =>
      rcases res with ⟨nm, args0, decomps⟩
      dsimp only
      cases classifyHoistVarying args0 decomps with
      | none => rfl
      | some opt =>
        cases opt with
        | none => rfl
        | some idx => rfl
  rcases hp : peelAllArms ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).1 with
    _ | ⟨nm, args0, decomps⟩
  · exact Or.inl (by rw [hbase]; simp [hp])
  · rcases hcl : classifyHoistVarying args0 decomps with _ | opt
    · exact Or.inl (by rw [hbase]; simp [hp, hcl])
    · rcases opt with _ | idx
      · exact Or.inr (Or.inr ⟨nm, args0, decomps, rfl, hcl, by rw [hbase]; simp [hp, hcl]⟩)
      · exact Or.inr (Or.inl ⟨nm, args0, decomps, idx, rfl, hcl, by rw [hbase]; simp [hp, hcl]⟩)

private theorem hoistMatchTailCallListM_length (xs : List Expr) (c : Nat) :
    ((hoistMatchTailCallListM xs).run c).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x tl ih =>
    rw [hoistMatchTailCallListM_run_cons]
    simp [ih]

/-! ## Part 3: `wrapLets` Structural Helpers & Variable Accounting -/

private theorem hasFreeVar_wrapLets_mono {lets : List (Pat × Expr)} {b1 b2 : Expr}
    (hb : ∀ v, hasFreeVar v b1 = true → hasFreeVar v b2 = true) :
    ∀ v, hasFreeVar v (wrapLets lets b1) = true → hasFreeVar v (wrapLets lets b2) = true := by
  induction lets with
  | nil => exact hb
  | cons lx tl ih =>
    rcases lx with ⟨p, x⟩
    intro v hv
    simp only [wrapLets, hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
    rcases hv with h1 | ⟨hnot, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hnot, ih v h2⟩

private theorem hasFreeVar_wrapLets_tail {lets : List (Pat × Expr)} {body : Expr} {v : String}
    (hnot : v ∉ lets.flatMap (fun lx => patBoundVars lx.1))
    (hb : hasFreeVar v body = true) :
    hasFreeVar v (wrapLets lets body) = true := by
  induction lets with
  | nil => exact hb
  | cons lx tl ih =>
    rcases lx with ⟨p, x⟩
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnot
    simp only [wrapLets, hasFreeVar, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine Or.inr ⟨?_, ih hnot.2⟩
    cases hc : (patBoundVars p).contains v
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hnot.1

private theorem hasBoundVar_wrapLets_mono {lets : List (Pat × Expr)} {b1 b2 : Expr}
    (hb : ∀ v, hasBoundVar v b1 = true → hasBoundVar v b2 = true) :
    ∀ v, hasBoundVar v (wrapLets lets b1) = true → hasBoundVar v (wrapLets lets b2) = true := by
  induction lets with
  | nil => exact hb
  | cons lx tl ih =>
    rcases lx with ⟨p, x⟩
    intro v hv
    simp only [wrapLets, hasBoundVar, Bool.or_eq_true] at hv ⊢
    rcases hv with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (ih v h3)

private theorem hasFreeVarList_getD {xs : List Expr} {idx : Nat} {v : String}
    (h : hasFreeVar v (xs.getD idx (.literal 0)) = true) :
    hasFreeVarList v xs = true := by
  induction xs generalizing idx with
  | nil => simp [List.getD, hasFreeVar] at h
  | cons x tl ih =>
    cases idx with
    | zero => simp [List.getD] at h; simp [hasFreeVarList, h]
    | succ i => simp [List.getD] at h; simp [hasFreeVarList, ih h]

private theorem hasBoundVarList_getD {xs : List Expr} {idx : Nat} {v : String}
    (h : hasBoundVar v (xs.getD idx (.literal 0)) = true) :
    hasBoundVarList v xs = true := by
  induction xs generalizing idx with
  | nil => simp [List.getD, hasBoundVar] at h
  | cons x tl ih =>
    cases idx with
    | zero => simp [List.getD] at h; simp [hasBoundVarList, h]
    | succ i => simp [List.getD] at h; simp [hasBoundVarList, ih h]

private theorem hasFreeVarList_mem {xs : List Expr} {e : Expr} {v : String}
    (hmem : e ∈ xs) (hf : hasFreeVar v e = true) : hasFreeVarList v xs = true := by
  induction xs with
  | nil => cases hmem
  | cons x tl ih =>
    simp only [hasFreeVarList, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Or.inl hf
    · exact Or.inr (ih htl)

private theorem hasFreeVarList_iff_exists {xs : List Expr} {v : String} :
    hasFreeVarList v xs = true ↔ ∃ e ∈ xs, hasFreeVar v e = true := by
  induction xs with
  | nil => simp [hasFreeVarList]
  | cons x tl ih =>
    simp only [hasFreeVarList, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

private theorem hasBoundVarList_iff_exists {xs : List Expr} {v : String} :
    hasBoundVarList v xs = true ↔ ∃ e ∈ xs, hasBoundVar v e = true := by
  induction xs with
  | nil => simp [hasBoundVarList]
  | cons x tl ih =>
    simp only [hasBoundVarList, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

private theorem hasFreeVarArms_map_hoist {nm : String} {args0 : List Expr}
    {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (hrel : List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
      arms decomps)
    (f : List Expr → Expr)
    (hf : ∀ d ∈ decomps, ∀ v, hasFreeVar v (f d.2.2) = true → hasFreeVarList v d.2.2 = true) :
    ∀ v, hasFreeVarArms v (decomps.map fun (p, lets, args) => (p, wrapLets lets (f args))) = true →
      hasFreeVarArms v arms = true := by
  induction hrel with
  | nil => intro _ h; simp [hasFreeVarArms] at h
  | @cons arm d atl dtl h1 _ ih =>
    rcases arm with ⟨p, b⟩
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, _⟩ := h1
    intro v hv
    simp only [List.map_cons, hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
    rcases hv with ⟨hnot, hbody⟩ | hrest
    · refine Or.inl ⟨hnot, hasFreeVar_wrapLets_mono (fun u hu => ?_) v hbody⟩
      simpa [hasFreeVar] using hf (p, lets, args) List.mem_cons_self u hu
    · exact Or.inr (ih (fun d' hd' => hf d' (List.mem_cons_of_mem _ hd')) v hrest)

private theorem hasBoundVarArms_map_hoist {nm : String} {args0 : List Expr}
    {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (hrel : List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
      arms decomps)
    (f : List Expr → Expr)
    (hf : ∀ d ∈ decomps, ∀ v, hasBoundVar v (f d.2.2) = true → hasBoundVarList v d.2.2 = true) :
    ∀ v, hasBoundVarArms v (decomps.map fun (p, lets, args) => (p, wrapLets lets (f args))) = true →
      hasBoundVarArms v arms = true := by
  induction hrel with
  | nil => intro _ h; simp [hasBoundVarArms] at h
  | @cons arm d atl dtl h1 _ ih =>
    rcases arm with ⟨p, b⟩
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, _⟩ := h1
    intro v hv
    simp only [List.map_cons, hasBoundVarArms, Bool.or_eq_true] at hv ⊢
    rcases hv with (hp | hbody) | hrest
    · exact Or.inl (Or.inl hp)
    · refine Or.inl (Or.inr (hasBoundVar_wrapLets_mono (fun u hu => ?_) v hbody))
      simpa [hasBoundVar] using hf (p, lets, args) List.mem_cons_self u hu
    · exact Or.inr (ih (fun d' hd' => hf d' (List.mem_cons_of_mem _ hd')) v hrest)

private theorem hasFreeVar_arms_of_invariant {nm : String} {args0 : List Expr}
    {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (hhead : ∃ p0 lets0 tl, decomps = (p0, lets0, args0) :: tl)
    (hrel : List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
      arms decomps)
    {k : Nat} (hk : k < args0.length)
    (hinv : isInvariantHoistArg args0[k] k decomps = true)
    {v : String} (hf : hasFreeVar v args0[k] = true) :
    hasFreeVarArms v arms = true := by
  obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
  cases hrel with
  | @cons arm0 _ atl _ h1 _ =>
    rcases arm0 with ⟨p0', b0⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, _⟩ := h1
    obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec hinv List.mem_cons_self
    rcases hkind with ⟨x, hx, hnotArm⟩ | ⟨n, hn⟩
    · rw [hx] at hf
      simp only [hasFreeVar, beq_iff_eq] at hf; subst hf
      simp only [armPeeledBoundVars, List.mem_append, not_or] at hnotArm
      simp only [hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine Or.inl ⟨?_, hasFreeVar_wrapLets_tail hnotArm.2 ?_⟩
      · cases hc : (patBoundVars p0').contains x
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hnotArm.1
      · simp only [hasFreeVar]
        exact hasFreeVarList_mem (List.getElem_mem hk) (by rw [hx]; simp [hasFreeVar])
    · rw [hn] at hf; simp [hasFreeVar] at hf

private theorem hasBoundVar_false_of_invariant {args0 : List Expr}
    {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (hhead : ∃ p0 lets0 tl, decomps = (p0, lets0, args0) :: tl)
    {k : Nat} (hk : k < args0.length)
    (hinv : isInvariantHoistArg args0[k] k decomps = true) (v : String) :
    hasBoundVar v args0[k] = false := by
  obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
  obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec hinv List.mem_cons_self
  rcases hkind with ⟨x, hx, _⟩ | ⟨n, hn⟩
  · rw [hx]; rfl
  · rw [hn]; rfl

mutual

/-- Counter monotonicity, free-variable subset, and bound-variable fresh-name invariant for
`hoistMatchTailCallM`. -/
theorem hoistMatchTailCallM_vars :
    ∀ (e : Expr) (c : Nat),
      c ≤ ((hoistMatchTailCallM e).run c).2 ∧
      (∀ v, hasFreeVar v ((hoistMatchTailCallM e).run c).1 = true → hasFreeVar v e = true) ∧
      (∀ v, hasBoundVar v ((hoistMatchTailCallM e).run c).1 = true →
        hasBoundVar v e = true ∨
        ∃ k, c ≤ k ∧ k < ((hoistMatchTailCallM e).run c).2 ∧ v = inlinePfx k ++ "hc")
  | .literal _, c | .var _, c | .global _ _, c | .control _ _, c =>
    ⟨Nat.le_refl c, fun _ h => h, fun _ h => Or.inl h⟩
  | .tuple xs, c | .array xs, c | .construct _ _ _ xs, c | .constructAs _ _ _ xs, c
  | .record _ xs, c | .update _ xs, c | .builtin _ xs, c | .call _ _ xs, c =>
    hoistMatchTailCallListM_vars xs c
  | .repeat x _, c | .index x _, c | .slice x _ _, c | .member x _, c | .project x _, c
  | .store x, c | .load x, c | .hint _ x _, c | .neg x, c =>
    hoistMatchTailCallM_vars x c
  | .binary _ l r, c => by
    rw [hoistMatchTailCallM_run_binary]
    have hl := hoistMatchTailCallM_vars l c
    have hr := hoistMatchTailCallM_vars r ((hoistMatchTailCallM l).run c).2
    refine ⟨Nat.le_trans hl.1 hr.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVar, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl (hl.2.1 v h1)
      · exact Or.inr (hr.2.1 v h2)
    · simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · rcases hl.2.2 v h1 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨k, hk1, Nat.lt_of_lt_of_le hk2 hr.1, heq⟩
      · rcases hr.2.2 v h2 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨k, Nat.le_trans hl.1 hk1, hk2, heq⟩
  | .letValue p x b, c => by
    rw [hoistMatchTailCallM_run_letValue]
    have hx := hoistMatchTailCallM_vars x c
    have hb := hoistMatchTailCallM_vars b ((hoistMatchTailCallM x).run c).2
    refine ⟨Nat.le_trans hx.1 hb.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
      rcases hv with h1 | ⟨hnot, h2⟩
      · exact Or.inl (hx.2.1 v h1)
      · exact Or.inr ⟨hnot, hb.2.1 v h2⟩
    · simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
      rcases hv with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · rcases hx.2.2 v h2 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr ⟨k, hk1, Nat.lt_of_lt_of_le hk2 hb.1, heq⟩
      · rcases hb.2.2 v h3 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨k, Nat.le_trans hx.1 hk1, hk2, heq⟩
  | .matchValue scrut arms, c => by
    have hs := hoistMatchTailCallM_vars scrut c
    have ha := hoistMatchTailCallArmsM_vars arms ((hoistMatchTailCallM scrut).run c).2
    rcases hoistMatchTailCallM_run_matchValue_cases scrut arms c with
      hno | ⟨nm, args0, decomps, idx, hpeel, hcl, hres⟩ | ⟨nm, args0, decomps, hpeel, hcl, hres⟩
    · rw [hno]
      refine ⟨Nat.le_trans hs.1 ha.1, fun v hv => ?_, fun v hv => ?_⟩
      · simp only [hasFreeVar, Bool.or_eq_true] at hv ⊢
        rcases hv with h1 | h2
        · exact Or.inl (hs.2.1 v h1)
        · exact Or.inr (ha.2.1 v h2)
      · simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
        rcases hv with h1 | h2
        · rcases hs.2.2 v h1 with h | ⟨k, hk1, hk2, heq⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨k, hk1, Nat.lt_of_lt_of_le hk2 ha.1, heq⟩
        · rcases ha.2.2 v h2 with h | ⟨k, hk1, hk2, heq⟩
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨k, Nat.le_trans hs.1 hk1, hk2, heq⟩
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      obtain ⟨hidx, hinv⟩ := classifyHoistVarying_some hcl
      refine ⟨Nat.le_trans (Nat.le_trans hs.1 ha.1) (Nat.le_succ _), fun v hv => ?_, fun v hv => ?_⟩
      · simp only [hasFreeVar, patBoundVars, List.contains_cons, List.contains_nil,
          Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hv ⊢
        rcases hv with (h1 | h2) | ⟨hne, h3⟩
        · exact Or.inl (hs.2.1 v h1)
        · refine Or.inr (ha.2.1 v (hasFreeVarArms_map_hoist hrel (fun args => args.getD idx (.literal 0))
            (fun _ _ _ h => hasFreeVarList_getD h) v h2))
        · obtain ⟨e, heMem, hfe⟩ := hasFreeVarList_iff_exists.mp h3
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp heMem
          have hk0 : k < args0.length := by simpa [List.length_set] using hk
          by_cases hki : k = idx
          · subst hki
            rw [List.getElem_set_self] at hget
            rw [← hget] at hfe
            simp only [hasFreeVar, beq_iff_eq] at hfe
            exact absurd hfe.symm hne
          · rw [List.getElem_set_ne (Ne.symm hki)] at hget
            rw [← hget] at hfe
            exact Or.inr (ha.2.1 v (hasFreeVar_arms_of_invariant hhead hrel hk0 (hinv k hk0 hki) hfe))
      · simp only [hasBoundVar, patBoundVars, List.contains_cons, List.contains_nil,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hv ⊢
        rcases hv with (heq | (h1 | h2)) | h3
        · exact Or.inr ⟨_, Nat.le_trans hs.1 ha.1, Nat.lt_succ_self _, heq⟩
        · rcases hs.2.2 v h1 with h | ⟨k, hk1, hk2, heq⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨k, hk1, Nat.lt_trans (Nat.lt_of_lt_of_le hk2 ha.1) (Nat.lt_succ_self _), heq⟩
        · have hb' := hasBoundVarArms_map_hoist hrel (fun args => args.getD idx (.literal 0))
            (fun _ _ _ h => hasBoundVarList_getD h) v h2
          rcases ha.2.2 v hb' with h | ⟨k, hk1, hk2, heq⟩
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨k, Nat.le_trans hs.1 hk1, Nat.lt_trans hk2 (Nat.lt_succ_self _), heq⟩
        · obtain ⟨e, heMem, hbe⟩ := hasBoundVarList_iff_exists.mp h3
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp heMem
          have hk0 : k < args0.length := by simpa [List.length_set] using hk
          by_cases hki : k = idx
          · subst hki; rw [List.getElem_set_self] at hget; rw [← hget] at hbe; simp [hasBoundVar] at hbe
          · rw [List.getElem_set_ne (Ne.symm hki)] at hget
            rw [← hget, hasBoundVar_false_of_invariant hhead hk0 (hinv k hk0 hki)] at hbe
            cases hbe
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      have hinv := classifyHoistVarying_none hcl
      refine ⟨Nat.le_trans hs.1 ha.1, fun v hv => ?_, fun v hv => ?_⟩
      · simp only [hasFreeVar, patBoundVars, List.contains_nil, Bool.not_false, Bool.true_and,
          Bool.or_eq_true] at hv ⊢
        rcases hv with (h1 | h2) | h3
        · exact Or.inl (hs.2.1 v h1)
        · refine Or.inr (ha.2.1 v (hasFreeVarArms_map_hoist hrel (fun _ => .literal 0)
            (fun _ _ _ h => by simp [hasFreeVar] at h) v h2))
        · obtain ⟨e, heMem, hfe⟩ := hasFreeVarList_iff_exists.mp h3
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp heMem
          rw [← hget] at hfe
          exact Or.inr (ha.2.1 v (hasFreeVar_arms_of_invariant hhead hrel hk (hinv k hk) hfe))
      · simp only [hasBoundVar, patBoundVars, List.contains_nil, Bool.false_or,
          Bool.or_eq_true] at hv ⊢
        rcases hv with (h1 | h2) | h3
        · rcases hs.2.2 v h1 with h | ⟨k, hk1, hk2, heq⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨k, hk1, Nat.lt_of_lt_of_le hk2 ha.1, heq⟩
        · have hb' := hasBoundVarArms_map_hoist hrel (fun _ => .literal 0)
            (fun _ _ _ h => by simp [hasBoundVar] at h) v h2
          rcases ha.2.2 v hb' with h | ⟨k, hk1, hk2, heq⟩
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨k, Nat.le_trans hs.1 hk1, hk2, heq⟩
        · obtain ⟨e, heMem, hbe⟩ := hasBoundVarList_iff_exists.mp h3
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp heMem
          rw [← hget, hasBoundVar_false_of_invariant hhead hk (hinv k hk)] at hbe
          cases hbe
termination_by structural e _ => e

theorem hoistMatchTailCallListM_vars :
    ∀ (xs : List Expr) (c : Nat),
      c ≤ ((hoistMatchTailCallListM xs).run c).2 ∧
      (∀ v, hasFreeVarList v ((hoistMatchTailCallListM xs).run c).1 = true → hasFreeVarList v xs = true) ∧
      (∀ v, hasBoundVarList v ((hoistMatchTailCallListM xs).run c).1 = true →
        hasBoundVarList v xs = true ∨
        ∃ k, c ≤ k ∧ k < ((hoistMatchTailCallListM xs).run c).2 ∧ v = inlinePfx k ++ "hc")
  | [], c => ⟨Nat.le_refl c, fun _ h => h, fun _ h => Or.inl h⟩
  | x :: xs, c => by
    rw [hoistMatchTailCallListM_run_cons]
    have hx := hoistMatchTailCallM_vars x c
    have hxs := hoistMatchTailCallListM_vars xs ((hoistMatchTailCallM x).run c).2
    refine ⟨Nat.le_trans hx.1 hxs.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVarList, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl (hx.2.1 v h1)
      · exact Or.inr (hxs.2.1 v h2)
    · simp only [hasBoundVarList, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · rcases hx.2.2 v h1 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨k, hk1, Nat.lt_of_lt_of_le hk2 hxs.1, heq⟩
      · rcases hxs.2.2 v h2 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨k, Nat.le_trans hx.1 hk1, hk2, heq⟩
termination_by structural xs _ => xs

theorem hoistMatchTailCallArmsM_vars :
    ∀ (arms : List (Pat × Expr)) (c : Nat),
      c ≤ ((hoistMatchTailCallArmsM arms).run c).2 ∧
      (∀ v, hasFreeVarArms v ((hoistMatchTailCallArmsM arms).run c).1 = true → hasFreeVarArms v arms = true) ∧
      (∀ v, hasBoundVarArms v ((hoistMatchTailCallArmsM arms).run c).1 = true →
        hasBoundVarArms v arms = true ∨
        ∃ k, c ≤ k ∧ k < ((hoistMatchTailCallArmsM arms).run c).2 ∧ v = inlinePfx k ++ "hc")
  | [], c => ⟨Nat.le_refl c, fun _ h => h, fun _ h => Or.inl h⟩
  | (p, b) :: rest, c => by
    rw [hoistMatchTailCallArmsM_run_cons]
    have hb := hoistMatchTailCallM_vars b c
    have hr := hoistMatchTailCallArmsM_vars rest ((hoistMatchTailCallM b).run c).2
    refine ⟨Nat.le_trans hb.1 hr.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
      rcases hv with ⟨hnot, h1⟩ | h2
      · exact Or.inl ⟨hnot, hb.2.1 v h1⟩
      · exact Or.inr (hr.2.1 v h2)
    · simp only [hasBoundVarArms, Bool.or_eq_true] at hv ⊢
      rcases hv with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · rcases hb.2.2 v h2 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr ⟨k, hk1, Nat.lt_of_lt_of_le hk2 hr.1, heq⟩
      · rcases hr.2.2 v h3 with h | ⟨k, hk1, hk2, heq⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨k, Nat.le_trans hb.1 hk1, hk2, heq⟩
termination_by structural arms _ => arms

end

theorem exprNoPrefixGe_hoistMatchTailCallM {e : Expr} {c : Nat}
    (hnp : ExprNoPrefixGe c e) :
    ExprNoPrefixGe ((hoistMatchTailCallM e).run c).2 ((hoistMatchTailCallM e).run c).1 := by
  have hv := hoistMatchTailCallM_vars e c
  refine ⟨fun v hfv => (hnp.1 v (hv.2.1 v hfv)).mono hv.1, fun v hbv => ?_⟩
  rcases hv.2.2 v hbv with hold | ⟨k, _, hlt, rfl⟩
  · exact (hnp.2 v hold).mono hv.1
  · exact noPrefixGe_inlinePfx_lt hlt "hc"

/-! ## Part 4: `noInlinableCalls` Verbatim Identity -/

private theorem peelLetTailJp_none_of_noInlinableCalls :
    ∀ {e : Expr}, noInlinableCalls e = true → peelLetTailJp e = none
  | .call nm (some []) args, h => by
    simp only [noInlinableCalls, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    simp [peelLetTailJp, h.1.2]
  | .letValue p x b, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    simp [peelLetTailJp, peelLetTailJp_none_of_noInlinableCalls h.2]
  | .literal _, _ | .var _, _ | .global _ _, _ | .control _ _, _ | .tuple _, _ | .array _, _
  | .construct _ _ _ _, _ | .constructAs _ _ _ _, _ | .record _ _, _ | .update _ _, _
  | .builtin _ _, _ | .call _ none _, _ | .call _ (some (_ :: _)) _, _
  | .repeat _ _, _ | .index _ _, _ | .slice _ _ _, _ | .member _ _, _ | .project _ _, _
  | .store _, _ | .load _, _ | .hint _ _ _, _ | .neg _, _ | .binary _ _ _, _
  | .matchValue _ _, _ => rfl

mutual

theorem hoistMatchTailCallM_of_noInlinableCalls :
    ∀ {e : Expr} (c : Nat), noInlinableCalls e = true → (hoistMatchTailCallM e).run c = (e, c)
  | .literal _, _, _ | .var _, _, _ | .global _ _, _, _ | .control _ _, _, _ => rfl
  | .tuple xs, c, h => by simp only [hoistMatchTailCallM_run_tuple, hoistMatchTailCallListM_of_noInlinableCalls c h]
  | .array xs, c, h => by simp only [hoistMatchTailCallM_run_array, hoistMatchTailCallListM_of_noInlinableCalls c h]
  | .construct _ _ _ xs, c, h => by simp only [hoistMatchTailCallM_run_construct, hoistMatchTailCallListM_of_noInlinableCalls c h]
  | .constructAs _ _ _ xs, c, h => by simp only [hoistMatchTailCallM_run_constructAs, hoistMatchTailCallListM_of_noInlinableCalls c h]
  | .record _ xs, c, h => by simp only [hoistMatchTailCallM_run_record, hoistMatchTailCallListM_of_noInlinableCalls c h]
  | .update _ xs, c, h => by simp only [hoistMatchTailCallM_run_update, hoistMatchTailCallListM_of_noInlinableCalls c h]
  | .builtin _ xs, c, h => by simp only [hoistMatchTailCallM_run_builtin, hoistMatchTailCallListM_of_noInlinableCalls c h]
  | .call _ _ xs, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    simp only [hoistMatchTailCallM_run_call, hoistMatchTailCallListM_of_noInlinableCalls c h.2]
  | .repeat x _, c, h => by rw [hoistMatchTailCallM_run_repeat, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .index x _, c, h => by rw [hoistMatchTailCallM_run_index, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .slice x _ _, c, h => by rw [hoistMatchTailCallM_run_slice, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .member x _, c, h => by rw [hoistMatchTailCallM_run_member, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .project x _, c, h => by rw [hoistMatchTailCallM_run_project, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .store x, c, h => by rw [hoistMatchTailCallM_run_store, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .load x, c, h => by rw [hoistMatchTailCallM_run_load, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .hint _ x _, c, h => by rw [hoistMatchTailCallM_run_hint, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .neg x, c, h => by rw [hoistMatchTailCallM_run_neg, hoistMatchTailCallM_of_noInlinableCalls (e := x) c h]
  | .binary _ l r, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    simp only [hoistMatchTailCallM_run_binary, hoistMatchTailCallM_of_noInlinableCalls c h.1,
      hoistMatchTailCallM_of_noInlinableCalls c h.2]
  | .letValue _ v b, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    simp only [hoistMatchTailCallM_run_letValue, hoistMatchTailCallM_of_noInlinableCalls c h.1,
      hoistMatchTailCallM_of_noInlinableCalls c h.2]
  | .matchValue s arms, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    have hs := hoistMatchTailCallM_of_noInlinableCalls c h.1
    have ha := hoistMatchTailCallArmsM_of_noInlinableCalls c h.2
    have hpeel : peelAllArms arms = none := by
      cases arms with
      | nil => rfl
      | cons a0 rest =>
        cases rest with
        | nil => rfl
        | cons a1 rest2 =>
          rcases a0 with ⟨p0, b0⟩
          simp only [noInlinableCallsArms, Bool.and_eq_true] at h
          simp [peelAllArms, peelLetTailJp_none_of_noInlinableCalls h.2.1]
    rcases hoistMatchTailCallM_run_matchValue_cases s arms c with
      hno | ⟨_, _, _, _, hp, _, _⟩ | ⟨_, _, _, hp, _, _⟩
    · simp only [hno, hs, ha]
    · simp only [hs, ha, hpeel] at hp; cases hp
    · simp only [hs, ha, hpeel] at hp; cases hp
termination_by structural e _ _ => e

theorem hoistMatchTailCallListM_of_noInlinableCalls :
    ∀ {xs : List Expr} (c : Nat), noInlinableCallsList xs = true → (hoistMatchTailCallListM xs).run c = (xs, c)
  | [], _, _ => rfl
  | x :: xs, c, h => by
    simp only [noInlinableCallsList, Bool.and_eq_true] at h
    simp only [hoistMatchTailCallListM_run_cons, hoistMatchTailCallM_of_noInlinableCalls c h.1,
      hoistMatchTailCallListM_of_noInlinableCalls c h.2]
termination_by structural xs _ _ => xs

theorem hoistMatchTailCallArmsM_of_noInlinableCalls :
    ∀ {arms : List (Pat × Expr)} (c : Nat),
      noInlinableCallsArms arms = true → (hoistMatchTailCallArmsM arms).run c = (arms, c)
  | [], _, _ => rfl
  | (p, b) :: rest, c, h => by
    simp only [noInlinableCallsArms, Bool.and_eq_true] at h
    simp only [hoistMatchTailCallArmsM_run_cons, hoistMatchTailCallM_of_noInlinableCalls c h.1,
      hoistMatchTailCallArmsM_of_noInlinableCalls c h.2]
termination_by structural arms _ _ => arms

end

/-! ## Part 5: `HasTy` Preservation -/

private theorem hasTy_wrapLets_inv {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {lets : List (Pat × Expr)} {Γ : TyEnv} {body : Expr} {t : Lower.Ty},
      HasTy sigs enums Γ (wrapLets lets body) t →
      ∃ Δ, (∀ x, x ∈ Δ.map Prod.fst ↔ x ∈ lets.flatMap (fun lx => patBoundVars lx.1)) ∧
        HasTy sigs enums (Δ ++ Γ) body t ∧
        (∀ body' t', HasTy sigs enums (Δ ++ Γ) body' t' → HasTy sigs enums Γ (wrapLets lets body') t')
  | [], Γ, body, t, h => ⟨[], by simp, h, fun _ _ h' => h'⟩
  | (p, x) :: rest, Γ, body, t, h => by
    cases h with
    | letValue hx hp hb =>
      rename_i Δp
      obtain ⟨Δr, hdomR, hbody, hwrapR⟩ := hasTy_wrapLets_inv hb
      refine ⟨Δr ++ Δp, fun z => ?_, by simpa [List.append_assoc] using hbody, fun body' t' h' => ?_⟩
      · simp only [List.map_append, List.mem_append, List.flatMap_cons, hdomR, hp.dom_eq]
        exact or_comm
      · exact .letValue hx hp (hwrapR body' t' (by simpa [List.append_assoc] using h'))

private theorem hasTyList_getElem {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList sigs enums Γ xs ts →
      ∀ (k : Nat) (hk : k < xs.length) (hkt : k < ts.length),
        HasTy sigs enums Γ xs[k] ts[k]
  | _, _, _, .nil, _, hk, _ => by cases hk
  | _, _, _, .cons hd tl, 0, _, _ => hd
  | _, _, _, .cons _ tl, k + 1, hk, hkt =>
    hasTyList_getElem tl k (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkt)

private theorem hasTyList_of_getElem {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      xs.length = ts.length →
      (∀ (k : Nat) (hk : k < xs.length) (hkt : k < ts.length), HasTy sigs enums Γ xs[k] ts[k]) →
      HasTyList sigs enums Γ xs ts
  | _, [], [], _, _ => .nil
  | _, _ :: _, [], hlen, _ | _, [], _ :: _, hlen, _ => by cases hlen
  | _, x :: xs, t :: ts, hlen, hall =>
    .cons (hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (hasTyList_of_getElem (Nat.succ.inj hlen) fun k hk hkt =>
        hall (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hkt))

private theorem hasTy_invariant_in_ext {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ Δ0 : TyEnv} {p0 : Pat} {lets0 : List (Pat × Expr)} {args0 : List Expr}
    {decomps : List (Pat × List (Pat × Expr) × List Expr)} {a0 : Expr} {k : Nat} {tk : Lower.Ty}
    (hmem0 : (p0, lets0, args0) ∈ decomps)
    (hdom0 : ∀ x, x ∈ Δ0.map Prod.fst ↔ x ∈ armPeeledBoundVars p0 lets0)
    (hinv : isInvariantHoistArg a0 k decomps = true)
    (ha0 : HasTy sigs enums (Δ0 ++ Γ) a0 tk)
    {Γ' : TyEnv} (hagree : ∀ x, a0 = .var x → Γ'.lookup x = Γ.lookup x) :
    HasTy sigs enums Γ' a0 tk := by
  obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec hinv hmem0
  rcases hkind with ⟨x, rfl, hnot⟩ | ⟨n, rfl⟩
  · cases ha0 with | var hl =>
      have hnotΔ : x ∉ Δ0.map Prod.fst := fun hm => hnot ((hdom0 x).mp hm)
      rw [lookup_append_of_not_mem_poly hnotΔ] at hl
      exact .var ((hagree x rfl).trans hl)
  · cases ha0; exact .literal

private theorem hasTyArms_hoist_1 {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {ts tb : Lower.Ty} {nm : String} {ptys : List Lower.Ty} {args0 : List Expr}
    {idx : Nat} (hidx : idx < args0.length) (hidxT : idx < ptys.length)
    (hsig : sigs (qualifyName nm) = some (ptys, tb)) :
    ∀ {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)},
      HasTyArms sigs enums Γ ts arms tb →
      List.Forall₂ (fun arm d =>
        arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
        arms decomps →
      HasTyArms sigs enums Γ ts
        (decomps.map fun (p, lets, args) => (p, wrapLets lets (args.getD idx (.literal 0)))) ptys[idx]
  | _, _, .nil, .nil => .nil
  | _, _, .cons hp hb htl, .cons h1 hrel => by
    rename_i p b rest Δp d dtl
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, hlen⟩ := h1
    obtain ⟨Δl, _, hcall, hwrap⟩ := hasTy_wrapLets_inv hb
    cases hcall with | call hsig' items =>
      rw [hsig] at hsig'
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
      obtain ⟨rfl, _⟩ := hsig'
      have hltA : idx < args.length := hlen ▸ hidx
      have hget : args.getD idx (.literal 0) = args[idx] := by
        simp [List.getD, List.getElem?_eq_getElem hltA]
      rw [List.map_cons]; dsimp only; rw [hget]
      exact .cons hp (hwrap args[idx] ptys[idx] (hasTyList_getElem items idx hltA hidxT))
        (hasTyArms_hoist_1 hidx hidxT hsig htl hrel)

private theorem hasTyArms_hoist_0 {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {ts tb : Lower.Ty} {nm : String} {args0 : List Expr} :
    ∀ {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)},
      HasTyArms sigs enums Γ ts arms tb →
      List.Forall₂ (fun arm d =>
        arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
        arms decomps →
      HasTyArms sigs enums Γ ts
        (decomps.map fun (p, lets, _) => (p, wrapLets lets (.literal 0))) .field
  | _, _, .nil, .nil => .nil
  | _, _, .cons hp hb htl, .cons h1 hrel => by
    rename_i p b rest Δp d dtl
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, _⟩ := h1
    obtain ⟨_, _, _, hwrap⟩ := hasTy_wrapLets_inv hb
    rw [List.map_cons]
    exact .cons hp (hwrap (.literal 0) .field .literal) (hasTyArms_hoist_0 htl hrel)

mutual

/-- `hoistMatchTailCallM` preserves `HasTy` whenever `ExprNoPrefixGe c e` holds! -/
theorem hasTy_hoistMatchTailCallM {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty} (c : Nat),
      ExprNoPrefixGe c e →
      HasTy sigs enums Γ e t →
      HasTy sigs enums Γ ((hoistMatchTailCallM e).run c).1 t
  | _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, .var hl => .var hl
  | _, _, _, c, hnp, .tuple items => by
    rw [hoistMatchTailCallM_run_tuple]; exact .tuple (hasTyList_hoistMatchTailCallListM c hnp items)
  | _, _, _, c, hnp, .array hlen items => by
    rw [hoistMatchTailCallM_run_array]
    exact .array (by rw [hoistMatchTailCallListM_length]; exact hlen)
      (hasTyList_hoistMatchTailCallListM c hnp items)
  | _, _, _, c, hnp, .repeat hx => by
    rw [hoistMatchTailCallM_run_repeat]; exact .repeat (hasTy_hoistMatchTailCallM c hnp hx)
  | _, _, _, c, hnp, .index hx => by
    rw [hoistMatchTailCallM_run_index]; exact .index (hasTy_hoistMatchTailCallM c hnp hx)
  | _, _, _, c, hnp, .project hx hget => by
    rw [hoistMatchTailCallM_run_project]; exact .project (hasTy_hoistMatchTailCallM c hnp hx) hget
  | _, _, _, c, hnp, .slice hnot hx => by
    rw [hoistMatchTailCallM_run_slice]; exact .slice hnot (hasTy_hoistMatchTailCallM c hnp hx)
  | _, _, _, c, hnp, .construct h1 h2 h3 h4 hctor items => by
    rw [hoistMatchTailCallM_run_construct]
    exact .construct h1 h2 h3 h4 hctor (hasTyList_hoistMatchTailCallListM c hnp items)
  | _, _, _, c, hnp, .builtin items => by
    rw [hoistMatchTailCallM_run_builtin]
    exact .builtin (hasTyList_hoistMatchTailCallListM c hnp items)
  | _, _, _, c, hnp, .store hx => by
    rw [hoistMatchTailCallM_run_store]; exact .store (hasTy_hoistMatchTailCallM c hnp hx)
  | _, _, _, c, hnp, .load hx => by
    rw [hoistMatchTailCallM_run_load]; exact .load (hasTy_hoistMatchTailCallM c hnp hx)
  | _, _, _, c, hnp, .hint hfo hx => by
    rw [hoistMatchTailCallM_run_hint]; exact .hint hfo (hasTy_hoistMatchTailCallM c hnp hx)
  | _, _, _, c, hnp, .neg hx => by
    rw [hoistMatchTailCallM_run_neg]; exact .neg (hasTy_hoistMatchTailCallM c hnp hx)
  | _, .binary _ l r, _, c, hnp, .binary hl hr => by
    have hle := (hoistMatchTailCallM_vars l c).1
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((hoistMatchTailCallM l).run c).2 r :=
      ExprNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    rw [hoistMatchTailCallM_run_binary]
    exact .binary (hasTy_hoistMatchTailCallM c hnpL hl) (hasTy_hoistMatchTailCallM _ hnpR hr)
  | _, .call _ _ _, _, c, hnp, .call hsig items => by
    rw [hoistMatchTailCallM_run_call]
    exact .call hsig (hasTyList_hoistMatchTailCallListM c hnp items)
  | _, .letValue _ v _, _, c, hnp, .letValue hx hp hb => by
    have hle := (hoistMatchTailCallM_vars v c).1
    rw [hoistMatchTailCallM_run_letValue]
    exact .letValue (hasTy_hoistMatchTailCallM c (exprNoPrefixGe_letValue_rhs hnp) hx) hp
      (hasTy_hoistMatchTailCallM _ ((exprNoPrefixGe_letValue_body hnp).mono hle) hb)
  | Γ, .matchValue scrut arms, tb, c, hnp, .matchValue hs harms => by
    have hsV := hoistMatchTailCallM_vars scrut c
    have haV := hoistMatchTailCallArmsM_vars arms ((hoistMatchTailCallM scrut).run c).2
    have hsTy' := hasTy_hoistMatchTailCallM c (exprNoPrefixGe_matchValue_scrut hnp) hs
    have haTy' := hasTyArms_hoistMatchTailCallArmsM ((hoistMatchTailCallM scrut).run c).2
      ((armsNoPrefixGe_matchValue hnp).mono hsV.1) harms
    rcases hoistMatchTailCallM_run_matchValue_cases scrut arms c with
      hno | ⟨nm, args0, decomps, idx, hpeel, hcl, hres⟩ | ⟨nm, args0, decomps, hpeel, hcl, hres⟩
    · rw [hno]; exact .matchValue hsTy' haTy'
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      obtain ⟨hidx, hinv⟩ := classifyHoistVarying_some hcl
      obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
      generalize harmsEq : ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).1 = arms' at haTy' hrel haV
      cases hrel with
      | @cons arm0 _ atl _ h1 hrelTl =>
        rcases arm0 with ⟨p0', b0⟩
        dsimp only at h1
        obtain ⟨rfl, rfl, _⟩ := h1
        cases haTy' with
        | cons hp0 hb0 haTl =>
          rename_i Δp0
          obtain ⟨Δl0, hdomL0, hcall0, _⟩ := hasTy_wrapLets_inv hb0
          cases hcall0 with | call hsig items0 =>
            rename_i ptys
            have hlenT : args0.length = ptys.length := items0.length_eq
            have hidxT : idx < ptys.length := hlenT ▸ hidx
            have hrelFull : List.Forall₂ (fun arm d =>
                arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
                ((p0', wrapLets lets0 (.call nm (some []) args0)) :: atl)
                ((p0', lets0, args0) :: dtl) := .cons ⟨rfl, rfl, rfl⟩ hrelTl
            have hnewArms := hasTyArms_hoist_1 hidx hidxT hsig (.cons hp0 hb0 haTl) hrelFull
            have hdom0 : ∀ x, x ∈ (Δl0 ++ Δp0).map Prod.fst ↔ x ∈ armPeeledBoundVars p0' lets0 := by
              intro x
              simp only [List.map_append, List.mem_append, armPeeledBoundVars, hdomL0, hp0.dom_eq]
              exact or_comm
            refine .letValue (.matchValue hsTy' hnewArms) .bind (.call hsig ?_)
            refine hasTyList_of_getElem (by simp [hlenT]) fun k hk hkt => ?_
            have hk0 : k < args0.length := by simpa [List.length_set] using hk
            by_cases hki : k = idx
            · subst hki
              rw [List.getElem_set_self]
              exact .var (by simp)
            · rw [List.getElem_set_ne (Ne.symm hki)]
              have hkInv := hinv k hk0 hki
              have htyK := hasTyList_getElem items0 k hk0 hkt
              refine hasTy_invariant_in_ext List.mem_cons_self hdom0 hkInv
                (by simpa [List.append_assoc] using htyK) fun x hx => ?_
              have hfreeA : hasFreeVarArms x ((p0', wrapLets lets0 (.call nm (some []) args0)) :: atl) = true :=
                hasFreeVar_arms_of_invariant ⟨p0', lets0, dtl, rfl⟩ hrelFull hk0 hkInv
                  (by rw [hx]; simp [hasFreeVar])
              have hfreeOrig : hasFreeVar x (.matchValue scrut arms) = true := by
                simp only [hasFreeVar, Bool.or_eq_true]
                exact Or.inr (haV.2.1 x hfreeA)
              have hne : x ≠ inlinePfx ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).2 ++ "hc" :=
                ne_inlinePfx_of_noPrefixGe (hnp.1 x hfreeOrig) (Nat.le_trans hsV.1 haV.1) "hc"
              simp [List.lookup, beq_false_of_ne hne]
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      have hinv := classifyHoistVarying_none hcl
      obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
      generalize harmsEq : ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).1 = arms' at haTy' hrel
      cases hrel with
      | @cons arm0 _ atl _ h1 hrelTl =>
        rcases arm0 with ⟨p0', b0⟩
        dsimp only at h1
        obtain ⟨rfl, rfl, _⟩ := h1
        cases haTy' with
        | cons hp0 hb0 haTl =>
          rename_i Δp0
          obtain ⟨Δl0, hdomL0, hcall0, _⟩ := hasTy_wrapLets_inv hb0
          cases hcall0 with | call hsig items0 =>
            rename_i ptys
            have hlenT : args0.length = ptys.length := items0.length_eq
            have hrelFull : List.Forall₂ (fun arm d =>
                arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
                ((p0', wrapLets lets0 (.call nm (some []) args0)) :: atl)
                ((p0', lets0, args0) :: dtl) := .cons ⟨rfl, rfl, rfl⟩ hrelTl
            have hnewArms := hasTyArms_hoist_0 (.cons hp0 hb0 haTl) hrelFull
            have hdom0 : ∀ x, x ∈ (Δl0 ++ Δp0).map Prod.fst ↔ x ∈ armPeeledBoundVars p0' lets0 := by
              intro x
              simp only [List.map_append, List.mem_append, armPeeledBoundVars, hdomL0, hp0.dom_eq]
              exact or_comm
            refine .letValue (.matchValue hsTy' hnewArms) .wildcard (.call hsig ?_)
            refine hasTyList_of_getElem hlenT fun k hk hkt => ?_
            exact hasTy_invariant_in_ext List.mem_cons_self hdom0 (hinv k hk)
              (by simpa [List.append_assoc] using hasTyList_getElem items0 k hk hkt)
              fun _ _ => rfl
termination_by structural _ e _ _ _ _ => e

theorem hasTyList_hoistMatchTailCallListM {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty} (c : Nat),
      ListNoPrefixGe c xs →
      HasTyList sigs enums Γ xs ts →
      HasTyList sigs enums Γ ((hoistMatchTailCallListM xs).run c).1 ts
  | _, _, _, _, _, .nil => .nil
  | _, x :: xs, _, c, hnp, .cons hd tl => by
    have hxV := hoistMatchTailCallM_vars x c
    have hnpH : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpT : ListNoPrefixGe ((hoistMatchTailCallM x).run c).2 xs :=
      ListNoPrefixGe.mono hxV.1
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    rw [hoistMatchTailCallListM_run_cons]
    exact .cons (hasTy_hoistMatchTailCallM c hnpH hd) (hasTyList_hoistMatchTailCallListM _ hnpT tl)
termination_by structural _ xs _ _ _ _ => xs

theorem hasTyArms_hoistMatchTailCallArmsM {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)} (c : Nat),
      ArmsNoPrefixGe c arms →
      HasTyArms sigs enums Γ ts arms tb →
      HasTyArms sigs enums Γ ts ((hoistMatchTailCallArmsM arms).run c).1 tb
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, (p, b) :: rest, c, hnp, .cons hp hb tl => by
    have hbV := hoistMatchTailCallM_vars b c
    rw [hoistMatchTailCallArmsM_run_cons]
    exact .cons hp (hasTy_hoistMatchTailCallM c (exprNoPrefixGe_arm_body hnp) hb)
      (hasTyArms_hoistMatchTailCallArmsM _ ((armsNoPrefixGe_tail hnp).mono hbV.1) tl)
termination_by structural _ _ _ arms _ _ _ => arms

end

/-! ## Part 6: `NoLetShadow`, `literalsBounded`, `noInlinableInBoundedCalls` Preservation -/

private theorem noLetShadow_wrapLets_replace :
    ∀ {lets : List (Pat × Expr)} {scope : List String} {b1 b2 : Expr},
      NoLetShadow scope (wrapLets lets b1) →
      (∀ v, hasBoundVar v b2 = true → hasBoundVar v b1 = true) →
      (∀ s, NoLetShadow s b1 → NoLetShadow s b2) →
      NoLetShadow scope (wrapLets lets b2)
  | [], _, _, _, hns, _, hrep => hrep _ hns
  | (_, _) :: rest, _, _, _, hns, hbv, hrep => by
    rcases hns with ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun v hv => ?_, h3, noLetShadow_wrapLets_replace h4 hbv hrep⟩
    have ⟨hn1, hn2⟩ := h2 v hv
    refine ⟨hn1, ?_⟩
    cases hb2 : hasBoundVar v (wrapLets rest _) with
    | false => rfl
    | true =>
      have hb1 := hasBoundVar_wrapLets_mono hbv v hb2
      rw [hb1] at hn2; cases hn2

private theorem noLetShadowList_getD {scope : List String} :
    ∀ {xs : List Expr} (idx : Nat),
      NoLetShadowList scope xs → NoLetShadow scope (xs.getD idx (.literal 0))
  | [], _, _ => trivial
  | _ :: _, 0, ⟨_, hx, _⟩ => hx
  | _ :: _, idx + 1, ⟨_, _, htl⟩ => noLetShadowList_getD idx htl

private theorem noLetShadowList_of_noBound {scope : List String} :
    ∀ {xs : List Expr}, (∀ e ∈ xs, (∀ v, hasBoundVar v e = false) ∧ NoLetShadow scope e) →
      NoLetShadowList scope xs
  | [], _ => trivial
  | x :: _, hall =>
    ⟨(fun v hv => by rw [(hall x List.mem_cons_self).1 v] at hv; cases hv),
     (hall x List.mem_cons_self).2,
     noLetShadowList_of_noBound fun e he => hall e (List.mem_cons_of_mem _ he)⟩

private theorem noLetShadowArms_hoist {nm : String} {args0 : List Expr} {scope : List String}
    (f : List Expr → Expr)
    (hbv : ∀ args v, hasBoundVar v (f args) = true → hasBoundVarList v args = true)
    (hnsF : ∀ s args, NoLetShadowList s args → NoLetShadow s (f args))
    {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (hns : NoLetShadowArms scope arms)
    (hrel : List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
      arms decomps) :
    NoLetShadowArms scope (decomps.map fun (p, lets, args) => (p, wrapLets lets (f args))) := by
  induction hrel with
  | nil => trivial
  | @cons arm d _ _ h1 _ ih =>
    rcases arm with ⟨p, b⟩
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, _⟩ := h1
    rcases hns with ⟨hp, hb, htl⟩
    exact ⟨hp, noLetShadow_wrapLets_replace hb (fun v hv => hbv args v hv)
      (fun s h => hnsF s args h), ih htl⟩

mutual

theorem noLetShadow_hoistMatchTailCallM :
    ∀ {scope : List String} {e : Expr} (c : Nat),
      (∀ s ∈ scope, NoPrefixGe c s) →
      ExprNoPrefixGe c e →
      NoLetShadow scope e →
      NoLetShadow scope ((hoistMatchTailCallM e).run c).1
  | _, .literal _, _, _, _, _ | _, .var _, _, _, _, _
  | _, .global _ _, _, _, _, _ | _, .control _ _, _, _, _, _ => trivial
  | _, .tuple xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_tuple]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .array xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_array]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .construct _ _ _ xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_construct]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .constructAs _ _ _ xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_constructAs]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .record _ xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_record]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .update _ xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_update]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .builtin _ xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_builtin]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .call _ _ xs, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_call]; exact noLetShadowList_hoistMatchTailCallListM c hsc hnp hns
  | _, .repeat x _, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_repeat]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .index x _, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_index]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .slice x _ _, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_slice]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .member x _, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_member]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .project x _, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_project]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .store x, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_store]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .load x, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_load]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .hint _ x _, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_hint]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | _, .neg x, c, hsc, hnp, hns => by
    rw [hoistMatchTailCallM_run_neg]; exact noLetShadow_hoistMatchTailCallM c hsc hnp hns
  | scope, .binary _ l r, c, hsc, hnp, ⟨hdisj, hl, hr⟩ => by
    have hlV := hoistMatchTailCallM_vars l c
    have hrV := hoistMatchTailCallM_vars r ((hoistMatchTailCallM l).run c).2
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((hoistMatchTailCallM l).run c).2 r :=
      ExprNoPrefixGe.mono hlV.1
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    rw [hoistMatchTailCallM_run_binary]
    refine ⟨fun v hv => ?_,
      noLetShadow_hoistMatchTailCallM c hsc hnpL hl,
      noLetShadow_hoistMatchTailCallM ((hoistMatchTailCallM l).run c).2 (fun s hs => (hsc s hs).mono hlV.1) hnpR hr⟩
    cases hrb : hasBoundVar v ((hoistMatchTailCallM r).run ((hoistMatchTailCallM l).run c).2).1 with
    | false => rfl
    | true =>
      rcases hlV.2.2 v hv with h1 | ⟨k1, hk1, hk1', rfl⟩
      · rcases hrV.2.2 v hrb with h2 | ⟨k2, hk2, _, rfl⟩
        · rw [hdisj v h1] at h2; cases h2
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnpL.2 _ h1) (Nat.le_trans hlV.1 hk2) "hc")
      · rcases hrV.2.2 _ hrb with h2 | ⟨k2, hk2, _, heq⟩
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVar, h2])) hk1 "hc")
        · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
  | scope, .letValue p x b, c, hsc, hnp, ⟨hp, hdisj, hx, hb⟩ => by
    have hxV := hoistMatchTailCallM_vars x c
    have hbV := hoistMatchTailCallM_vars b ((hoistMatchTailCallM x).run c).2
    rw [hoistMatchTailCallM_run_letValue]
    refine ⟨hp, fun v hv => ?_,
      noLetShadow_hoistMatchTailCallM c hsc (exprNoPrefixGe_letValue_rhs hnp) hx,
      noLetShadow_hoistMatchTailCallM ((hoistMatchTailCallM x).run c).2 (fun s hs => ?_)
        ((exprNoPrefixGe_letValue_body hnp).mono hxV.1) hb⟩
    · refine ⟨fun hmem => ?_, ?_⟩
      · rcases hxV.2.2 v hv with h1 | ⟨k1, hk1, _, rfl⟩
        · exact (hdisj v h1).1 hmem
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVar, hmem])) hk1 "hc")
      · cases hrb : hasBoundVar v ((hoistMatchTailCallM b).run ((hoistMatchTailCallM x).run c).2).1 with
        | false => rfl
        | true =>
          rcases hxV.2.2 v hv with h1 | ⟨k1, hk1, hk1', rfl⟩
          · rcases hbV.2.2 v hrb with h2 | ⟨k2, hk2, _, rfl⟩
            · rw [(hdisj v h1).2] at h2; cases h2
            · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVar, h1])) (Nat.le_trans hxV.1 hk2) "hc")
          · rcases hbV.2.2 _ hrb with h2 | ⟨k2, hk2, _, heq⟩
            · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVar, h2])) hk1 "hc")
            · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
    · rcases List.mem_append.mp hs with h1 | h2
      · exact (hnp.2 s (by simp [hasBoundVar, h1])).mono hxV.1
      · exact (hsc s h2).mono hxV.1
  | scope, .matchValue scrut arms, c, hsc, hnp, ⟨hs, harms⟩ => by
    have hsV := hoistMatchTailCallM_vars scrut c
    have haV := hoistMatchTailCallArmsM_vars arms ((hoistMatchTailCallM scrut).run c).2
    have hsNs' := noLetShadow_hoistMatchTailCallM c hsc (exprNoPrefixGe_matchValue_scrut hnp) hs
    have haNs' := noLetShadowArms_hoistMatchTailCallArmsM ((hoistMatchTailCallM scrut).run c).2
      (fun s hs => (hsc s hs).mono hsV.1) ((armsNoPrefixGe_matchValue hnp).mono hsV.1) harms
    rcases hoistMatchTailCallM_run_matchValue_cases scrut arms c with
      hno | ⟨nm, args0, decomps, idx, hpeel, hcl, hres⟩ | ⟨nm, args0, decomps, hpeel, hcl, hres⟩
    · rw [hno]; exact ⟨hsNs', haNs'⟩
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      obtain ⟨_, hinv⟩ := classifyHoistVarying_some hcl
      have hc12 : ((hoistMatchTailCallM scrut).run c).2 ≤
          ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).2 := haV.1
      have hcallNoBound : ∀ e ∈ args0.set idx (.var (inlinePfx ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).2 ++ "hc")),
          (∀ v, hasBoundVar v e = false) ∧
          NoLetShadow (patBoundVars (.bind (inlinePfx ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).2 ++ "hc")) ++ scope) e := by
        intro e he
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
        have hk0 : k < args0.length := by simpa [List.length_set] using hk
        by_cases hki : k = idx
        · subst hki; rw [List.getElem_set_self] at hget; subst hget; exact ⟨fun _ => rfl, trivial⟩
        · rw [List.getElem_set_ne (Ne.symm hki)] at hget; subst hget
          obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
          obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk0 hki) List.mem_cons_self
          rcases hkind with ⟨x, hx, _⟩ | ⟨n, hn⟩
          · rw [hx]; exact ⟨fun _ => rfl, trivial⟩
          · rw [hn]; exact ⟨fun _ => rfl, trivial⟩
      refine ⟨?_, ?_, ⟨hsNs', noLetShadowArms_hoist (fun args => args.getD idx (.literal 0))
          (fun _ _ h => hasBoundVarList_getD h) (fun _ _ hns => noLetShadowList_getD idx hns) haNs' hrel⟩,
        noLetShadowList_of_noBound hcallNoBound⟩
      · intro v hv hmem
        simp only [patBoundVars, List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
        exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hsc _ hmem) (Nat.le_trans hsV.1 haV.1) "hc")
      · intro v hv
        refine ⟨fun hmem => ?_, ?_⟩
        · simp only [patBoundVars, List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
          simp only [hasBoundVar, Bool.or_eq_true] at hv
          rcases hv with h1 | h2
          · rcases hsV.2.2 _ h1 with hold | ⟨k, _, hlt, heq⟩
            · exact absurd rfl (ne_inlinePfx_of_noPrefixGe
                (hnp.2 _ (by simp only [hasBoundVar, Bool.or_eq_true]; exact Or.inl hold))
                (Nat.le_trans hsV.1 haV.1) "hc")
            · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
          · have hb' := hasBoundVarArms_map_hoist hrel (fun args => args.getD idx (.literal 0))
              (fun _ _ _ h => hasBoundVarList_getD h) _ h2
            rcases haV.2.2 _ hb' with hold | ⟨k, _, hlt, heq⟩
            · exact absurd rfl (ne_inlinePfx_of_noPrefixGe
                (hnp.2 _ (by simp only [hasBoundVar, Bool.or_eq_true]; exact Or.inr hold))
                (Nat.le_trans hsV.1 haV.1) "hc")
            · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
        · cases hbCall : hasBoundVar v (.call nm (some []) (args0.set idx (.var (inlinePfx ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM scrut).run c).2).2 ++ "hc")))) with
          | false => rfl
          | true =>
            obtain ⟨e, he, hbe⟩ := hasBoundVarList_iff_exists.mp hbCall
            rw [(hcallNoBound e he).1 v] at hbe; cases hbe
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      have hinv := classifyHoistVarying_none hcl
      have hcallNoBound : ∀ e ∈ args0,
          (∀ v, hasBoundVar v e = false) ∧ NoLetShadow (patBoundVars .wildcard ++ scope) e := by
        intro e he
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he; subst hget
        obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
        obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk) List.mem_cons_self
        rcases hkind with ⟨x, hx, _⟩ | ⟨n, hn⟩
        · rw [hx]; exact ⟨fun _ => rfl, trivial⟩
        · rw [hn]; exact ⟨fun _ => rfl, trivial⟩
      refine ⟨fun _ h => by simp [patBoundVars] at h, fun v _ => ⟨by simp [patBoundVars], ?_⟩,
        ⟨hsNs', noLetShadowArms_hoist (fun _ => .literal 0)
          (fun _ _ h => by simp [hasBoundVar] at h) (fun _ _ _ => trivial) haNs' hrel⟩,
        noLetShadowList_of_noBound hcallNoBound⟩
      cases hbCall : hasBoundVar v (.call nm (some []) args0) with
      | false => rfl
      | true =>
        obtain ⟨e, he, hbe⟩ := hasBoundVarList_iff_exists.mp hbCall
        rw [(hcallNoBound e he).1 v] at hbe; cases hbe
termination_by structural _ e _ _ _ _ => e

theorem noLetShadowList_hoistMatchTailCallListM :
    ∀ {scope : List String} {xs : List Expr} (c : Nat),
      (∀ s ∈ scope, NoPrefixGe c s) →
      ListNoPrefixGe c xs →
      NoLetShadowList scope xs →
      NoLetShadowList scope ((hoistMatchTailCallListM xs).run c).1
  | _, [], _, _, _, _ => trivial
  | scope, x :: xs, c, hsc, hnp, ⟨hdisj, hx, hxs⟩ => by
    have hxV := hoistMatchTailCallM_vars x c
    have hxsV := hoistMatchTailCallListM_vars xs ((hoistMatchTailCallM x).run c).2
    have hnpX : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpXs : ListNoPrefixGe ((hoistMatchTailCallM x).run c).2 xs :=
      ListNoPrefixGe.mono hxV.1
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    rw [hoistMatchTailCallListM_run_cons]
    refine ⟨fun v hv => ?_,
      noLetShadow_hoistMatchTailCallM c hsc hnpX hx,
      noLetShadowList_hoistMatchTailCallListM ((hoistMatchTailCallM x).run c).2
        (fun s hs => (hsc s hs).mono hxV.1) hnpXs hxs⟩
    cases hrb : hasBoundVarList v ((hoistMatchTailCallListM xs).run ((hoistMatchTailCallM x).run c).2).1 with
    | false => rfl
    | true =>
      rcases hxV.2.2 v hv with h1 | ⟨k1, hk1, hk1', rfl⟩
      · rcases hxsV.2.2 v hrb with h2 | ⟨k2, hk2, _, rfl⟩
        · rw [hdisj v h1] at h2; cases h2
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnpX.2 _ h1) (Nat.le_trans hxV.1 hk2) "hc")
      · rcases hxsV.2.2 _ hrb with h2 | ⟨k2, hk2, _, heq⟩
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVarList, h2])) hk1 "hc")
        · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
termination_by structural _ xs _ _ _ _ => xs

theorem noLetShadowArms_hoistMatchTailCallArmsM :
    ∀ {scope : List String} {arms : List (Pat × Expr)} (c : Nat),
      (∀ s ∈ scope, NoPrefixGe c s) →
      ArmsNoPrefixGe c arms →
      NoLetShadowArms scope arms →
      NoLetShadowArms scope ((hoistMatchTailCallArmsM arms).run c).1
  | _, [], _, _, _, _ => trivial
  | scope, (p, b) :: rest, c, hsc, hnp, ⟨hp, hb, hrest⟩ => by
    have hbV := hoistMatchTailCallM_vars b c
    rw [hoistMatchTailCallArmsM_run_cons]
    refine ⟨hp, noLetShadow_hoistMatchTailCallM c (fun s hs => ?_) (exprNoPrefixGe_arm_body hnp) hb,
      noLetShadowArms_hoistMatchTailCallArmsM ((hoistMatchTailCallM b).run c).2
        (fun s hs => (hsc s hs).mono hbV.1) ((armsNoPrefixGe_tail hnp).mono hbV.1) hrest⟩
    rcases List.mem_append.mp hs with h1 | h2
    · exact hnp.2 s (by simp [hasBoundVarArms, h1])
    · exact hsc s h2
termination_by structural _ arms _ _ _ _ => arms

end

private theorem literalsBounded_wrapLets_replace :
    ∀ {lets : List (Pat × Expr)} {b1 b2 : Expr},
      literalsBounded (wrapLets lets b1) = true →
      (literalsBounded b1 = true → literalsBounded b2 = true) →
      literalsBounded (wrapLets lets b2) = true
  | [], _, _, h, hrep => hrep h
  | (_, _) :: _, _, _, h, hrep => by
    simp only [wrapLets, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, literalsBounded_wrapLets_replace h.2 hrep⟩

private theorem noInlinableInBoundedCalls_wrapLets_replace :
    ∀ {lets : List (Pat × Expr)} {b1 b2 : Expr},
      noInlinableInBoundedCalls (wrapLets lets b1) = true →
      (noInlinableInBoundedCalls b1 = true → noInlinableInBoundedCalls b2 = true) →
      noInlinableInBoundedCalls (wrapLets lets b2) = true
  | [], _, _, h, hrep => hrep h
  | (_, _) :: _, _, _, h, hrep => by
    simp only [wrapLets, noInlinableInBoundedCalls, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noInlinableInBoundedCalls_wrapLets_replace h.2 hrep⟩

private theorem literalsBoundedList_getD :
    ∀ {xs : List Expr} (idx : Nat),
      literalsBoundedList xs = true → literalsBounded (xs.getD idx (.literal 0)) = true
  | [], _, _ => rfl
  | _ :: _, 0, h => (Bool.and_eq_true _ _ |>.mp h).1
  | _ :: _, idx + 1, h => literalsBoundedList_getD idx (Bool.and_eq_true _ _ |>.mp h).2

private theorem noInlinableInBoundedCallsList_getD :
    ∀ {xs : List Expr} (idx : Nat),
      noInlinableInBoundedCallsList xs = true → noInlinableInBoundedCalls (xs.getD idx (.literal 0)) = true
  | [], _, _ => rfl
  | _ :: _, 0, h => (Bool.and_eq_true _ _ |>.mp h).1
  | _ :: _, idx + 1, h => noInlinableInBoundedCallsList_getD idx (Bool.and_eq_true _ _ |>.mp h).2

private theorem literalsBounded_call_j {nm : String} (hj : nm.startsWith "j" = true)
    {xs : List Expr} (h : literalsBoundedList xs = true) :
    literalsBounded (.call nm (some []) xs) = true := by
  obtain ⟨h1, h2, h3⟩ := nm_not_bounded_of_startsWith_j hj
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | cons _ _ => exact h
    | nil =>
      simp only [literalsBoundedList, Bool.and_true] at h
      simp [literalsBounded, h1, h2, h3, h]

private theorem noInlinableInBoundedCalls_call_j {nm : String} (hj : nm.startsWith "j" = true)
    {xs : List Expr} (h : noInlinableInBoundedCallsList xs = true) :
    noInlinableInBoundedCalls (.call nm (some []) xs) = true := by
  obtain ⟨h1, h2, h3⟩ := nm_not_bounded_of_startsWith_j hj
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | cons _ _ => exact h
    | nil =>
      simp only [noInlinableInBoundedCallsList, Bool.and_true] at h
      simp [noInlinableInBoundedCalls, h1, h2, h3, h]

private theorem literalsBoundedList_of_atoms :
    ∀ {xs : List Expr}, (∀ e ∈ xs, (∃ x, e = .var x) ∨ (∃ n, e = .literal n)) →
      literalsBoundedList xs = true ∧ noInlinableInBoundedCallsList xs = true
  | [], _ => ⟨rfl, rfl⟩
  | x :: _, hall => by
    have ⟨h1, h2⟩ := literalsBoundedList_of_atoms fun e he => hall e (List.mem_cons_of_mem _ he)
    rcases hall x List.mem_cons_self with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨by simp [literalsBoundedList, literalsBounded, h1],
             by simp [noInlinableInBoundedCallsList, noInlinableInBoundedCalls, h2]⟩
    · exact ⟨by simp [literalsBoundedList, literalsBounded, h1],
             by simp [noInlinableInBoundedCallsList, noInlinableInBoundedCalls, h2]⟩

private theorem boundedArms_hoist {nm : String} {args0 : List Expr}
    (f : List Expr → Expr)
    (hlbF : ∀ args, literalsBoundedList args = true → literalsBounded (f args) = true)
    (hniF : ∀ args, noInlinableInBoundedCallsList args = true → noInlinableInBoundedCalls (f args) = true)
    {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (hlb : literalsBoundedArms arms = true)
    (hni : noInlinableInBoundedCallsArms arms = true)
    (hrel : List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
      arms decomps) :
    literalsBoundedArms (decomps.map fun (p, lets, args) => (p, wrapLets lets (f args))) = true ∧
    noInlinableInBoundedCallsArms (decomps.map fun (p, lets, args) => (p, wrapLets lets (f args))) = true := by
  induction hrel with
  | nil => exact ⟨rfl, rfl⟩
  | @cons arm d _ _ h1 _ ih =>
    rcases arm with ⟨p, b⟩
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, _⟩ := h1
    simp only [literalsBoundedArms, noInlinableInBoundedCallsArms, Bool.and_eq_true] at hlb hni
    have hrest := ih hlb.2 hni.2
    refine ⟨by simp only [List.map_cons, literalsBoundedArms, Bool.and_eq_true]
               exact ⟨literalsBounded_wrapLets_replace hlb.1 (fun h => hlbF args (literalsBounded_call_args h)), hrest.1⟩,
            by simp only [List.map_cons, noInlinableInBoundedCallsArms, Bool.and_eq_true]
               exact ⟨noInlinableInBoundedCalls_wrapLets_replace hni.1 (fun h => hniF args (noInlinableInBoundedCalls_call_args h)), hrest.2⟩⟩

mutual

theorem literalsBounded_hoistMatchTailCallM :
    ∀ {e : Expr} (c : Nat),
      literalsBounded e = true →
      noInlinableInBoundedCalls e = true →
      literalsBounded ((hoistMatchTailCallM e).run c).1 = true ∧
      noInlinableInBoundedCalls ((hoistMatchTailCallM e).run c).1 = true
  | .literal _, _, _, _ | .var _, _, _, _ | .global _ _, _, _, _ => ⟨rfl, rfl⟩
  | .control _ _, _, hlb, hni => ⟨hlb, hni⟩
  | .tuple xs, c, hlb, hni => by rw [hoistMatchTailCallM_run_tuple]; exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
  | .array xs, c, hlb, hni => by rw [hoistMatchTailCallM_run_array]; exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
  | .construct _ _ _ xs, c, hlb, hni => by rw [hoistMatchTailCallM_run_construct]; exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
  | .constructAs _ _ _ xs, c, hlb, hni => by rw [hoistMatchTailCallM_run_constructAs]; exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
  | .record _ xs, c, hlb, hni => by rw [hoistMatchTailCallM_run_record]; exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
  | .update _ xs, c, hlb, hni => by rw [hoistMatchTailCallM_run_update]; exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
  | .builtin _ xs, c, hlb, hni => by rw [hoistMatchTailCallM_run_builtin]; exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
  | .repeat x _, c, hlb, hni => by rw [hoistMatchTailCallM_run_repeat]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .index x _, c, hlb, hni => by rw [hoistMatchTailCallM_run_index]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .slice x _ _, c, hlb, hni => by rw [hoistMatchTailCallM_run_slice]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .member x _, c, hlb, hni => by rw [hoistMatchTailCallM_run_member]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .project x _, c, hlb, hni => by rw [hoistMatchTailCallM_run_project]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .store x, c, hlb, hni => by rw [hoistMatchTailCallM_run_store]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .load x, c, hlb, hni => by rw [hoistMatchTailCallM_run_load]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .hint _ x _, c, hlb, hni => by rw [hoistMatchTailCallM_run_hint]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .neg x, c, hlb, hni => by rw [hoistMatchTailCallM_run_neg]; exact literalsBounded_hoistMatchTailCallM c (e := x) hlb hni
  | .binary _ l r, c, hlb, hni => by
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true] at hlb hni
    rw [hoistMatchTailCallM_run_binary]
    have hl := literalsBounded_hoistMatchTailCallM c hlb.1 hni.1
    have hr := literalsBounded_hoistMatchTailCallM ((hoistMatchTailCallM l).run c).2 hlb.2 hni.2
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
    exact ⟨⟨hl.1, hr.1⟩, ⟨hl.2, hr.2⟩⟩
  | .letValue _ v b, c, hlb, hni => by
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true] at hlb hni
    rw [hoistMatchTailCallM_run_letValue]
    have hv := literalsBounded_hoistMatchTailCallM c hlb.1 hni.1
    have hb := literalsBounded_hoistMatchTailCallM ((hoistMatchTailCallM v).run c).2 hlb.2 hni.2
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
    exact ⟨⟨hv.1, hb.1⟩, ⟨hv.2, hb.2⟩⟩
  | .call nm targs xs, c, hlb, hni => by
    rw [hoistMatchTailCallM_run_call]
    cases targs with
    | none => exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
    | some ts =>
      cases ts with
      | cons _ _ => exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
      | nil =>
        cases xs with
        | nil => exact ⟨rfl, rfl⟩
        | cons x rest =>
          cases rest with
          | cons _ _ => exact literalsBoundedList_hoistMatchTailCallListM c hlb hni
          | nil =>
            rw [hoistMatchTailCallListM_run_cons, hoistMatchTailCallListM_run_nil]
            cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
            | true =>
              have hniX : noInlinableCalls x = true := by simpa [noInlinableInBoundedCalls, h1] using hni
              rw [hoistMatchTailCallM_of_noInlinableCalls c hniX]
              exact ⟨hlb, hni⟩
            | false =>
              cases h2 : (nm == "UInt32::from_field") with
              | true =>
                have hniX : noInlinableCalls x = true := by simpa [noInlinableInBoundedCalls, h1, h2] using hni
                rw [hoistMatchTailCallM_of_noInlinableCalls c hniX]
                exact ⟨hlb, hni⟩
              | false =>
                have hx := literalsBounded_hoistMatchTailCallM c
                  (by simpa [literalsBounded, h1, h2] using hlb)
                  (by simpa [noInlinableInBoundedCalls, h1, h2] using hni)
                simpa [literalsBounded, noInlinableInBoundedCalls, h1, h2] using hx
  | .matchValue s arms, c, hlb, hni => by
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true] at hlb hni
    have hs := literalsBounded_hoistMatchTailCallM c hlb.1 hni.1
    have ha := literalsBoundedArms_hoistMatchTailCallArmsM ((hoistMatchTailCallM s).run c).2 hlb.2 hni.2
    rcases hoistMatchTailCallM_run_matchValue_cases s arms c with
      hno | ⟨nm, args0, decomps, idx, hpeel, hcl, hres⟩ | ⟨nm, args0, decomps, hpeel, hcl, hres⟩
    · rw [hno]
      simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
      exact ⟨⟨hs.1, ha.1⟩, ⟨hs.2, ha.2⟩⟩
    · rw [hres]
      obtain ⟨hnmJ, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      obtain ⟨_, hinv⟩ := classifyHoistVarying_some hcl
      have har := boundedArms_hoist (fun args => args.getD idx (.literal 0))
        (fun _ h => literalsBoundedList_getD idx h)
        (fun _ h => noInlinableInBoundedCallsList_getD idx h) ha.1 ha.2 hrel
      have hatoms : ∀ e ∈ args0.set idx (.var (inlinePfx ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM s).run c).2).2 ++ "hc")),
          (∃ x, e = .var x) ∨ (∃ n, e = .literal n) := by
        intro e he
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
        have hk0 : k < args0.length := by simpa [List.length_set] using hk
        by_cases hki : k = idx
        · subst hki; rw [List.getElem_set_self] at hget; exact Or.inl ⟨_, hget.symm⟩
        · rw [List.getElem_set_ne (Ne.symm hki)] at hget; subst hget
          obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
          obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk0 hki) List.mem_cons_self
          rcases hkind with ⟨x, hx, _⟩ | ⟨n, hn⟩
          · exact Or.inl ⟨x, hx⟩
          · exact Or.inr ⟨n, hn⟩
      have hcall := literalsBoundedList_of_atoms hatoms
      simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
      exact ⟨⟨⟨hs.1, har.1⟩, literalsBounded_call_j hnmJ hcall.1⟩,
             ⟨⟨hs.2, har.2⟩, noInlinableInBoundedCalls_call_j hnmJ hcall.2⟩⟩
    · rw [hres]
      obtain ⟨hnmJ, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      have hinv := classifyHoistVarying_none hcl
      have har := boundedArms_hoist (fun _ => .literal 0)
        (fun _ _ => rfl) (fun _ _ => rfl) ha.1 ha.2 hrel
      have hatoms : ∀ e ∈ args0, (∃ x, e = .var x) ∨ (∃ n, e = .literal n) := by
        intro e he
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he; subst hget
        obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
        obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk) List.mem_cons_self
        rcases hkind with ⟨x, hx, _⟩ | ⟨n, hn⟩
        · exact Or.inl ⟨x, hx⟩
        · exact Or.inr ⟨n, hn⟩
      have hcall := literalsBoundedList_of_atoms hatoms
      simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
      exact ⟨⟨⟨hs.1, har.1⟩, literalsBounded_call_j hnmJ hcall.1⟩,
             ⟨⟨hs.2, har.2⟩, noInlinableInBoundedCalls_call_j hnmJ hcall.2⟩⟩
termination_by structural e _ _ _ => e

theorem literalsBoundedList_hoistMatchTailCallListM :
    ∀ {xs : List Expr} (c : Nat),
      literalsBoundedList xs = true →
      noInlinableInBoundedCallsList xs = true →
      literalsBoundedList ((hoistMatchTailCallListM xs).run c).1 = true ∧
      noInlinableInBoundedCallsList ((hoistMatchTailCallListM xs).run c).1 = true
  | [], _, _, _ => ⟨rfl, rfl⟩
  | x :: xs, c, hlb, hni => by
    simp only [literalsBoundedList, noInlinableInBoundedCallsList, Bool.and_eq_true] at hlb hni
    rw [hoistMatchTailCallListM_run_cons]
    have hx := literalsBounded_hoistMatchTailCallM c hlb.1 hni.1
    have hxs := literalsBoundedList_hoistMatchTailCallListM ((hoistMatchTailCallM x).run c).2 hlb.2 hni.2
    simp only [literalsBoundedList, noInlinableInBoundedCallsList, Bool.and_eq_true]
    exact ⟨⟨hx.1, hxs.1⟩, ⟨hx.2, hxs.2⟩⟩
termination_by structural xs _ _ _ => xs

theorem literalsBoundedArms_hoistMatchTailCallArmsM :
    ∀ {arms : List (Pat × Expr)} (c : Nat),
      literalsBoundedArms arms = true →
      noInlinableInBoundedCallsArms arms = true →
      literalsBoundedArms ((hoistMatchTailCallArmsM arms).run c).1 = true ∧
      noInlinableInBoundedCallsArms ((hoistMatchTailCallArmsM arms).run c).1 = true
  | [], _, _, _ => ⟨rfl, rfl⟩
  | (_, b) :: rest, c, hlb, hni => by
    simp only [literalsBoundedArms, noInlinableInBoundedCallsArms, Bool.and_eq_true] at hlb hni
    rw [hoistMatchTailCallArmsM_run_cons]
    have hb := literalsBounded_hoistMatchTailCallM c hlb.1 hni.1
    have hr := literalsBoundedArms_hoistMatchTailCallArmsM ((hoistMatchTailCallM b).run c).2 hlb.2 hni.2
    simp only [literalsBoundedArms, noInlinableInBoundedCallsArms, Bool.and_eq_true]
    exact ⟨⟨hb.1, hr.1⟩, ⟨hb.2, hr.2⟩⟩
termination_by structural arms _ _ _ => arms

end

/-! ## Part 7: Cleanliness Preservation & Depth-Preserving `EvalExprN`/`EvalExpr` Backward Simulation -/

private theorem isCleanList_getD :
    ∀ {xs : List Expr} (idx : Nat), isCleanList xs = true → isCleanExpr (xs.getD idx (.literal 0)) = true
  | [], _, _ => rfl
  | _ :: _, 0, h => (Bool.and_eq_true _ _ |>.mp h).1
  | _ :: _, idx + 1, h => isCleanList_getD idx (Bool.and_eq_true _ _ |>.mp h).2

private theorem isCleanExpr_wrapLets_replace :
    ∀ {lets : List (Pat × Expr)} {b1 b2 : Expr},
      isCleanExpr (wrapLets lets b1) = true →
      (isCleanExpr b1 = true → isCleanExpr b2 = true) →
      isCleanExpr (wrapLets lets b2) = true
  | [], _, _, h, hrep => hrep h
  | (_, _) :: _, _, _, h, hrep => by
    simp only [wrapLets, isCleanExpr, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, isCleanExpr_wrapLets_replace h.2 hrep⟩

private theorem isCleanArms_hoist_map {nm : String} {args0 : List Expr} (f : List Expr → Expr)
    (hf : ∀ args, isCleanList args = true → isCleanExpr (f args) = true)
    {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    (hcl : isCleanArms arms = true)
    (hrel : List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
      arms decomps) :
    isCleanArms (decomps.map fun (p, lets, args) => (p, wrapLets lets (f args))) = true := by
  induction hrel with
  | nil => rfl
  | @cons arm d _ _ h1 _ ih =>
    rcases arm with ⟨p, b⟩
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, _⟩ := h1
    simp only [isCleanArms, Bool.and_eq_true] at hcl
    simp only [List.map_cons, isCleanArms, Bool.and_eq_true]
    exact ⟨⟨hcl.1.1, isCleanExpr_wrapLets_replace hcl.1.2 (fun hb => hf args hb)⟩, ih hcl.2⟩

mutual

private theorem isCleanExpr_hoistMatchTailCallM :
    ∀ {e : Expr} (c : Nat), isCleanExpr e = true → isCleanExpr ((hoistMatchTailCallM e).run c).1 = true
  | .literal _, _, _ | .var _, _, _ => rfl
  | .global _ _, _, h | .control _ _, _, h => by simp [isCleanExpr] at h
  | .tuple xs, c, h => by rw [hoistMatchTailCallM_run_tuple]; exact isCleanList_hoistMatchTailCallListM c h
  | .array xs, c, h => by rw [hoistMatchTailCallM_run_array]; exact isCleanList_hoistMatchTailCallListM c h
  | .construct _ _ _ xs, c, h => by rw [hoistMatchTailCallM_run_construct]; exact isCleanList_hoistMatchTailCallListM c h
  | .constructAs _ _ _ xs, c, h => by rw [hoistMatchTailCallM_run_constructAs]; exact isCleanList_hoistMatchTailCallListM c h
  | .record _ xs, c, h => by rw [hoistMatchTailCallM_run_record]; exact isCleanList_hoistMatchTailCallListM c h
  | .update _ xs, c, h => by rw [hoistMatchTailCallM_run_update]; exact isCleanList_hoistMatchTailCallListM c h
  | .builtin _ xs, c, h => by rw [hoistMatchTailCallM_run_builtin]; exact isCleanList_hoistMatchTailCallListM c h
  | .call _ _ xs, c, h => by rw [hoistMatchTailCallM_run_call]; exact isCleanList_hoistMatchTailCallListM c h
  | .repeat x _, c, h => by rw [hoistMatchTailCallM_run_repeat]; exact isCleanExpr_hoistMatchTailCallM c h
  | .index x _, c, h => by rw [hoistMatchTailCallM_run_index]; exact isCleanExpr_hoistMatchTailCallM c h
  | .slice x _ _, c, h => by rw [hoistMatchTailCallM_run_slice]; exact isCleanExpr_hoistMatchTailCallM c h
  | .member x _, c, h => by rw [hoistMatchTailCallM_run_member]; exact isCleanExpr_hoistMatchTailCallM c h
  | .project x _, c, h => by rw [hoistMatchTailCallM_run_project]; exact isCleanExpr_hoistMatchTailCallM c h
  | .store x, c, h => by rw [hoistMatchTailCallM_run_store]; exact isCleanExpr_hoistMatchTailCallM c h
  | .load x, c, h => by rw [hoistMatchTailCallM_run_load]; exact isCleanExpr_hoistMatchTailCallM c h
  | .hint _ x _, c, h => by rw [hoistMatchTailCallM_run_hint]; exact isCleanExpr_hoistMatchTailCallM c h
  | .neg x, c, h => by rw [hoistMatchTailCallM_run_neg]; exact isCleanExpr_hoistMatchTailCallM c h
  | .binary _ l r, c, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    rw [hoistMatchTailCallM_run_binary]
    simp [isCleanExpr, isCleanExpr_hoistMatchTailCallM c h.1, isCleanExpr_hoistMatchTailCallM _ h.2]
  | .letValue p v b, c, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    rw [hoistMatchTailCallM_run_letValue]
    simp [isCleanExpr, h.1.1, isCleanExpr_hoistMatchTailCallM c h.1.2, isCleanExpr_hoistMatchTailCallM _ h.2]
  | .matchValue s arms, c, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    have hs := isCleanExpr_hoistMatchTailCallM c h.1
    have ha := isCleanArms_hoistMatchTailCallArmsM ((hoistMatchTailCallM s).run c).2 h.2
    rcases hoistMatchTailCallM_run_matchValue_cases s arms c with
      hno | ⟨nm, args0, decomps, idx, hpeel, hcl, hres⟩ | ⟨nm, args0, decomps, hpeel, hcl, hres⟩
    · rw [hno]; simp [isCleanExpr, hs, ha]
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      obtain ⟨_, hinv⟩ := classifyHoistVarying_some hcl
      have hcArms : isCleanArms (decomps.map fun (p, lets, args) => (p, wrapLets lets (args.getD idx (.literal 0)))) = true :=
        isCleanArms_hoist_map (fun args => args.getD idx (.literal 0))
          (fun _ hcl => isCleanList_getD idx hcl) ha hrel
      have hcCall : isCleanList (args0.set idx (.var (inlinePfx ((hoistMatchTailCallArmsM arms).run ((hoistMatchTailCallM s).run c).2).2 ++ "hc"))) = true := by
        rw [isCleanList_iff]
        intro e he
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
        have hk0 : k < args0.length := by simpa [List.length_set] using hk
        by_cases hki : k = idx
        · subst hki; rw [List.getElem_set_self] at hget; subst hget; rfl
        · rw [List.getElem_set_ne (Ne.symm hki)] at hget; subst hget
          obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
          obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk0 hki) List.mem_cons_self
          rcases hkind with ⟨_, hx, _⟩ | ⟨_, hn⟩
          · rw [hx]; rfl
          · rw [hn]; rfl
      simp only [isCleanExpr, isSimplePat, hs, hcArms, hcCall, Bool.and_self]
    · rw [hres]
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      have hinv := classifyHoistVarying_none hcl
      have hcArms : isCleanArms (decomps.map fun (p, lets, _) => (p, wrapLets lets (.literal 0))) = true :=
        isCleanArms_hoist_map (fun _ => .literal 0) (fun _ _ => rfl) ha hrel
      have hcCall : isCleanList args0 = true := by
        rw [isCleanList_iff]
        intro e he
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he; subst hget
        obtain ⟨p0, lets0, dtl, rfl⟩ := hhead
        obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk) List.mem_cons_self
        rcases hkind with ⟨_, hx, _⟩ | ⟨_, hn⟩
        · rw [hx]; rfl
        · rw [hn]; rfl
      simp only [isCleanExpr, isSimplePat, hs, hcArms, hcCall, Bool.and_self]
termination_by structural e _ _ => e

private theorem isCleanList_hoistMatchTailCallListM :
    ∀ {xs : List Expr} (c : Nat), isCleanList xs = true → isCleanList ((hoistMatchTailCallListM xs).run c).1 = true
  | [], _, _ => rfl
  | x :: xs, c, h => by
    simp only [isCleanList, Bool.and_eq_true] at h
    rw [hoistMatchTailCallListM_run_cons]
    simp [isCleanList, isCleanExpr_hoistMatchTailCallM c h.1, isCleanList_hoistMatchTailCallListM _ h.2]
termination_by structural xs _ _ => xs

private theorem isCleanArms_hoistMatchTailCallArmsM :
    ∀ {arms : List (Pat × Expr)} (c : Nat), isCleanArms arms = true → isCleanArms ((hoistMatchTailCallArmsM arms).run c).1 = true
  | [], _, _ => rfl
  | (p, b) :: rest, c, h => by
    simp only [isCleanArms, Bool.and_eq_true] at h
    rw [hoistMatchTailCallArmsM_run_cons]
    simp [isCleanArms, h.1.1, isCleanExpr_hoistMatchTailCallM c h.1.2, isCleanArms_hoistMatchTailCallArmsM _ h.2]
termination_by structural arms _ _ => arms

end

section EvalHoist

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalArgsN_append {world : World F} {D : Nat} {locals : Environment F Nat} :
    ∀ {es1 es2 : List (Aiur.Generic.Expr F)} {h1 h2 h3 : Heap F} {vs1 vs2 : List (SourceValue F)},
      EvalArgsN world D [] locals es1 h1 vs1 h2 →
      EvalArgsN world D [] locals es2 h2 vs2 h3 →
      EvalArgsN world D [] locals (es1 ++ es2) h1 (vs1 ++ vs2) h3
  | [], _, _, _, _, _, _, .nil, ev2 => ev2
  | _ :: _, _, _, _, _, _, _, .cons hd tl, ev2 => .cons hd (evalArgsN_append tl ev2)

private theorem evalArgsN_append_inv {world : World F} {D : Nat} {locals : Environment F Nat} :
    ∀ {es1 es2 : List (Aiur.Generic.Expr F)} {h1 h3 : Heap F} {vs : List (SourceValue F)},
      EvalArgsN world D [] locals (es1 ++ es2) h1 vs h3 →
      ∃ vs1 vs2 h2, vs = vs1 ++ vs2 ∧
        EvalArgsN world D [] locals es1 h1 vs1 h2 ∧
        EvalArgsN world D [] locals es2 h2 vs2 h3
  | [], _, _, _, vs, ev => ⟨[], vs, _, rfl, .nil, ev⟩
  | _ :: _, _, _, _, _, .cons hd tl => by
    obtain ⟨vs1, vs2, h2, rfl, ev1, ev2⟩ := evalArgsN_append_inv tl
    exact ⟨_ :: vs1, vs2, h2, rfl, .cons hd ev1, ev2⟩

private theorem evalArgsN_pure_atoms {world : World F} {D : Nat}
    {loc1 loc2 : Environment F Nat} :
    ∀ {xs : List Expr} {h1 h2 : Heap F} {vs : List (SourceValue F)},
      (∀ e ∈ xs,
        (∃ x, e = .var x ∧ loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) ∨
        (∃ n, e = .literal n)) →
      EvalArgsN world D [] loc1 (xs.map (qualifyExprF F)) h1 vs h2 →
      h2 = h1 ∧ ∀ h0, EvalArgsN world D [] loc2 (xs.map (qualifyExprF F)) h0 vs h0
  | [], h1, _, _, _, .nil => ⟨rfl, fun _ => .nil⟩
  | x :: tl, h1, h2, vs, hall, ev => by
    simp only [List.map_cons] at ev
    cases ev with | cons evH evT =>
      rename_i v hm vsT
      have htl := evalArgsN_pure_atoms (fun e he => hall e (List.mem_cons_of_mem _ he)) evT
      rcases hall x List.mem_cons_self with ⟨nm, rfl, hfind⟩ | ⟨n, rfl⟩
      · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evH
        cases evH with | var hl =>
          refine ⟨htl.1, fun h0 => ?_⟩
          simp only [List.map_cons, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          exact .cons (.var (hfind.symm.trans hl)) (htl.2 h0)
      · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evH
        cases evH
        refine ⟨htl.1, fun h0 => ?_⟩
        simp only [List.map_cons, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact .cons .literal (htl.2 h0)

private theorem isCleanExpr_wrapLets_inv :
    ∀ {lets : List (Pat × Expr)} {body : Expr},
      isCleanExpr (wrapLets lets body) = true →
      (∀ lx ∈ lets, isSimplePat lx.1 = true) ∧ isCleanExpr body = true
  | [], _, h => ⟨(fun _ hm => by cases hm), h⟩
  | (_, _) :: _, _, h => by
    simp only [wrapLets, isCleanExpr, Bool.and_eq_true] at h
    have hr := isCleanExpr_wrapLets_inv h.2
    refine ⟨fun lx hm => ?_, hr.2⟩
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1.1
    · exact hr.1 lx htl

private theorem evalExprN_wrapLets_inv {world : World F} {D : Nat} :
    ∀ {lets : List (Pat × Expr)} {locals : Environment F Nat} {b1 : Expr}
      {h h1 : Heap F} {v1 : SourceValue F},
      (∀ lx ∈ lets, isSimplePat lx.1 = true) →
      EvalExprN world D [] locals (qualifyExprF F (wrapLets lets b1)) h v1 h1 →
      ∃ bs_lets h_lets,
        (∀ x, x ∈ bs_lets.map Prod.fst ↔ x ∈ lets.flatMap (fun lx => patBoundVars lx.1)) ∧
        EvalExprN world D [] (bs_lets ++ locals) (qualifyExprF F b1) h_lets v1 h1 ∧
        (∀ b2 r h',
          EvalExprN world D [] (bs_lets ++ locals) (qualifyExprF F b2) h_lets r h' →
          EvalExprN world D [] locals (qualifyExprF F (wrapLets lets b2)) h r h')
  | [], locals, b1, h, h1, v1, _, ev =>
    ⟨[], h, by simp, ev, fun _ _ _ ev2 => ev2⟩
  | (p, x) :: rest, locals, b1, h, h1, v1, hsp, ev => by
    simp only [wrapLets] at ev
    rw [qualifyExprF_letValue] at ev
    cases ev with | letValue evX hm evB =>
      rename_i input hmHeap bsP
      have hnamesP : bsP.map Prod.fst = patBoundVars p :=
        matchPattern_names_of_simple (hsp (p, x) List.mem_cons_self) hm
      obtain ⟨bsR, hLets, hdomR, evTail, hrewrapR⟩ :=
        evalExprN_wrapLets_inv (fun lx hlx => hsp lx (List.mem_cons_of_mem _ hlx)) evB
      refine ⟨bsR ++ bsP, hLets, fun z => ?_, by simpa [List.append_assoc] using evTail,
        fun b2 r h' ev2 => ?_⟩
      · simp only [List.map_append, List.mem_append, List.flatMap_cons, hdomR, hnamesP]
        exact or_comm
      · simp only [wrapLets]
        rw [qualifyExprF_letValue]
        exact .letValue evX hm (hrewrapR b2 r h' (by simpa [List.append_assoc] using ev2))

private theorem selectArm_hoist_map {world : World F} {h : Heap F}
    {nm : String} {args0 : List Expr} (f : List Expr → Expr)
    {arms : List (Pat × Expr)} {decomps : List (Pat × List (Pat × Expr) × List Expr)}
    {sv : SourceValue F} {bs : Environment F Nat} {branch' : Aiur.Generic.Expr F}
    (hrel : List.Forall₂ (fun arm d =>
      arm.1 = d.1 ∧ arm.2 = wrapLets d.2.1 (.call nm (some []) d.2.2) ∧ d.2.2.length = args0.length)
      arms decomps)
    (hsel : SourceSemantics.selectArm world [] h sv
      ((decomps.map fun (p, lets, args) => (p, wrapLets lets (f args))).map
        fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) = .ok (some (bs, branch'))) :
    ∃ p lets args, (p, lets, args) ∈ decomps ∧
      (p, wrapLets lets (.call nm (some []) args)) ∈ arms ∧
      args.length = args0.length ∧
      branch' = qualifyExprF F (wrapLets lets (f args)) ∧
      world.matchPattern [] h (qualifyPatF F p) sv = .ok (some bs) ∧
      SourceSemantics.selectArm world [] h sv
        (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        .ok (some (bs, qualifyExprF F (wrapLets lets (.call nm (some []) args)))) := by
  induction hrel with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | @cons arm d _ _ h1 _ ih =>
    rcases arm with ⟨p, b⟩
    rcases d with ⟨p', lets, args⟩
    dsimp only at h1
    obtain ⟨rfl, rfl, hlen⟩ := h1
    simp only [List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    cases hm : world.matchPattern [] h (qualifyPatF F p) sv with
    | error err => simp [hm, bind, Except.bind] at hsel
    | ok opt =>
      cases opt with
      | none =>
        simp only [hm, bind, Except.bind] at hsel ⊢
        obtain ⟨p1, l1, a1, hmD, hmA, hlen1, hbr, hm1, hsel1⟩ := ih hsel
        exact ⟨p1, l1, a1, List.mem_cons_of_mem _ hmD, List.mem_cons_of_mem _ hmA,
          hlen1, hbr, hm1, hsel1⟩
      | some bs0 =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq, Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, lets, args, List.mem_cons_self, List.mem_cons_self, hlen, rfl, hm, ⟨rfl, rfl⟩⟩

private theorem selectArm_hoistArmsM {world : World F} {h : Heap F} :
    ∀ {arms : List (Pat × Expr)} (c : Nat) {sv : SourceValue F} {bs : Environment F Nat}
      {branch' : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h sv
        (((hoistMatchTailCallArmsM arms).run c).1.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        .ok (some (bs, branch')) →
      ∃ p b c_b, (p, b) ∈ arms ∧ c ≤ c_b ∧
        branch' = qualifyExprF F ((hoistMatchTailCallM b).run c_b).1 ∧
        world.matchPattern [] h (qualifyPatF F p) sv = .ok (some bs) ∧
        SourceSemantics.selectArm world [] h sv
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F b))
  | [], _, _, _, _, hsel => by
    simp [hoistMatchTailCallArmsM_run_nil, SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, c, sv, bs, branch', hsel => by
    rw [hoistMatchTailCallArmsM_run_cons] at hsel
    simp only [List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    cases hm : world.matchPattern [] h (qualifyPatF F p) sv with
    | error err => simp [hm, bind, Except.bind] at hsel
    | ok opt =>
      cases opt with
      | none =>
        simp only [hm, bind, Except.bind] at hsel ⊢
        obtain ⟨p0, b0, cb, hmem, hle, hbr, hm0, hsel0⟩ :=
          selectArm_hoistArmsM (c := ((hoistMatchTailCallM b).run c).2) hsel
        exact ⟨p0, b0, cb, List.mem_cons_of_mem _ hmem,
          Nat.le_trans (hoistMatchTailCallM_vars b c).1 hle, hbr, hm0, hsel0⟩
      | some bs0 =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq, Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, c, List.mem_cons_self, Nat.le_refl c, rfl, hm, ⟨rfl, rfl⟩⟩

private theorem list_take_eq_of_getElem {α : Type} {xs ys : List α} {n : Nat}
    (hlen : xs.length = ys.length)
    (heq : ∀ k (hkx : k < xs.length) (hky : k < ys.length), k < n → xs[k] = ys[k]) :
    xs.take n = ys.take n := by
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hiX : i < xs.length := by simp at h1; omega
  have hiY : i < ys.length := by simp at h2; omega
  have hiN : i < n := by simp at h1; omega
  simp only [List.getElem_take]
  exact heq i hiX hiY hiN

private theorem list_drop_eq_of_getElem {α : Type} {xs ys : List α} {n : Nat}
    (hlen : xs.length = ys.length)
    (heq : ∀ k (hkx : k < xs.length) (hky : k < ys.length), n ≤ k → xs[k] = ys[k]) :
    xs.drop n = ys.drop n := by
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hiX : n + i < xs.length := by simp at h1; omega
  have hiY : n + i < ys.length := by simp at h2; omega
  simp only [List.getElem_drop]
  exact heq (n + i) hiX hiY (Nat.le_add_right n i)

private theorem list_set_split {α : Type} {xs : List α} {idx : Nat} (hidx : idx < xs.length) (v : α) :
    xs.set idx v = xs.take idx ++ [v] ++ xs.drop (idx + 1) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < xs.length := by simpa [List.length_set] using h1
  by_cases hlt : i < idx
  · have hlt1 : i < (xs.take idx).length := by simp; omega
    simp [List.getElem_set_ne (show idx ≠ i by omega), List.append_assoc,
      List.getElem_append_left hlt1]
  · by_cases heq : i = idx
    · subst heq
      have hge1 : (xs.take i).length ≤ i := by simp
      have hlt2 : i < (xs.take i ++ [v]).length := by simp; omega
      rw [List.getElem_set_self, List.getElem_append_left hlt2, List.getElem_append_right hge1]
      simp [Nat.min_eq_left (Nat.le_of_lt hidx)]
    · have hge1 : (xs.take idx ++ [v]).length ≤ i := by simp; omega
      rw [List.getElem_set_ne (show idx ≠ i by omega), List.getElem_append_right hge1, List.getElem_drop]
      congr 1; simp; omega

private theorem list_split_at {α : Type} {xs : List α} {idx : Nat} (hidx : idx < xs.length) :
    xs = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) := by
  have h := list_set_split hidx xs[idx]
  simp only [List.set_getElem_self] at h
  exact h

omit [DecidableEq F] in
private theorem map_qualifyExprF_eq (xs : List Expr) :
    xs.map (qualifyExprF F) = (xs.map qualifyExpr).map (Aiur.Generic.Expr.map Nat.cast) := by
  rw [List.map_map]; rfl

omit [DecidableEq F] in
private theorem map_qualifyArmsF_eq (arms : List (Pat × Expr)) :
    (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
      (arms.map fun arm => (qualifyPat arm.1, qualifyExpr arm.2)).map
        (fun arm => (arm.1.map Nat.cast, arm.2.map Nat.cast)) := by
  rw [List.map_map]; rfl

omit [DecidableEq F] in
private theorem qualifyExprF_call_eq (nm : String) (ta : Option (List Lower.Ty)) (xs : List Expr) :
    qualifyExprF F (.call nm ta xs) =
      .call (qualifyName nm) (ta.map (·.map Lower.qualifyTy)) (xs.map (qualifyExprF F)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF_eq]

omit [DecidableEq F] in
private theorem qualifyExprF_matchValue_eq (s : Expr) (arms : List (Pat × Expr)) :
    qualifyExprF F (.matchValue s arms) =
      .matchValue (qualifyExprF F s) (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  rw [← map_qualifyArmsF_eq]; rfl

mutual

/-- **Exact Depth-Preserving Backward Soundness for `hoistMatchTailCallM`:**
Every `EvalExprN world D` derivation on `(hoistMatchTailCallM e).run c` lifts backward to
`EvalExprN world D` (identical depth `D`!) on `e` in the same world! -/
theorem evalExprN_hoistMatchTailCallM_backward {world : World F} {D : Nat} :
    ∀ {locals : Environment F Nat} {e : Expr} (c : Nat) {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      ExprNoPrefixGe c e →
      EvalExprN world D [] locals (qualifyExprF F ((hoistMatchTailCallM e).run c).1) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, .literal _, _, _, _, _, _, _, ev => ev
  | _, .var _, _, _, _, _, _, _, ev => ev
  | _, .global _ _, _, _, _, _, hc, _, _ | _, .control _ _, _, _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | _, .tuple xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_tuple] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [← map_qualifyExprF_eq] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs)
  | _, .array xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_array] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [← map_qualifyExprF_eq] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs)
  | _, .construct _ _ _ xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_construct] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [← map_qualifyExprF_eq] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs)
  | _, .constructAs _ _ _ xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_constructAs] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [← map_qualifyExprF_eq] at ev ⊢
    cases ev with | constructAs evs =>
      exact .constructAs (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs)
  | _, .record _ xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_record] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [← map_qualifyExprF_eq] at ev ⊢
    cases ev with | record evs =>
      exact .record (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs)
  | _, .update _ xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_update] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [← map_qualifyExprF_eq] at ev ⊢
    cases ev with | update evs hu =>
      exact .update (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs) hu
  | _, .builtin _ xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_builtin] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [← map_qualifyExprF_eq] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs) ha
  | _, .call _ _ xs, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_call] at ev
    rw [qualifyExprF_call_eq] at ev ⊢
    cases ev with | call hlt evs hfn =>
      exact .call hlt (evalArgsN_hoistMatchTailCallListM_backward c hc hnp evs) hfn
  | _, .repeat x _, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_repeat] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_hoistMatchTailCallM_backward c hc hnp item)
  | _, .index x _, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_index] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_hoistMatchTailCallM_backward c hc hnp item) hp
  | _, .slice x _ _, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_slice] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_hoistMatchTailCallM_backward c hc hnp item) hs
  | _, .member x _, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_member] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hm =>
      exact .member (evalExprN_hoistMatchTailCallM_backward c hc hnp item) hm
  | _, .project x _, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_project] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_hoistMatchTailCallM_backward c hc hnp item) hp
  | _, .store x, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_store] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_hoistMatchTailCallM_backward c hc hnp item)
  | _, .load x, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_load] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_hoistMatchTailCallM_backward c hc hnp item) hl
  | _, .hint _ x _, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_hint] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_hoistMatchTailCallM_backward c (e := x) hc hnp item) ht
  | _, .neg x, c, _, _, _, hc, hnp, ev => by
    rw [hoistMatchTailCallM_run_neg] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_hoistMatchTailCallM_backward c hc hnp item) hop
  | _, .binary _ l r, c, _, _, _, hc, hnp, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    have hle := (hoistMatchTailCallM_vars l c).1
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((hoistMatchTailCallM l).run c).2 r :=
      ExprNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    rw [hoistMatchTailCallM_run_binary] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      exact .binary (evalExprN_hoistMatchTailCallM_backward c hc.1 hnpL evL)
        (evalExprN_hoistMatchTailCallM_backward _ hc.2 hnpR evR) hop
  | _, .letValue _ v b, c, _, _, _, hc, hnp, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    have hle := (hoistMatchTailCallM_vars v c).1
    rw [hoistMatchTailCallM_run_letValue] at ev
    rw [qualifyExprF_letValue] at ev ⊢
    cases ev with | letValue evX hm evB =>
      exact .letValue
        (evalExprN_hoistMatchTailCallM_backward c hc.1.2 (exprNoPrefixGe_letValue_rhs hnp) evX) hm
        (evalExprN_hoistMatchTailCallM_backward _ hc.2 ((exprNoPrefixGe_letValue_body hnp).mono hle) evB)
  | locals, .matchValue scrut arms, c, h, h', r, hc, hnp, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    have hsV := hoistMatchTailCallM_vars scrut c
    have haV := hoistMatchTailCallArmsM_vars arms ((hoistMatchTailCallM scrut).run c).2
    let scrut' := ((hoistMatchTailCallM scrut).run c).1
    let c1 := ((hoistMatchTailCallM scrut).run c).2
    let arms' := ((hoistMatchTailCallArmsM arms).run c1).1
    let c2 := ((hoistMatchTailCallArmsM arms).run c1).2
    have hliftMatch :
        EvalExprN world D [] locals (qualifyExprF F (.matchValue scrut' arms')) h r h' →
        EvalExprN world D [] locals (qualifyExprF F (.matchValue scrut arms)) h r h' := by
      intro evM
      rw [qualifyExprF_matchValue_eq] at evM ⊢
      cases evM with | matchValue evS hsel evB =>
        have evSOrig := evalExprN_hoistMatchTailCallM_backward c hc.1 (exprNoPrefixGe_matchValue_scrut hnp) evS
        obtain ⟨p, b, cb, hmem, hleCb, rfl, _, hselOrig⟩ := selectArm_hoistArmsM c1 hsel
        have hcB : isCleanExpr b = true := (isCleanArms_iff.mp hc.2 (p, b) hmem).2
        have hnpB := (armsNoPrefixGe_mem (armsNoPrefixGe_matchValue hnp) hmem).mono (Nat.le_trans hsV.1 hleCb)
        exact .matchValue evSOrig hselOrig (evalExprN_hoistMatchTailCallM_backward cb hcB hnpB evB)
    rcases hoistMatchTailCallM_run_matchValue_cases scrut arms c with
      hno | ⟨nm, args0, decomps, idx, hpeel, hcl, hres⟩ | ⟨nm, args0, decomps, hpeel, hcl, hres⟩
    · rw [hno] at ev; exact hliftMatch ev
    · -- Case 1: 1-varying-arg hoist
      rw [hres] at ev
      apply hliftMatch
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      obtain ⟨hidx, hinv⟩ := classifyHoistVarying_some hcl
      rw [qualifyExprF_letValue] at ev
      cases ev with | letValue evMatch hmBind evCall =>
        rename_i val h1 bsBind
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
        subst hmBind
        simp only [List.singleton_append] at evCall
        rw [qualifyExprF_matchValue_eq] at evMatch
        cases evMatch with | matchValue evS hselNew evArmNew =>
          rename_i sv h_s bsArm branchNew
          obtain ⟨p, lets, args, hmD, hmArms', hlenA, rfl, hmPat, hselArms'⟩ :=
            selectArm_hoist_map (fun a => a.getD idx (.literal 0)) hrel hselNew
          have hcArms' := isCleanArms_hoistMatchTailCallArmsM c1 hc.2
          have hcArm : isSimplePat p = true ∧ isCleanExpr (wrapLets lets (.call nm (some []) args)) = true :=
            isCleanArms_iff.mp hcArms' (p, wrapLets lets (.call nm (some []) args)) hmArms'
          have hspLets := (isCleanExpr_wrapLets_inv hcArm.2).1
          have hnamesPat : bsArm.map Prod.fst = patBoundVars p :=
            matchPattern_names_of_simple hcArm.1 hmPat
          obtain ⟨bsLets, hLets, hdomLets, evIdx, hrewrapLets⟩ :=
            evalExprN_wrapLets_inv hspLets evArmNew
          have hidxA : idx < args.length := hlenA.symm ▸ hidx
          have hgetIdx : args.getD idx (.literal 0) = args[idx] := by
            simp [List.getD, List.getElem?_eq_getElem hidxA]
          rw [hgetIdx] at evIdx
          rw [qualifyExprF_call_eq] at evCall
          cases evCall with | call hlt evCallArgs evFn =>
            rename_i vs h2
            let v := inlinePfx c2 ++ "hc"
            have hinvAtom : ∀ k (hk0 : k < args0.length), k ≠ idx →
                (∃ x, args0[k] = .var x ∧
                  (((v, val) :: locals).find? (·.1 == x)) =
                  ((bsLets ++ bsArm ++ locals).find? (·.1 == x))) ∨
                (∃ n, args0[k] = .literal n) := by
              intro k hk0 hki
              obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk0 hki) hmD
              rcases hkind with ⟨x, hx, hnotArm⟩ | ⟨n, hn⟩
              · left
                refine ⟨x, hx, ?_⟩
                have hfreeA' : hasFreeVarArms x arms' = true :=
                  hasFreeVar_arms_of_invariant hhead hrel hk0 (hinv k hk0 hki) (by rw [hx]; simp [hasFreeVar])
                have hfreeOrig : hasFreeVar x (.matchValue scrut arms) = true := by
                  simp only [hasFreeVar, Bool.or_eq_true]
                  exact Or.inr (haV.2.1 x hfreeA')
                have hneV : x ≠ v :=
                  ne_inlinePfx_of_noPrefixGe (hnp.1 x hfreeOrig) (Nat.le_trans hsV.1 haV.1) "hc"
                simp only [armPeeledBoundVars, List.mem_append, not_or] at hnotArm
                have hnotBs : x ∉ (bsLets ++ bsArm).map Prod.fst := by
                  rw [List.map_append, List.mem_append, hdomLets, hnamesPat]; tauto
                simp only [List.find?_cons, beq_false_of_ne (Ne.symm hneV)]
                rw [find?_append_of_not_mem_poly hnotBs]
              · exact Or.inr ⟨n, hn⟩
            have htakeEq : args.take idx = args0.take idx :=
              list_take_eq_of_getElem hlenA fun k hkA hk0 hltK => by
                have hg := (isInvariantHoistArg_spec (hinv k hk0 (by omega)) hmD).1
                rw [List.getElem?_eq_getElem hkA, Option.some.injEq] at hg
                exact hg
            have hdropEq : args.drop (idx + 1) = args0.drop (idx + 1) :=
              list_drop_eq_of_getElem hlenA fun k hkA hk0 hgeK => by
                have hg := (isInvariantHoistArg_spec (hinv k hk0 (by omega)) hmD).1
                rw [List.getElem?_eq_getElem hkA, Option.some.injEq] at hg
                exact hg
            have hcallSplit := list_set_split hidx (.var v)
            rw [hcallSplit, List.map_append, List.map_append] at evCallArgs
            obtain ⟨vs12, vs3, h12, rfl, ev12, ev3⟩ := evalArgsN_append_inv evCallArgs
            obtain ⟨vs1, vs2, h11, rfl, ev1, ev2⟩ := evalArgsN_append_inv ev12
            have hatomTake : ∀ e ∈ args0.take idx,
                (∃ x, e = .var x ∧ ((v, val) :: locals).find? (·.1 == x) =
                  ((bsLets ++ bsArm ++ locals).find? (·.1 == x))) ∨
                (∃ n, e = .literal n) := by
              intro e he
              obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
              have hk0 : k < args0.length := by simp at hk; omega
              have hltK : k < idx := by simp at hk; omega
              simp only [List.getElem_take] at hget; subst hget
              exact hinvAtom k hk0 (by omega)
            have hatomDrop : ∀ e ∈ args0.drop (idx + 1),
                (∃ x, e = .var x ∧ ((v, val) :: locals).find? (·.1 == x) =
                  ((bsLets ++ bsArm ++ locals).find? (·.1 == x))) ∨
                (∃ n, e = .literal n) := by
              intro e he
              obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
              have hk0 : idx + 1 + k < args0.length := by simp at hk; omega
              simp only [List.getElem_drop] at hget; subst hget
              exact hinvAtom (idx + 1 + k) hk0 (by omega)
            obtain ⟨heq1, ev1New⟩ := evalArgsN_pure_atoms hatomTake ev1
            rw [heq1] at ev2
            simp only [List.map_cons, List.map_nil, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev2
            cases ev2 with | cons evV evNil =>
              cases evNil
              cases evV with | var hlV =>
                dsimp only [v, c2, c1] at hlV
                simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlV
                obtain ⟨_, rfl⟩ := hlV
                obtain ⟨heq3, ev3New⟩ := evalArgsN_pure_atoms hatomDrop ev3
                rw [heq3] at evFn
                have evArgsNew : EvalArgsN world D [] (bsLets ++ bsArm ++ locals)
                    (args.map (qualifyExprF F)) hLets (vs1 ++ [val] ++ vs3) h1 := by
                  rw [list_split_at hidxA, htakeEq, hdropEq, List.map_append, List.map_append]
                  refine evalArgsN_append (evalArgsN_append (ev1New hLets) ?_) (ev3New h1)
                  simp only [List.map_cons, List.map_nil]
                  exact .cons (by simpa [List.append_assoc] using evIdx) .nil
                have evCallNew : EvalExprN world D [] (bsLets ++ bsArm ++ locals)
                    (qualifyExprF F (.call nm (some []) args)) hLets r h' := by
                  rw [qualifyExprF_call_eq]
                  exact .call hlt evArgsNew evFn
                have evArmOrig : EvalExprN world D [] (bsArm ++ locals)
                    (qualifyExprF F (wrapLets lets (.call nm (some []) args))) h_s r h' :=
                  hrewrapLets (.call nm (some []) args) r h' (by simpa [List.append_assoc] using evCallNew)
                rw [qualifyExprF_matchValue_eq]
                exact .matchValue evS hselArms' evArmOrig
    · -- Case 2: 0-varying-arg hoist
      rw [hres] at ev
      apply hliftMatch
      obtain ⟨_, _, hhead, hrel⟩ := peelAllArms_spec hpeel
      have hinv := classifyHoistVarying_none hcl
      rw [qualifyExprF_letValue] at ev
      cases ev with | letValue evMatch hmWild evCall =>
        rename_i val h1 bsWild
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmWild
        subst hmWild
        simp only [List.nil_append] at evCall
        rw [qualifyExprF_matchValue_eq] at evMatch
        cases evMatch with | matchValue evS hselNew evArmNew =>
          rename_i sv h_s bsArm branchNew
          obtain ⟨p, lets, args, hmD, hmArms', hlenA, rfl, hmPat, hselArms'⟩ :=
            selectArm_hoist_map (fun _ => .literal 0) hrel hselNew
          have hcArms' := isCleanArms_hoistMatchTailCallArmsM c1 hc.2
          have hcArm : isSimplePat p = true ∧ isCleanExpr (wrapLets lets (.call nm (some []) args)) = true :=
            isCleanArms_iff.mp hcArms' (p, wrapLets lets (.call nm (some []) args)) hmArms'
          have hspLets := (isCleanExpr_wrapLets_inv hcArm.2).1
          have hnamesPat : bsArm.map Prod.fst = patBoundVars p :=
            matchPattern_names_of_simple hcArm.1 hmPat
          obtain ⟨bsLets, hLets, hdomLets, evLit0, hrewrapLets⟩ :=
            evalExprN_wrapLets_inv hspLets evArmNew
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evLit0
          cases evLit0
          rw [qualifyExprF_call_eq] at evCall
          cases evCall with | call hlt evCallArgs evFn =>
            have hargsEq : args = args0 :=
              List.ext_getElem hlenA fun k hkA hk0 => by
                have hg := (isInvariantHoistArg_spec (hinv k hk0) hmD).1
                rw [List.getElem?_eq_getElem hkA, Option.some.injEq] at hg
                exact hg
            have hatomAll : ∀ e ∈ args0,
                (∃ x, e = .var x ∧ locals.find? (·.1 == x) =
                  ((bsLets ++ bsArm ++ locals).find? (·.1 == x))) ∨
                (∃ n, e = .literal n) := by
              intro e he
              obtain ⟨k, hk0, hget⟩ := List.mem_iff_getElem.mp he; subst hget
              obtain ⟨_, hkind⟩ := isInvariantHoistArg_spec (hinv k hk0) hmD
              rcases hkind with ⟨x, hx, hnotArm⟩ | ⟨n, hn⟩
              · left
                refine ⟨x, hx, ?_⟩
                simp only [armPeeledBoundVars, List.mem_append, not_or] at hnotArm
                have hnotBs : x ∉ (bsLets ++ bsArm).map Prod.fst := by
                  rw [List.map_append, List.mem_append, hdomLets, hnamesPat]; tauto
                rw [find?_append_of_not_mem_poly hnotBs]
              · exact Or.inr ⟨n, hn⟩
            obtain ⟨heqH, evArgsNew⟩ := evalArgsN_pure_atoms hatomAll evCallArgs
            rw [heqH] at evFn
            have evCallNew : EvalExprN world D [] (bsLets ++ bsArm ++ locals)
                (qualifyExprF F (.call nm (some []) args)) h1 r h' := by
              rw [hargsEq, qualifyExprF_call_eq]
              exact .call hlt (evArgsNew h1) evFn
            have evArmOrig : EvalExprN world D [] (bsArm ++ locals)
                (qualifyExprF F (wrapLets lets (.call nm (some []) args))) h_s r h' :=
              hrewrapLets (.call nm (some []) args) r h' (by simpa [List.append_assoc] using evCallNew)
            rw [qualifyExprF_matchValue_eq]
            exact .matchValue evS hselArms' evArmOrig
termination_by _ e _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_hoistMatchTailCallListM_backward {world : World F} {D : Nat} :
    ∀ {locals : Environment F Nat} {xs : List Expr} (c : Nat) {h h' : Heap F}
      {vs : List (SourceValue F)},
      isCleanList xs = true →
      ListNoPrefixGe c xs →
      EvalArgsN world D [] locals (((hoistMatchTailCallListM xs).run c).1.map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, [], _, _, _, _, _, _, ev => by cases ev; exact .nil
  | _, x :: xs, c, _, _, _, hc, hnp, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    have hle := (hoistMatchTailCallM_vars x c).1
    have hnpH : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpT : ListNoPrefixGe ((hoistMatchTailCallM x).run c).2 xs :=
      ListNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    rw [hoistMatchTailCallListM_run_cons] at ev
    simp only [List.map_cons] at ev ⊢
    cases ev with | cons evH evT =>
      exact .cons (evalExprN_hoistMatchTailCallM_backward c hc.1 hnpH evH)
        (evalArgsN_hoistMatchTailCallListM_backward _ hc.2 hnpT evT)
termination_by _ xs _ _ _ _ _ _ _ => sizeOf xs

end

/-- Unbounded `EvalExpr` backward soundness for `hoistMatchTailCallM`, immediately derived
from the exact depth-preserving `EvalExprN` theorem! -/
theorem evalExpr_hoistMatchTailCallM_backward {world : World F}
    {locals : Environment F Nat} {e : Expr} (c : Nat) {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanExpr e = true) (hnp : ExprNoPrefixGe c e)
    (ev : EvalExpr world [] locals (qualifyExprF F ((hoistMatchTailCallM e).run c).1) h r h') :
    EvalExpr world [] locals (qualifyExprF F e) h r h' := by
  obtain ⟨D, evN⟩ := EvalExprN.ofEvalExpr ev
  exact (evalExprN_hoistMatchTailCallM_backward c hc hnp evN).toEvalExpr

end EvalHoist

end HoistProof

end IxCC.AiurBackend.InlineFuseProof
