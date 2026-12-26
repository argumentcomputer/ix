import IxCCAiur.InlineFuseDriverCore
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseDriverBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv evalExprN_call_inv)
open IxCC.AiurBackend.World
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof

open private evalExprN_call3_inv evalExprN_array4_inv evalExprN_index_inv
  evalExprN_let_tuple2_wild_inv evalExprN_let_bind_qual_inv
  evalExprN_localsAgree_clean qualifyExprF_letValue' matchPattern_bind_ok' from IxCCAiur.InlineFuseDriverCore

section BoundedInlineFuse

variable {F : Type} [Field F] [DecidableEq F]

section ExtraSigsBridge

variable {extra : ExtraSigs}

/-! ### Part 5C: Passes 1 & 2 (`foldConstU32OfField` & `flattenLets`) at `EvalExprN` -/

private theorem foldConstU32OfFieldArms_eq_map' (arms : List (Lower.Pat × Lower.Expr)) :
    foldConstU32OfFieldArms arms = arms.map fun arm => (arm.1, foldConstU32OfField arm.2) := by
  induction arms with
  | nil => rfl
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [foldConstU32OfFieldArms, ih]

mutual

private theorem evalExprN_foldConstU32OfField_backward {world : World F} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) :
    ∀ {e : Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      EvalExprN world D [] locals (qualifyExprF F (foldConstU32OfField e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | .literal _, _, _, _, _, ev | .var _, _, _, _, _, ev
  | .global _ _, _, _, _, _, ev | .control _ _, _, _, _, _, ev => ev
  | .tuple xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .array xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .construct ty targs nm xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .constructAs ps ty nm xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .record hd xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .update ps xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_foldConstU32OfField_backward spec hu32D items) ha
  | .builtin op xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_foldConstU32OfField_backward spec hu32D items) ha
  | .repeat x n, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_foldConstU32OfField_backward spec hu32D item)
  | .index x i, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_foldConstU32OfField_backward spec hu32D item) hp
  | .slice x a b, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_foldConstU32OfField_backward spec hu32D item) hs
  | .member x f, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_foldConstU32OfField_backward spec hu32D item) hp
  | .project x i, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_foldConstU32OfField_backward spec hu32D item) hp
  | .store x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_foldConstU32OfField_backward spec hu32D item)
  | .load x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_foldConstU32OfField_backward spec hu32D item) hl
  | .hint ty x ch, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_foldConstU32OfField_backward spec hu32D item) ht
  | .neg x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_foldConstU32OfField_backward spec hu32D item) hop
  | .binary op l r, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_foldConstU32OfField_backward spec hu32D el)
        (evalExprN_foldConstU32OfField_backward spec hu32D er) hop
  | .letValue p x b, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evX hm evB =>
      exact .letValue
        (evalExprN_foldConstU32OfField_backward spec hu32D evX) hm
        (evalExprN_foldConstU32OfField_backward spec hu32D evB)
  | .matchValue s arms, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      rw [map_qualifyArmsF, foldConstU32OfFieldArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F (foldConstU32OfField arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, _, hselOrig⟩ :=
        selectArm_mapBody (fun _ b => foldConstU32OfField b) hsel'
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue
        (evalExprN_foldConstU32OfField_backward spec hu32D evS)
        hselOrig
        (evalExprN_foldConstU32OfField_backward spec hu32D evB)
  | .call nm targs xs, _, _, _, _, ev => by
    unfold foldConstU32OfField at ev
    split at ev
    · next n =>
      split at ev
      · next hn =>
        simp only [qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_u32_from_fields,
          TypedGadgets.qualifyName_u32_of_field, Option.map_some, List.map,
          Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨_, varr, hm, _, evArr, hfn⟩ := evalExprN_call1_inv ev
        obtain ⟨v0, v1, v2, v3, h1, h2, h3, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evArr
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e3
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, he0, he1, he2, he3, hrU32, rfl⟩ :=
          spec.tg.from_fields _ _ _ _ _ _ _ hfn.toEvalFn
        set m := n % 4294967296
        have hmEq : m = n % U32.base := rfl
        have hlt : m < 4294967296 := Nat.mod_lt n (by omega)
        have hb0 : m % 256 < 256 := Nat.mod_lt _ (by omega)
        have hb1 : (m / 256) % 256 < 256 := Nat.mod_lt _ (by omega)
        have hb2 : (m / 65536) % 256 < 256 := Nat.mod_lt _ (by omega)
        have hb3 : (m / 16777216) % 256 < 256 := Nat.mod_lt _ (by omega)
        have injByte : ∀ {a b : Nat}, a < 256 → b < 256 →
            (Value.field (a : F) : SourceValue F) = .field (b : F) → a = b := fun ha hb he =>
          spec.fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega) (Value.field.inj he)
        have ec0 : m % 256 = c0 := injByte hb0 hc0 he0
        have ec1 : (m / 256) % 256 = c1 := injByte hb1 hc1 he1
        have ec2 : (m / 65536) % 256 = c2 := injByte hb2 hc2 he2
        have ec3 : (m / 16777216) % 256 = c3 := injByte hb3 hc3 he3
        subst ec0; subst ec1; subst ec2; subst ec3
        have hpack : n % U32.base =
            U32.pack (m % 256) ((m / 256) % 256) ((m / 65536) % 256) ((m / 16777216) % 256) := by
          have hd1 : m / 256 / 256 = m / 65536 := by rw [Nat.div_div_eq_div_mul]
          have hd2 : m / 65536 / 256 = m / 16777216 := by rw [Nat.div_div_eq_div_mul]
          have hd3 : (m / 16777216) % 256 = m / 16777216 := Nat.mod_eq_of_lt (by omega)
          rw [← hmEq]; unfold U32.pack; omega
        rw [← hpack] at hrU32
        exact .call hu32D (.cons .literal .nil)
          (by simpa [instanceName, Instance.symbol] using spec.u32_of_field_mk_N n _ _ hn hrU32)
      · simpa only [foldConstU32OfFieldList, foldConstU32OfField] using ev
    · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      rw [map_qualifyExprF] at ev ⊢
      cases ev with | call hlt items hcal =>
        exact .call hlt (evalArgsN_foldConstU32OfField_backward spec hu32D items) hcal
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_foldConstU32OfField_backward {world : World F} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) :
    ∀ {xs : List Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN world D [] locals ((foldConstU32OfFieldList xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | [], _, _, _, _, ev => by cases ev; exact .nil
  | x :: xs, _, _, _, _, ev => by
    cases ev with
    | cons hd tl =>
      exact .cons
        (evalExprN_foldConstU32OfField_backward spec hu32D hd)
        (evalArgsN_foldConstU32OfField_backward spec hu32D tl)
termination_by xs => sizeOf xs

end

private theorem flattenLetsArms_eq_map' (fuel : Nat) (arms : List (Lower.Pat × Lower.Expr)) :
    flattenLetsArms fuel arms = arms.map fun arm => (arm.1, flattenLets fuel arm.2) := by
  induction arms with
  | nil => simp [flattenLetsArms]
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [flattenLetsArms, ih]

private theorem flattenLets_letValue_other' (fuel : Nat) (p : Lower.Pat) (x body : Lower.Expr)
    (hx : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1) :
    flattenLets fuel (.letValue p x body) =
      .letValue p (flattenLets fuel x) (flattenLets fuel body) := by
  cases x <;> first | exact absurd rfl (hx _ _ _) | simp only [flattenLets]

mutual

private theorem evalExprN_flattenLets_backward {world : World F} {D : Nat} :
    ∀ (fuel : Nat) {e : Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      EvalExprN world D [] locals (qualifyExprF F (flattenLets fuel e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, .control .., _, _, _, _, hc, _ | _, .global .., _, _, _, _, hc, _ => by
    simp [isCleanExpr] at hc
  | _, .literal _, _, _, _, _, _, ev | _, .var _, _, _, _, _, _, ev => by
    simpa only [flattenLets] using ev
  | fuel, .tuple xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .array xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .construct ty targs nm xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .constructAs ps ty nm xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .record hd xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .update ps xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_flattenLets_backward fuel hc items) ha
  | fuel, .builtin op xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_flattenLets_backward fuel hc items) ha
  | fuel, .call nm targs xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt items hcal => exact .call hlt (evalArgsN_flattenLets_backward fuel hc items) hcal
  | fuel, .repeat x n, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_flattenLets_backward fuel hc item)
  | fuel, .index x i, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_flattenLets_backward fuel hc item) hp
  | fuel, .slice x a b, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_flattenLets_backward fuel hc item) hs
  | fuel, .member x f, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_flattenLets_backward fuel hc item) hp
  | fuel, .project x i, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_flattenLets_backward fuel hc item) hp
  | fuel, .store x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_flattenLets_backward fuel hc item)
  | fuel, .load x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_flattenLets_backward fuel hc item) hl
  | fuel, .hint ty x ch, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_flattenLets_backward fuel (e := x) hc item) ht
  | fuel, .neg x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_flattenLets_backward fuel hc item) hop
  | fuel, .binary op l r, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_flattenLets_backward fuel hc.1 el)
        (evalExprN_flattenLets_backward fuel hc.2 er) hop
  | fuel, .matchValue s arms, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      rw [map_qualifyArmsF, flattenLetsArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F (flattenLets fuel arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, _, hselOrig⟩ :=
        selectArm_mapBody (fun _ b => flattenLets fuel b) hsel'
      have hcb := ((isCleanArms_iff.mp hc.2) (p, b) hmem).2
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue
        (evalExprN_flattenLets_backward fuel hc.1 evS)
        hselOrig
        (evalExprN_flattenLets_backward fuel hcb evB)
  | fuel, .letValue p x body, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hx⟩, hb⟩ := hc
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      simp only [isCleanExpr, Bool.and_eq_true] at hx
      obtain ⟨⟨hp1, hrhs1⟩, hbody1⟩ := hx
      have hxc : isCleanExpr (.letValue p1 rhs1 body1) = true := by
        simp [isCleanExpr, hp1, hrhs1, hbody1]
      cases fuel with
      | zero =>
        rw [flattenLets] at ev
        rw [qualifyExprF_letValue'] at ev ⊢
        cases ev with
        | letValue evX hm evB =>
          exact .letValue
            (evalExprN_flattenLets_backward 0 hxc evX) hm
            (evalExprN_flattenLets_backward 0 hb evB)
      | succ fuel' =>
        rw [flattenLets] at ev
        dsimp only at ev
        split at ev
        · next hfresh =>
          have hcHoist : isCleanExpr (.letValue p1 rhs1 (.letValue p body1 body)) = true := by
            simp [isCleanExpr, hp1, hrhs1, hp, hbody1, hb]
          have evHoist := evalExprN_flattenLets_backward fuel' hcHoist ev
          rw [qualifyExprF_letValue', qualifyExprF_letValue'] at evHoist ⊢
          cases evHoist with
          | letValue evRhs1 hm1 evInner =>
            rename_i _ _ bs1
            cases evInner with
            | letValue evBody1 hm evBody =>
              have hnames1 := matchPattern_names_of_simple hp1 hm1
              refine .letValue (.letValue evRhs1 hm1 evBody1) hm ?_
              refine evalExprN_localsAgree_clean hb ?_ evBody
              intro z hz
              refine find?_append_agree fun _ => ?_
              have hnot1 : z ∉ bs1.map Prod.fst := by
                rw [hnames1]
                exact hasFreeVar_not_in_pat hfresh hz
              exact find?_append_of_not_mem hnot1
        · rw [qualifyExprF_letValue'] at ev ⊢
          cases ev with
          | letValue evX hm evB =>
            exact .letValue
              (evalExprN_flattenLets_backward (fuel' + 1) hxc evX) hm
              (evalExprN_flattenLets_backward (fuel' + 1) hb evB)
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun p1 rhs1 body1 heq =>
        hlet ⟨p1, rhs1, body1, heq⟩
      rw [flattenLets_letValue_other' fuel p x body hnot] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with
      | letValue evX hm evB =>
        exact .letValue
          (evalExprN_flattenLets_backward fuel hx evX) hm
          (evalExprN_flattenLets_backward fuel hb evB)
termination_by fuel e _ _ _ _ _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_flattenLets_backward {world : World F} {D : Nat} :
    ∀ (fuel : Nat) {xs : List Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      EvalArgsN world D [] locals ((flattenLetsList fuel xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, [], _, _, _, _, _, ev => by
    simp only [flattenLetsList, List.map_nil] at ev ⊢
    cases ev; exact .nil
  | fuel, x :: xs, _, _, _, _, hc, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    simp only [flattenLetsList, List.map_cons] at ev ⊢
    cases ev with
    | cons hd tl =>
      exact .cons
        (evalExprN_flattenLets_backward fuel hc.1 hd)
        (evalArgsN_flattenLets_backward fuel hc.2 tl)
termination_by fuel xs _ _ _ _ _ _ => (fuel, sizeOf xs)

end

/-! ### Part 5D: Pass 3 (`Peephole.lowerByteShifts`) at `EvalExprN` -/

private theorem evalExprN_isPureU32Atom_heapIndep {world : World F} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {locals : Environment F Nat} {e : Lower.Expr} {h h' h2 : Heap F} {r : SourceValue F}
    (hatom : Peephole.isPureU32Atom e = true)
    (ev : EvalExprN world D [] locals (qualifyExprF F e) h r h') :
    h' = h ∧ EvalExprN world D [] locals (qualifyExprF F e) h2 r h2 := by
  unfold Peephole.isPureU32Atom at hatom
  split at hatom
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | var hl => exact ⟨rfl, .var hl⟩
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact ⟨rfl, .literal⟩
  · next nm n =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hatom
    rw [qualifyExprF_call] at ev ⊢
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal] at ev ⊢
    obtain ⟨_, v0, hm, _, evL, hfn⟩ := evalExprN_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
    have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
      simp [instanceName, Instance.symbol]
    rcases hatom with (rfl | rfl) | rfl
    · obtain ⟨⟨k, hk, hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn.toEvalFn
      refine ⟨rfl, .call hu32D (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl, hfeq]
      exact spec.u32_of_field_mk_N k r h2 hk hr
    · obtain ⟨⟨k, hk, hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn.toEvalFn
      refine ⟨rfl, .call hu32D (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "Prog::u32_of_field" = qualified "u32_of_field" from rfl, hfeq]
      exact spec.u32_of_field_mk_N k r h2 hk hr
    · obtain ⟨k, _, hfeq, hr, rfl⟩ := spec.tg.from_field _ _ _ _ hfn.toEvalFn
      refine ⟨rfl, .call hu32D (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl, hfeq]
      exact spec.from_field_mk_N k r h2 hr
  · cases hatom

omit [Field F] [DecidableEq F] in
private theorem extractU32Const?_inv' {env : Peephole.ConstEnv} {e : Lower.Expr} {k : Nat}
    (h : Peephole.extractU32Const? env e = some k) :
    (∃ n, e = .literal n ∧ k = n % U32.base) ∨
    (∃ nm, e = .var nm ∧ env.lookup nm = some k) ∨
    (∃ nm n, e = .call nm (some []) [.literal n] ∧ Peephole.isU32OfFieldName nm = true ∧ k = n % U32.base) ∨
    (∃ b0 b1 b2 b3, e = .call "UInt32::from_fields" (some [])
      [.array [.literal b0, .literal b1, .literal b2, .literal b3]] ∧
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ k = U32.pack b0 b1 b2 b3) ∨
    (∃ a b va vb, e = .call "UInt32::sub" (some []) [a, b] ∧
      Peephole.extractU32Const? env a = some va ∧
      Peephole.extractU32Const? env b = some vb ∧
      k = (U32.base + va - vb) % U32.base) := by
  unfold Peephole.extractU32Const? at h
  split at h
  · simp only [Option.some.injEq] at h; exact Or.inl ⟨_, rfl, h.symm⟩
  · exact Or.inr (Or.inl ⟨_, rfl, h⟩)
  · split at h
    · next his => simp only [Option.some.injEq] at h; exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, his, h.symm⟩))
    · cases h
  · split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl,
        hlt.1.1.1, hlt.1.1.2, hlt.1.2, hlt.2, h.symm⟩)))
    · cases h
  · next a b =>
    cases ha : Peephole.extractU32Const? env a with
    | none => simp [ha] at h
    | some va =>
      cases hb : Peephole.extractU32Const? env b with
      | none => simp [ha, hb] at h
      | some vb =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, va, vb, rfl, ha, hb, h.symm⟩)))
  · cases h

private theorem evalExprN_extractU32Const?_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e : Lower.Expr} {k : Nat} {t : Lower.Ty} (h : Heap F)
    (hex : Peephole.extractU32Const? env e = some k)
    (hlb : literalsBounded e = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t)
    (hce : ConstEnvOk env locals Γ) :
    ∃ v, EvalExprN world D [] locals (qualifyExprF F e) h v h ∧
      (t = u32Ty → isU32Val k v) := by
  rcases extractU32Const?_inv' hex with
    ⟨n, rfl, rfl⟩ |
    ⟨nm, rfl, hlook⟩ |
    ⟨nm, n, rfl, his, rfl⟩ |
    ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3, rfl⟩ |
    ⟨a, b, va, vb, rfl, ha, hb, rfl⟩
  · cases hty
    exact ⟨.field (n : F), by rw [qualifyExprF_literal]; exact .literal, fun hbad => by cases hbad⟩
  · cases hty with | var hl =>
    obtain ⟨v0, hfound, hu⟩ := hce nm k hlook
    exact ⟨v0, by rw [qualifyExprF_var]; exact .var hfound, fun ht => by subst ht; exact hu hl⟩
  · have hw : isU32Val (n % U32.base) (u32ValOfNat F (n % U32.base)) :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨u32ValOfNat F (n % U32.base), ?_, fun _ => hw⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal]
    simp only [Peephole.isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at his
    rcases his with (rfl | rfl) | rfl
    · simp only [literalsBounded, allLitsLt, beq_self_eq_true, Bool.true_or, ↓reduceIte,
        Bool.and_true, decide_eq_true_eq] at hlb
      exact .call hu32D (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol] using spec.u32_of_field_mk_N n _ h hlb hw)
    · simp only [literalsBounded, allLitsLt, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        Bool.and_true, decide_eq_true_eq] at hlb
      exact .call hu32D (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol, show qualifyName "Prog::u32_of_field" = qualified "u32_of_field" from rfl] using
          spec.u32_of_field_mk_N n _ h hlb hw)
    · simp [literalsBounded, allLitsLt] at hlb
      have hw' : isU32Val n (u32ValOfNat F (n % U32.base)) := by
        rw [Nat.mod_eq_of_lt hlb]; exact isU32Val_u32ValOfNat hlb
      exact .call hu32D (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol] using spec.from_field_mk_N n _ h hw')
  · let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
    have hw : isU32Val (U32.pack b0 b1 b2 b3) w := ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
    refine ⟨w, ?_, fun _ => hw⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_array,
      qualifyExprF_literal, TypedGadgets.qualifyName_u32_from_fields]
    exact .call hu32D (.cons (.array (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))) .nil)
      (by simpa [instanceName, Instance.symbol] using spec.from_fields_mk_N _ w h hw)
  · cases hty with | call hsig items =>
    rw [show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        sigsWithU32OfField_ext_lib fns rfl] at hsig
    simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig
    obtain ⟨rfl, rfl⟩ := hsig
    cases items with | cons htyA items1 =>
    cases items1 with | cons htyB items2 =>
    have hlbArgs := literalsBounded_call_args hlb
    simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
    obtain ⟨wa, evA, hwa⟩ := evalExprN_extractU32Const?_mk spec hu32D h ha hlbArgs.1 htyA hce
    obtain ⟨wb, evB, hwb⟩ := evalExprN_extractU32Const?_mk spec hu32D h hb hlbArgs.2.1 htyB hce
    let wr := u32ValOfNat F ((U32.base + va - vb) % U32.base)
    have hwr : isU32Val ((U32.base + va - vb) % U32.base) wr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨wr, ?_, fun _ => hwr⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons,
      show qualifyName "UInt32::sub" = "UInt32::sub" from rfl]
    exact .call hu32D (.cons evA (.cons evB .nil))
      (by simpa [instanceName, Instance.symbol] using
        spec.sub_mk_N va vb wa wb wr h (hwa rfl) (hwb rfl) hwr)
termination_by sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp only [Aiur.Generic.Expr.call.sizeOf_spec, List.cons.sizeOf_spec]
  all_goals omega

private def pickSlotByte' (b0 b1 b2 b3 : Nat) : Option Nat → Nat
  | some 0 => b0
  | some 1 => b1
  | some 2 => b2
  | some 3 => b3
  | _ => 0

private theorem evalExprN_byteShuffleE_inv_gen {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns)
    {Γ : TyEnv} {locals : Environment F Nat} {x : Lower.Expr}
    {s0 s1 s2 s3 : Option Nat} {h h' : Heap F} {r : SourceValue F}
    (hs0 : s0.all (· < 4) = true) (hs1 : s1.all (· < 4) = true)
    (hs2 : s2.all (· < 4) = true) (hs3 : s3.all (· < 4) = true)
    (hx : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExprN world D [] locals (qualifyExprF F (Peephole.byteShuffleE x [s0, s1, s2, s3])) h r h') :
    ∃ vx b0 b1 b2 b3,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      EvalExprN world D [] locals (qualifyExprF F x) h vx h' ∧
      isU32Val (U32.pack b0 b1 b2 b3) vx ∧
      isU32Val (U32.pack (pickSlotByte' b0 b1 b2 b3 s0) (pickSlotByte' b0 b1 b2 b3 s1)
        (pickSlotByte' b0 b1 b2 b3 s2) (pickSlotByte' b0 b1 b2 b3 s3)) r := by
  unfold Peephole.byteShuffleE Lower.letE Lower.callE Lower.litE Lower.vE at ev
  rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_letValue', qualifyExprF_call,
    qualifyExprF_call] at ev
  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, Option.map_some, List.map_nil,
    List.map_cons, qualifyExprF_array, qualifyExprF_literal,
    TypedGadgets.qualifyName_u32_to_bytes, TypedGadgets.qualifyName_u8_from_fields,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl] at ev
  obtain ⟨vb, h1, evTb, evRest1⟩ := evalExprN_let_bind_inv ev
  obtain ⟨_, vx, h0', _, evX, hfnTb⟩ := evalExprN_call1_inv evTb
  have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hx henv evX.toEvalExpr
  obtain ⟨nx, hvx⟩ := (ValOk_u32 ..).mp hokX
  obtain ⟨rfl, rfl⟩ := spec.peep.to_bytes nx vx h0' vb h1 hvx hfnTb.toEvalFn
  obtain ⟨vz, vw, h2, evZ, evRest2⟩ := evalExprN_let_tuple2_wild_inv evRest1
  obtain ⟨_, v0, v1, hz1, hz2, _, evL0, evL1, hfnZ⟩ := evalExprN_call2_inv evZ
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL1
  obtain ⟨rfl, a0, a1, _ha0, _ha1, hfa0, _hfa1, htupZ⟩ := spec.peep.u8_from_fields _ _ _ _ _ hfnZ.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupZ
  obtain ⟨rfl, _⟩ := htupZ
  have ha0Zero : a0 = 0 := by
    have heq : ((0 : Nat) : F) = (a0 : F) := by simpa [Value.field.injEq] using hfa0
    exact (spec.fc.toU32Compatible (by unfold U32.base; change 0 < 3 * 4294967296; omega)
      (by unfold U32.base; change a0 < 3 * 4294967296; omega) heq).symm
  subst ha0Zero
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hvx
  obtain ⟨_, varr, h3, _, evArr, hfnFb⟩ := evalExprN_call1_inv evRest2
  obtain ⟨w0, w1, w2, w3, ha1, ha2, ha3, ev0, ev1, ev2, ev3, rfl⟩ := evalExprN_array4_inv evArr
  have evalSlot : ∀ (s : Option Nat) (hf : Heap F) (w : SourceValue F) (hf' : Heap F),
      EvalExprN world D []
        (("__peep_z", Value.field ((0 : Nat) : F)) ::
          ("__peep_b", Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) ::
          locals)
        (qualifyExprF F (match s with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z"))
        hf w hf' →
      s.all (· < 4) = true →
      w = .field ((pickSlotByte' b0 b1 b2 b3 s : Nat) : F) ∧ hf' = hf := by
    intro s hf w hf' evs hi
    cases s with
    | none =>
      rw [qualifyExprF_var] at evs
      obtain ⟨hlook, rfl⟩ := evalExprN_var_inv evs
      simp at hlook
      exact ⟨by simpa [pickSlotByte'] using hlook.symm, rfl⟩
    | some idx =>
      rw [qualifyExprF_index, qualifyExprF_var] at evs
      obtain ⟨vv, evv, hproj⟩ := evalExprN_index_inv evs
      obtain ⟨hlook, rfl⟩ := evalExprN_var_inv evv
      simp at hlook; subst hlook
      simp only [Option.all_some, decide_eq_true_eq] at hi
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
        · simp [Aiur.projectValue] at hproj
          exact ⟨by simpa [pickSlotByte'] using hproj.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := evalSlot s0 _ w0 ha1 ev0 hs0
  obtain ⟨rfl, rfl⟩ := evalSlot s1 _ w1 ha2 ev1 hs1
  obtain ⟨rfl, rfl⟩ := evalSlot s2 _ w2 ha3 ev2 hs2
  obtain ⟨rfl, rfl⟩ := evalSlot s3 _ w3 h3 ev3 hs3
  have pickLt : ∀ s : Option Nat, pickSlotByte' b0 b1 b2 b3 s < 256 := by
    intro s; cases s with
    | none => simp [pickSlotByte']
    | some idx => rcases idx with _ | _ | _ | _ | _ <;> simp [pickSlotByte'] <;> omega
  have hU32Arr : isU32Val
      (U32.pack (pickSlotByte' b0 b1 b2 b3 s0) (pickSlotByte' b0 b1 b2 b3 s1)
        (pickSlotByte' b0 b1 b2 b3 s2) (pickSlotByte' b0 b1 b2 b3 s3))
      (.tuple [
        .field ((pickSlotByte' b0 b1 b2 b3 s0 : Nat) : F),
        .field ((pickSlotByte' b0 b1 b2 b3 s1 : Nat) : F),
        .field ((pickSlotByte' b0 b1 b2 b3 s2 : Nat) : F),
        .field ((pickSlotByte' b0 b1 b2 b3 s3 : Nat) : F)]) :=
    ⟨_, _, _, _, pickLt s0, pickLt s1, pickLt s2, pickLt s3, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := spec.peep.from_bytes _ _ _ _ _ hU32Arr hfnFb.toEvalFn
  exact ⟨_, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX,
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, hU32Arr⟩

private theorem evalExprN_tryLowerByteShift_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {xs : List Lower.Expr} {e' : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryLowerByteShift env nm (some []) xs = some e')
    (hlb : literalsBounded (.call nm (some []) xs) = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (ev : EvalExprN world D [] locals (qualifyExprF F e') h r h') :
    EvalExprN world D [] locals (qualifyExprF F (.call nm (some []) xs)) h r h' := by
  unfold Peephole.tryLowerByteShift at htr
  cases xs with
  | nil => cases htr
  | cons x rest =>
    cases rest with
    | nil => cases htr
    | cons c rest2 =>
      cases rest2 with
      | cons _ _ => cases htr
      | nil =>
        cases hty with | call hsig items =>
        cases items with | cons hx items1 =>
        cases items1 with | cons hc items2 =>
        cases items2
        have hlbArgs := literalsBounded_call_args hlb
        simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
        dsimp only at htr
        split at htr
        · next hshr =>
          have hq := qualifyName_of_isShrName hshr
          rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
          simp only [List.cons.injEq, and_true] at hpt
          obtain ⟨rfl, rfl⟩ := hpt
          cases hcext : Peephole.extractU32Const? env c with
          | none => simp [hcext] at htr
          | some k =>
            rw [hcext] at htr; simp only [Option.bind_some, Peephole.byteShrE] at htr
            rw [qualifyExprF_call]
            simp only [Option.map_some, List.map_nil, List.map_cons, hq]
            have hinst : instanceName [] (qualified "u32_shr") (some []) = qualified "u32_shr" := by
              simp [instanceName, Instance.symbol]
            split at htr
            · next hk0 =>
              simp only [Option.some.injEq] at htr; subst htr
              have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx henv ev.toEvalExpr
              obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hres : isU32Val (nx >>> (k % 32)) r := by rwa [hk0, Nat.shiftRight_zero]
              exact .call hu32D (.cons ev (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N nx k r vc r h' hnx (hvc rfl) hres)
            · next hk8 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte' b0 b1 b2 b3 (some 1)) (pickSlotByte' b0 b1 b2 b3 (some 2))
                    (pickSlotByte' b0 b1 b2 b3 (some 3)) (pickSlotByte' b0 b1 b2 b3 none) := by
                rw [hk8]; exact Peephole.shr8_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call hu32D (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
            · next hk16 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte' b0 b1 b2 b3 (some 2)) (pickSlotByte' b0 b1 b2 b3 (some 3))
                    (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none) := by
                rw [hk16]; exact Peephole.shr16_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call hu32D (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
            · next hk24 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte' b0 b1 b2 b3 (some 3)) (pickSlotByte' b0 b1 b2 b3 none)
                    (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none) := by
                rw [hk24]; exact Peephole.shr24_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call hu32D (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
            · cases htr
        · split at htr
          · next hshl =>
            have hq := qualifyName_of_isShlName hshl
            rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
            obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
            simp only [List.cons.injEq, and_true] at hpt
            obtain ⟨rfl, rfl⟩ := hpt
            cases hcext : Peephole.extractU32Const? env c with
            | none => simp [hcext] at htr
            | some k =>
              rw [hcext] at htr; simp only [Option.bind_some, Peephole.byteShlE] at htr
              rw [qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons, hq]
              have hinst : instanceName [] (qualified "u32_shl") (some []) = qualified "u32_shl" := by
                simp [instanceName, Instance.symbol]
              split at htr
              · next hk0 =>
                simp only [Option.some.injEq] at htr; subst htr
                have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx henv ev.toEvalExpr
                obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hres : isU32Val ((nx <<< (k % 32)) % U32.base) r := by
                  rwa [hk0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (isU32Val_lt hnx)]
                exact .call hu32D (.cons ev (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N nx k r vc r h' hnx (hvc rfl) hres)
              · next hk8 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 (some 0))
                      (pickSlotByte' b0 b1 b2 b3 (some 1)) (pickSlotByte' b0 b1 b2 b3 (some 2)) := by
                  rw [hk8]; exact Peephole.shl8_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call hu32D (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
              · next hk16 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none)
                      (pickSlotByte' b0 b1 b2 b3 (some 0)) (pickSlotByte' b0 b1 b2 b3 (some 1)) := by
                  rw [hk16]; exact Peephole.shl16_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call hu32D (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
              · next hk24 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none)
                      (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 (some 0)) := by
                  rw [hk24]; exact Peephole.shl24_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call hu32D (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
              · cases htr
          · cases htr

private theorem lowerByteShiftsArms_eq_map' (env : Peephole.ConstEnv) (arms : List (Lower.Pat × Lower.Expr)) :
    Peephole.lowerByteShiftsArms env arms =
      arms.map fun arm => (arm.1, Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.lowerByteShiftsArms, ih]

mutual

private theorem evalExprN_lowerByteShifts_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {locals : Environment F Nat}
      {e : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      literalsBounded e = true →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalExprN world D [] locals (qualifyExprF F (Peephole.lowerByteShifts env e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, .literal, _, _, ev => ev
  | _, _, _, _, _, _, _, _, _, .var _, _, _, ev => ev
  | env, _, _, _, _, _, _, _, hlb, .tuple items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .array _ items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .repeat hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item)
  | env, _, _, _, _, _, _, _, hlb, .index hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hp
  | env, _, _, _, _, _, _, _, hlb, .project hx _, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hp
  | env, _, _, _, _, _, _, _, hlb, .slice _ hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hs
  | env, _, _, _, _, _, _, _, hlb, .construct _ _ _ _ _ items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .builtin items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs) ha
  | env, _, _, _, _, _, _, _, hlb, .store hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item)
  | env, _, _, _, _, _, _, _, hlb, .load hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hl
  | env, _, _, _, _, _, _, _, hlb, .hint _ hx, henv, hce, ev => by
    simp only [literalsBounded] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) ht
  | env, _, _, _, _, _, _, _, hlb, .neg hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hop
  | env, _, _, _, _, _, _, _, hlb, .binary hl hr, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hl henv hce evL
      have hext := evL'.heap_extends
      have evR' := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 hr
        (henv.mono hext hext.length_le) hce evR
      exact .binary evL' evR' hop
  | env, Γ, locals, .call nm (some []) xs, t, h, h', r, hlb, .call hsig items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts] at ev
    have hlbXs := literalsBounded_call_args hlb
    have hlbXs' := literalsBounded_lowerByteShiftsList env hlbXs
    have htyCall' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
        (.call nm (some []) (Peephole.lowerByteShiftsList env xs)) t :=
      .call hsig (hasTy_lowerByteShiftsList hSigs env items)
    have evCall' : EvalExprN world D [] locals
        (qualifyExprF F (.call nm (some []) (Peephole.lowerByteShiftsList env xs))) h r h' := by
      cases htr : Peephole.tryLowerByteShift env nm (some []) (Peephole.lowerByteShiftsList env xs) with
      | none => simpa [htr] using ev
      | some e' =>
        rw [htr, Option.getD_some] at ev
        have hlbCall' : literalsBounded (.call nm (some []) (Peephole.lowerByteShiftsList env xs)) = true := by
          unfold Peephole.tryLowerByteShift at htr
          split at htr
          · next x' c' heq => rw [heq]; simpa [literalsBounded, heq] using hlbXs'
          · cases htr
        exact evalExprN_tryLowerByteShift_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          htr hlbCall' htyCall' henv hce ev
    rw [qualifyExprF_call] at evCall' ⊢
    cases evCall' with | call hlt evArgs hfn =>
      exact .call hlt
        (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlbXs items henv hce evArgs) hfn
  | env, Γ, locals, .letValue p v b, _, h, h', r, hlb, .letValue (tx := tv) (Δ := Δ) hv hp hb,
      henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    cases p with
    | bind nm =>
      cases hp
      simp only [Peephole.lowerByteShifts] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i inp _ _
        have evV := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern .bind hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        have hceB : ConstEnvOk
            (match Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
             | some k => (nm, k) :: Peephole.envRemove [nm] env
             | none => Peephole.envRemove [nm] env)
            ([(nm, inp)] ++ locals) ([(nm, tv)] ++ Γ) := by
          cases hcext : Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
          | none =>
            exact constEnvOk_envRemove (by simp) (by simp) hce
          | some k =>
            refine constEnvOk_cons_val hce fun htv => ?_
            subst htv
            have hlbV' := literalsBounded_lowerByteShifts env hlb.1
            have htyV' := hasTy_lowerByteShifts hSigs env hv
            exact (evalExpr_extractU32Const?_sound spec.toU32WorldSpec hcext hlbV' htyV' hce evV'.toEvalExpr).1
        exact .letValue evV (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith])
          (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlb.2 hb henvB hceB evB')
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.lowerByteShifts] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i _ _ bs
        have evV := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern hp hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomB := matchPattern_names_of_simple hp.isSimple hm
        have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
        rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
        exact .letValue evV hm
          (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlb.2 hb henvB hceB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | env, Γ, locals, .matchValue s arms, _, h, h', r, hlb, .matchValue hs harms, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS' hsel evB' =>
      rename_i _ _ bindings _
      have evS := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hs henv hce evS'
      have hokS := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hs henv evS.toEvalExpr
      have hext := evS.heap_extends
      rw [map_qualifyArmsF, lowerByteShiftsArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1,
            qualifyExprF F (Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2))) =
          .ok (some (bindings, _)) := hsel
      obtain ⟨p, b, hmem, rfl, hm, hselOrig⟩ :=
        selectArm_mapBody (fun p b => Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames p) env) b) hsel'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hlbB := literalsBounded_mem_arms hlb.2 hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      have hdomB := matchPattern_names_of_simple hp.isSimple hm
      have hceB : ConstEnvOk (Peephole.envRemove (Peephole.patBoundNames p) env) (bindings ++ locals) (Δ ++ Γ) := by
        rw [← patBoundVars_eq_patBoundNames hp.isSimple]
        exact constEnvOk_envRemove hdomB hp.dom_eq hce
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evS hselOrig
        (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlbB hb henvB hceB evB')
termination_by _ _ _ e _ _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_lowerByteShifts_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {locals : Environment F Nat}
      {xs : List Lower.Expr} {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      literalsBoundedList xs = true →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalArgsN world D [] locals ((Peephole.lowerByteShiftsList env xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, .nil, _, _, ev => by cases ev; exact .nil
  | env, _, _, _, _, _, _, _, hlb, .cons hd tl, henv, hce, ev => by
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    cases ev with | cons evH evT =>
      have evH' := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hd henv hce evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 tl
          (henv.mono hext hext.length_le) hce evT)
termination_by _ _ _ xs _ _ _ _ _ _ _ _ _ => sizeOf xs

end

/-! ### Part 5E: Pass 4 (`Peephole.fuseExpr` & `Peephole.rewriteExpr`) at `EvalExprN` -/

private theorem hasTy_drop_bind' {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {nm : String} {tv tb : Lower.Ty} {b : Lower.Expr}
    (hb : HasTy sigs enums ((nm, tv) :: Γ) b tb)
    (hnot : Peephole.occursFree nm b = false) :
    HasTy sigs enums Γ b tb := by
  refine hasTy_envAgree hb fun z hz => ?_
  have hne : z ≠ nm := by
    intro heq; subst heq
    rw [hasFreeVar_eq_occursFree z hb.isClean, hnot] at hz; cases hz
  simp [List.lookup, beq_false_of_ne hne]

private theorem hasTy_u32Bin_inv' {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {nm : String} {a b : Lower.Expr} {t : Lower.Ty}
    (hnm : nm = "UInt32::add" ∨ nm = "UInt32::xor" ∨ nm = "UInt32::or")
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) [a, b]) t) :
    t = u32Ty ∧
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ a u32Ty ∧
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ b u32Ty := by
  cases hty with | call hsig items =>
  cases items with | cons ha items1 =>
  cases items1 with | cons hb items2 =>
  cases items2
  rcases hnm with rfl | rfl | rfl <;>
    · rw [show qualifyName _ = _ from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
      injection hsig with hsig; cases hsig; exact ⟨rfl, ha, hb⟩

private theorem hasTy_shift_inv' {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {env : Peephole.ConstEnv} {Γ : TyEnv}
    {e x : Lower.Expr} {isR : Bool} {k : Nat} {t : Lower.Ty}
    (hsh : Peephole.matchShiftConst env e = some (isR, x, k))
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t) :
    t = u32Ty ∧ HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty := by
  obtain ⟨nm, c, k0, rfl, _, _, hdir⟩ := matchShiftConst_inv hsh
  cases hty with | call hsig items =>
  cases items with | cons hx items1 =>
  cases items1 with | cons hc items2 =>
  cases items2
  rcases hdir with ⟨_, hshr⟩ | ⟨_, hshl⟩
  · rw [qualifyName_of_isShrName hshr, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    exact ⟨rfl, hx⟩
  · rw [qualifyName_of_isShlName hshl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    exact ⟨rfl, hx⟩

private theorem evalExprN_lift_bind {world : World F} {D : Nat} {locals : Environment F Nat}
    {nm : String} {v : SourceValue F} {e : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanExpr e = true) (hnot : Peephole.occursFree nm e = false)
    (ev : EvalExprN world D [] locals (qualifyExprF F e) h r h') :
    EvalExprN world D [] ((nm, v) :: locals) (qualifyExprF F e) h r h' := by
  refine evalExprN_localsAgree_clean hc (fun z hz => ?_) ev
  have hne : z ≠ nm := by
    intro heq; subst heq; rw [hasFreeVar_eq_occursFree z hc, hnot] at hz; cases hz
  simp [beq_false_of_ne (Ne.symm hne)]

private theorem evalExprN_lift_bind_under {world : World F} {D : Nat} {locals : Environment F Nat}
    {y nm : String} {vy v : SourceValue F} {e : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanExpr e = true)
    (hcond : (nm == y || !Peephole.occursFree nm e) = true)
    (ev : EvalExprN world D [] ((y, vy) :: locals) (qualifyExprF F e) h r h') :
    EvalExprN world D [] ((y, vy) :: (nm, v) :: locals) (qualifyExprF F e) h r h' := by
  refine evalExprN_localsAgree_clean hc (fun z hz => ?_) ev
  by_cases hzy : z = y
  · subst hzy; simp
  · simp only [List.find?_cons, beq_false_of_ne (Ne.symm hzy)]
    have hznm : z ≠ nm := by
      intro heq; subst heq
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      rcases hcond with rfl | hnf
      · exact hzy rfl
      · rw [hasFreeVar_eq_occursFree z hc, hnf] at hz; cases hz
    simp [beq_false_of_ne (Ne.symm hznm)]

private theorem evalExprN_shift_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e x : Lower.Expr} {isR : Bool} {k nx : Nat} {vx : SourceValue F} {h h1 : Heap F}
    (hsh : Peephole.matchShiftConst env e = some (isR, x, k))
    (hlb : literalsBounded e = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e u32Ty)
    (hce : ConstEnvOk env locals Γ)
    (evX : EvalExprN world D [] locals (qualifyExprF F x) h vx h1)
    (hvx : isU32Val nx vx) :
    ∃ r, EvalExprN world D [] locals (qualifyExprF F e) h r h1 ∧
      (if isR then isU32Val (nx >>> k) r else isU32Val ((nx <<< k) % U32.base) r) := by
  obtain ⟨nm, c, k0, rfl, hcext, rfl, hdir⟩ := matchShiftConst_inv hsh
  cases hty with | call hsig items =>
  cases items with | cons _ items1 =>
  cases items1 with | cons hc items2 =>
  cases items2
  have hlbArgs := literalsBounded_call_args hlb
  simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
  rw [qualifyExprF_call]
  simp only [Option.map_some, List.map_nil, List.map_cons]
  rcases hdir with ⟨rfl, hshr⟩ | ⟨rfl, hshl⟩
  · have hq := qualifyName_of_isShrName hshr
    rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, _⟩ := hSigs.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h1 hcext hlbArgs.2.1 hc hce
    have hlt : nx >>> (k0 % 32) < U32.base := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (isU32Val_lt hvx)
    let wr := u32ValOfNat F (nx >>> (k0 % 32))
    have hwr : isU32Val (nx >>> (k0 % 32)) wr := isU32Val_u32ValOfNat hlt
    refine ⟨wr, .call hu32D (.cons evX (.cons evC .nil)) ?_, hwr⟩
    rw [hq]
    simpa [instanceName, Instance.symbol] using spec.shr_mk_N nx k0 vx vc wr h1 hvx (hvc rfl) hwr
  · have hq := qualifyName_of_isShlName hshl
    rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, _⟩ := hSigs.2.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h1 hcext hlbArgs.2.1 hc hce
    let wr := u32ValOfNat F ((nx <<< (k0 % 32)) % U32.base)
    have hwr : isU32Val ((nx <<< (k0 % 32)) % U32.base) wr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨wr, .call hu32D (.cons evX (.cons evC .nil)) ?_, hwr⟩
    rw [hq]
    simpa [instanceName, Instance.symbol] using spec.shl_mk_N nx k0 vx vc wr h1 hvx (hvc rfl) hwr

private theorem nat_lor_comm' (a b : Nat) : a ||| b = b ||| a := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]

private theorem evalExprN_rotPair_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e1 e2 x : Lower.Expr} {kShr kShl nx : Nat} {vx r : SourceValue F} {h : Heap F}
    (hrp : Peephole.matchRotPair env e1 e2 = some (x, kShr, kShl))
    (hlb1 : literalsBounded e1 = true) (hlb2 : literalsBounded e2 = true)
    (hty1 : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e1 u32Ty)
    (hty2 : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e2 u32Ty)
    (hce : ConstEnvOk env locals Γ)
    (evX : EvalExprN world D [] locals (qualifyExprF F x) h vx h)
    (hvx : isU32Val nx vx)
    (hr : isU32Val ((nx >>> kShr) ||| ((nx <<< kShl) % U32.base)) r) :
    EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) h r h := by
  rw [qualifyExprF_call]
  simp only [Option.map_some, List.map_nil, List.map_cons,
    show qualifyName "UInt32::or" = "UInt32::or" from rfl]
  rcases (matchRotPair_inv hrp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨v1, ev1, hv1⟩ := evalExprN_shift_mk spec hu32D hSigs h1 hlb1 hty1 hce evX hvx
    obtain ⟨v2, ev2, hv2⟩ := evalExprN_shift_mk spec hu32D hSigs h2 hlb2 hty2 hce evX hvx
    exact .call hu32D (.cons ev1 (.cons ev2 .nil))
      (by simpa [instanceName, Instance.symbol] using spec.or_mk_N _ _ v1 v2 r h hv1 hv2 hr)
  · obtain ⟨v1, ev1, hv1⟩ := evalExprN_shift_mk spec hu32D hSigs h1 hlb1 hty1 hce evX hvx
    obtain ⟨v2, ev2, hv2⟩ := evalExprN_shift_mk spec hu32D hSigs h2 hlb2 hty2 hce evX hvx
    have hr' : isU32Val (((nx <<< kShl) % U32.base) ||| (nx >>> kShr)) r := by
      rwa [nat_lor_comm']
    exact .call hu32D (.cons ev1 (.cons ev2 .nil))
      (by simpa [instanceName, Instance.symbol] using spec.or_mk_N _ _ v1 v2 r h hv1 hv2 hr')

private theorem evalExprN_tryFuseCall_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {xs : List Lower.Expr} {e' : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryFuseCall env nm (some []) xs = some e')
    (hlb : literalsBoundedList xs = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (ev : EvalExprN world D [] locals (qualifyExprF F e') h r h') :
    EvalExprN world D [] locals (qualifyExprF F (.call nm (some []) xs)) h r h' := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b _ =>
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    obtain ⟨hlbA, hlbB, _⟩ := hlb
    split at htr
    · next hadd =>
      simp only [beq_iff_eq] at hadd; subst hadd
      obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hty
      cases hma : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [hma] at htr; simp only [Option.some.injEq] at htr; subst htr
        have haEq := matchAdd_eq hma; subst haEq
        obtain ⟨_, hxTy, hyTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) haTy
        rw [Lower.callE, qualifyExprF_call] at ev
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
        obtain ⟨_, vx, vy, vb, h1, h2, hm, _, evX, evY, evB, hfn⟩ := evalExprN_call3_inv ev
        have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hxTy henv evX.toEvalExpr
        have hext1 := evX.heap_extends
        have hokY := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hyTy (henv.mono hext1 hext1.length_le) evY.toEvalExpr
        have hext2 := hext1.trans evY.heap_extends
        have hokB := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext2 hext2.length_le) evB.toEvalExpr
        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
        obtain ⟨ny, hny⟩ := (ValOk_u32 ..).mp hokY
        obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp hokB
        obtain ⟨hr, rfl⟩ := spec.peep.add3 nx ny nb vx vy vb hm r h' hnx hny hnb hfn.toEvalFn
        let vxy := u32ValOfNat F ((nx + ny) % U32.base)
        have hvxy : isU32Val ((nx + ny) % U32.base) vxy := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
        have hr' : isU32Val (((nx + ny) % U32.base + nb) % U32.base) r := by
          rwa [Peephole.add3_left_nat]
        rw [qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add" = "UInt32::add" from rfl]
        refine .call hu32D (.cons ?_ (.cons evB .nil))
          (by simpa [instanceName, Instance.symbol] using spec.add_mk_N _ nb vxy vb r h' hvxy hnb hr')
        rw [qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add" = "UInt32::add" from rfl]
        exact .call hu32D (.cons evX (.cons evY .nil))
          (by simpa [instanceName, Instance.symbol] using spec.add_mk_N nx ny vx vy vxy h2 hnx hny hvxy)
      | none =>
        rw [hma] at htr; dsimp only at htr
        cases hmb : Peephole.matchAdd b with
        | none => simp [hmb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hmb] at htr; simp only [Option.some.injEq] at htr; subst htr
          have hbEq := matchAdd_eq hmb; subst hbEq
          obtain ⟨_, hyTy, hzTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hbTy
          rw [Lower.callE, qualifyExprF_call] at ev
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
          obtain ⟨_, va, vy, vz, h1, h2, hm, _, evA, evY, evZ, hfn⟩ := evalExprN_call3_inv ev
          have hokA := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr
          have hext1 := evA.heap_extends
          have hokY := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hyTy (henv.mono hext1 hext1.length_le) evY.toEvalExpr
          have hext2 := hext1.trans evY.heap_extends
          have hokZ := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hzTy (henv.mono hext2 hext2.length_le) evZ.toEvalExpr
          obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp hokA
          obtain ⟨ny, hny⟩ := (ValOk_u32 ..).mp hokY
          obtain ⟨nz, hnz⟩ := (ValOk_u32 ..).mp hokZ
          obtain ⟨hr, rfl⟩ := spec.peep.add3 na ny nz va vy vz hm r h' hna hny hnz hfn.toEvalFn
          let vyz := u32ValOfNat F ((ny + nz) % U32.base)
          have hvyz : isU32Val ((ny + nz) % U32.base) vyz := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
          have hr' : isU32Val ((na + (ny + nz) % U32.base) % U32.base) r := by
            rwa [Peephole.add3_right_nat]
          rw [qualifyExprF_call]
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          refine .call hu32D (.cons evA (.cons ?_ .nil))
            (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na _ va vyz r h' hna hvyz hr')
          rw [qualifyExprF_call]
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call hu32D (.cons evY (.cons evZ .nil))
            (by simpa [instanceName, Instance.symbol] using spec.add_mk_N ny nz vy vz vyz h' hny hnz hvyz)
    · split at htr
      · next hor =>
        simp only [beq_iff_eq] at hor; subst hor
        obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inr rfl)) hty
        cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, kShr, kShl⟩; rw [hr] at htr; dsimp only at htr
          obtain ⟨hpX, hpair⟩ := matchRotPair_inv hr
          have hxTy : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty := by
            rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hasTy_shift_inv' hSigs h1 haTy).2
          cases hrot : Peephole.rotrFnOf? kShr kShl with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            rw [Lower.callE, qualifyExprF_call] at ev
            simp only [Option.map_some, List.map_nil, List.map_cons] at ev
            obtain ⟨_, vx, hm, _, evX, hfn⟩ := evalExprN_call1_inv ev
            have h1 := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpX hxTy henv evX.toEvalExpr
            subst h1
            have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hxTy henv evX.toEvalExpr
            obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
            rcases rotrFnOf?_inv hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · obtain ⟨hrU, rfl⟩ := spec.peep.rotr16 nx vx hm r h' hnx hfn.toEvalFn
              exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evX hnx hrU
            · obtain ⟨hrU, rfl⟩ := spec.peep.rotr8 nx vx hm r h' hnx hfn.toEvalFn
              exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evX hnx hrU
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                have hxEq := matchXor_eq hxor; subst hxEq
                obtain ⟨_, huTy, hwTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inl rfl)) hxTy
                simp only [Peephole.isHeapPure, Peephole.isHeapPureList, Bool.and_eq_true] at hpX
                obtain ⟨_, hpU, hpW, _⟩ := hpX
                rw [Lower.callE, qualifyExprF_call] at ev
                simp only [Option.map_some, List.map_nil, List.map_cons] at ev
                obtain ⟨_, vu, vw, h1, hm, _, evU, evW, hfn⟩ := evalExprN_call2_inv ev
                have hh1 := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpU huTy henv evU.toEvalExpr
                subst hh1
                have hh2 := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpW hwTy henv evW.toEvalExpr
                subst hh2
                obtain ⟨nu, hnu⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT huTy henv evU.toEvalExpr)
                obtain ⟨nw, hnw⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hwTy henv evW.toEvalExpr)
                let vxor := u32ValOfNat F (Nat.xor nu nw)
                have hvxor : isU32Val (Nat.xor nu nw) vxor :=
                  isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hnu) (isU32Val_lt hnw))
                have evXor : EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [u, w])) hm vxor hm := by
                  rw [qualifyExprF_call]
                  simp only [Option.map_some, List.map_nil, List.map_cons,
                    show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                  exact .call hu32D (.cons evU (.cons evW .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.xor_mk_N nu nw vu vw vxor hm hnu hnw hvxor)
                rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · obtain ⟨hrU, rfl⟩ := spec.peep.xor_rotr12 nu nw vu vw hm r h' hnu hnw hfn.toEvalFn
                  exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evXor hvxor hrU
                · obtain ⟨hrU, rfl⟩ := spec.peep.xor_rotr7 nu nw vu vw hm r h' hnu hnw hfn.toEvalFn
                  exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evXor hvxor hrU
      · split at htr
        · next hsh =>
          cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              cases hty with | call hsig items =>
              cases items with | cons haTy items1 =>
              cases items1 with | cons hbTy items2 =>
              cases items2
              cases hbTy with | var hΓvn =>
              obtain ⟨vvn, hfound, huVn⟩ := hce vn k hl
              rw [Lower.callE] at ev
              rw [qualifyExprF_call] at ev ⊢
              simp only [Option.map_some, List.map_nil, List.map_cons] at ev ⊢
              obtain ⟨_, va, vk, h1, h2, _, evA, evK, hfn⟩ := evalExprN_call2_inv ev
              rw [Lower.callE, Lower.litE, qualifyExprF_call] at evK
              simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal,
                show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl] at evK
              obtain ⟨_, vl, hl1, _, evL, hfnK⟩ := evalExprN_call1_inv evK
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
              obtain ⟨⟨k', hk', hfeq, hvk⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfnK.toEvalFn
              have hkEq : k % 32 = k' := spec.fc.natCast_inj56
                (lt_trans (Nat.mod_lt k (by omega)) (by decide)) hk' (Value.field.inj hfeq)
              subst hkEq
              have hvk' : isU32Val (k % 32) vk := by
                rwa [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt k (by omega)) (by decide))] at hvk
              simp only [Bool.or_eq_true] at hsh
              rcases hsh with hshr | hshl
              · have hq := qualifyName_of_isShrName hshr
                rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
                simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                rw [hq] at hfn ⊢
                obtain ⟨hrU, rfl⟩ := spec.peep.shr na (k % 32) va vk h2 r h' hna hvk' hfn.toEvalFn
                rw [Nat.mod_mod] at hrU
                refine .call hu32D (.cons evA (.cons (by rw [qualifyExprF_var]; exact .var hfound) .nil)) ?_
                simpa [instanceName, Instance.symbol] using
                  spec.shr_mk_N na k va vvn r h' hna (huVn hΓvn) hrU
              · have hq := qualifyName_of_isShlName hshl
                rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
                simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                rw [hq] at hfn ⊢
                obtain ⟨hrU, rfl⟩ := spec.peep.shl na (k % 32) va vk h2 r h' hna hvk' hfn.toEvalFn
                rw [Nat.mod_mod] at hrU
                refine .call hu32D (.cons evA (.cons (by rw [qualifyExprF_var]; exact .var hfound) .nil)) ?_
                simpa [instanceName, Instance.symbol] using
                  spec.shl_mk_N na k va vvn r h' hna (huVn hΓvn) hrU
          | _ => cases htr
        · cases htr
  · cases htr

private theorem evalExprN_tryFuseLet_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {val body e' : Lower.Expr} {tv tb : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hlbV : literalsBounded val = true) (hlbB : literalsBounded body = true)
    (hv : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ val tv)
    (hb : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, tv) :: Γ) body tb)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (hnotNm : nm ∉ env.map Prod.fst)
    (hnotB : ∀ s, hasBoundVar s body = true → s ∉ env.map Prod.fst)
    (ev : EvalExprN world D [] locals (qualifyExprF F e') h r h') :
    EvalExprN world D [] locals (qualifyExprF F (.letValue (.bind nm) val body)) h r h' := by
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hcext : Peephole.extractU32Const? env val with
    | none => simp [hcext] at h1
    | some k =>
      rw [hcext] at h1; dsimp only at h1; split at h1
      · next hnf =>
        simp only [Option.some.injEq] at h1; subst h1
        simp only [Bool.not_eq_true'] at hnf
        obtain ⟨v0, evV, _⟩ := evalExprN_extractU32Const?_mk spec hu32D h hcext hlbV hv hce
        rw [qualifyExprF_letValue']
        exact .letValue evV (matchPattern_bind_ok' nm v0)
          (evalExprN_lift_bind hb.isClean hnf ev)
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        have hvalEq := matchAdd_eq ha; subst hvalEq
        obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hv
        split at h2
        · next y rhs rest =>
          cases hb with | letValue hrhsTy hpY hrestTy =>
          cases hpY
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrhsEq := matchAdd_eq hr; subst hrhsEq
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hrhsTy
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨⟨rfl, hnfQ⟩, hcondRest⟩ := hcond
              have hqTy' := hasTy_drop_bind' hqTy hnfQ
              rw [Lower.letE] at ev
              obtain ⟨vy, h1', evAdd3, evRest⟩ := evalExprN_let_bind_qual_inv ev
              rw [Lower.callE, qualifyExprF_call] at evAdd3
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at evAdd3
              obtain ⟨_, va, vb, vq, ha1, hb1, hm, _, evA, evB, evQ, hfn⟩ := evalExprN_call3_inv evAdd3
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
              have hext2 := hext1.trans evB.heap_extends
              obtain ⟨nq, hnq⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hqTy' (henv.mono hext2 hext2.length_le) evQ.toEvalExpr)
              obtain ⟨hvy, rfl⟩ := spec.peep.add3 na nb nq va vb vq hm vy h1' hna hnb hnq hfn.toEvalFn
              let vnm := u32ValOfNat F ((na + nb) % U32.base)
              have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
              have hvy' : isU32Val (((na + nb) % U32.base + nq) % U32.base) vy := by
                rwa [Peephole.add3_left_nat]
              rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_letValue', qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add" = "UInt32::add" from rfl]
              refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm hb1 hna hnb hvnm))
                (matchPattern_bind_ok' nm vnm) ?_
              have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) hb1 vnm hb1 := by
                rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
              refine .letValue (.call hu32D (.cons evVar (.cons (evalExprN_lift_bind hqTy.isClean hnfQ evQ) .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N _ nq vnm vq vy h1' hvnm hnq hvy'))
                (matchPattern_bind_ok' y vy)
                (evalExprN_lift_bind_under hrestTy.isClean hcondRest evRest)
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨⟨rfl, hnfP⟩, hatomP⟩, hcondRest⟩ := hcond
                have hpTy' := hasTy_drop_bind' hpTy hnfP
                rw [Lower.letE] at ev
                obtain ⟨vy, h1', evAdd3, evRest⟩ := evalExprN_let_bind_qual_inv ev
                rw [Lower.callE, qualifyExprF_call] at evAdd3
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at evAdd3
                obtain ⟨_, vp, va, vb, hp1, ha1, hm, _, evP, evA, evB, hfn⟩ := evalExprN_call3_inv evAdd3
                obtain ⟨rfl, evPm⟩ := evalExprN_isPureU32Atom_heapIndep spec hu32D (h2 := hm) hatomP evP
                obtain ⟨np, hnp⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hpTy' henv evP.toEvalExpr)
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                have hext1 := evA.heap_extends
                obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
                obtain ⟨hvy, rfl⟩ := spec.peep.add3 np na nb vp va vb hm vy h1' hnp hna hnb hfn.toEvalFn
                let vnm := u32ValOfNat F ((na + nb) % U32.base)
                have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
                have hvy' : isU32Val ((np + (na + nb) % U32.base) % U32.base) vy := by
                  rwa [Peephole.add3_right_nat]
                rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_letValue', qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add" = "UInt32::add" from rfl]
                refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm h1' hna hnb hvnm))
                  (matchPattern_bind_ok' nm vnm) ?_
                have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) h1' vnm h1' := by
                  rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
                refine .letValue (.call hu32D (.cons (evalExprN_lift_bind hpTy.isClean hnfP evPm) (.cons evVar .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk_N np _ vp vnm vy h1' hnp hvnm hvy'))
                  (matchPattern_bind_ok' y vy)
                  (evalExprN_lift_bind_under hrestTy.isClean hcondRest evRest)
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hbodyEq := matchAdd_eq hr; subst hbodyEq
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hb
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨rfl, hnfQ⟩ := hcond
              have hqTy' := hasTy_drop_bind' hqTy hnfQ
              rw [Lower.callE, qualifyExprF_call] at ev
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
              obtain ⟨_, va, vb, vq, ha1, hb1, hm, _, evA, evB, evQ, hfn⟩ := evalExprN_call3_inv ev
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
              have hext2 := hext1.trans evB.heap_extends
              obtain ⟨nq, hnq⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hqTy' (henv.mono hext2 hext2.length_le) evQ.toEvalExpr)
              obtain ⟨hvr, rfl⟩ := spec.peep.add3 na nb nq va vb vq hm r h' hna hnb hnq hfn.toEvalFn
              let vnm := u32ValOfNat F ((na + nb) % U32.base)
              have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
              have hvr' : isU32Val (((na + nb) % U32.base + nq) % U32.base) r := by
                rwa [Peephole.add3_left_nat]
              rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add" = "UInt32::add" from rfl]
              refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm hb1 hna hnb hvnm))
                (matchPattern_bind_ok' nm vnm) ?_
              have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) hb1 vnm hb1 := by
                rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
              exact .call hu32D (.cons evVar (.cons (evalExprN_lift_bind hqTy.isClean hnfQ evQ) .nil))
                (by simpa [instanceName, Instance.symbol] using spec.add_mk_N _ nq vnm vq r h' hvnm hnq hvr')
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨rfl, hnfP⟩, hatomP⟩ := hcond
                have hpTy' := hasTy_drop_bind' hpTy hnfP
                rw [Lower.callE, qualifyExprF_call] at ev
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
                obtain ⟨_, vp, va, vb, hp1, ha1, hm, _, evP, evA, evB, hfn⟩ := evalExprN_call3_inv ev
                obtain ⟨rfl, evPm⟩ := evalExprN_isPureU32Atom_heapIndep spec hu32D (h2 := hm) hatomP evP
                obtain ⟨np, hnp⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hpTy' henv evP.toEvalExpr)
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                have hext1 := evA.heap_extends
                obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
                obtain ⟨hvr, rfl⟩ := spec.peep.add3 np na nb vp va vb hm r h' hnp hna hnb hfn.toEvalFn
                let vnm := u32ValOfNat F ((na + nb) % U32.base)
                have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
                have hvr' : isU32Val ((np + (na + nb) % U32.base) % U32.base) r := by
                  rwa [Peephole.add3_right_nat]
                rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add" = "UInt32::add" from rfl]
                refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm h' hna hnb hvnm))
                  (matchPattern_bind_ok' nm vnm) ?_
                have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) h' vnm h' := by
                  rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
                exact .call hu32D (.cons (evalExprN_lift_bind hpTy.isClean hnfP evPm) (.cons evVar .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N np _ vp vnm r h' hnp hvnm hvr')
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨rfl, hx1Ty⟩ := hasTy_shift_inv' hSigs hs1 hv
          split at h3
          · cases h3
          · next hpX1 =>
            have hpX1' : Peephole.isHeapPure x1 = true := by
              cases h : Peephole.isHeapPure x1 <;> simp_all
            split at h3
            · next s2 val2 body2 =>
              simp only [literalsBounded, Bool.and_eq_true] at hlbB
              cases hb with | letValue hval2Ty hpS2 hbody2Ty =>
              cases hpS2
              split at h3
              · cases h3
              · next hs2Ne =>
                have hs2Ne' : s2 ≠ nm := fun heq => hs2Ne (by simp [heq])
                cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  obtain ⟨rfl, hx2Ty⟩ := hasTy_shift_inv' hSigs hs2 hval2Ty
                  split at h3
                  · cases h3
                  · next hchk =>
                    have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                    have hxEq : x1 = x2 := by
                      by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    have hnfX2 : Peephole.occursFree nm x2 = false := by
                      cases h : Peephole.occursFree nm x2
                      · rfl
                      · exact False.elim (hchk (by simp [h]))
                    subst hxEq
                    cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      have buildOr : ∀ {o1 o2 : Lower.Expr} {vy : SourceValue F} {hh : Heap F},
                          Peephole.isVarPair nm s2 o1 o2 = true →
                          EvalExprN world D [] locals (qualifyExprF F (Lower.callE rnm [x1])) hh vy hh →
                          EnvOk enums hh hh.length Γ locals →
                          ∃ v1 v2,
                            EvalExprN world D [] locals (qualifyExprF F val) hh v1 hh ∧
                            EvalExprN world D [] ((nm, v1) :: locals) (qualifyExprF F val2) hh v2 hh ∧
                            EvalExprN world D [] ((s2, v2) :: (nm, v1) :: locals)
                              (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) hh vy hh := by
                        intro o1 o2 vy hh hvp evRot henvH
                        rw [Lower.callE, qualifyExprF_call] at evRot
                        simp only [Option.map_some, List.map_nil, List.map_cons] at evRot
                        obtain ⟨_, vx, hm, _, evX, hfnRot⟩ := evalExprN_call1_inv evRot
                        have hhh := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpX1' hx1Ty henvH evX.toEvalExpr
                        subst hhh
                        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx1Ty henvH evX.toEvalExpr)
                        have hvyRot : isU32Val ((nx >>> (if d1 = true then k1 else k2)) |||
                            ((nx <<< (if d1 = true then k2 else k1)) % U32.base)) vy := by
                          rcases rotrFnOf?_inv hrot with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                          · obtain ⟨hru, _⟩ := spec.peep.rotr16 nx vx hm vy hm hnx hfnRot.toEvalFn
                            rwa [hk1, hk2]
                          · obtain ⟨hru, _⟩ := spec.peep.rotr8 nx vx hm vy hm hnx hfnRot.toEvalFn
                            rwa [hk1, hk2]
                        obtain ⟨v1, ev1, hv1⟩ := evalExprN_shift_mk spec hu32D hSigs hs1 hlbV hv hce evX hnx
                        have evX' := evalExprN_lift_bind (v := v1) hx1Ty.isClean hnfX2 evX
                        have hce1 := constEnvOk_cons_not_mem (val := v1) (tv := u32Ty) hce hnotNm
                        obtain ⟨v2, ev2, hv2⟩ := evalExprN_shift_mk spec hu32D hSigs hs2 hlbB.1 hval2Ty hce1 evX' hnx
                        refine ⟨v1, v2, ev1, ev2, ?_⟩
                        rw [qualifyExprF_call]
                        simp only [Option.map_some, List.map_nil, List.map_cons,
                          show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                        have hvar1 : EvalExprN world D [] ((s2, v2) :: (nm, v1) :: locals) (.var nm) hm v1 hm :=
                          .var (by simp [beq_false_of_ne hs2Ne'])
                        have hvar2 : EvalExprN world D [] ((s2, v2) :: (nm, v1) :: locals) (.var s2) hm v2 hm :=
                          .var (by simp)
                        cases d1 <;> cases d2
                        · exact absurd rfl hdNe
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyRot
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                                (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v1 v2 vy hm hv1 hv2 (by rwa [nat_lor_comm']))
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                                (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v2 v1 vy hm hv2 hv1 hvyRot)
                        · simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2 hvyRot
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                                (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v1 v2 vy hm hv1 hv2 hvyRot)
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                                (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v2 v1 vy hm hv2 hv1 (by rwa [nat_lor_comm']))
                        · exact absurd rfl hdNe
                      have rotPure : ∀ {vy : SourceValue F} {hh hh' : Heap F},
                          EvalExprN world D [] locals (qualifyExprF F (Lower.callE rnm [x1])) hh vy hh' →
                          EnvOk enums hh hh.length Γ locals → hh' = hh := by
                        intro vy hh hh' evRot henvH
                        rw [Lower.callE, qualifyExprF_call] at evRot
                        simp only [Option.map_some, List.map_nil, List.map_cons] at evRot
                        obtain ⟨_, vx, hm, _, evX, hfnRot⟩ := evalExprN_call1_inv evRot
                        have hhh := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpX1' hx1Ty henvH evX.toEvalExpr
                        subst hhh
                        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx1Ty henvH evX.toEvalExpr)
                        rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                        · exact (spec.peep.rotr16 nx vx hm vy hh' hnx hfnRot.toEvalFn).2
                        · exact (spec.peep.rotr8 nx vx hm vy hh' hnx hfnRot.toEvalFn).2
                      split at h3
                      · next y rhs rest =>
                        cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                        cases hpY
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have hrhsEq := matchOr_eq hor; subst hrhsEq
                          split at h3
                          · next hcond =>
                            simp only [Option.some.injEq] at h3; subst h3
                            simp only [Bool.and_eq_true] at hcond
                            obtain ⟨⟨hvp, hcondNm⟩, hcondS2⟩ := hcond
                            rw [Lower.letE] at ev
                            obtain ⟨vy, h1', evRot, evRest⟩ := evalExprN_let_bind_qual_inv ev
                            have hh1 := rotPure evRot henv; subst hh1
                            obtain ⟨v1, v2, ev1, ev2, evOr⟩ := buildOr hvp evRot henv
                            have evRest1 := evalExprN_lift_bind_under (v := v1) hrestTy.isClean hcondNm evRest
                            have evRest2 := evalExprN_lift_bind_under (v := v2) hrestTy.isClean hcondS2 evRest1
                            rw [qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue']
                            exact .letValue ev1 (matchPattern_bind_ok' nm v1)
                              (.letValue ev2 (matchPattern_bind_ok' s2 v2)
                                (.letValue evOr (matchPattern_bind_ok' y vy) evRest2))
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have hbody2Eq := matchOr_eq hor; subst hbody2Eq
                          split at h3
                          · next hvp =>
                            simp only [Option.some.injEq] at h3; subst h3
                            have hh1 := rotPure ev henv; subst hh1
                            obtain ⟨v1, v2, ev1, ev2, evOr⟩ := buildOr hvp ev henv
                            rw [qualifyExprF_letValue', qualifyExprF_letValue']
                            exact .letValue ev1 (matchPattern_bind_ok' nm v1)
                              (.letValue ev2 (matchPattern_bind_ok' s2 v2) evOr)
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            have hvalEq := matchXor_eq hx; subst hvalEq
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inl rfl)) hv
            simp only [literalsBounded, Bool.and_eq_true] at hlbB
            cases hb with | letValue hval1Ty hpS1 hinner =>
            cases hpS1
            cases hinner with | letValue hval2Ty hpS2 hbody2Ty =>
            cases hpS2
            have hnotS1 : s1 ∉ env.map Prod.fst :=
              hnotB s1 (by simp [hasBoundVar, patBoundVars])
            split at h4
            · cases h4
            · next hne =>
              have hs1Nm : s1 ≠ nm := fun heq => hne (by simp [heq])
              have hs2Nm : s2 ≠ nm := fun heq => hne (by simp [heq])
              have hs1S2 : s1 ≠ s2 := fun heq => hne (by simp [heq])
              split at h4
              · next d1 x1 k1 d2 x2 k2 hs1 hs2 =>
                obtain ⟨rfl, _⟩ := hasTy_shift_inv' hSigs hs1 hval1Ty
                obtain ⟨rfl, _⟩ := hasTy_shift_inv' hSigs hs2 hval2Ty
                split at h4
                · cases h4
                · next hchk =>
                  have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                  have hx1Eq : x1 = .var nm := by
                    by_contra hneq; apply hchk; simp [Lower.vE, beq_false_of_ne hneq]
                  have hx2Eq : x2 = .var nm := by
                    by_contra hneq; apply hchk; simp [Lower.vE, beq_false_of_ne hneq]
                  subst hx1Eq; subst hx2Eq
                  dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    have buildChain : ∀ {o1 o2 : Lower.Expr} {vy : SourceValue F} {hh hm : Heap F},
                        Peephole.isVarPair s1 s2 o1 o2 = true →
                        EvalExprN world D [] locals (qualifyExprF F (Lower.callE xfn [a, b])) hh vy hm →
                        EnvOk enums hh hh.length Γ locals →
                        ∃ vxor vs1 vs2,
                          EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm ∧
                          EvalExprN world D [] ((nm, vxor) :: locals) (qualifyExprF F val1) hm vs1 hm ∧
                          EvalExprN world D [] ((s1, vs1) :: (nm, vxor) :: locals) (qualifyExprF F val2) hm vs2 hm ∧
                          EvalExprN world D [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals)
                            (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) hm vy hm := by
                      intro o1 o2 vy hh hm hvp evXr henvH
                      rw [Lower.callE, qualifyExprF_call] at evXr
                      simp only [Option.map_some, List.map_nil, List.map_cons] at evXr
                      obtain ⟨_, va, vb, h1', h2', _, evA, evB, hfnXr⟩ := evalExprN_call2_inv evXr
                      obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henvH evA.toEvalExpr)
                      have hext1 := evA.heap_extends
                      obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henvH.mono hext1 hext1.length_le) evB.toEvalExpr)
                      have hvyRot : isU32Val ((Nat.xor na nb >>> (if d1 = true then k1 else k2)) |||
                          ((Nat.xor na nb <<< (if d1 = true then k2 else k1)) % U32.base)) vy ∧ hm = h2' := by
                        rcases xorRotrFnOf?_inv hxr with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                        · obtain ⟨hru, heq⟩ := spec.peep.xor_rotr12 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
                          rw [hk1, hk2]; exact ⟨hru, heq⟩
                        · obtain ⟨hru, heq⟩ := spec.peep.xor_rotr7 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
                          rw [hk1, hk2]; exact ⟨hru, heq⟩
                      obtain ⟨hvyRot, rfl⟩ := hvyRot
                      let vxor := u32ValOfNat F (Nat.xor na nb)
                      have hvxor : isU32Val (Nat.xor na nb) vxor :=
                        isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
                      have evXor : EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm := by
                        rw [qualifyExprF_call]
                        simp only [Option.map_some, List.map_nil, List.map_cons,
                          show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                        exact .call hu32D (.cons evA (.cons evB .nil))
                          (by simpa [instanceName, Instance.symbol] using spec.xor_mk_N na nb va vb vxor hm hna hnb hvxor)
                      have hce1 := constEnvOk_cons_not_mem (val := vxor) (tv := u32Ty) hce hnotNm
                      have evNm1 : EvalExprN world D [] ((nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                        rw [qualifyExprF_var]; exact .var (by simp)
                      obtain ⟨vs1, evS1, hvs1⟩ := evalExprN_shift_mk spec hu32D hSigs hs1 hlbB.1 hval1Ty hce1 evNm1 hvxor
                      have hce2 := constEnvOk_cons_not_mem (val := vs1) (tv := u32Ty) hce1 hnotS1
                      have evNm2 : EvalExprN world D [] ((s1, vs1) :: (nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                        rw [qualifyExprF_var]; exact .var (by simp [beq_false_of_ne hs1Nm])
                      obtain ⟨vs2, evS2, hvs2⟩ := evalExprN_shift_mk spec hu32D hSigs hs2 hlbB.2.1 hval2Ty hce2 evNm2 hvxor
                      refine ⟨vxor, vs1, vs2, evXor, evS1, evS2, ?_⟩
                      rw [qualifyExprF_call]
                      simp only [Option.map_some, List.map_nil, List.map_cons,
                        show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                      have hvar1 : EvalExprN world D [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals) (.var s1) hm vs1 hm :=
                        .var (by simp [beq_false_of_ne (Ne.symm hs1S2)])
                      have hvar2 : EvalExprN world D [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals) (.var s2) hm vs2 hm :=
                        .var (by simp)
                      cases d1 <;> cases d2
                      · exact absurd rfl hdNe
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hvs1 hvs2 hvyRot
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                              (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs1 vs2 vy hm hvs1 hvs2 (by rwa [nat_lor_comm']))
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                              (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs2 vs1 vy hm hvs2 hvs1 hvyRot)
                      · simp only [↓reduceIte, Bool.false_eq_true] at hvs1 hvs2 hvyRot
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                              (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs1 vs2 vy hm hvs1 hvs2 hvyRot)
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                              (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs2 vs1 vy hm hvs2 hvs1 (by rwa [nat_lor_comm']))
                      · exact absurd rfl hdNe
                    split at h4
                    · next y rhs rest =>
                      cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                      cases hpY
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have hrhsEq := matchOr_eq hor; subst hrhsEq
                        split at h4
                        · next hcond =>
                          simp only [Option.some.injEq] at h4; subst h4
                          simp only [Bool.and_eq_true] at hcond
                          obtain ⟨⟨⟨hvp, hcondNm⟩, hcondS1⟩, hcondS2⟩ := hcond
                          rw [Lower.letE] at ev
                          obtain ⟨vy, hm, evXr, evRest⟩ := evalExprN_let_bind_qual_inv ev
                          obtain ⟨vxor, vs1, vs2, evXor, evS1, evS2, evOr⟩ := buildChain hvp evXr henv
                          have evR1 := evalExprN_lift_bind_under (v := vxor) hrestTy.isClean hcondNm evRest
                          have evR2 := evalExprN_lift_bind_under (v := vs1) hrestTy.isClean hcondS1 evR1
                          have evR3 := evalExprN_lift_bind_under (v := vs2) hrestTy.isClean hcondS2 evR2
                          rw [qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue']
                          exact .letValue evXor (matchPattern_bind_ok' nm vxor)
                            (.letValue evS1 (matchPattern_bind_ok' s1 vs1)
                              (.letValue evS2 (matchPattern_bind_ok' s2 vs2)
                                (.letValue evOr (matchPattern_bind_ok' y vy) evR3)))
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have hbody2Eq := matchOr_eq hor; subst hbody2Eq
                        split at h4
                        · next hvp =>
                          simp only [Option.some.injEq] at h4; subst h4
                          obtain ⟨vxor, vs1, vs2, evXor, evS1, evS2, evOr⟩ := buildChain hvp ev henv
                          rw [qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue']
                          exact .letValue evXor (matchPattern_bind_ok' nm vxor)
                            (.letValue evS1 (matchPattern_bind_ok' s1 vs1)
                              (.letValue evS2 (matchPattern_bind_ok' s2 vs2) evOr))
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            have hvalEq := matchXor_eq hx; subst hvalEq
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inl rfl)) hv
            have buildHalf : ∀ {e1 e2 : Lower.Expr} {kShr kShl : Nat} {xfn : String}
                {vy : SourceValue F} {hh hm : Heap F},
                Peephole.matchRotPair env e1 e2 = some (.var nm, kShr, kShl) →
                Peephole.xorRotrFnOf? kShr kShl = some xfn →
                literalsBounded e1 = true → literalsBounded e2 = true →
                HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, u32Ty) :: Γ) e1 u32Ty →
                HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, u32Ty) :: Γ) e2 u32Ty →
                EvalExprN world D [] locals (qualifyExprF F (Lower.callE xfn [a, b])) hh vy hm →
                EnvOk enums hh hh.length Γ locals →
                ∃ vxor,
                  EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm ∧
                  EvalExprN world D [] ((nm, vxor) :: locals)
                    (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) hm vy hm := by
              intro e1 e2 kShr kShl xfn vy hh hm hrp hxr hlb1 hlb2 hty1 hty2 evXr henvH
              rw [Lower.callE, qualifyExprF_call] at evXr
              simp only [Option.map_some, List.map_nil, List.map_cons] at evXr
              obtain ⟨_, va, vb, h1', h2', _, evA, evB, hfnXr⟩ := evalExprN_call2_inv evXr
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henvH evA.toEvalExpr)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henvH.mono hext1 hext1.length_le) evB.toEvalExpr)
              have hvyRot : isU32Val ((Nat.xor na nb >>> kShr) ||| ((Nat.xor na nb <<< kShl) % U32.base)) vy ∧ hm = h2' := by
                rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact spec.peep.xor_rotr12 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
                · exact spec.peep.xor_rotr7 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
              obtain ⟨hvyRot, rfl⟩ := hvyRot
              let vxor := u32ValOfNat F (Nat.xor na nb)
              have hvxor : isU32Val (Nat.xor na nb) vxor :=
                isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
              have evXor : EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm := by
                rw [qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                exact .call hu32D (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.xor_mk_N na nb va vb vxor hm hna hnb hvxor)
              have hce1 := constEnvOk_cons_not_mem (val := vxor) (tv := u32Ty) hce hnotNm
              have evNm : EvalExprN world D [] ((nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                rw [qualifyExprF_var]; exact .var (by simp)
              exact ⟨vxor, evXor, evalExprN_rotPair_mk spec hu32D hSigs hrp hlb1 hlb2 hty1 hty2 hce1 evNm hvxor hvyRot⟩
            split at htr
            · next y rhs rest =>
              simp only [literalsBounded, Bool.and_eq_true] at hlbB
              cases hb with | letValue hrhsTy hpY hrestTy =>
              cases hpY
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have hrhsEq := matchOr_eq hor; subst hrhsEq
                obtain ⟨rfl, hty1, hty2⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inr rfl)) hrhsTy
                have hlbRhs := literalsBounded_call_args hlbB.1
                simp only [literalsBoundedList, Bool.and_eq_true] at hlbRhs
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hnot =>
                    have hxEq : x = .var nm := by
                      by_contra hneq; apply hnot; simp [Lower.vE, beq_false_of_ne hneq]
                    subst hxEq
                    have hcondNm : (nm == y || !Peephole.occursFree nm rest) = true := by
                      by_contra hf; apply hnot; simp [Bool.eq_false_iff.mpr hf]
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rw [Lower.letE] at ev
                      obtain ⟨vy, hm, evXr, evRest⟩ := evalExprN_let_bind_qual_inv ev
                      obtain ⟨vxor, evXor, evOr⟩ :=
                        buildHalf hrp hxr hlbRhs.1 hlbRhs.2.1 hty1 hty2 evXr henv
                      rw [qualifyExprF_letValue', qualifyExprF_letValue']
                      exact .letValue evXor (matchPattern_bind_ok' nm vxor)
                        (.letValue evOr (matchPattern_bind_ok' y vy)
                          (evalExprN_lift_bind_under hrestTy.isClean hcondNm evRest))
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have hbodyEq := matchOr_eq hor; subst hbodyEq
                obtain ⟨rfl, hty1, hty2⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inr rfl)) hb
                have hlbOr := literalsBounded_call_args hlbB
                simp only [literalsBoundedList, Bool.and_eq_true] at hlbOr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hnot =>
                    have hxEq : x = .var nm := by
                      by_contra hneq; apply hnot; simp [Lower.vE, beq_false_of_ne hneq]
                    subst hxEq
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      obtain ⟨vxor, evXor, evOr⟩ :=
                        buildHalf hrp hxr hlbOr.1 hlbOr.2.1 hty1 hty2 ev henv
                      rw [qualifyExprF_letValue']
                      exact .letValue evXor (matchPattern_bind_ok' nm vxor) evOr

private theorem fuseArms_eq_map' (env : Peephole.ConstEnv) (arms : List (Lower.Pat × Lower.Expr)) :
    Peephole.fuseArms env arms =
      arms.map fun arm => (arm.1, Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.fuseArms, ih]

mutual

private theorem evalExprN_fuseExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
      {e : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      literalsBounded e = true →
      NoLetShadow scope e →
      (∀ k ∈ env.map Prod.fst, k ∈ scope) →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalExprN world D [] locals (qualifyExprF F (Peephole.fuseExpr env e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, _, _, _, .literal, _, _, ev => ev
  | _, _, _, _, _, _, _, _, _, _, _, _, .var _, _, _, ev => ev
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .tuple items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .array _ items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .repeat hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .index hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hp
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .project hx _, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hp
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .slice _ hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hs
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .construct _ _ _ _ _ items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .builtin items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs) ha
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .store hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .load hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hl
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .hint _ hx, henv, hce, ev => by
    simp only [literalsBounded] at hlb
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) ht
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .neg hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hop
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .binary hl hr, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨_, hnsL, hnsR⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsL hsub hl henv hce evL
      have hext := evL'.heap_extends
      have evR' := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 hnsR hsub hr
        (henv.mono hext hext.length_le) hce evR
      exact .binary evL' evR' hop
  | env, _, Γ, locals, .call nm (some []) xs, t, h, h', r, hlb, hns, hsub, .call hsig items, henv, hce, ev => by
    simp only [Peephole.fuseExpr] at ev
    have hlbXs := literalsBounded_call_args hlb
    have hlbXs' := literalsBounded_fuseList env hlbXs
    have htyCall' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
        (.call nm (some []) (Peephole.fuseList env xs)) t :=
      .call hsig (hasTy_fuseList hSigs env items)
    have evCall' : EvalExprN world D [] locals
        (qualifyExprF F (.call nm (some []) (Peephole.fuseList env xs))) h r h' := by
      cases htr : Peephole.tryFuseCall env nm (some []) (Peephole.fuseList env xs) with
      | none => simpa [htr] using ev
      | some e' =>
        rw [htr, Option.getD_some] at ev
        exact evalExprN_tryFuseCall_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          htr hlbXs' htyCall' henv hce ev
    rw [qualifyExprF_call] at evCall' ⊢
    cases evCall' with | call hlt evArgs hfn =>
      exact .call hlt
        (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlbXs hns hsub items henv hce evArgs) hfn
  | env, scope, Γ, locals, .letValue p v b, tb, h, h', r, hlb, hns, hsub,
      .letValue (tx := tv) (Δ := Δ) hv hp hb, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨hnp, _, hnsV, hnsB⟩
    cases p with
    | bind nm =>
      cases hp
      simp only [Peephole.fuseExpr] at ev
      let v' := Peephole.fuseExpr env v
      let env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env v' with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      let b' := Peephole.fuseExpr env' b
      have hlbV' : literalsBounded v' = true := literalsBounded_fuseExpr env hlb.1
      have hlbB' : literalsBounded b' = true := literalsBounded_fuseExpr env' hlb.2
      have hv' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ v' tv := hasTy_fuseExpr hSigs env hv
      have hb' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, tv) :: Γ) b' tb := hasTy_fuseExpr hSigs env' hb
      have hnotNm : nm ∉ env.map Prod.fst := fun hmem => hnp nm (by simp [patBoundVars]) (hsub nm hmem)
      have hnotB' : ∀ s, hasBoundVar s b' = true → s ∉ env.map Prod.fst := by
        intro s hs hmem
        have hsB := hasBoundVar_fuseExpr_sub s env' b hs
        have hfalse := noLetShadow_implies_noBoundVar hnsB s (List.mem_append_right _ (hsub s hmem))
        rw [hfalse] at hsB; cases hsB
      have evLet' : EvalExprN world D [] locals (qualifyExprF F (.letValue (.bind nm) v' b')) h r h' := by
        cases htr : Peephole.tryFuseLet env nm v' b' with
        | none =>
          change EvalExprN world D [] locals (qualifyExprF F ((Peephole.tryFuseLet env nm v' b').getD (.letValue (.bind nm) v' b'))) h r h' at ev
          simpa [htr] using ev
        | some e' =>
          change EvalExprN world D [] locals (qualifyExprF F ((Peephole.tryFuseLet env nm v' b').getD (.letValue (.bind nm) v' b'))) h r h' at ev
          rw [htr, Option.getD_some] at ev
          exact evalExprN_tryFuseLet_backward hnd hHas hProv hLib spec hu32D hWT hSigs
            htr hlbV' hlbB' hv' hb' henv hce hnotNm hnotB' ev
      rw [qualifyExprF_letValue'] at evLet' ⊢
      cases evLet' with | letValue evV' hm evB' =>
        rename_i inp _ _
        have evV := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsV hsub hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern .bind hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        have hsub' : ∀ k ∈ env'.map Prod.fst, k ∈ patBoundVars (.bind nm) ++ scope := by
          intro k hk
          dsimp only [env'] at hk
          cases hcext : Peephole.extractU32Const? env v' with
          | none =>
            rw [hcext] at hk; exact List.mem_append_right _ (hsub k (envRemove_subset hk))
          | some _ =>
            rw [hcext] at hk
            rcases List.mem_cons.mp hk with rfl | htl
            · exact List.mem_append_left _ (by simp [patBoundVars])
            · exact List.mem_append_right _ (hsub k (envRemove_subset htl))
        have hceB : ConstEnvOk env' ([(nm, inp)] ++ locals) ([(nm, tv)] ++ Γ) := by
          dsimp only [env']
          cases hcext : Peephole.extractU32Const? env v' with
          | none => exact constEnvOk_envRemove (by simp) (by simp) hce
          | some k =>
            refine constEnvOk_cons_val hce fun htv => ?_
            subst htv
            exact (evalExpr_extractU32Const?_sound spec.toU32WorldSpec hcext hlbV' hv' hce evV'.toEvalExpr).1
        exact .letValue evV (matchPattern_bind_ok' nm inp)
          (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env' hlb.2 hnsB hsub' hb henvB hceB evB')
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.fuseExpr] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i _ _ bs
        have evV := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsV hsub hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern hp hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomB := matchPattern_names_of_simple hp.isSimple hm
        have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
        rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
        exact .letValue evV hm
          (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlb.2 hnsB
            (fun k hk => List.mem_append_right _ (hsub k (envRemove_subset hk))) hb henvB hceB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | env, scope, Γ, locals, .matchValue s arms, _, h, h', r, hlb, hns, hsub,
      .matchValue hs harms, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨hnsS, hnsArms⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS' hsel evB' =>
      have evS := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsS hsub hs henv hce evS'
      have hokS := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hs henv evS.toEvalExpr
      have hext := evS.heap_extends
      rw [map_qualifyArmsF, fuseArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1,
            qualifyExprF F (Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, hm, hselOrig⟩ :=
        selectArm_mapBody (fun p b => Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames p) env) b) hsel'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hlbB := literalsBounded_mem_arms hlb.2 hmem
      have ⟨_, hnsB⟩ := noLetShadowArms_mem hnsArms hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      have hdomB := matchPattern_names_of_simple hp.isSimple hm
      have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
      rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
      have hsub' : ∀ k ∈ (Peephole.envRemove (Peephole.patBoundNames p) env).map Prod.fst,
          k ∈ patBoundVars p ++ scope :=
        fun k hk => List.mem_append_right _ (hsub k (envRemove_subset hk))
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evS hselOrig
        (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlbB hnsB hsub' hb henvB hceB evB')
termination_by _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_fuseExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
      {xs : List Lower.Expr} {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      literalsBoundedList xs = true →
      NoLetShadowList scope xs →
      (∀ k ∈ env.map Prod.fst, k ∈ scope) →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalArgsN world D [] locals ((Peephole.fuseList env xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, ev => by cases ev; exact .nil
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .cons hd tl, henv, hce, ev => by
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    rcases hns with ⟨_, hnsH, hnsT⟩
    cases ev with | cons evH evT =>
      have evH' := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsH hsub hd henv hce evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 hnsT hsub tl
          (henv.mono hext hext.length_le) hce evT)
termination_by _ _ _ _ xs _ _ _ _ _ _ _ _ _ _ _ => sizeOf xs

end

private theorem evalExprN_peephole_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
    {e : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (hlb : literalsBounded e = true)
    (hns : NoLetShadow scope e)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExprN world D [] locals (qualifyExprF F (Peephole.rewriteExpr e)) h r h') :
    EvalExprN world D [] locals (qualifyExprF F e) h r h' := by
  have htyExt := hasTy_to_sigsWithU32OfField hSigs hty
  have hlbFused := literalsBounded_fuseExpr [] hlb
  have htyFused := hasTy_fuseExpr hSigs [] htyExt
  have evFused : EvalExprN world D [] locals (qualifyExprF F (Peephole.fuseExpr [] e)) h r h' :=
    evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs []
      hlbFused htyFused henv (constEnvOk_nil locals Γ) ev
  exact evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs []
    hlb hns (fun _ hk => by cases hk) htyExt henv (constEnvOk_nil locals Γ) evFused


end ExtraSigsBridge

end BoundedInlineFuse

end IxCC.AiurBackend.InlineFuseDriverBridge
