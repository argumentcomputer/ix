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

open private evalExprN_let_bind_qual_inv evalExprN_localsAgree_clean
  evalArgsN_localsAgree_clean qualifyExprF_letValue' matchPattern_bind_ok' from IxCCAiur.InlineFuseDriverCore

section BoundedInlineFuse

variable {F : Type} [Field F] [DecidableEq F]

section ExtraSigsBridge

variable {extra : ExtraSigs}

/-! ### Part 5F: Pass 5 (`prefixExpr`, `bindParams` & `inlineCallsM`) at `EvalExprN` -/

private theorem find?_append_map_prefix' {α : Type} (pfx : String)
    {bs loc1 loc2 : List (String × α)} {x : String}
    (hnot : x ∉ bs.map Prod.fst →
      (loc1.find? (·.1 == x)).map Prod.snd = (loc2.find? (·.1 == pfx ++ x)).map Prod.snd) :
    ((bs ++ loc1).find? (·.1 == x)).map Prod.snd =
      (((bs.map fun q => (pfx ++ q.1, q.2)) ++ loc2).find? (·.1 == pfx ++ x)).map Prod.snd := by
  induction bs with
  | nil => exact hnot (by simp)
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.cons_append, List.find?_cons]
    by_cases hx : k = x
    · subst hx; simp
    · have hne : pfx ++ k ≠ pfx ++ x := fun heq => hx (string_append_left_inj heq)
      simp only [beq_false_of_ne hx, beq_false_of_ne hne]
      exact ih fun hn => hnot (by simp [Ne.symm hx, hn])

mutual

private theorem evalExprN_prefixExpr_backward {world : World F} {D : Nat} (pfx : String) :
    ∀ (scope : List String) {locOrig locPref : Environment F Nat} {e : Lower.Expr}
      {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true →
        x ∈ scope ∧ (locOrig.find? (·.1 == x)).map Prod.snd = (locPref.find? (·.1 == pfx ++ x)).map Prod.snd) →
      EvalExprN world D [] locPref (qualifyExprF F (prefixExpr pfx scope e)) h r h' →
      EvalExprN world D [] locOrig (qualifyExprF F e) h r h'
  | _, _, _, .control .., _, _, _, hc, _, _ | _, _, _, .global .., _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | _, _, _, .literal _, _, _, _, _, _, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | scope, locOrig, locPref, .var x, _, _, r, _, hag, ev => by
    obtain ⟨hmem, heq⟩ := hag x (by simp [hasFreeVar])
    have hcont : scope.contains x = true := List.contains_iff_mem.mpr hmem
    simp only [prefixExpr, hcont, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | var hl =>
      rw [hl] at heq
      cases ho : locOrig.find? (·.1 == x) with
      | none => rw [ho] at heq; cases heq
      | some kv =>
        rw [ho] at heq
        simp only [Option.map_some, Option.some.injEq] at heq
        rcases kv with ⟨k, v⟩; dsimp only at heq; subst heq
        have hk : k = x := by simpa [beq_iff_eq] using List.find?_some ho
        subst hk
        exact .var ho
  | scope, _, _, .tuple xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .array xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .construct _ _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .constructAs _ _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs evs =>
      exact .constructAs (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .record _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record evs =>
      exact .record (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .update _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update evs ha =>
      exact .update (evalArgsN_prefixExprList_backward pfx scope hc hag evs) ha
  | scope, _, _, .builtin _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_prefixExprList_backward pfx scope hc hag evs) ha
  | scope, _, _, .call _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt evs hfn =>
      exact .call hlt (evalArgsN_prefixExprList_backward pfx scope hc hag evs) hfn
  | scope, _, _, .repeat x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_prefixExpr_backward pfx scope hc hag item)
  | scope, _, _, .index x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .slice x _ _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_prefixExpr_backward pfx scope hc hag item) hs
  | scope, _, _, .member x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp =>
      exact .member (evalExprN_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .project x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .store x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_prefixExpr_backward pfx scope hc hag item)
  | scope, _, _, .load x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_prefixExpr_backward pfx scope hc hag item) hl
  | scope, _, _, .hint _ x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_prefixExpr_backward pfx scope (e := x) hc hag item) ht
  | scope, _, _, .neg x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_prefixExpr_backward pfx scope hc hag item) hop
  | scope, _, _, .binary _ l r, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      exact .binary
        (evalExprN_prefixExpr_backward pfx scope hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) evL)
        (evalExprN_prefixExpr_backward pfx scope hc.2 (fun x hx => hag x (by simp [hasFreeVar, hx])) evR) hop
  | scope, locOrig, locPref, .letValue p x b, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr] at ev
    rw [qualifyExprF_letValue'] at ev ⊢
    cases ev with | letValue evX hm' evB =>
      rename_i val middle bs'
      have evXOrig := evalExprN_prefixExpr_backward pfx scope hc.1.2
        (fun z hz => hag z (by simp [hasFreeVar, hz])) evX
      rw [matchPattern_prefixPat pfx val hc.1.1] at hm'
      cases hm : world.matchPattern [] middle (qualifyPatF F p) val with
      | error err => simp [hm, Except.map] at hm'
      | ok opt =>
        cases opt with
        | none => simp [hm, Except.map] at hm'
        | some bs =>
          simp only [hm, Except.map, Option.map_some, Except.ok.injEq,
            Option.some.injEq] at hm'
          subst hm'
          have hdom := matchPattern_names_of_simple hc.1.1 hm
          refine .letValue evXOrig hm (evalExprN_prefixExpr_backward pfx (patBoundVars p ++ scope) hc.2 ?_ evB)
          intro z hfz
          refine ⟨?_, find?_append_map_prefix' pfx fun hnot => ?_⟩
          · by_cases hp : z ∈ patBoundVars p
            · exact List.mem_append_left _ hp
            · exact List.mem_append_right _ (hag z (by simp [hasFreeVar, hp, hfz])).1
          · rw [hdom] at hnot
            exact (hag z (by simp [hasFreeVar, hnot, hfz])).2
  | scope, locOrig, locPref, .matchValue s arms, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      have evSOrig := evalExprN_prefixExpr_backward pfx scope hc.1
        (fun z hz => hag z (by simp [hasFreeVar, hz])) evS
      rw [map_qualifyArmsF] at hsel
      obtain ⟨p, b, bs, hmem, rfl, rfl, hm, hselOrig⟩ :=
        selectArm_prefixArms pfx scope hc.2 hsel
      obtain ⟨hpSimple, hbClean⟩ := isCleanArms_iff.mp hc.2 (p, b) hmem
      have hdom := matchPattern_names_of_simple hpSimple hm
      rw [← map_qualifyArmsF] at hselOrig
      refine .matchValue evSOrig hselOrig
        (evalExprN_prefixExpr_backward pfx (patBoundVars p ++ scope) hbClean ?_ evB)
      have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
          hasFreeVarArms z arms = true := by
        clear hselOrig hsel evB evS evSOrig hm hdom hag hc
        intro z hnot hfz
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases hd with ⟨p0, b0⟩
          simp only [hasFreeVarArms, Bool.or_eq_true]
          rcases List.mem_cons.mp hmem with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact Or.inl (by simp [hnot, hfz])
          · exact Or.inr (ih htl)
      intro z hfz
      refine ⟨?_, find?_append_map_prefix' pfx fun hnot => ?_⟩
      · by_cases hp : z ∈ patBoundVars p
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (hag z (by simp [hasFreeVar, harmFree z hp hfz])).1
      · rw [hdom] at hnot
        exact (hag z (by simp [hasFreeVar, harmFree z hnot hfz])).2
termination_by _ _ _ e _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_prefixExprList_backward {world : World F} {D : Nat} (pfx : String) :
    ∀ (scope : List String) {locOrig locPref : Environment F Nat} {xs : List Lower.Expr}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true →
        x ∈ scope ∧ (locOrig.find? (·.1 == x)).map Prod.snd = (locPref.find? (·.1 == pfx ++ x)).map Prod.snd) →
      EvalArgsN world D [] locPref ((prefixExprList pfx scope xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locOrig (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, [], _, _, _, _, _, ev => by cases ev; exact .nil
  | scope, _, _, x :: xs, _, _, _, hc, hag, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    cases ev with | cons evH evT =>
      exact .cons
        (evalExprN_prefixExpr_backward pfx scope hc.1 (fun z hz => hag z (by simp [hasFreeVarList, hz])) evH)
        (evalArgsN_prefixExprList_backward pfx scope hc.2 (fun z hz => hag z (by simp [hasFreeVarList, hz])) evT)
termination_by _ _ _ xs _ _ _ _ _ _ => sizeOf xs

end

private theorem evalExprN_bindParams_inv {world : World F} {D : Nat} (pfx : String) :
    ∀ (pNames : List String) (xs : List Lower.Expr) (body : Lower.Expr)
      {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      pNames.length = xs.length →
      isCleanList xs = true →
      (∀ p ∈ pNames, hasFreeVarList (pfx ++ p) xs = false) →
      EvalExprN world D [] locals (qualifyExprF F (bindParams pfx (pNames.zip xs) body)) h r h' →
      ∃ vs hm, vs.length = xs.length ∧
        EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs hm ∧
        EvalExprN world D [] (((pNames.map (pfx ++ ·)).zip vs).reverse ++ locals)
          (qualifyExprF F body) hm r h'
  | [], [], body, locals, h, _, r, _, _, _, ev =>
    ⟨[], h, rfl, .nil, ev⟩
  | p :: ps, x :: xs, body, locals, h, h', r, hlen, hclean, hnf, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hclean
    simp only [List.zip_cons_cons, bindParams] at ev
    obtain ⟨vx, h1, evX, evRest⟩ := evalExprN_let_bind_qual_inv ev
    have hnfP : hasFreeVarList (pfx ++ p) xs = false := by
      have h0 := hnf p List.mem_cons_self
      simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2
    obtain ⟨vs, hm, hlenVs, evXs', evBody⟩ := evalExprN_bindParams_inv pfx ps xs body
      (Nat.succ.inj hlen) hclean.2 (fun q hq => by
        have h0 := hnf q (List.mem_cons_of_mem _ hq)
        simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2) evRest
    have evXs : EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h1 vs hm := by
      refine evalArgsN_localsAgree_clean hclean.2 (fun z hz => ?_) evXs'
      have hne : z ≠ pfx ++ p := by intro heq; subst heq; rw [hnfP] at hz; cases hz
      simp [beq_false_of_ne (Ne.symm hne)]
    refine ⟨vx :: vs, hm, congrArg Nat.succ hlenVs, .cons evX evXs, ?_⟩
    simpa [List.map_cons, List.zip_cons_cons, List.reverse_cons, List.append_assoc] using evBody

private theorem stateM_bind_eq' {σ α β : Type} (m : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := by
  change (match m.run s with | (a, s') => (f a).run s') = _
  cases m.run s; rfl

private theorem inlineCallsM_run_tuple' (imap : List (String × Fn)) (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.tuple xs)).run c =
      (.tuple ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_array' (imap : List (String × Fn)) (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.array xs)).run c =
      (.array ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_construct' (imap : List (String × Fn)) (ty : String)
    (targs : Option (List Lower.Ty)) (nm : String) (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.construct ty targs nm xs)).run c =
      (.construct ty targs nm ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_builtin' (imap : List (String × Fn)) (op : Builtin)
    (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.builtin op xs)).run c =
      (.builtin op ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_repeat' (imap : List (String × Fn)) (x : Lower.Expr) (n c : Nat) :
    (inlineCallsM imap (.repeat x n)).run c =
      (.repeat ((inlineCallsM imap x).run c).1 n, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_index' (imap : List (String × Fn)) (x : Lower.Expr) (i c : Nat) :
    (inlineCallsM imap (.index x i)).run c =
      (.index ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_slice' (imap : List (String × Fn)) (x : Lower.Expr) (a : Nat) (b : Option Nat) (c : Nat) :
    (inlineCallsM imap (.slice x a b)).run c =
      (.slice ((inlineCallsM imap x).run c).1 a b, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_project' (imap : List (String × Fn)) (x : Lower.Expr) (i c : Nat) :
    (inlineCallsM imap (.project x i)).run c =
      (.project ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_store' (imap : List (String × Fn)) (x : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.store x)).run c =
      (.store ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_load' (imap : List (String × Fn)) (x : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.load x)).run c =
      (.load ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_hint' (imap : List (String × Fn)) (ty : Lower.Ty) (x : Lower.Expr)
    (ch : String) (c : Nat) :
    (inlineCallsM imap (.hint ty x ch)).run c =
      (.hint ty ((inlineCallsM imap x).run c).1 ch, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_neg' (imap : List (String × Fn)) (x : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.neg x)).run c =
      (.neg ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_binary' (imap : List (String × Fn)) (op : BinOp)
    (l r : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.binary op l r)).run c =
      (.binary op ((inlineCallsM imap l).run c).1 ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).1,
       ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsM_run_letValue' (imap : List (String × Fn)) (p : Lower.Pat)
    (v b : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.letValue p v b)).run c =
      (.letValue p ((inlineCallsM imap v).run c).1 ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).1,
       ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsM_run_matchValue' (imap : List (String × Fn)) (s : Lower.Expr)
    (arms : List (Lower.Pat × Lower.Expr)) (c : Nat) :
    (inlineCallsM imap (.matchValue s arms)).run c =
      (.matchValue ((inlineCallsM imap s).run c).1 ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).1,
       ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsListM_run_cons' (imap : List (String × Fn)) (x : Lower.Expr)
    (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsListM imap (x :: xs)).run c =
      (((inlineCallsM imap x).run c).1 :: ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).1,
       ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).2) := by
  rw [inlineCallsListM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsArmsM_run_cons' (imap : List (String × Fn)) (p : Lower.Pat) (b : Lower.Expr)
    (rest : List (Lower.Pat × Lower.Expr)) (c : Nat) :
    (inlineCallsArmsM imap ((p, b) :: rest)).run c =
      ((p, ((inlineCallsM imap b).run c).1) :: ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).1,
       ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).2) := by
  rw [inlineCallsArmsM, stateM_bind_eq', stateM_bind_eq']; rfl

private theorem inlineCallsM_run_call_cases' (imap : List (String × Fn)) (nm : String)
    (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.call nm (some []) xs)).run c =
      (.call nm (some []) ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) ∨
    (∃ callee, imap.lookup nm = some callee ∧
      callee.params.length = ((inlineCallsListM imap xs).run c).1.length ∧
      (inlineCallsM imap (.call nm (some []) xs)).run c =
        (bindParams (inlinePfx ((inlineCallsListM imap xs).run c).2)
          ((callee.params.map Prod.fst).zip ((inlineCallsListM imap xs).run c).1)
          (prefixExpr (inlinePfx ((inlineCallsListM imap xs).run c).2)
            (callee.params.map Prod.fst) callee.body),
         ((inlineCallsListM imap xs).run c).2 + 1)) := by
  cases hl : imap.lookup nm with
  | none =>
    exact Or.inl (by rw [inlineCallsM, stateM_bind_eq', hl]; rfl)
  | some callee =>
    by_cases hlen : callee.params.length = ((inlineCallsListM imap xs).run c).1.length
    · refine Or.inr ⟨callee, rfl, hlen, ?_⟩
      rw [inlineCallsM, stateM_bind_eq', hl]
      dsimp only
      simp only [beq_iff_eq.mpr hlen, ↓reduceIte]
      rfl
    · refine Or.inl ?_
      rw [inlineCallsM, stateM_bind_eq', hl]
      dsimp only
      rw [beq_false_of_ne hlen]
      rfl

private theorem inlineMapValid_closed' {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst :=
  fun nm callee hl u hu => hasFreeVar_of_hasTy (hvalid.mem nm callee hl).2.2.2.2.2.2.2.1 u hu

private theorem find?_append_of_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∈ l1.map Prod.fst → (l1 ++ l2).find? (·.1 == x) = l1.find? (·.1 == x)
  | [], _, _, hmem => by cases hmem
  | (k, _) :: tl, l2, x, hmem => by
    simp only [List.cons_append, List.find?_cons]
    by_cases hx : k = x
    · subst hx; simp
    · simp only [beq_false_of_ne hx]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact find?_append_of_mem_poly' (hmem.resolve_left (Ne.symm hx))

private theorem armsNoPrefixGe_mem' {c : Nat} {arms : List (Lower.Pat × Lower.Expr)}
    {p : Lower.Pat} {b : Lower.Expr}
    (h : ArmsNoPrefixGe c arms) (hmem : (p, b) ∈ arms) : ExprNoPrefixGe c b := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact exprNoPrefixGe_arm_body h
    · exact ih (armsNoPrefixGe_tail h) htl

private theorem selectArm_inlineCallsArmsM' {world : World F} {h : Heap F}
    {imap : List (String × Fn)}
    (hcl : ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} (c : Nat) {v : SourceValue F} {bs : Environment F Nat}
      {branch' : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
          (((inlineCallsArmsM imap arms).run c).1.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        .ok (some (bs, branch')) →
      ∃ p b c_b, (p, b) ∈ arms ∧ c ≤ c_b ∧
        branch' = qualifyExprF F ((inlineCallsM imap b).run c_b).1 ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) ∧
        SourceSemantics.selectArm world [] h v
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F b))
  | [], _, _, _, _, hsel => by simp [inlineCallsArmsM, StateT.run, pure, StateT.pure, SourceSemantics.selectArm, Except.pure] at hsel
  | (p, b) :: rest, c, v, bs, branch', hsel => by
    rw [inlineCallsArmsM_run_cons'] at hsel
    simp only [List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error err => simp [hm, bind, Except.bind] at hsel
    | ok opt =>
      cases opt with
      | none =>
        simp only [hm, bind, Except.bind] at hsel ⊢
        obtain ⟨p0, b0, cb, hmem, hle, hbr, hm0, hsel0⟩ :=
          selectArm_inlineCallsArmsM' hcl (c := ((inlineCallsM imap b).run c).2) hsel
        exact ⟨p0, b0, cb, List.mem_cons_of_mem _ hmem,
          Nat.le_trans (inlineCallsM_vars hcl b c).1 hle, hbr, hm0, hsel0⟩
      | some bs0 =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, c, List.mem_cons_self, Nat.le_refl c, rfl, hm, ⟨rfl, rfl⟩⟩

mutual

/-- **Depth-Bounded Stage 5 (`inlineCallsM`) Backward Soundness (`D → D + 1`):**
every inlined callee body evaluated at depth `D` wraps back into a depth-`D` `EvalFnN` call
at caller depth `D + 1`, with zero `u32D` requirement! -/
private theorem evalExprN_inlineCallsM_backward {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)} {D : Nat}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Lower.Expr} {t : Lower.Ty} (c : Nat)
      {h h' : Heap F} {r : SourceValue F},
      ExprNoPrefixGe c e →
      HasTy sigs enums Γ e t →
      EvalExprN world D [] locals (qualifyExprF F ((inlineCallsM imap e).run c).1) h r h' →
      EvalExprN world (D + 1) [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, .literal, ev => ev.mono (Nat.le_succ D)
  | _, _, _, _, _, _, _, _, _, .var _, ev => ev.mono (Nat.le_succ D)
  | _, _, _, _, c, _, _, _, hnp, .tuple items, ev => by
    rw [inlineCallsM_run_tuple'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .array _ items, ev => by
    rw [inlineCallsM_run_array'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .repeat hx, ev => by
    rw [inlineCallsM_run_repeat'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_inlineCallsM_backward hvalid c hnp hx item)
  | _, _, _, _, c, _, _, _, hnp, .index hx, ev => by
    rw [inlineCallsM_run_index'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hp
  | _, _, _, _, c, _, _, _, hnp, .project hx _, ev => by
    rw [inlineCallsM_run_project'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hp
  | _, _, _, _, c, _, _, _, hnp, .slice _ hx, ev => by
    rw [inlineCallsM_run_slice'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hs
  | _, _, _, _, c, _, _, _, hnp, .construct _ _ _ _ _ items, ev => by
    rw [inlineCallsM_run_construct'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .builtin items, ev => by
    rw [inlineCallsM_run_builtin'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs) ha
  | _, _, _, _, c, _, _, _, hnp, .store hx, ev => by
    rw [inlineCallsM_run_store'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_inlineCallsM_backward hvalid c hnp hx item)
  | _, _, _, _, c, _, _, _, hnp, .load hx, ev => by
    rw [inlineCallsM_run_load'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hl
  | _, _, .hint _ x _, _, c, _, _, _, hnp, .hint _ hx, ev => by
    rw [inlineCallsM_run_hint'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_inlineCallsM_backward hvalid c (e := x) hnp hx item) ht
  | _, _, _, _, c, _, _, _, hnp, .neg hx, ev => by
    rw [inlineCallsM_run_neg'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hop
  | _, _, .binary _ l r, _, c, _, _, _, hnp, .binary hl hr, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl l c).1
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((inlineCallsM imap l).run c).2 r :=
      (ExprNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩)
    rw [inlineCallsM_run_binary'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      exact .binary
        (evalExprN_inlineCallsM_backward hvalid c hnpL hl evL)
        (evalExprN_inlineCallsM_backward hvalid _ hnpR hr evR) hop
  | _, _, .letValue _ v _, _, c, _, _, _, hnp, .letValue hx _ hb, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl v c).1
    rw [inlineCallsM_run_letValue'] at ev
    rw [qualifyExprF_letValue'] at ev ⊢
    cases ev with | letValue evX hm evB =>
      exact .letValue
        (evalExprN_inlineCallsM_backward hvalid c (exprNoPrefixGe_letValue_rhs hnp) hx evX)
        hm
        (evalExprN_inlineCallsM_backward hvalid _ ((exprNoPrefixGe_letValue_body hnp).mono hle) hb evB)
  | _, _, .matchValue s _, _, c, _, _, _, hnp, .matchValue hs harms, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl s c).1
    rw [inlineCallsM_run_matchValue'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      have evSOrig := evalExprN_inlineCallsM_backward hvalid c (exprNoPrefixGe_matchValue_scrut hnp) hs evS
      rw [map_qualifyArmsF] at hsel
      obtain ⟨p, b, cb, hmem, hleCb, rfl, _, hselOrig⟩ :=
        selectArm_inlineCallsArmsM' hcl (c := ((inlineCallsM imap s).run c).2) hsel
      obtain ⟨_, _, hb⟩ := harms.mem hmem
      have hnpB := (armsNoPrefixGe_mem' (armsNoPrefixGe_matchValue hnp) hmem).mono (Nat.le_trans hle hleCb)
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evSOrig hselOrig (evalExprN_inlineCallsM_backward hvalid cb hnpB hb evB)
  | Γ, locals, .call nm (some []) xs, t, c, h, h', r, hnp, .call hsig items, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hxsV := inlineCallsListM_vars hcl xs c
    have hxsTy := hasTyList_inlineCallsListM hvalid c hnp items
    rcases inlineCallsM_run_call_cases' imap nm xs c with hno | ⟨callee, hl, hlen, hres⟩
    · rw [hno] at ev
      rw [qualifyExprF_call] at ev ⊢
      cases ev with | call hlt evs hfn =>
        exact .call (Nat.lt_succ_of_lt hlt)
          (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs) hfn
    · rw [hres] at ev
      obtain ⟨_, _, _, hnoCol, hdist, _, hprovCal, htyCal, _, _, _⟩ := hvalid.mem nm callee hl
      let c1 := ((inlineCallsListM imap xs).run c).2
      let xs' := ((inlineCallsListM imap xs).run c).1
      let pNames := callee.params.map Prod.fst
      have hlen' : pNames.length = xs'.length := by simp [pNames, xs', hlen]
      have hnf : ∀ p ∈ pNames, hasFreeVarList (inlinePfx c1 ++ p) xs' = false := by
        intro p _
        cases hf : hasFreeVarList (inlinePfx c1 ++ p) xs' with
        | false => rfl
        | true =>
          exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.1 _ (hxsV.2.1 _ hf)) hxsV.1 p)
      obtain ⟨vs, hm, hlenVs, evArgs', evBodyPref⟩ :=
        evalExprN_bindParams_inv (inlinePfx c1) pNames xs'
          (prefixExpr (inlinePfx c1) pNames callee.body) hlen' hxsTy.isClean hnf ev
      have evArgsOrig := evalArgsN_inlineCallsListM_backward hvalid c hnp items evArgs'
      have hnd : pNames.Nodup := nodup_of_allDistinct hdist
      have hndPref : ((pNames.map (inlinePfx c1 ++ ·)).zip vs |>.map Prod.fst).Nodup := by
        have hmapEq : ((pNames.map (inlinePfx c1 ++ ·)).zip vs).map Prod.fst = pNames.map (inlinePfx c1 ++ ·) :=
          List.map_fst_zip (by simp [hlen', hlenVs])
        rw [hmapEq]
        exact hnd.map fun _ _ heq => string_append_left_inj heq
      have evBodyOrig : EvalExprN world D [] (pNames.zip vs) (qualifyExprF F callee.body) hm r h' := by
        refine evalExprN_prefixExpr_backward (inlinePfx c1) pNames htyCal.isClean (fun x hfx => ?_) evBodyPref
        have hxMem : x ∈ pNames := hasFreeVar_of_hasTy htyCal x hfx
        refine ⟨hxMem, ?_⟩
        have hmemRev : inlinePfx c1 ++ x ∈
            (((pNames.map (inlinePfx c1 ++ ·)).zip vs).reverse).map Prod.fst := by
          rw [List.map_reverse]
          refine List.mem_reverse.mpr ?_
          rw [List.map_fst_zip (by simp [hlen', hlenVs])]
          exact List.mem_map.mpr ⟨x, hxMem, rfl⟩
        have hfindApp : ((((pNames.map (inlinePfx c1 ++ ·)).zip vs).reverse ++ locals).find?
            (·.1 == inlinePfx c1 ++ x)) =
            (((pNames.map (inlinePfx c1 ++ ·)).zip vs).reverse).find? (·.1 == inlinePfx c1 ++ x) :=
          find?_append_of_mem_poly' hmemRev
        rw [hfindApp, find?_reverse_of_nodup hndPref]
        have hzipMap : (pNames.map (inlinePfx c1 ++ ·)).zip vs =
            (pNames.zip vs).map (fun q => (inlinePfx c1 ++ q.1, q.2)) := by
          clear hmemRev hfindApp hndPref hnd hlen' hlenVs evArgs' evBodyPref evArgsOrig
          induction pNames generalizing vs with
          | nil => cases vs <;> rfl
          | cons p ps ih =>
            cases vs with
            | nil => rfl
            | cons v vs' => simp [ih]
        rw [hzipMap]
        have hfindPref : ∀ (l : List (String × SourceValue F)),
            ((l.map fun q => (inlinePfx c1 ++ q.1, q.2)).find? (·.1 == inlinePfx c1 ++ x)).map Prod.snd =
            (l.find? (·.1 == x)).map Prod.snd := by
          intro l; induction l with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨k, v⟩
            simp only [List.map_cons, List.find?_cons]
            by_cases hkx : k = x
            · subst hkx; simp
            · have hne : inlinePfx c1 ++ k ≠ inlinePfx c1 ++ x := fun heq => hkx (string_append_left_inj heq)
              simp only [beq_false_of_ne hkx, beq_false_of_ne hne]; exact ih
        exact (hfindPref (pNames.zip vs)).symm
      have hq : qualifyName nm = qualified nm := by simp [qualifyName, hnoCol]
      rw [qualifyExprF_call]
      refine .call (Nat.lt_succ_self D) evArgsOrig ?_
      rw [hq]
      have hfn : EvalFnN world D (qualified nm) vs hm r h' :=
        .intro (hprovCal vs (by rw [hlenVs, ← hlen'])) evBodyOrig
      simpa [instanceName, Instance.symbol] using hfn
termination_by _ _ e _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_inlineCallsListM_backward {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)} {D : Nat}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Lower.Expr} {ts : List Lower.Ty} (c : Nat)
      {h h' : Heap F} {vs : List (SourceValue F)},
      ListNoPrefixGe c xs →
      HasTyList sigs enums Γ xs ts →
      EvalArgsN world D [] locals (((inlineCallsListM imap xs).run c).1.map (qualifyExprF F)) h vs h' →
      EvalArgsN world (D + 1) [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, .nil, ev => by cases ev; exact .nil
  | _, _, x :: xs, _, c, _, _, _, hnp, .cons hd tl, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl x c).1
    have hnpH : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpT : ListNoPrefixGe ((inlineCallsM imap x).run c).2 xs :=
      (ListNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩)
    rw [inlineCallsListM_run_cons'] at ev
    simp only [List.map_cons] at ev ⊢
    cases ev with | cons evH evT =>
      exact .cons (evalExprN_inlineCallsM_backward hvalid c hnpH hd evH)
        (evalArgsN_inlineCallsListM_backward hvalid _ hnpT tl evT)
termination_by _ _ xs _ _ _ _ _ _ _ _ => sizeOf xs

end

/-! ### Part 5G: Pass 6 (`simpExpr`) at `EvalExprN` -/

omit [Field F] [DecidableEq F] in
private theorem lookup_append_of_not_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∉ l1.map Prod.fst → (l1 ++ l2).lookup x = l2.lookup x
  | [], _, _, _ => rfl
  | (k, _) :: tl, l2, x, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.lookup, beq_false_of_ne hnot.1]
    exact lookup_append_of_not_mem_poly' hnot.2

omit [Field F] [DecidableEq F] in
private theorem lookup_append_of_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∈ l1.map Prod.fst → (l1 ++ l2).lookup x = l1.lookup x
  | [], _, _, hmem => by cases hmem
  | (k, _) :: tl, l2, x, hmem => by
    simp only [List.cons_append, List.lookup]
    by_cases hx : x = k
    · subst hx; simp
    · simp only [beq_false_of_ne hx]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact lookup_append_of_mem_poly' (hmem.resolve_left hx)

omit [Field F] [DecidableEq F] in
private theorem find?_append_of_not_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∉ l1.map Prod.fst → (l1 ++ l2).find? (·.1 == x) = l2.find? (·.1 == x)
  | [], _, _, _ => rfl
  | (k, _) :: tl, l2, x, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne (Ne.symm hnot.1)]
    exact find?_append_of_not_mem_poly' hnot.2

omit [Field F] [DecidableEq F] in
private theorem not_mem_map_fst_of_lookup_none' {α : Type} {z : String} :
    ∀ {xs : List (String × α)}, xs.lookup z = none → z ∉ xs.map Prod.fst
  | [], _, hm => by cases hm
  | (k, _) :: tl, hnone, hm => by
    simp only [List.lookup] at hnone
    by_cases hzk : z = k
    · subst hzk; simp at hnone
    · simp only [beq_false_of_ne hzk] at hnone
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | htl
      · exact hzk rfl
      · exact not_mem_map_fst_of_lookup_none' hnone htl

omit [Field F] [DecidableEq F] in
private theorem hasBoundVarArms_of_mem' {v : String} {p : Lower.Pat} {b : Lower.Expr}
    {arms : List (Lower.Pat × Lower.Expr)}
    (hmem : (p, b) ∈ arms) (hb : hasBoundVar v b = true) :
    hasBoundVarArms v arms = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [hasBoundVarArms, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inl (Or.inr hb)
    · exact Or.inr (ih htl)

omit [Field F] [DecidableEq F] in
private theorem hasTyList_map_var_inv' {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {Γ : TyEnv} :
    ∀ {fvs : List String} {fts : List Lower.Ty},
      HasTyList sigs enums Γ (fvs.map Aiur.Generic.Expr.var) fts →
      List.Forall₂ (fun fv ft => Γ.lookup fv = some ft) fvs fts
  | [], _, .nil => .nil
  | _ :: _, _, .cons (.var hl) tl => .cons hl (hasTyList_map_var_inv' tl)

omit [Field F] [DecidableEq F] in
private theorem hasTy_compactU32_inv' {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {e inner : Lower.Expr} {t : Lower.Ty}
    (hmc : matchCompactU32 e = some inner)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t) :
    t = .field ∧ HasTy (fnSigsOfExt enums extra fns) enums Γ inner u32Ty := by
  rw [matchCompactU32_inv hmc] at hty
  cases hty with | call hsig1 items1 =>
  cases items1 with | cons hcmp items1' =>
  cases items1'
  rw [show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
      fnSigsOfExt_lib fns rfl] at hsig1
  injection hsig1 with hsig1; cases hsig1
  cases hcmp with | call hsig2 items2 =>
  cases items2 with | cons hinner items2' =>
  cases items2'
  rw [show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
      fnSigsOfExt_lib fns rfl] at hsig2
  injection hsig2 with hsig2; cases hsig2
  exact ⟨rfl, hinner⟩

omit [Field F] [DecidableEq F] in
private theorem ctorTyInv_shadow' {ctors : CtorMap} {enums : List Aiur.Generic.EnumDecl}
    {ΓOpt Δ : TyEnv} {bs : List String} {a : AliasMap} {m : AliasMap}
    (hc : CtorTyInv ctors enums ΓOpt) (hdom : Δ.map Prod.fst = bs) :
    CtorTyInv (shadowMaps bs a ctors m).2.1 enums (Δ ++ ΓOpt) := by
  intro v en nm fvs hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hfilt
  have hvNot : v ∉ bs := fun hm => by
    have := List.contains_iff_mem.mpr hm; rw [this] at hfilt; cases hfilt.1
  obtain ⟨hvTy, fts, hctor, hall⟩ := hc v en nm fvs hmemOrig
  refine ⟨by rw [lookup_append_of_not_mem_poly' (hdom ▸ hvNot)]; exact hvTy, fts, hctor, ?_⟩
  have hnotAll : ∀ fv ∈ fvs, fv ∉ bs := fun fv hfv hm => by
    have h1 := hfilt.2 fv hfv
    have h2 := List.contains_iff_mem.mpr hm
    rw [h2] at h1; cases h1
  clear hfilt hmem hmemOrig hvNot hvTy hctor hc
  induction hall with
  | nil => exact .nil
  | @cons fv ft fvs' fts' hfv _ ih =>
    refine .cons ?_ (ih fun u hu => hnotAll u (List.mem_cons_of_mem _ hu))
    rw [lookup_append_of_not_mem_poly' (hdom ▸ hnotAll fv List.mem_cons_self)]
    exact hfv

omit [Field F] [DecidableEq F] in
private theorem compactTyInv_shadow' {compacts : AliasMap} {ΓOpt Δ : TyEnv}
    {bs : List String} {a : AliasMap} {c : CtorMap}
    (hm : CompactTyInv compacts ΓOpt) (hdom : Δ.map Prod.fst = bs) :
    CompactTyInv (shadowMaps bs a c compacts).2.2 (Δ ++ ΓOpt) := by
  intro t u hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
  have huNot : u ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.2
  rw [lookup_append_of_not_mem_poly' (hdom ▸ huNot)]
  exact hm t u hmemOrig

omit [Field F] [DecidableEq F] in
private theorem aliasTyInv_shadow' {aliases : AliasMap} {ctors : CtorMap} {compacts : AliasMap}
    {ΓOrig ΓOpt Δ : TyEnv} {p : Lower.Pat} {b : Lower.Expr}
    (hdom : Δ.map Prod.fst = patBoundVars p)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false)
    (hfree : ∀ x, x ∉ patBoundVars p → hasFreeVar x b = true →
      ΓOrig.lookup x = ΓOpt.lookup (resolveAlias aliases x)) :
    AliasTyInv (shadowMaps (patBoundVars p) aliases ctors compacts).1 (Δ ++ ΓOrig) (Δ ++ ΓOpt) b := by
  refine ⟨fun q hq => (hno2 q (List.mem_filter.mp hq).1).2, fun x hfx => ?_⟩
  rw [resolveAlias_shadowMaps (patBoundVars p) aliases ctors compacts (fun q hq => (hno2 q hq).1)]
  by_cases hx : x ∈ patBoundVars p
  · simp only [hx, ↓reduceIte]
    rw [lookup_append_of_mem_poly' (hdom ▸ hx), lookup_append_of_mem_poly' (hdom ▸ hx)]
  · simp only [hx, ↓reduceIte]
    have hrNot : resolveAlias aliases x ∉ patBoundVars p := by
      unfold resolveAlias
      cases hl : aliases.lookup x with
      | none => exact hx
      | some y => exact (hno2 (x, y) (mem_of_lookup_eq_some hl)).1
    rw [lookup_append_of_not_mem_poly' (hdom ▸ hx), lookup_append_of_not_mem_poly' (hdom ▸ hrNot)]
    exact hfree x hx hfx

omit [Field F] [DecidableEq F] in
private theorem ctorLocInv_shadow' {ctors : CtorMap} {locOpt bsEnv : Environment F Nat}
    {bs : List String} {a : AliasMap} {m : AliasMap}
    (hc : CtorLocInv ctors locOpt) (hdom : bsEnv.map Prod.fst = bs) :
    CtorLocInv (shadowMaps bs a ctors m).2.1 (bsEnv ++ locOpt) := by
  intro v en nm fvs hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hfilt
  have hvNot : v ∉ bs := fun hm => by
    have := List.contains_iff_mem.mpr hm; rw [this] at hfilt; cases hfilt.1
  obtain ⟨vs, hvLoc, hall⟩ := hc v en nm fvs hmemOrig
  refine ⟨vs, by rw [find?_append_of_not_mem_poly' (hdom ▸ hvNot)]; exact hvLoc, ?_⟩
  have hnotAll : ∀ fv ∈ fvs, fv ∉ bs := fun fv hfv hm => by
    have h1 := hfilt.2 fv hfv; have := List.contains_iff_mem.mpr hm; rw [this] at h1; cases h1
  clear hfilt hmem hmemOrig hvLoc hvNot hc
  induction hall with
  | nil => exact .nil
  | @cons fv val fvs1 vs1 hfv _ ih =>
    refine .cons ?_ (ih fun x hx => hnotAll x (List.mem_cons_of_mem _ hx))
    rw [find?_append_of_not_mem_poly' (hdom ▸ hnotAll fv List.mem_cons_self)]; exact hfv

omit [DecidableEq F] in
private theorem compactLocInv_shadow' {compacts : AliasMap} {locOpt bsEnv : Environment F Nat}
    {bs : List String} {a : AliasMap} {c : CtorMap}
    (hm : CompactLocInv compacts locOpt) (hdom : bsEnv.map Prod.fst = bs) :
    CompactLocInv (shadowMaps bs a c compacts).2.2 (bsEnv ++ locOpt) := by
  intro t u hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
  have htNot : t ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.1
  have huNot : u ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.2
  obtain ⟨n, w, huLoc, hw, htLoc⟩ := hm t u hmemOrig
  exact ⟨n, w, by rw [find?_append_of_not_mem_poly' (hdom ▸ huNot)]; exact huLoc, hw,
    by rw [find?_append_of_not_mem_poly' (hdom ▸ htNot)]; exact htLoc⟩

omit [Field F] [DecidableEq F] in
private theorem aliasLocInv_shadow' {aliases : AliasMap} {ctors : CtorMap} {compacts : AliasMap}
    {locOrig locOpt bsEnv : Environment F Nat} {p : Lower.Pat} {b : Lower.Expr}
    (hdom : bsEnv.map Prod.fst = patBoundVars p)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false)
    (hfree : ∀ x, x ∉ patBoundVars p → hasFreeVar x b = true →
      (locOrig.find? (·.1 == x)).map Prod.snd = (locOpt.find? (·.1 == resolveAlias aliases x)).map Prod.snd) :
    AliasLocInv (shadowMaps (patBoundVars p) aliases ctors compacts).1 (bsEnv ++ locOrig) (bsEnv ++ locOpt) b := by
  refine ⟨fun q hq => (hno2 q (List.mem_filter.mp hq).1).2, fun x hfx => ?_⟩
  rw [resolveAlias_shadowMaps (patBoundVars p) aliases ctors compacts (fun q hq => (hno2 q hq).1)]
  by_cases hx : x ∈ patBoundVars p
  · simp only [hx, ↓reduceIte]
    rw [find?_append_of_mem_poly' (hdom ▸ hx), find?_append_of_mem_poly' (hdom ▸ hx)]
  · simp only [hx, ↓reduceIte]
    have hrNot : resolveAlias aliases x ∉ patBoundVars p := by
      unfold resolveAlias
      cases hl : aliases.lookup x with
      | none => exact hx
      | some y => exact (hno2 (x, y) (mem_of_lookup_eq_some hl)).1
    rw [find?_append_of_not_mem_poly' (hdom ▸ hx), find?_append_of_not_mem_poly' (hdom ▸ hrNot)]
    exact hfree x hx hfx

private theorem evalArgsN_pureVarsOrLits {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {D : Nat} {ΓOpt : TyEnv} {locOpt : Environment F Nat} {h : Heap F}
    (henv : EnvOk enums h h.length ΓOpt locOpt) :
    ∀ {ys : List Lower.Expr} {ts : List Lower.Ty},
      (∀ y ∈ ys, (match y with | .var _ | .literal _ => true | _ => false) = true) →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOpt ys ts →
      ∃ vs, EvalArgsN world D [] locOpt (ys.map (qualifyExprF F)) h vs h
  | [], _, _, .nil => ⟨[], .nil⟩
  | y :: rest, ty :: ts', hall, .cons hy hrest => by
    have hyP := hall y List.mem_cons_self
    obtain ⟨vs, evRest⟩ := evalArgsN_pureVarsOrLits henv (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hrest
    cases y with
    | var u =>
      cases hy with | var hΓu =>
      obtain ⟨v, hfound, _⟩ := henv u ty hΓu
      exact ⟨v :: vs, .cons (by rw [qualifyExprF_var]; exact .var hfound) evRest⟩
    | literal n =>
      exact ⟨.field (n : F) :: vs, .cons (by rw [qualifyExprF_literal]; exact .literal) evRest⟩
    | _ => simp at hyP

private theorem evalExprN_isPureCtorOrVar {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {x : Lower.Expr} {tx : Lower.Ty} (h : Heap F)
    (hpure : isPureCtorOrVar x = true)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x tx)
    (henv : EnvOk enums h h.length ΓOpt locOpt) :
    ∃ v, EvalExprN world D [] locOpt (qualifyExprF F x) h v h := by
  cases x with
  | var u =>
    cases hty with | var hΓu =>
    obtain ⟨v, hfound, _⟩ := henv u tx hΓu
    exact ⟨v, by rw [qualifyExprF_var]; exact .var hfound⟩
  | literal n =>
    exact ⟨.field (n : F), by rw [qualifyExprF_literal]; exact .literal⟩
  | construct en targs nm xs =>
    cases hty with | construct _ _ _ _ _ items =>
    simp only [isPureCtorOrVar, List.all_eq_true] at hpure
    obtain ⟨vs, evArgs⟩ := evalArgsN_pureVarsOrLits (D := D) henv hpure items
    refine ⟨.construct (qualifyName en) nm vs, ?_⟩
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    rw [map_qualifyExprF]
    exact .construct evArgs
  | call nm targs xs =>
    simp only [isPureCtorOrVar] at hpure
    cases hmc : matchCompactU32 (.call nm targs xs) with
    | none => rw [hmc] at hpure; cases hpure
    | some inner =>
      cases inner with
      | var u =>
        obtain ⟨_, huTy⟩ := hasTy_compactU32_inv' hmc hty
        cases huTy with | var hΓu =>
        obtain ⟨w, hfound, hokW⟩ := henv u u32Ty hΓu
        obtain ⟨n, hn⟩ := (ValOk_u32 ..).mp hokW
        refine ⟨.field (n : F), ?_⟩
        rw [matchCompactU32_inv hmc, qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call, qualifyExprF_var,
          show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
          show qualifyName "UInt32::compact" = "UInt32::compact" from rfl]
        refine .call hu32D (.cons (.call hu32D (.cons (.var hfound) .nil)
            (by simpa [instanceName, Instance.symbol] using spec.compact_mk_N n w h hn)) .nil)
          (by simpa [instanceName, Instance.symbol] using spec.compact_field_mk_N (n : F) h)
      | _ => rw [hmc] at hpure; cases hpure
  | global _ _ | control _ _ | tuple _ | array _ | constructAs _ _ _ _ | record _ _
  | update _ _ | builtin _ _ | «repeat» _ _ | index _ _ | slice _ _ _ | member _ _
  | project _ _ | store _ | load _ | hint _ _ _ | neg _ | binary _ _ _ | letValue _ _ _
  | matchValue _ _ => simp [isPureCtorOrVar, matchCompactU32] at hpure

private theorem evalArgsN_map_var_inv {world : World F} {D : Nat} {loc : Environment F Nat} :
    ∀ {fvs : List String} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN world D [] loc ((fvs.map Aiur.Generic.Expr.var).map (qualifyExprF F)) h vs h' →
      h' = h ∧ List.Forall₂ (fun fv val => loc.find? (·.1 == fv) = some (fv, val)) fvs vs
  | [], _, _, _, ev => by cases ev; exact ⟨rfl, .nil⟩
  | fv :: fvs, _, _, _, ev => by
    simp only [List.map_cons, qualifyExprF_var] at ev
    cases ev with | cons evH evT =>
      cases evH with | var hl =>
        obtain ⟨rfl, hall⟩ := evalArgsN_map_var_inv evT
        exact ⟨rfl, .cons hl hall⟩

private theorem evalArgsN_map_var_mk {world : World F} {D : Nat} {loc : Environment F Nat} {h : Heap F} :
    ∀ {fvs : List String} {vs : List (SourceValue F)},
      List.Forall₂ (fun fv val => loc.find? (·.1 == fv) = some (fv, val)) fvs vs →
      EvalArgsN world D [] loc ((fvs.map Aiur.Generic.Expr.var).map (qualifyExprF F)) h vs h
  | _, _, .nil => .nil
  | _, _, .cons hl tl => by
    simp only [List.map_cons, qualifyExprF_var]
    exact .cons (.var hl) (evalArgsN_map_var_mk tl)

omit [DecidableEq F] in
private theorem map_qualifyPatF_eq' (ps : List Lower.Pat) :
    List.map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) (List.map qualifyPat ps) =
      ps.map (qualifyPatF F) := by
  induction ps with
  | nil => rfl
  | cons p tl ih => simp [qualifyPatF, ih]

private theorem matchListWith_matchCtorPats' {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {h : Heap F} {ΓOpt : TyEnv} {locOpt : Environment F Nat} :
    ∀ {pats : List Lower.Pat} {fts : List Lower.Ty} {Δ : TyEnv} {fvs : List String}
      {vs : List (SourceValue F)} {binds : AliasMap},
      PatListHasTy enums pats fts Δ →
      matchCtorPats pats fvs = some binds →
      List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs →
      List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts →
      ∃ bs, matchListWith (fun p v => world.matchPattern [] h p v) (pats.map (qualifyPatF F)) vs =
          .ok (some bs) ∧
        bs.map Prod.fst = binds.map Prod.fst ∧
        Δ.map Prod.fst = binds.map Prod.fst ∧
        (∀ v fv, binds.lookup v = some fv →
          (bs.find? (·.1 == v)).map Prod.snd = (locOpt.find? (·.1 == fv)).map Prod.snd ∧
          Δ.lookup v = ΓOpt.lookup fv)
  | [], _, _, [], _, _, .nil, hm, .nil, .nil => by
    simp only [matchCtorPats, Option.some.injEq] at hm; subst hm
    exact ⟨[], by simp [matchListWith, pure, Except.pure], rfl, rfl, fun _ _ h => by cases h⟩
  | .bind v :: ps, ft :: fts, _, fv :: fvs, val :: vs, binds, .cons .bind tl, hm, .cons hloc hlocs, .cons hty htys => by
    simp only [matchCtorPats] at hm
    cases hr : matchCtorPats ps fvs with
    | none => rw [hr] at hm; cases hm
    | some bs0 =>
      rw [hr] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm
      obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats' (world := world) (h := h) tl hr hlocs htys
      refine ⟨(v, val) :: bs, ?_, by simp [hdomBs], by simp [hdomΔ], fun x fx hlk => ?_⟩
      · simp only [List.map_cons, matchListWith, matchPattern_bind_ok', bind, Except.bind, hml,
          pure, Except.pure, List.cons_append, List.nil_append]
      · by_cases hxv : x = v
        · subst hxv
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk; subst hlk
          exact ⟨by simp [hloc], by simp [hty]⟩
        · simp only [List.lookup, beq_false_of_ne hxv] at hlk ⊢
          obtain ⟨hl1, hl2⟩ := hlook x fx hlk
          exact ⟨by simp [beq_false_of_ne (Ne.symm hxv), hl1],
            by simp only [List.cons_append, List.nil_append, List.lookup, beq_false_of_ne hxv]; exact hl2⟩
  | .wildcard :: ps, ft :: fts, _, fv :: fvs, val :: vs, binds, .cons .wildcard tl, hm, .cons _ hlocs, .cons _ htys => by
    simp only [matchCtorPats] at hm
    obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats' (world := world) (h := h) tl hm hlocs htys
    refine ⟨bs, ?_, hdomBs, by simpa using hdomΔ, hlook⟩
    have hwild : world.matchPattern [] h (qualifyPatF F .wildcard) val = .ok (some []) := by
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [List.map_cons, matchListWith, hwild, bind, Except.bind, hml, pure, Except.pure, List.nil_append]
  | .literal _ :: _, _, _, _, _, _, _, hm, _, _ | .tuple _ :: _, _, _, _, _, _, _, hm, _, _
  | .array _ :: _, _, _, _, _, _, _, hm, _, _ | .construct _ _ _ :: _, _, _, _, _, _, _, hm, _, _
  | .global _ _ :: _, _, _, _, _, _, _, hm, _, _ | .load _ :: _, _, _, _, _, _, _, hm, _, _
  | .orElse _ _ _ :: _, _, _, _, _, _, _, hm, _, _ | .repeat _ _ :: _, _, _, _, _, _, _, hm, _, _
  | .record _ _ :: _, _, _, _, _, _, _, hm, _, _ | .constructAs _ _ _ _ :: _, _, _, _, _, _, _, hm, _, _ => by
    simp [matchCtorPats] at hm

private theorem selectArm_of_pickCtorArm' {world : World F} {fns : List Fn}
    {enums : List Aiur.Generic.EnumDecl} {h : Heap F}
    {ΓOrig ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {enumTy nm : String} {fvs : List String} {vs : List (SourceValue F)} {fts : List Lower.Ty}
    {tb : Lower.Ty}
    (hctor : findCtorFields enums enumTy nm = some fts)
    (hlocs : List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs)
    (htys : List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} {binds : AliasMap} {armBody : Lower.Expr},
      HasTyArms (fnSigsOfExt enums extra fns) enums ΓOrig (.named enumTy []) arms tb →
      pickCtorArm enumTy nm fvs arms = some (binds, armBody) →
      ∃ p bs Δ, (p, armBody) ∈ arms ∧
        PatHasTy enums p (.named enumTy []) Δ ∧
        HasTy (fnSigsOfExt enums extra fns) enums (Δ ++ ΓOrig) armBody tb ∧
        SourceSemantics.selectArm world [] h (.construct (qualifyName enumTy) nm vs)
            (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F armBody)) ∧
        bs.map Prod.fst = binds.map Prod.fst ∧
        Δ.map Prod.fst = binds.map Prod.fst ∧
        (∀ v fv, binds.lookup v = some fv →
          (bs.find? (·.1 == v)).map Prod.snd = (locOpt.find? (·.1 == fv)).map Prod.snd ∧
          Δ.lookup v = ΓOpt.lookup fv)
  | [], _, _, .nil, hp => by simp [pickCtorArm] at hp
  | (p, b) :: rest, binds, armBody, .cons (Δ := Δ) hpPat hb tl, hpick => by
    have hlenVs : fvs.length = vs.length := hlocs.length_eq
    cases hpPat with
    | wildcard =>
      simp only [pickCtorArm, Option.some.injEq, Prod.mk.injEq] at hpick
      obtain ⟨rfl, rfl⟩ := hpick
      refine ⟨.wildcard, [], [], List.mem_cons_self, .wildcard, hb, ?_, rfl, rfl, fun _ _ h => by cases h⟩
      simp [SourceSemantics.selectArm, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
        World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]
    | bind => simp [pickCtorArm] at hpick
    | @construct _ ctor' pats fts' _ hne4 hctor' pitems =>
      simp only [pickCtorArm, beq_self_eq_true, Bool.true_and] at hpick
      by_cases hcond : (ctor' == nm && pats.length == fvs.length) = true
      · simp only [hcond, ↓reduceIte] at hpick
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hplen⟩ := hcond
        cases hmp : matchCtorPats pats fvs with
        | none => simp [hmp] at hpick
        | some bs0 =>
          rw [hmp] at hpick; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpick
          obtain ⟨rfl, rfl⟩ := hpick
          rw [hctor] at hctor'; simp only [Option.some.injEq] at hctor'; subst hctor'
          obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats' (world := world) (h := h) pitems hmp hlocs htys
          refine ⟨_, bs, Δ, List.mem_cons_self, .construct hne4 hctor pitems, hb, ?_, hdomBs, hdomΔ, hlook⟩
          have hmatch : world.matchPattern [] h (qualifyPatF F (.construct (.named enumTy []) ctor' pats))
              (.construct (qualifyName enumTy) ctor' vs) = .ok (some bs) := by
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
            rw [matchPatternWith]
            have hcn : constructorName [] (.named (qualifyName enumTy) []) = qualifyName enumTy := by
              simp [constructorName, Aiur.Generic.Ty.toCore, Instance.symbol]
            have hlenEq : pats.length = vs.length := hplen.trans hlenVs
            simp only [qualifyTy, List.map_nil, hcn, List.length_map, hlenEq, bne_self_eq_false,
              Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
              pure, Except.pure, matchListWith_attach, map_qualifyPatF_eq']
            exact hml
          simp [SourceSemantics.selectArm, hmatch, bind, Except.bind, pure, Except.pure]
      · have hcondF : (ctor' == nm && pats.length == fvs.length) = false := Bool.eq_false_iff.mpr hcond
        rw [hcondF] at hpick; simp only [Bool.false_eq_true, ↓reduceIte] at hpick
        have hnone : world.matchPattern [] h (qualifyPatF F (.construct (.named enumTy []) ctor' pats))
            (.construct (qualifyName enumTy) nm vs) = .ok none := by
          simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
          rw [matchPatternWith]
          have hcn : constructorName [] (.named (qualifyName enumTy) []) = qualifyName enumTy := by
            simp [constructorName, Aiur.Generic.Ty.toCore, Instance.symbol]
          have hne : (qualifyName enumTy != qualifyName enumTy || nm != ctor' ||
              (List.map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) (List.map qualifyPat pats)).length != vs.length) = true := by
            simp only [List.length_map, ← hlenVs]
            by_cases hcn' : ctor' = nm
            · subst hcn'
              have hneLen : pats.length ≠ fvs.length := fun heq => hcond (by simp [heq])
              simp [bne_iff_ne, hneLen]
            · simp [bne_iff_ne, Ne.symm hcn']
          simp only [qualifyTy, List.map_nil, hcn, hne, ↓reduceIte, pure, Except.pure]
        obtain ⟨p0, bs, Δ0, hmem, hp0, hb0, hsel, hdomBs, hdomΔ, hlook⟩ :=
          selectArm_of_pickCtorArm' (world := world) (h := h) hctor hlocs htys tl hpick
        refine ⟨p0, bs, Δ0, List.mem_cons_of_mem _ hmem, hp0, hb0, ?_, hdomBs, hdomΔ, hlook⟩
        simp [SourceSemantics.selectArm, hnone, bind, Except.bind, hsel]

private theorem evalExprN_letBind_post_inv {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {v : String} {x' b' res : Lower.Expr} {tx tb : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (hres : res = .letValue (.bind v) x' b' ∨ (res = x' ∧ b' = .var v) ∨
      (res = b' ∧ isPureCtorOrVar x' = true ∧ hasFreeVar v b' = false))
    (hx' : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x' tx)
    (hb' : HasTy (fnSigsOfExt enums extra fns) enums ((v, tx) :: ΓOpt) b' tb)
    (henv : EnvOk enums h h.length ΓOpt locOpt)
    (ev : EvalExprN world D [] locOpt (qualifyExprF F res) h r h') :
    ∃ vx hm, EvalExprN world D [] locOpt (qualifyExprF F x') h vx hm ∧
      EvalExprN world D [] ((v, vx) :: locOpt) (qualifyExprF F b') hm r h' := by
  rcases hres with rfl | ⟨rfl, rfl⟩ | ⟨hresEq, hpure, hnotFree⟩
  · exact evalExprN_let_bind_qual_inv ev
  · exact ⟨r, h', ev, by rw [qualifyExprF_var]; exact .var (by simp)⟩
  · rw [hresEq] at ev
    obtain ⟨vx, evX'⟩ := evalExprN_isPureCtorOrVar spec hu32D h hpure hx' henv
    have evB' : EvalExprN world D [] ((v, vx) :: locOpt) (qualifyExprF F b') h r h' := by
      refine evalExprN_localsAgree_clean hb'.isClean (fun z hz => ?_) ev
      have hne : z ≠ v := by intro heq; subst heq; rw [hnotFree] at hz; cases hz
      simp [beq_false_of_ne (Ne.symm hne)]
    exact ⟨vx, h, evX', evB'⟩

private theorem evalExpr_compactU32_inv' {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {x' : Lower.Expr} {u : String} {tx : Lower.Ty} {h hm : Heap F} {vx : SourceValue F}
    (hmc : matchCompactU32 x' = some (.var u))
    (hx' : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x' tx)
    (henv : EnvOk enums h h.length ΓOpt locOpt)
    (evX' : EvalExpr world [] locOpt (qualifyExprF F x') h vx hm) :
    ∃ n w, locOpt.find? (·.1 == u) = some (u, w) ∧ isU32Val n w ∧ vx = .field (n : F) := by
  obtain ⟨_, huTy⟩ := hasTy_compactU32_inv' hmc hx'
  cases huTy with | var hΓu =>
  rw [matchCompactU32_inv hmc, qualifyExprF_call] at evX'
  simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call, qualifyExprF_var,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl] at evX'
  obtain ⟨vc, hc1, evCmp, hfnCf⟩ := evalExpr_call1_inv evX'
  obtain ⟨w, hw1, evU, hfnCmp⟩ := evalExpr_call1_inv evCmp
  cases evU with | var hfound =>
  obtain ⟨w0, hfound0, hokW⟩ := henv u u32Ty hΓu
  rw [hfound0, Option.some.injEq, Prod.mk.injEq] at hfound
  obtain ⟨_, rfl⟩ := hfound
  obtain ⟨n, hn⟩ := (ValOk_u32 ..).mp hokW
  obtain ⟨rfl, rfl⟩ := spec.tg.compact n w0 _ vc hc1 hn hfnCmp
  obtain ⟨rfl, _⟩ := spec.tg.compact_field (.field (n : F)) _ vx hm hfnCf
  exact ⟨n, w0, hfound0, hn, rfl⟩

private theorem simpArms_eq_map' (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
    (arms : List (Lower.Pat × Lower.Expr)) :
    simpArms fuel a c m arms =
      arms.map fun arm =>
        let (a0, c0, m0) := shadowMaps (patBoundVars arm.1) a c m
        (arm.1, simpExpr fuel a0 c0 m0 arm.2) := by
  induction arms with
  | nil => rw [simpArms]; rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [simpArms, ih]

private abbrev SimpExprBackward (world : World F) (D : Nat) (enums : List Aiur.Generic.EnumDecl)
    (extra : ExtraSigs) (fns : List Fn) (e : Lower.Expr) : Prop :=
  ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {locOrig locOpt : Environment F Nat}
      {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      AliasTyInv a ΓOrig ΓOpt e →
      AliasLocInv a locOrig locOpt e →
      CtorTyInv c enums ΓOpt →
      CtorLocInv c locOpt →
      CompactTyInv m ΓOpt →
      CompactLocInv m locOpt →
      HasTy (fnSigsOfExt enums extra fns) enums ΓOrig e t →
      EnvOk enums h h.length ΓOpt locOpt →
      EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m e)) h r h' →
      EvalExprN world D [] locOrig (qualifyExprF F e) h r h'

set_option maxHeartbeats 1600000 in
mutual

private theorem evalExprN_simpExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ {e : Lower.Expr}, SimpExprBackward world D enums extra fns e
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .literal, _, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | .var x, _, a, _, _, _, _, locOrig, locOpt, _, _, _, r, _, hal, _, _, _, _, .var _, _, ev => by
    simp only [simpExpr, qualifyExprF_var] at ev
    rw [qualifyExprF_var]
    cases ev with | var hl =>
      have heq := hal.2 x (by simp [hasFreeVar])
      rw [hl] at heq
      cases ho : locOrig.find? (·.1 == x) with
      | none => rw [ho] at heq; cases heq
      | some kv =>
        rw [ho] at heq; simp only [Option.map_some, Option.some.injEq] at heq
        rcases kv with ⟨k, v⟩; dsimp only at heq; subst heq
        have hk : k = x := by simpa [beq_iff_eq] using List.find?_some ho
        subst hk; exact .var ho
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .tuple items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .array _ items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .repeat hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .index hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hp
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .project hx _, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hp
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .slice _ hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hs
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .construct _ _ _ _ _ items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .builtin items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs) ha
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .store hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .load hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hl
  | .hint _ x _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .hint _ hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m (e := x) hat hal hct hcl hmt hml hx henv item) ht
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .neg hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hop
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .binary hl hr, henv, ev => by
    have hatL : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hat.2 x (by simp [hasFreeVar, hx])⟩
    have halL : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hal.2 x (by simp [hasFreeVar, hx])⟩
    have hatR : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hat.2 x (by simp [hasFreeVar, hx])⟩
    have halR : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hal.2 x (by simp [hasFreeVar, hx])⟩
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hatL halL hct hcl hmt hml hl henv evL
      have hext := evL'.heap_extends
      have evR' := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hatR halR hct hcl hmt hml hr (henv.mono hext hext.length_le) evR
      exact .binary evL' evR' hop
  | .call nm (some []) xs, fuel, a, c, m, _, _, _, locOpt, t, h, h', r, hat, hal, hct, hcl, hmt, hml,
      .call hsig items, henv, ev => by
    rcases simpExpr_call_cases fuel a c m nm (some []) xs with
      hres | ⟨hnm, _, ⟨x0, tvar, u, hxs, hx0, hlk, hres⟩ | ⟨x0, arg, inner, hxs, hx0, hmc, hres⟩⟩
    · rw [hres, qualifyExprF_call] at ev
      rw [qualifyExprF_call]
      cases ev with | call hlt evs hfn =>
        exact .call hlt (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hat hal hct hcl hmt hml items henv evs) hfn
    · rw [hres, qualifyExprF_var] at ev
      cases ev with | var huFound =>
      obtain ⟨n, w, huLoc, hw, htLoc⟩ := hml tvar u (mem_of_lookup_eq_some hlk)
      rw [huLoc, Option.some.injEq, Prod.mk.injEq] at huFound
      obtain ⟨_, rfl⟩ := huFound
      have evArg' : EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m x0)) h (.field (n : F)) h := by
        rw [hx0, qualifyExprF_var]; exact .var htLoc
      have evArgs' : EvalArgsN world D [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h [.field (n : F)] h := by
        rw [hxs, simpExprList, simpExprList, List.map_cons, List.map_nil]
        exact .cons evArg' .nil
      have evArgs := evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evArgs'
      rw [qualifyExprF_call]
      simp only [Option.map_some, List.map_nil]
      rcases hnm with rfl | rfl
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl]
        have hlt := isU32Val_lt hw
        simpa [instanceName, Instance.symbol] using
          spec.u32_of_field_mk_N n w h (lt_trans hlt (by unfold U32.base natLimit; omega)) (by rwa [Nat.mod_eq_of_lt hlt])
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl]
        simpa [instanceName, Instance.symbol] using spec.from_field_mk_N n w h hw
    · rw [hres] at ev
      have hxsTy := hasTyList_simpExprList hSigs fuel a c m hat hct hmt items
      rw [hxs, simpExprList] at hxsTy
      cases hxsTy with | cons hargTy _ =>
      rw [hx0] at hargTy
      obtain ⟨_, hinnerTy⟩ := hasTy_compactU32_inv' hmc hargTy
      have hokR := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hinnerTy henv ev.toEvalExpr
      obtain ⟨n, hrU32⟩ := (ValOk_u32 ..).mp hokR
      have evArg' : EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m x0)) h (.field (n : F)) h' := by
        rw [hx0, matchCompactU32_inv hmc, qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call,
          show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
          show qualifyName "UInt32::compact" = "UInt32::compact" from rfl]
        refine .call hu32D (.cons (.call hu32D (.cons ev .nil)
            (by simpa [instanceName, Instance.symbol] using spec.compact_mk_N n r h' hrU32)) .nil)
          (by simpa [instanceName, Instance.symbol] using spec.compact_field_mk_N (n : F) h')
      have evArgs' : EvalArgsN world D [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h [.field (n : F)] h' := by
        rw [hxs, simpExprList, simpExprList, List.map_cons, List.map_nil]
        exact .cons evArg' .nil
      have evArgs := evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evArgs'
      rw [qualifyExprF_call]
      simp only [Option.map_some, List.map_nil]
      rcases hnm with rfl | rfl
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl]
        have hlt := isU32Val_lt hrU32
        simpa [instanceName, Instance.symbol] using
          spec.u32_of_field_mk_N n r h' (lt_trans hlt (by unfold U32.base natLimit; omega)) (by rwa [Nat.mod_eq_of_lt hlt])
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl]
        simpa [instanceName, Instance.symbol] using spec.from_field_mk_N n r h' hrU32
  | .letValue p x b, fuel, a, c, m, ΓOrig, ΓOpt, locOrig, locOpt, tb, h, h', r,
      hat, hal, hct, hcl, hmt, hml, .letValue (tx := tx) (Δ := Δ) hx hp hb, henv, ev => by
    have hatX : AliasTyInv a ΓOrig ΓOpt x :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1.2,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halX : AliasLocInv a locOrig locOpt x :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1.2,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hx' := hasTy_simpExpr hSigs fuel a c m hatX hct hmt hx
    have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
      intro q hq
      have h0 := hat.1 q hq
      simp only [hasBoundVar, Bool.or_eq_false_iff] at h0
      exact ⟨(fun hmem => by have := List.contains_iff_mem.mpr hmem; rw [this] at h0; cases h0.1.1), h0.2⟩
    have hfreeBTy : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        ΓOrig.lookup z = ΓOpt.lookup (resolveAlias a z) :=
      fun z hnot hfz => hat.2 z (by simp [hasFreeVar, hnot, hfz])
    have hfreeBLoc : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        (locOrig.find? (·.1 == z)).map Prod.snd = (locOpt.find? (·.1 == resolveAlias a z)).map Prod.snd :=
      fun z hnot hfz => hal.2 z (by simp [hasFreeVar, hnot, hfz])
    have hatB0 := aliasTyInv_shadow' (ctors := c) (compacts := m) hp.dom_eq hno2 hfreeBTy
    have hct0 := ctorTyInv_shadow' (a := a) (m := m) hct hp.dom_eq
    have hmt0 := compactTyInv_shadow' (a := a) (c := c) hmt hp.dom_eq
    cases p with
    | bind v =>
      cases hp
      rcases simpExpr_letValue_bind_cases fuel a c m v x b with
        ⟨y, hy, hbvY, hres⟩ | ⟨c1, m1, hc1, hm1, hres⟩
      · rw [hres] at ev
        rw [hy] at hx'
        cases hx' with | var hΓy =>
        obtain ⟨vy, hyLoc, _⟩ := henv y tx hΓy
        have evX' : EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m x)) h vy h := by
          rw [hy, qualifyExprF_var]; exact .var hyLoc
        have evX := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatX halX hct hcl hmt hml hx henv evX'
        have hatB1 : AliasTyInv ((v, y) :: a.filter fun q => q.1 != v) ((v, tx) :: ΓOrig) ΓOpt b := by
          refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact hbvY
            · exact (hno2 q (List.mem_filter.mp htl).1).2
          · rw [resolveAlias_cons_filter]
            by_cases hzv : z = v
            · subst hzv; simp [hΓy]
            · simp only [hzv, ↓reduceIte, List.lookup, beq_false_of_ne hzv]
              exact hfreeBTy z (by simp [patBoundVars, hzv]) hfz
        have halB1 : AliasLocInv ((v, y) :: a.filter fun q => q.1 != v) ((v, vy) :: locOrig) locOpt b := by
          refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact hbvY
            · exact (hno2 q (List.mem_filter.mp htl).1).2
          · rw [resolveAlias_cons_filter]
            by_cases hzv : z = v
            · subst hzv; simp [hyLoc]
            · simp only [hzv, ↓reduceIte, List.find?_cons, beq_false_of_ne (Ne.symm hzv)]
              exact hfreeBLoc z (by simp [patBoundVars, hzv]) hfz
        have evB := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel _ c m hatB1 halB1 hct hcl hmt hml hb henv ev
        rw [qualifyExprF_letValue']
        exact .letValue evX (matchPattern_bind_ok' v vy) evB
      · have hct1 : CtorTyInv c1 enums ((v, tx) :: ΓOpt) := by
          rcases hc1 with rfl | ⟨ty, nm, args, fvs, hxeq, hav, hvNot, rfl⟩
          · exact hct0
          · intro w en' nm' fvs' hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj heq
              obtain ⟨rfl, rfl, rfl⟩ := hinfo
              rw [hxeq, allVarNames_inv hav] at hx'
              cases hx' with | construct _ _ _ _ hctor items =>
              refine ⟨by simp [List.lookup], _, hctor, ?_⟩
              have hall := hasTyList_map_var_inv' items
              clear items hxeq hav hres hmem heq hctor
              induction hall with
              | nil => exact .nil
              | @cons fv ft fvs1 fts1 hfv _ ih =>
                simp only [List.mem_cons, not_or] at hvNot
                exact .cons (by simp [List.lookup, beq_false_of_ne (Ne.symm hvNot.1), hfv]) (ih hvNot.2)
            · exact hct0 w en' nm' fvs' htl
        have hmt1 : CompactTyInv m1 ((v, tx) :: ΓOpt) := by
          rcases hm1 with rfl | ⟨u, hmc, huv, rfl⟩
          · exact hmt0
          · intro tvar uvar hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨_, huTy⟩ := hasTy_compactU32_inv' hmc hx'
              cases huTy with | var hΓu =>
              simp [List.lookup, beq_false_of_ne huv, hΓu]
            · exact hmt0 tvar uvar htl
        have hb' := hasTy_simpExpr hSigs fuel _ c1 m1 hatB0 hct1 hmt1 hb
        obtain ⟨vx, hmHeap, evX', evB'⟩ := evalExprN_letBind_post_inv spec hu32D hres hx' hb' henv ev
        have hokVx := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hx' henv evX'.toEvalExpr
        have hext := evX'.heap_extends
        have henvB : EnvOk enums hmHeap hmHeap.length ((v, tx) :: ΓOpt) ((v, vx) :: locOpt) :=
          envOk_append (.cons ⟨rfl, hokVx⟩ .nil) (henv.mono hext hext.length_le)
        have evX := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatX halX hct hcl hmt hml hx henv evX'
        have halB0 := aliasLocInv_shadow' (ctors := c) (compacts := m) (bsEnv := [(v, vx)]) (p := .bind v)
          rfl hno2 hfreeBLoc
        have hcl0 := ctorLocInv_shadow' (a := a) (m := m) (bsEnv := [(v, vx)]) hcl rfl
        have hml0 := compactLocInv_shadow' (a := a) (c := c) (bsEnv := [(v, vx)]) hml rfl
        have hcl1 : CtorLocInv c1 ((v, vx) :: locOpt) := by
          rcases hc1 with rfl | ⟨ty, nm, args, fvs, hxeq, hav, hvNot, rfl⟩
          · exact hcl0
          · intro w en' nm' fvs' hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj heq
              obtain ⟨rfl, rfl, rfl⟩ := hinfo
              rw [hxeq, allVarNames_inv hav] at evX'
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX'
              rw [map_qualifyExprF] at evX'
              cases evX' with | construct evArgs =>
                obtain ⟨_, hall⟩ := evalArgsN_map_var_inv evArgs
                refine ⟨_, by simp [instanceName, Instance.symbol]; rfl, ?_⟩
                have go : ∀ {l1 : List String} {l2 : List (SourceValue F)} {v0 : SourceValue F},
                    w ∉ l1 →
                    List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) l1 l2 →
                    List.Forall₂ (fun fv val => ((w, v0) :: locOpt).find? (·.1 == fv) = some (fv, val)) l1 l2 := by
                  intro l1 l2 v0 hnot hl
                  induction hl with
                  | nil => exact .nil
                  | @cons fv val fvs1 vs1 hfv _ ih =>
                    simp only [List.mem_cons, not_or] at hnot
                    exact .cons (by simp [beq_false_of_ne hnot.1, hfv]) (ih hnot.2)
                exact go hvNot hall
            · exact hcl0 w en' nm' fvs' htl
        have hml1 : CompactLocInv m1 ((v, vx) :: locOpt) := by
          rcases hm1 with rfl | ⟨u, hmc, huv, rfl⟩
          · exact hml0
          · intro tvar uvar hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨n, w, huLoc, hw, rfl⟩ :=
                evalExpr_compactU32_inv' spec.toU32WorldSpec hmc hx' henv evX'.toEvalExpr
              exact ⟨n, w, by simp [beq_false_of_ne (Ne.symm huv), huLoc], hw, by simp⟩
            · exact hml0 tvar uvar htl
        have evB := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel _ c1 m1 hatB0 halB0 hct1 hcl1 hmt1 hml1 hb henvB evB'
        rw [qualifyExprF_letValue']
        exact .letValue evX (matchPattern_bind_ok' v vx) evB
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evX' hmPat evB' =>
        rename_i val middle bs
        have hokVal := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hx' henv evX'.toEvalExpr
        have hext := evX'.heap_extends
        have hbs := patHasTy_matchPattern hp hokVal hmPat
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomBs := matchPattern_names_of_simple hp.isSimple hmPat
        have halB0 := aliasLocInv_shadow' (ctors := c) (compacts := m) hdomBs hno2 hfreeBLoc
        have hcl0 := ctorLocInv_shadow' (a := a) (m := m) hcl hdomBs
        have hml0 := compactLocInv_shadow' (a := a) (c := c) hml hdomBs
        exact .letValue
          (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
            fuel a c m hatX halX hct hcl hmt hml hx henv evX')
          hmPat
          (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
            fuel _ _ _ hatB0 halB0 hct0 hcl0 hmt0 hml0 hb henvB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | .matchValue s arms, fuel, a, c, m, ΓOrig, ΓOpt, locOrig, locOpt, tb, h, h', r,
      hat, hal, hct, hcl, hmt, hml, .matchValue (ts := ts) hs harms, henv, ev => by
    have hatS : AliasTyInv a ΓOrig ΓOpt s :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halS : AliasLocInv a locOrig locOpt s :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hatArms : AliasTyInvArms a ΓOrig ΓOpt arms :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halArms : AliasLocInvArms a locOrig locOpt arms :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hs' := hasTy_simpExpr hSigs fuel a c m hatS hct hmt hs
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, hsrc, hpick, _, hbvBinds, hres⟩
    · rw [hres] at ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with | matchValue evS' hsel evB' =>
        rename_i input middle bindings _
        have hokS := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hs' henv evS'.toEvalExpr
        have hext := evS'.heap_extends
        have evS := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatS halS hct hcl hmt hml hs henv evS'
        rw [map_qualifyArmsF, simpArms_eq_map', List.map_map] at hsel
        have hsel' : SourceSemantics.selectArm world [] middle input
            (arms.map fun arm => (qualifyPatF F arm.1,
              qualifyExprF F (let (a0, c0, m0) := shadowMaps (patBoundVars arm.1) a c m; simpExpr fuel a0 c0 m0 arm.2))) =
            .ok (some (bindings, _)) := hsel
        obtain ⟨p, b, hmem, rfl, hmPat, hselOrig⟩ :=
          selectArm_mapBody (fun p b => let (a0, c0, m0) := shadowMaps (patBoundVars p) a c m; simpExpr fuel a0 c0 m0 b) hsel'
        obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
        have hbs := patHasTy_matchPattern hp hokS hmPat
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomBs := matchPattern_names_of_simple hp.isSimple hmPat
        have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
          intro q hq
          have h0 := hatArms.1 q hq
          clear hselOrig hsel' hsel evB' evS evS' hs' hs hatS halS hat hal harms hatArms halArms hres
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [hasBoundVarArms, Bool.or_eq_false_iff] at h0
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨(fun hm => by have := List.contains_iff_mem.mpr hm; rw [this] at h0; cases h0.1.1), h0.1.2⟩
            · exact ih htl h0.2
        have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
            hasFreeVarArms z arms = true := by
          clear hselOrig hsel' hsel evB' evS evS' hs' hs hatS halS hat hal harms hatArms halArms hres
          intro z hnot hfz
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [hasFreeVarArms, Bool.or_eq_true]
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (by simp [hnot, hfz])
            · exact Or.inr (ih htl)
        have hatB0 := aliasTyInv_shadow' (ctors := c) (compacts := m) hp.dom_eq hno2
          (fun z hnot hfz => hatArms.2 z (harmFree z hnot hfz))
        have halB0 := aliasLocInv_shadow' (ctors := c) (compacts := m) hdomBs hno2
          (fun z hnot hfz => halArms.2 z (harmFree z hnot hfz))
        have hct0 := ctorTyInv_shadow' (a := a) (m := m) hct hp.dom_eq
        have hcl0 := ctorLocInv_shadow' (a := a) (m := m) hcl hdomBs
        have hmt0 := compactTyInv_shadow' (a := a) (c := c) hmt hp.dom_eq
        have hml0 := compactLocInv_shadow' (a := a) (c := c) hml hdomBs
        rw [← map_qualifyArmsF] at hselOrig
        exact .matchValue evS hselOrig
          (evalArmN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs arms hmem
            fuel _ _ _ hatB0 halB0 hct0 hcl0 hmt0 hml0 hb henvB evB')
    · rw [hres] at ev
      have hknown : ts = .named enumTy [] ∧
          ∃ vs fts,
            EvalExprN world D [] locOpt (qualifyExprF F (simpExpr (fuel' + 1) a c m s)) h
              (.construct (qualifyName enumTy) nm vs) h ∧
            findCtorFields enums enumTy nm = some fts ∧
            List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs ∧
            List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts := by
        rcases hsrc with ⟨v, hscEq, hlk⟩ | ⟨args, hscEq, hav⟩
        · rw [hscEq] at hs'; cases hs' with | var hΓv =>
          obtain ⟨hvTy, fts, hctor, hfvTys⟩ := hct v enumTy nm fvs (mem_of_lookup_eq_some hlk)
          obtain ⟨vs, hvLoc, hfvLocs⟩ := hcl v enumTy nm fvs (mem_of_lookup_eq_some hlk)
          rw [hΓv, Option.some.injEq] at hvTy
          refine ⟨hvTy, vs, fts, ?_, hctor, hfvLocs, hfvTys⟩
          rw [hscEq, qualifyExprF_var]; exact .var hvLoc
        · rw [hscEq, allVarNames_inv hav] at hs'
          cases hs' with | construct _ _ _ _ hctor items =>
          have hfvTys := hasTyList_map_var_inv' items
          have mkVs : ∀ {fvs0 : List String} {fts0 : List Lower.Ty},
              List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs0 fts0 →
              ∃ vs0, List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs0 vs0 := by
            intro fvs0 fts0 hall
            induction hall with
            | nil => exact ⟨[], .nil⟩
            | @cons fv ft fvs1 fts1 hfv _ ih =>
              obtain ⟨val, hfound, _⟩ := henv fv ft hfv
              obtain ⟨vs1, hall1⟩ := ih
              exact ⟨val :: vs1, .cons hfound hall1⟩
          obtain ⟨vs, hfvLocs⟩ := mkVs hfvTys
          refine ⟨rfl, vs, _, ?_, hctor, hfvLocs, hfvTys⟩
          rw [hscEq, allVarNames_inv hav]
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          rw [map_qualifyExprF]
          exact .construct (evalArgsN_map_var_mk hfvLocs)
      obtain ⟨rfl, vs, fts, evScrut', hctor, hfvLocs, hfvTys⟩ := hknown
      have evScrut := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        (fuel' + 1) a c m hatS halS hct hcl hmt hml hs henv evScrut'
      obtain ⟨p, bs, Δ, hmem, hpPat, hb, hselOrig, hdomBs, hdomΔ, hlook⟩ :=
        selectArm_of_pickCtorArm' (world := world) (h := h) hctor hfvLocs hfvTys harms hpick
      have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z armBody = true →
          hasFreeVarArms z arms = true := by
        clear hselOrig hpick hfvTys hfvLocs evScrut' evScrut hs' hs hatS halS hat hal harms hatArms halArms hres
        intro z hnot hfz
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases hd with ⟨p0, b0⟩
          simp only [hasFreeVarArms, Bool.or_eq_true]
          rcases List.mem_cons.mp hmem with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (by simp [hnot, hfz])
          · exact Or.inr (ih htl)
      have harmBound : ∀ q ∈ a, hasBoundVar q.2 armBody = false := by
        intro q hq
        cases hbb : hasBoundVar q.2 armBody with
        | false => rfl
        | true =>
          have h0 := hatArms.1 q hq
          rw [hasBoundVarArms_of_mem' hmem hbb] at h0
          cases h0
      have hnotBindsOfNone : ∀ z, binds.lookup z = none → z ∉ binds.map Prod.fst :=
        fun _ hnone => not_mem_map_fst_of_lookup_none' hnone
      have hatB1 : AliasTyInv (binds ++ a.filter fun q => !(binds.map Prod.fst).contains q.1) (Δ ++ ΓOrig) ΓOpt armBody := by
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_append.mp hq with h1 | h2
          · exact hbvBinds q h1
          · exact harmBound q (List.mem_filter.mp h2).1
        · rw [resolveAlias_append_filter]
          cases hlb : binds.lookup z with
          | some fv =>
            have hzMem : z ∈ Δ.map Prod.fst := by
              rw [hdomΔ]; exact List.mem_map.mpr ⟨(z, fv), mem_of_lookup_eq_some hlb, rfl⟩
            rw [lookup_append_of_mem_poly' hzMem]
            exact (hlook z fv hlb).2
          | none =>
            have hzNotΔ : z ∉ Δ.map Prod.fst := by rw [hdomΔ]; exact hnotBindsOfNone z hlb
            have hzNotP : z ∉ patBoundVars p := by rw [← hpPat.dom_eq]; exact hzNotΔ
            rw [lookup_append_of_not_mem_poly' hzNotΔ]
            exact hatArms.2 z (harmFree z hzNotP hfz)
      have halB1 : AliasLocInv (binds ++ a.filter fun q => !(binds.map Prod.fst).contains q.1) (bs ++ locOrig) locOpt armBody := by
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_append.mp hq with h1 | h2
          · exact hbvBinds q h1
          · exact harmBound q (List.mem_filter.mp h2).1
        · rw [resolveAlias_append_filter]
          cases hlb : binds.lookup z with
          | some fv =>
            have hzMem : z ∈ bs.map Prod.fst := by
              rw [hdomBs]; exact List.mem_map.mpr ⟨(z, fv), mem_of_lookup_eq_some hlb, rfl⟩
            rw [find?_append_of_mem_poly' hzMem]
            exact (hlook z fv hlb).1
          | none =>
            have hzNotBs : z ∉ bs.map Prod.fst := by rw [hdomBs]; exact hnotBindsOfNone z hlb
            have hzNotP : z ∉ patBoundVars p := by
              rw [← hpPat.dom_eq, hdomΔ]; exact hnotBindsOfNone z hlb
            rw [find?_append_of_not_mem_poly' hzNotBs]
            exact halArms.2 z (harmFree z hzNotP hfz)
      have evArm := evalArmN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs arms hmem
        fuel' _ c m hatB1 halB1 hct hcl hmt hml hb henv ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evScrut hselOrig evArm
termination_by structural e => e

private theorem evalArgsN_simpExprList_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ {xs : List Lower.Expr} (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {locOrig locOpt : Environment F Nat}
      {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      AliasTyInvList a ΓOrig ΓOpt xs →
      AliasLocInvList a locOrig locOpt xs →
      CtorTyInv c enums ΓOpt →
      CtorLocInv c locOpt →
      CompactTyInv m ΓOpt →
      CompactLocInv m locOpt →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOrig xs ts →
      EnvOk enums h h.length ΓOpt locOpt →
      EvalArgsN world D [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locOrig (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, ev => by
    rw [simpExprList] at ev; cases ev; exact .nil
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .cons hd tl, henv, ev => by
    have hatH : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hat.2 x (by simp [hasFreeVarList, hx])⟩
    have halH : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hal.2 x (by simp [hasFreeVarList, hx])⟩
    have hatT : AliasTyInvList a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hat.2 x (by simp [hasFreeVarList, hx])⟩
    have halT : AliasLocInvList a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hal.2 x (by simp [hasFreeVarList, hx])⟩
    rw [simpExprList, List.map_cons] at ev
    cases ev with | cons evH evT =>
      have evH' := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hatH halH hct hcl hmt hml hd henv evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatT halT hct hcl hmt hml tl (henv.mono hext hext.length_le) evT)
termination_by structural xs => xs

/-- A selected arm is a subexpression. Walk the arm list so Lean can see the structural decrease. -/
private theorem evalArmN_simpExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (arms : List (Lower.Pat × Lower.Expr)) {p : Lower.Pat} {b : Lower.Expr},
      (p, b) ∈ arms → SimpExprBackward world D enums extra fns b
  | [], _, _, hm => by cases hm
  | (_, _) :: rest, _, _, hm => by
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq
      exact evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
    · exact evalArmN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs rest hrest
termination_by structural arms => arms

end

private theorem evalExprN_simpExpr_empty_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    (fuel : Nat) {Γ : TyEnv} {locals : Environment F Nat} {e : Lower.Expr} {t : Lower.Ty}
    {h h' : Heap F} {r : SourceValue F}
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExprN world D [] locals (qualifyExprF F (simpExpr fuel [] [] [] e)) h r h') :
    EvalExprN world D [] locals (qualifyExprF F e) h r h' :=
  evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs fuel [] [] []
    ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
    hty henv ev


end ExtraSigsBridge

end BoundedInlineFuse

end IxCC.AiurBackend.InlineFuseDriverBridge
