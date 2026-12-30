import IxCCAiur.Compression.Refine.StarkVerifier.OodLists
import IxCCAiur.Compression.Refine.StarkVerifier.OodRows

/-! # The constraint graph at the out-of-domain point (`Refine.StarkVerifier`)

`StarkVerifier::eval_at(nodes, i, rows…, publics, selectors)` evaluates node `i` of a circuit's
graph by recursion on its operands; the mirror `evalAtFuel nodes ctx fuel i` recurses on a fuel.
For a graph whose operands precede their nodes (`NodesOk`, which the key reader checks), every
fuel above `i` suffices, and the deployed value is the mirror's (`eval_at_refines`).

* `RepCtx`: the deployed rows, public values and selectors hold the mirror's `EvalCtx`;
* `eval_at_refines`, `fold_roots_refines` (`foldRoots`), `logup_fingerprint_refines`
  (`logupFingerprint`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (binop_add binop_sub binop_mul)

/-- **The deployed evaluation context** holding the mirror's `ctx`: the six opened rows, the
public values and the three selectors, in `eval_at`'s argument order. -/
def RepCtx (h : Heap F) (ctx : EvalCtx) (vs : List (SourceValue F)) : Prop :=
  ∃ vm vmn vp vpn vs2 vs2n vpub vf vl vt,
    vs = [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt] ∧
    RepExtList h ctx.main vm ∧ RepExtList h ctx.mainNext vmn ∧ RepExtList h ctx.prep vp ∧
    RepExtList h ctx.prepNext vpn ∧ RepExtList h ctx.s2 vs2 ∧ RepExtList h ctx.s2Next vs2n ∧
    RepExtList h ctx.publics vpub ∧ RepExt h ctx.isf vf ∧ RepExt h ctx.isl vl ∧ RepExt h ctx.ist vt

theorem repCtx_mono {h₁ h₂ : Heap F} {ctx : EvalCtx} {vs : List (SourceValue F)}
    (ext : Heap.Extends h₁ h₂) (r : RepCtx h₁ ctx vs) : RepCtx h₂ ctx vs := by
  obtain ⟨vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt, rfl, a, b, c, d, e, f, g, i, j, k⟩ := r
  exact ⟨vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt, rfl, repExtList_mono ext a,
    repExtList_mono ext b, repExtList_mono ext c, repExtList_mono ext d, repExtList_mono ext e,
    repExtList_mono ext f, repExtList_mono ext g, i, j, k⟩

/-- The value of a variable node's selector `src + src + off` decides the row it reads. -/
theorem var_sel {s o : Nat} {v w : SourceValue F}
    (e1 : evalBinOp .add (natV s) (natV s) = .ok w) (e2 : evalBinOp .add w (natV o) = .ok v) :
    v = natV (s + s + o) := by
  rw [binop_add e1] at e2
  rw [binop_add e2]
  simp

theorem sel_lit {n k : Nat} (hn : n < 6) (hk : k < 6) (e : natV n = .field (k : F)) : n = k :=
  natV_eq_lit (canon_lt (by omega)) (canon_lt (by omega)) e

/-! ## `eval_at` -/

/-- The node at `i` of a represented node list, with its well-formedness. -/
theorem node_at {ns : SysNodeList} {i : Nat} {vn r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hns : NodesOk ns) (hn : RepSysNodeList h ns vn) (hi : Canon i)
    (el : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::lookup<SystemDeserialize::SysNode>»
      [vn, natV i] h r h' cs) :
    h' = h ∧ i < sysNodeListLen ns ∧ RepSysNode h (sysNodeLookup ns i) r ∧
      NodeOk i (sysNodeLookup ns i) := by
  obtain ⟨rfl, hlt, hr⟩ := lookup_node_refines hn hi el
  exact ⟨rfl, hlt, hr, hns i hlt⟩

/-! ### The node a deployed node value holds -/

section NodeInv

variable {h : Heap F} {nd : SysNode}

theorem node_const {x : SourceValue F}
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "Const" [x])) :
    ∃ c, nd = .const c ∧ x = natV c ∧ Canon c := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr
  exact ⟨_, rfl, hr.1, hr.2⟩

theorem node_var {xs xo xi : SourceValue F}
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "Var" [xs, xo, xi])) :
    ∃ s o i, nd = .var s o i ∧ xs = natV s ∧ xo = natV o ∧ xi = natV i ∧ Canon i := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr
  exact ⟨_, _, _, rfl, hr.1.1, hr.1.2.1, hr.1.2.2, hr.2.2.2⟩

theorem node_pub {x : SourceValue F}
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "Public" [x])) :
    ∃ c, nd = .pub c ∧ x = natV c ∧ Canon c := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr
  exact ⟨_, rfl, hr.1, hr.2⟩

theorem node_first (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "IsFirstRow" [])) :
    nd = .isFirstRow := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr ⊢

theorem node_last (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "IsLastRow" [])) :
    nd = .isLastRow := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr ⊢

theorem node_trans
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "IsTransition" [])) :
    nd = .isTransition := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr ⊢

theorem node_add {xa xb : SourceValue F}
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "Add" [xa, xb])) :
    ∃ a b, nd = .add a b ∧ xa = natV a ∧ xb = natV b ∧ Canon a ∧ Canon b := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr
  exact ⟨_, _, rfl, hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩

theorem node_sub {xa xb : SourceValue F}
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "Sub" [xa, xb])) :
    ∃ a b, nd = .sub a b ∧ xa = natV a ∧ xb = natV b ∧ Canon a ∧ Canon b := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr
  exact ⟨_, _, rfl, hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩

theorem node_mul {xa xb : SourceValue F}
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "Mul" [xa, xb])) :
    ∃ a b, nd = .mul a b ∧ xa = natV a ∧ xb = natV b ∧ Canon a ∧ Canon b := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr
  exact ⟨_, _, rfl, hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩

theorem node_neg {xa : SourceValue F}
    (hr : RepSysNode h nd (.construct "SystemDeserialize::SysNode" "Neg" [xa])) :
    ∃ a, nd = .neg a ∧ xa = natV a ∧ Canon a := by
  cases nd <;> simp [RepSysNode, sysNodeV, SysNodeCanon] at hr
  exact ⟨_, rfl, hr.1, hr.2⟩

end NodeInv

/-! ### `eval_at` -/

theorem eval_at_obs {ns : SysNodeList} {ctx : EvalCtx} {vn : SourceValue F}
    {vctx : List (SourceValue F)} (hns : NodesOk ns) :
    ∀ (i : Nat) {f : Nat} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon i → (sysNodeListLen ns ≤ f ∨ i < f) → RepSysNodeList h ns vn → RepCtx h ctx vctx →
    ObsFn W "StarkVerifier::eval_at" (vn :: natV i :: vctx) h r h' cs →
    h' = h ∧ RepExt h (evalAtFuel ns ctx f i) r := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro f r h h' cs hic hif hn hc ob
  have hc' := hc
  obtain ⟨vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt, rfl, hm, hmn, hp, hpn, hs2, hs2n, hpub,
    hf, hl, ht⟩ := hc
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::eval_at».obs ob with
    ⟨m, _, x_c, el, hr, hh, -⟩ |
    ⟨m, _, x_s, x_o, x_i, x_w, _, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, x_s, x_o, x_i, x_w, _, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, x_s, x_o, x_i, x_w, _, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, x_s, x_o, x_i, x_w, _, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, x_s, x_o, x_i, x_w, _, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, x_s, x_o, x_i, x_v, x_w, _, el, ha1, ha2, n0, n1, n2, n3, n4, e2, -⟩ |
    ⟨m, _, x_i, _, el, e2, -⟩ |
    ⟨m, _, el, hr, hh, -⟩ | ⟨m, _, el, hr, hh, -⟩ | ⟨m, _, el, hr, hh, -⟩ |
    ⟨m, _, x_a, x_b, _, va, vb, ma, _, mb, _, el, ea, eb, e3, -⟩ |
    ⟨m, _, x_a, x_b, _, va, vb, ma, _, mb, _, el, ea, eb, e3, -⟩ |
    ⟨m, _, x_a, x_b, _, va, vb, ma, _, mb, _, el, ea, eb, e3, -⟩ |
    ⟨m, _, x_a, _, va, ma, _, el, ea, e3, -⟩
  all_goals
    obtain ⟨hmh, hlt, hnd, hok⟩ := node_at hns hn hic el
    subst m
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hrec := fun {a : Nat} {va : SourceValue F} {ma : Heap F} {csa : List (Call F)}
        (ha : Canon a) (hai : a < i)
        (ea : ObsFn W "StarkVerifier::eval_at"
          (vn :: natV a :: [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]) h va ma csa) =>
      ih a hai (f := g) ha (.inr (by omega)) hn hc' ea
    simp only [evalAtFuel]
  -- Const
  · subst r h'
    obtain ⟨c, hk, rfl, hc⟩ := node_const hnd
    refine ⟨rfl, ?_⟩
    simp only [hk]
    rw [← extV_ofBase]
    exact ⟨rfl, extOfBase_ok hc⟩
  -- Var: the selector `src + src + off` picks one of the six rows
  all_goals try (obtain ⟨s, o, idx, hk, rfl, rfl, rfl, hidx⟩ := node_var hnd
                 rw [hk] at hok
                 obtain ⟨hs3, ho2⟩ := hok
                 have hsel := var_sel ha1 ha2)
  · have h0 := sel_lit (n := s + s + o) (k := 0) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hp hidx e2
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, beq_self_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 1) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hpn hidx e2
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 2) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hm hidx e2
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 3) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hmn hidx e2
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 4) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hs2 hidx e2
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have hne : ∀ k : Nat, k < 5 → s + s + o ≠ k := by
      intro k hk5 e
      interval_cases k
      · exact n0 (by rw [hsel, e]; simp)
      · exact n1 (by rw [hsel, e]; simp)
      · exact n2 (by rw [hsel, e]; simp)
      · exact n3 (by rw [hsel, e]; simp)
      · exact n4 (by rw [hsel, e]; simp)
    have h5 : s + s + o = 5 := by
      have := hne 0 (by omega); have := hne 1 (by omega); have := hne 2 (by omega)
      have := hne 3 (by omega); have := hne 4 (by omega)
      omega
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hs2n hidx e2
    refine ⟨rfl, ?_⟩
    simp only [hk, h5, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  -- Public
  · obtain ⟨c, hk, rfl, hc⟩ := node_pub hnd
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hpub hc e2
    refine ⟨rfl, ?_⟩
    simp only [hk]
    exact hr
  -- the selectors
  · subst r h'
    refine ⟨rfl, ?_⟩
    simp only [node_first hnd]
    exact hf
  · subst r h'
    refine ⟨rfl, ?_⟩
    simp only [node_last hnd]
    exact hl
  · subst r h'
    refine ⟨rfl, ?_⟩
    simp only [node_trans hnd]
    exact ht
  -- Add, Sub, Mul, Neg
  all_goals first
    | (obtain ⟨a, b, hk, rfl, rfl, ha, hb⟩ := node_add hnd
       rw [hk] at hok
       obtain ⟨hai, hbi⟩ := hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec ha hai ea
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hb hbi eb
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_add_refines e3.erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)
    | (obtain ⟨a, b, hk, rfl, rfl, ha, hb⟩ := node_sub hnd
       rw [hk] at hok
       obtain ⟨hai, hbi⟩ := hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec ha hai ea
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hb hbi eb
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_sub_refines e3.erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)
    | (obtain ⟨a, b, hk, rfl, rfl, ha, hb⟩ := node_mul hnd
       rw [hk] at hok
       obtain ⟨hai, hbi⟩ := hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec ha hai ea
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hb hbi eb
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_mul_refines e3.erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)
    | (obtain ⟨a, hk, rfl, ha⟩ := node_neg hnd
       rw [hk] at hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec ha hok ea
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_neg_refines e3.erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)

/-- **`StarkVerifier::eval_at(nodes, i, rows…, publics, selectors)`** is
`evalAtFuel nodes ctx fuel i`, for a well-formed graph and every fuel at least its size. -/
theorem eval_at_refines {ns : SysNodeList} {ctx : EvalCtx} {i fuel : Nat}
    {vn r : SourceValue F} {vctx : List (SourceValue F)} {h h' : Heap F} (hns : NodesOk ns)
    (hfuel : sysNodeListLen ns ≤ fuel) (hi : Canon i) (hn : RepSysNodeList h ns vn)
    (hc : RepCtx h ctx vctx)
    (ev : EvalFn W "StarkVerifier::eval_at" (vn :: natV i :: vctx) h r h') :
    h' = h ∧ RepExt h (evalAtFuel ns ctx fuel i) r :=
  let ⟨_, ob⟩ := ev.observe
  eval_at_obs hns i hi (.inl hfuel) hn hc ob

/-! ## `fold_roots` -/

theorem natL_eq_cons {zs : NatList} {a : Nat} {l : List Nat} (h : zs.toL = a :: l) :
    ∃ rest, zs = .cons a rest ∧ rest.toL = l := by
  cases zs with
  | nil => simp [NatList.toL] at h
  | cons x rest =>
    simp only [NatList.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem natL_eq_nil {zs : NatList} (h : zs.toL = []) : zs = .nil := by
  cases zs with
  | nil => rfl
  | cons _ _ => simp [NatList.toL] at h

theorem fold_roots_obs {ns : SysNodeList} {ctx : EvalCtx} {vn : SourceValue F}
    {vctx : List (SourceValue F)} {fuel : Nat} (hns : NodesOk ns)
    (hfuel : sysNodeListLen ns ≤ fuel) :
    ∀ (zs : NatList) {acc alpha : ExtGl} {va valpha vz r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepExt h acc va → RepExt h alpha valpha → RepNatList h zs vz → RepSysNodeList h ns vn →
    RepCtx h ctx vctx →
    ObsFn W "StarkVerifier::fold_roots" (va :: valpha :: vz :: vn :: vctx) h r h' cs →
    h' = h ∧ RepExt h (foldRoots acc alpha zs ns ctx fuel) r
  | zs, acc, alpha, va, valpha, vz, r, h, h', cs, hacc, halpha, hz, hn, hc, ob => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := id hc
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::fold_roots».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨x_z, x_rest, v_e, m1, _, _, v_f, m2, _, ld, e1, e2, e3, -⟩
    · rcases repList_load_inv hz ld with ⟨hnil, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
      · obtain rfl := natL_eq_nil hnil
        exact ⟨rfl, hacc⟩
      · exact absurd he nil_ne_cons
    · rcases repList_load_inv hz ld with ⟨-, he⟩ | ⟨z, zs', hv, tp, hxs, he, hzv, hr⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he
      obtain ⟨rest, rfl, rfl⟩ := natL_eq_cons hxs
      obtain ⟨rfl, hzc⟩ := hzv
      obtain ⟨rfl, hv⟩ := eval_at_refines hns hfuel hzc hn hc e1.erase
      obtain ⟨rfl, -⟩ := hv
      obtain ⟨rfl, -⟩ := hacc
      obtain ⟨rfl, halok⟩ := halpha
      obtain ⟨rfl, hf⟩ := ood_fold_refines e2.erase
      exact fold_roots_obs hns hfuel rest hf ⟨rfl, halok⟩ hr hn hc e3

/-- **`StarkVerifier::fold_roots(acc, α, zeros, nodes, rows…)`** is `foldRoots`: the constraint
roots folded with `α`. -/
theorem fold_roots_refines {ns : SysNodeList} {ctx : EvalCtx} {zs : NatList} {fuel : Nat}
    {acc alpha : ExtGl} {va valpha vz vn r : SourceValue F} {vctx : List (SourceValue F)}
    {h h' : Heap F} (hns : NodesOk ns) (hfuel : sysNodeListLen ns ≤ fuel)
    (hacc : RepExt h acc va) (halpha : RepExt h alpha valpha) (hz : RepNatList h zs vz)
    (hn : RepSysNodeList h ns vn) (hc : RepCtx h ctx vctx)
    (ev : EvalFn W "StarkVerifier::fold_roots" (va :: valpha :: vz :: vn :: vctx) h r h') :
    h' = h ∧ RepExt h (foldRoots acc alpha zs ns ctx fuel) r :=
  let ⟨_, ob⟩ := ev.observe
  fold_roots_obs hns hfuel zs hacc halpha hz hn hc ob

/-! ## `logup_fingerprint` -/

theorem tuple3_inj {a b c x y z : SourceValue F}
    (e : (.tuple [a, b, c] : SourceValue F) = .tuple [x, y, z]) : a = x ∧ b = y ∧ c = z := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
  exact e

theorem logup_fingerprint_obs {ns : SysNodeList} {ctx : EvalCtx} {vn : SourceValue F}
    {vctx : List (SourceValue F)} {fuel : Nat} (hns : NodesOk ns)
    (hfuel : sysNodeListLen ns ≤ fuel) :
    ∀ (args : NatList) {gv : ExtTriple} {vargs vg0 vg1 vg2 r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepNatList h args vargs → RepExt h gv.e0 vg0 → RepExt h gv.e1 vg1 → RepExt h gv.e2 vg2 →
    RepSysNodeList h ns vn → RepCtx h ctx vctx →
    ObsFn W "StarkVerifier::logup_fingerprint" (vargs :: vg0 :: vg1 :: vg2 :: vn :: vctx) h r h'
      cs →
    h' = h ∧ RepTriple h (logupFingerprint args gv ns ctx fuel) r
  | args, gv, vargs, vg0, vg1, vg2, r, h, h', cs, ha, hg0, hg1, hg2, hn, hc, ob => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := id hc
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::logup_fingerprint».obs ob with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨x_a, x_rest, m1, _, x_f0, x_f1, x_f2, m2, _, x_m0, x_m1, x_m2, v_av, m3, _, v_r, m4, _,
        ld, e1, e2, e3, rfl, e4, rfl, -⟩
    · rcases repList_load_inv ha ld with ⟨hnil, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
      · obtain rfl := natL_eq_nil hnil
        refine ⟨rfl, ?_, Refine.Pcs.extZero_ok, Refine.Pcs.extZero_ok, Refine.Pcs.extZero_ok⟩
        simp [logupFingerprint, extV_zero]
      · exact absurd he nil_ne_cons
    · rcases repList_load_inv ha ld with ⟨-, he⟩ | ⟨a, as', hv, tp, hxs, he, hav, hr⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he
      obtain ⟨rest, rfl, rfl⟩ := natL_eq_cons hxs
      obtain ⟨rfl, hac⟩ := hav
      obtain ⟨rfl, hf, hf0, hf1, hf2⟩ :=
        logup_fingerprint_obs hns hfuel rest hr hg0 hg1 hg2 hn hc e1
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hf
      obtain ⟨rfl, -⟩ := id hg0
      obtain ⟨rfl, -⟩ := id hg1
      obtain ⟨rfl, -⟩ := id hg2
      obtain ⟨rfl, hm, hm0, hm1, hm2⟩ := triple_mul_refines (a := logupFingerprint rest gv ns ctx fuel)
        (b := gv) e2.erase
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hm
      obtain ⟨rfl, hv⟩ := eval_at_refines hns hfuel hac hn hc e3.erase
      obtain ⟨rfl, -⟩ := hv
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines e4.erase
      exact ⟨rfl, rfl, Refine.Pcs.extAdd_ok _ _, hm1, hm2⟩

/-- **`StarkVerifier::logup_fingerprint(args, γ…, nodes, rows…)`** is `logupFingerprint`: the
arguments' values folded with `γ` in `Ext[Y] / (Y³ - Y - 1)`. -/
theorem logup_fingerprint_refines {ns : SysNodeList} {ctx : EvalCtx} {args : NatList}
    {fuel : Nat} {gv : ExtTriple} {vargs vg0 vg1 vg2 vn r : SourceValue F}
    {vctx : List (SourceValue F)} {h h' : Heap F} (hns : NodesOk ns)
    (hfuel : sysNodeListLen ns ≤ fuel) (ha : RepNatList h args vargs) (hg0 : RepExt h gv.e0 vg0)
    (hg1 : RepExt h gv.e1 vg1) (hg2 : RepExt h gv.e2 vg2) (hn : RepSysNodeList h ns vn)
    (hc : RepCtx h ctx vctx)
    (ev : EvalFn W "StarkVerifier::logup_fingerprint" (vargs :: vg0 :: vg1 :: vg2 :: vn :: vctx)
      h r h') :
    h' = h ∧ RepTriple h (logupFingerprint args gv ns ctx fuel) r :=
  let ⟨_, ob⟩ := ev.observe
  logup_fingerprint_obs hns hfuel args ha hg0 hg1 hg2 hn hc ob

end Refine.StarkVerifier
