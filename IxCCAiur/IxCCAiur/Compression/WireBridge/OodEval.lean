import IxCCAiur.Compression.WireBridge.ExtModel
import IxCCAiur.Compression.WireBridge.Active

/-! # Constraint graphs at the out-of-domain point (`WireBridge.OodEval`)

The mirror evaluates node `i` of a circuit by recursion on the node list (`evalAtFuel`), reading
the opened rows from lists (`extGlListLookup`); CertiFRI sweeps the nodes once, first to last,
into a buffer (`Graph.sweep`), reading the rows from arrays (`Array.getD`). Both read zero past
the end of a row and evaluate an operation on the values of its operands.

* `LookRel xs a`: the mirror's list `xs` and CertiFRI's array `a` read the same field element at
  every position. `ExtListRel` gives it (`lookRel_of_extListRel`).
* `ViewRel ctx v`: the mirror's evaluation context and CertiFRI's `RowValues` read the same rows,
  public values and selectors.
* `sweep_bridge`: for a graph whose operations read earlier nodes only (`GraphEarlier`, which
  CertiFRI's key check `recomputeDegrees?` and the mirror's decoder both enforce), node `i` of
  CertiFRI's sweep is the mirror's `evalAtFuel` at node `i`, for every fuel above `i`.
* `foldRoots_bridge`: the mirror's fold of the constraint roots with `α` is CertiFRI's fold of
  `Graph.constraintValues`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The model of a CertiFRI extension element. -/
abbrev tm (a : GoldilocksExt3) : Fp3Model := GoldilocksExt3.toModel a

theorem deg3 : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl

theorem tm_zero : tm (0 : GoldilocksExt3) = 0 := GoldilocksExt3.toModel_zero
theorem tm_one : tm (1 : GoldilocksExt3) = 1 := GoldilocksExt3.toModel_one
theorem tm_add (a b : GoldilocksExt3) : tm (a + b) = tm a + tm b := GoldilocksExt3.toModel_add a b
theorem tm_sub (a b : GoldilocksExt3) : tm (a - b) = tm a - tm b := GoldilocksExt3.toModel_sub a b
theorem tm_mul (a b : GoldilocksExt3) : tm (a * b) = tm a * tm b := GoldilocksExt3.toModel_mul a b
theorem tm_neg (a : GoldilocksExt3) : tm (-a) = -tm a := GoldilocksExt3.toModel_neg a
theorem tm_inv (a : GoldilocksExt3) : tm a⁻¹ = (tm a)⁻¹ := GoldilocksExt3.toModel_inv a
theorem tm_fieldPowTwo (x : GoldilocksExt3) (k : Nat) : tm (fieldPowTwo x k) = tm x ^ (2 ^ k) :=
  toModel_fieldPowTwo x k

theorem tm_embed (a : Goldilocks) :
    tm (ExtensionOps.embed (F := Goldilocks) a : GoldilocksExt3) =
      Fp3Model.embed (Goldilocks.toZMod a) := toModel_embed a

/-- A mirror list and a CertiFRI array that read the same element at every position. -/
def LookRel (xs : ExtGlList) (a : Array GoldilocksExt3) : Prop :=
  ∀ i, toF3 (extGlListLookup xs i) = tm (a.getD i 0)

theorem lookRel_list : ∀ (xs : ExtGlList) (l : List GoldilocksExt3),
    LRel ExtRel (extGlListToList xs) l → ∀ i, toF3 (extGlListLookup xs i) = tm (l.getD i 0)
  | .nil, [], _, i => by
    cases i <;> simp [extGlListLookup, toF3_extZero, GoldilocksExt3.toModel_zero]
  | .nil, _ :: _, h, _ => by simp [extGlListToList, LRel] at h
  | .cons _ _, [], h, _ => by simp [extGlListToList, LRel] at h
  | .cons x xs, a :: l, h, i => by
    obtain ⟨hx, hr⟩ := h
    cases i with
    | zero => simp [extGlListLookup, toF3_of_extRel hx]
    | succ i => simpa [extGlListLookup] using lookRel_list xs l hr i

theorem lookRel_of_extListRel {xs : ExtGlList} {a : Array GoldilocksExt3} (h : ExtListRel xs a) :
    LookRel xs a := fun i => by
  rw [lookRel_list xs a.toList h i, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]

/-- The mirror's evaluation context and CertiFRI's row values. -/
structure ViewRel (ctx : EvalCtx) (v : RowValues GoldilocksExt3) : Prop where
  prep : LookRel ctx.prep v.preprocessed
  prepNext : LookRel ctx.prepNext v.preprocessedNext
  main : LookRel ctx.main v.main
  mainNext : LookRel ctx.mainNext v.mainNext
  s2 : LookRel ctx.s2 v.stage2
  s2Next : LookRel ctx.s2Next v.stage2Next
  publics : LookRel ctx.publics v.publics
  isf : toF3 ctx.isf = tm v.isFirstRow
  isl : toF3 ctx.isl = tm v.isLastRow
  ist : toF3 ctx.ist = tm v.isTransition

/-- The operands of node `i` are earlier nodes. -/
def NodeEarlier (i : Nat) : Node Goldilocks → Prop
  | .add a b => a < i ∧ b < i
  | .sub a b => a < i ∧ b < i
  | .mul a b => a < i ∧ b < i
  | .neg a => a < i
  | _ => True

/-- Every operation of a graph reads earlier nodes. -/
def GraphEarlier (nodes : Array (Node Goldilocks)) : Prop :=
  ∀ (i : Nat) (h : i < nodes.size), NodeEarlier i nodes[i]

theorem sysNodeLookup_getElem_rel : ∀ (ms : SysNodeList) (ns : List (Node Goldilocks)),
    LRel NodeRel (sysNodeListToList ms) ns → ∀ i (h : i < ns.length),
      NodeRel (sysNodeLookup ms i) ns[i]
  | .nil, [], _, _, h => by simp at h
  | .nil, _ :: _, hr, _, _ => by simp [sysNodeListToList, LRel] at hr
  | .cons _ _, [], hr, _, _ => by simp [sysNodeListToList, LRel] at hr
  | .cons m ms, n :: ns, hr, i, h => by
    cases i with
    | zero => exact hr.1
    | succ i =>
      simp only [sysNodeLookup, List.getElem_cons_succ]
      exact sysNodeLookup_getElem_rel ms ns hr.2 i (by simpa using h)

theorem sysNodeLookup_out : ∀ (ms : SysNodeList) (i : Nat),
    (sysNodeListToList ms).length ≤ i → sysNodeLookup ms i = .const 0
  | .nil, i, _ => by cases i <;> rfl
  | .cons _ ms, 0, h => by simp [sysNodeListToList] at h
  | .cons _ ms, i + 1, h => by
    simp only [sysNodeLookup]
    exact sysNodeLookup_out ms i (by simpa [sysNodeListToList] using h)

/-- A node past the last evaluates to zero, with any positive fuel. -/
theorem evalAtFuel_out {ms : SysNodeList} {ctx : EvalCtx} {f i : Nat}
    (h : (sysNodeListToList ms).length ≤ i) : toF3 (evalAtFuel ms ctx (f + 1) i) = 0 := by
  simp only [evalAtFuel, sysNodeLookup_out ms i h, toF3_extOfBase, Nat.cast_zero]
  rfl

theorem toModel_getD_zero {a : Array GoldilocksExt3} {i : Nat} (h : a.size ≤ i) :
    tm (a.getD i 0) = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]
  exact GoldilocksExt3.toModel_zero

/-- One node: CertiFRI's `evalNode` on a buffer that holds the mirror's values of the earlier
nodes is the mirror's value of the node. -/
theorem evalNode_bridge {ms : SysNodeList} {ctx : EvalCtx} {v : RowValues GoldilocksExt3}
    (hv : ViewRel ctx v) {buf : Array GoldilocksExt3} {f i : Nat} {nd : Node Goldilocks}
    (hnd : NodeRel (sysNodeLookup ms i) nd) (hops : NodeEarlier i nd)
    (hbuf : ∀ j, j < i → tm (buf.getD j 0) = toF3 (evalAtFuel ms ctx f j)) :
    tm (evalNode v buf nd) = toF3 (evalAtFuel ms ctx (f + 1) i) := by
  simp only [evalAtFuel]
  cases hm : sysNodeLookup ms i <;> rw [hm] at hnd <;> cases nd <;> simp only [NodeRel] at hnd <;>
    simp only [evalNode, NodeEarlier] at hops ⊢
  · rw [toF3_extOfBase, tm_embed, hnd]; rfl
  · rename_i s o idx col
    obtain ⟨hs, ho, hi⟩ := hnd
    subst hs ho hi
    unfold RowValues.var
    cases col with
    | mk source next index =>
      cases source <;> cases next
      · exact (hv.prep index).symm
      · exact (hv.prepNext index).symm
      · exact (hv.main index).symm
      · exact (hv.mainNext index).symm
      · exact (hv.s2 index).symm
      · exact (hv.s2Next index).symm
  · rw [hnd]; exact (hv.publics _).symm
  · exact hv.isf.symm
  · exact hv.isl.symm
  · exact hv.ist.symm
  · obtain ⟨rfl, rfl⟩ := hnd
    rw [tm_add, hbuf _ hops.1, hbuf _ hops.2, toF3_extAdd]
  · obtain ⟨rfl, rfl⟩ := hnd
    rw [tm_sub, hbuf _ hops.1, hbuf _ hops.2, toF3_extSub]
  · obtain ⟨rfl, rfl⟩ := hnd
    rw [tm_mul, hbuf _ hops.1, hbuf _ hops.2, toF3_extMul]
  · subst hnd
    rw [tm_neg, hbuf _ hops, toF3_extNeg]

/-- **The sweep**: node `j` of CertiFRI's buffer is the mirror's value of node `j`, at every fuel
above `j`. -/
theorem sweep_bridge {ms : SysNodeList} {g : Graph Goldilocks} {ctx : EvalCtx}
    {v : RowValues GoldilocksExt3} (hv : ViewRel ctx v)
    (hn : LRel NodeRel (sysNodeListToList ms) g.nodes.toList) (he : GraphEarlier g.nodes) :
    (g.sweep v).size = g.nodes.size ∧
      ∀ j f, j < g.nodes.size → j < f → tm ((g.sweep v).getD j 0) = toF3 (evalAtFuel ms ctx f j) := by
  unfold Graph.sweep
  refine Array.foldl_induction
    (motive := fun i (buf : Array GoldilocksExt3) => buf.size = i ∧
      ∀ j f, j < i → j < f → tm (buf.getD j 0) = toF3 (evalAtFuel ms ctx f j))
    ⟨by simp, fun j f hj _ => absurd hj (Nat.not_lt_zero _)⟩ ?_
  intro i buf ⟨hsz, hb⟩
  refine ⟨by simp [hsz], fun j f hj hjf => ?_⟩
  by_cases hji : j < i.1
  · have hne : j ≠ buf.size := by omega
    have hget : (buf.push (evalNode v buf g.nodes[i])).getD j 0 = buf.getD j 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hne, ↓reduceIte]
    rw [hget]
    exact hb j f hji hjf
  · have hj' : j = i.1 := by omega
    subst hj'
    have hget : (buf.push (evalNode v buf g.nodes[i])).getD i.1 0 = evalNode v buf g.nodes[i] := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, ↓reduceIte,
        Option.getD_some]
    rw [hget]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hrel := sysNodeLookup_getElem_rel ms g.nodes.toList hn i.1 (by simp)
    simp only [Array.getElem_toList] at hrel
    exact evalNode_bridge hv hrel (he i.1 i.2) (fun j hj => hb j f' (by omega) (by omega))

/-- Node `z` of CertiFRI's buffer is the mirror's value of node `z` at the fuel `n + 1` of a
graph of `n` nodes, wherever `z` is. -/
theorem sweep_getD {ms : SysNodeList} {g : Graph Goldilocks} {ctx : EvalCtx}
    {v : RowValues GoldilocksExt3} (hv : ViewRel ctx v)
    (hn : LRel NodeRel (sysNodeListToList ms) g.nodes.toList) (he : GraphEarlier g.nodes) (z : Nat) :
    tm ((g.sweep v).getD z 0) = toF3 (evalAtFuel ms ctx (g.nodes.size + 1) z) := by
  obtain ⟨hsz, hb⟩ := sweep_bridge hv hn he
  by_cases hz : z < g.nodes.size
  · exact hb z _ hz (by omega)
  · rw [toModel_getD_zero (by omega), evalAtFuel_out]
    have := hn.length_eq
    simp only [Array.length_toList] at this
    omega

/-- The fold `acc ↦ acc * α + x` of CertiFRI's constraint values. -/
def foldAlpha (alpha : GoldilocksExt3) (init : GoldilocksExt3) (xs : List GoldilocksExt3) :
    GoldilocksExt3 :=
  xs.foldl (fun folded x => folded * alpha + x) init

theorem toF3_oodFold (acc alpha x : ExtGl) :
    toF3 (oodFold acc alpha x) = toF3 acc * toF3 alpha + toF3 x := by
  unfold oodFold; rw [toF3_extAdd, toF3_extMul]

/-- **The constraint roots**: the mirror's `foldRoots` is CertiFRI's fold of the values of the
zeros, from related starting values. -/
theorem foldRoots_bridge {ms : SysNodeList} {ctx : EvalCtx} {fuel : Nat} {alphaM : ExtGl}
    {alpha : GoldilocksExt3} (ha : toF3 alphaM = tm alpha) {buf : Array GoldilocksExt3}
    (hbuf : ∀ z, tm (buf.getD z 0) = toF3 (evalAtFuel ms ctx fuel z)) :
    ∀ (zs : NatList) (accM : ExtGl) (acc : GoldilocksExt3), toF3 accM = tm acc →
      toF3 (foldRoots accM alphaM zs ms ctx fuel) =
        tm (foldAlpha alpha acc ((natListToList zs).map fun z => buf.getD z 0))
  | .nil, _, _, h => h
  | .cons z rest, accM, acc, h => by
    simp only [foldRoots, natListToList, List.map_cons, foldAlpha, List.foldl_cons]
    refine foldRoots_bridge ha hbuf rest _ _ ?_
    rw [toF3_oodFold, h, ha, ← hbuf z, tm_add, tm_mul]

end WireBridge
