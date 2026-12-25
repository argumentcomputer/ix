import Ix.Cert.MultiStark.KeyGraphLink
import Ix.Cert.MultiStark.FormalKeySem
import Ix.Cert.IxVMBridge.LinkFormalKey
import Ix.Cert.ProgramBridge.Link

set_option autoImplicit false

/-! # Per-Circuit Kernel-Checked Key-to-Program Refinement Certificates (`W7` / Phase C2)

Replaces monolithic `formalKeyOf` evaluation inside the Lean kernel with **independent,
linear-time, zero-`HashMap` per-circuit certificates** proving `FormalKey.CircuitRefines kc c`
and assembling `KeyGraphRefinesLowering` / `KeyGraphSem` compositionally across circuits:

1. **`topoOk` (`O(|nodes|)`):** verifies every operand in `kc.graph.nodes` precedes its node,
   discharging the topological sweep invariant (`topoOk_sem`) for any `ι : Goldilocks → R` and
   `v : RowValues R`.
2. **`ExprHint` & `checkExpr` (`O(|e|)`):** verifies `rowEval embed v e = (sweep ι nodes v).getD z 0`
   directly against `kc.graph.nodes` using a compact per-expression algebraic witness covering
   every rule of `KeyGraph.compileExpr` (`add`/`sub`/`mul`/`neg` constant folding, zero/one
   identities, commutativity, `subSame`, `negCancel`) after `AirExpr.ofOps`.
3. **`CircuitRefinesCert` & `checkCircuitRefines`:** checks circuit widths/heights/lookupGroupSize,
   `checkCertiFriPlainOk`, `topoOk`, forward constraint-to-zero matching (with surjectivity onto
   `kc.graph.zeros` so every constraint is checked only once), and ordered lookup matching.
   `circuitRefines_of_check` proves `FormalKey.CircuitRefines kc c` with zero `HashMap` or
   compiler re-execution in the kernel.
4. **Compositional assembly (`keyGraphRefinesLowering_of_perCircuit`, `keyGraphSem_of_perCircuit`):**
   glues `N` independent per-circuit kernel proofs (`CircuitCert_0 .. CircuitCert_{N-1}`, checked
   in parallel across modules/workers) into `KeyGraphRefinesLowering key lowered` and
   `Ix.Cert.IxVMBridge.KeyGraphSem sys lowered`.
5. **Offline witness emitter (`emitCircuitRefinesCert`):** runs alongside `KeyGraph.compileGraph`
   in `O(|circuit|)` time to emit a `CircuitRefinesCert` for any `(inp, c, kc)`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`. -/

namespace Ix.Cert.ProgramBridge.CircuitCert

open Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp checkCertiFriPlainOk)
open Ix.Cert.MultiStark.FormalKey (toFelt rowEval CircuitRefines KeyGraphRefinesLowering
  keyGraphSem_of_refines)
open Ix.Cert.MultiStark.KeyGraph (ChildrenLt)

/-! ## Section 1: Decidable Topological Order & General `sweep` Readback -/

/-- Decidable check that all operands of `n` are strictly less than `i`. -/
def childrenLtB {F : Type} (i : Nat) : Node F → Bool
  | .add a b | .sub a b | .mul a b => decide (a < i) && decide (b < i)
  | .neg a => decide (a < i)
  | _ => true

theorem childrenLtB_spec {F : Type} {i : Nat} {n : Node F} (h : childrenLtB i n = true) :
    ChildrenLt n i := by
  cases n <;> simp only [childrenLtB, ChildrenLt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;>
    exact h

/-- Decidable check that a graph's node vector is topologically ordered. -/
def topoOk {F : Type} (nodes : Array (Node F)) : Bool :=
  (List.range nodes.size).all fun i =>
    match nodes[i]? with
    | some n => childrenLtB i n
    | none => false

theorem topoOk_get {F : Type} {nodes : Array (Node F)} (h : topoOk nodes = true)
    {i : Nat} (hi : i < nodes.size) : ChildrenLt nodes[i] i := by
  unfold topoOk at h
  have hi' := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [Array.getElem?_eq_getElem hi] at hi'
  exact childrenLtB_spec hi'

private theorem nodeVal_congr_gen {F R : Type} [CommRing R] (ι : F → R) (v : RowValues R)
    {n : Node F} {k : Nat} (hn : ChildrenLt n k) {b₁ b₂ : Array R}
    (hb : ∀ c < k, b₁.getD c 0 = b₂.getD c 0) :
    nodeVal ι v b₁ n = nodeVal ι v b₂ n := by
  cases n <;> simp only [ChildrenLt] at hn <;> simp only [nodeVal]
  all_goals first
    | rfl
    | rw [hb _ hn.1, hb _ hn.2]
    | rw [hb _ hn]

private theorem topoOk_sem_aux {F R : Type} [CommRing R] (ι : F → R) (v : RowValues R) :
    ∀ (xs : List (Node F)),
      (∀ i n, xs.toArray[i]? = some n → ChildrenLt n i) →
      ∀ i n, xs.toArray[i]? = some n →
        (sweep ι xs.toArray v).getD i 0 = nodeVal ι v (sweep ι xs.toArray v) n := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _ i n h; simp at h
  | append_singleton xs x ih =>
    intro htopo i n hi
    have hpush : (xs ++ [x]).toArray = xs.toArray.push x := by simp
    rw [hpush] at htopo hi ⊢
    have htopo' : ∀ j m, xs.toArray[j]? = some m → ChildrenLt m j := by
      intro j m hm
      have hj : j < xs.toArray.size := by
        by_contra hge
        rw [Array.getElem?_eq_none (by omega)] at hm
        cases hm
      refine htopo j m ?_
      rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]
      exact hm
    have hx : ChildrenLt x xs.toArray.size :=
      htopo xs.toArray.size x (by rw [Array.getElem?_push_size])
    have hpre : Ix.Cert.MultiStark.ArrayPrefix xs.toArray (xs.toArray.push x) :=
      Ix.Cert.MultiStark.ArrayPrefix.push xs.toArray x
    have hagree : ∀ c < xs.toArray.size,
        (sweep ι xs.toArray v).getD c 0 = (sweep ι (xs.toArray.push x) v).getD c 0 :=
      fun c hc => (Ix.Cert.MultiStark.getD_sweep_prefix ι hpre v hc).symm
    have hiLt : i < (xs.toArray.push x).size := by
      by_contra hge
      rw [Array.getElem?_eq_none (by omega)] at hi
      cases hi
    rw [Array.size_push] at hiLt
    by_cases hlt : i < xs.toArray.size
    · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hi
      rw [Ix.Cert.MultiStark.getD_sweep_prefix ι hpre v hlt, ih htopo' i n hi]
      exact nodeVal_congr_gen ι v (htopo' i n hi) fun c hc => hagree c (by omega)
    · have heq : i = xs.toArray.size := by omega
      subst heq
      rw [Array.getElem?_push_size, Option.some.injEq] at hi
      subst hi
      rw [Ix.Cert.MultiStark.getD_sweep_push_size]
      exact nodeVal_congr_gen ι v hx hagree

/-- On any topologically ordered node array, every node sweeps to its own `nodeVal`. -/
theorem topoOk_sem {F R : Type} [CommRing R] (ι : F → R) (v : RowValues R)
    {nodes : Array (Node F)} (h : topoOk nodes = true) {i : Nat} {n : Node F}
    (hg : nodes[i]? = some n) :
    (sweep ι nodes v).getD i 0 = nodeVal ι v (sweep ι nodes v) n := by
  have hlt : ∀ j m, nodes[j]? = some m → ChildrenLt m j := by
    intro j m hm
    have hj : j < nodes.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (by omega)] at hm
      cases hm
    rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hm
    subst hm
    exact topoOk_get h hj
  cases nodes with
  | mk xs => exact topoOk_sem_aux ι v xs hlt i n hg

/-! ## Section 2: Compact Algebraic Expression-Match Certificate (`ExprHint`) -/

/-- Per-expression witness tying an `AirExpr Fp` (after `AirExpr.ofOps`) to a node ID `z` in
`kc.graph.nodes`, covering every simplification of `KeyGraph.Interner`. -/
inductive ExprHint where
  | leaf
  | add (l r : ExprHint) (comm : Bool)
  | addConst (za zb : Nat) (cx cy : Fp) (l r : ExprHint)
  | addZeroL (za : Nat) (l r : ExprHint)
  | addZeroR (zb : Nat) (l r : ExprHint)
  | sub (l r : ExprHint)
  | subConst (za zb : Nat) (cx cy : Fp) (l r : ExprHint)
  | subSame (id : Nat) (l r : ExprHint)
  | subZeroR (zb : Nat) (l r : ExprHint)
  | subZeroL (za : Nat) (l r : ExprHint)
  | subZeroLCancel (za ib : Nat) (l r : ExprHint)
  | mul (l r : ExprHint) (comm : Bool)
  | mulConst (za zb : Nat) (cx cy : Fp) (l r : ExprHint)
  | mulZeroL (za : Nat) (l : ExprHint)
  | mulZeroR (zb : Nat) (r : ExprHint)
  | mulOneL (za : Nat) (l r : ExprHint)
  | mulOneR (zb : Nat) (l r : ExprHint)
  | neg (a : ExprHint)
  | negConst (za : Nat) (cx : Fp) (a : ExprHint)
  | negCancel (ia : Nat) (a : ExprHint)
  deriving Repr, DecidableEq, Inhabited

/-- Check that `nodes[z]` is `.const (toFelt c)`. -/
def isConstNode (nodes : Array (Node Goldilocks)) (z : Nat) (c : Fp) : Bool :=
  match nodes[z]? with
  | some (.const g) => decide (g = toFelt c)
  | _ => false

theorem isConstNode_sem {R : Type} [CommRing R] {ι : Goldilocks → R} {embed : Fp →+* R}
    (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (ht : topoOk nodes = true) {z : Nat} {c : Fp}
    (h : isConstNode nodes z c = true) :
    (sweep ι nodes v).getD z 0 = embed c := by
  unfold isConstNode at h
  cases hg : nodes[z]? with
  | none => simp [hg] at h
  | some n =>
    cases n with
    | const g =>
      simp only [hg, decide_eq_true_eq] at h
      subst h
      rw [topoOk_sem ι v ht hg]
      simp [nodeVal, hι]
    | _ => simp [hg] at h

/-- Linear-time zero-`HashMap` checker verifying `rowEval embed v e = (sweep ι nodes v).getD z 0`. -/
def checkExpr (nodes : Array (Node Goldilocks)) (e : AirExpr Fp) (z : Nat) (h : ExprHint) : Bool :=
  match e with
  | .const c =>
    match h with
    | .leaf => isConstNode nodes z c
    | _ => false
  | .main col =>
    match h with
    | .leaf => decide (nodes[z]? = some (.var ⟨.main, false, col⟩))
    | _ => false
  | .mainNext col =>
    match h with
    | .leaf => decide (nodes[z]? = some (.var ⟨.main, true, col⟩))
    | _ => false
  | .preprocessed col =>
    match h with
    | .leaf => decide (nodes[z]? = some (.var ⟨.preprocessed, false, col⟩))
    | _ => false
  | .isFirstRow =>
    match h with
    | .leaf => decide (nodes[z]? = some .isFirstRow)
    | _ => false
  | .isLastRow =>
    match h with
    | .leaf => decide (nodes[z]? = some .isLastRow)
    | _ => false
  | .isTransition =>
    match h with
    | .leaf => decide (nodes[z]? = some .isTransition)
    | _ => false
  | .add a b =>
    match h with
    | .add hl hr comm =>
      match nodes[z]? with
      | some (.add za zb) =>
        if comm then checkExpr nodes a zb hl && checkExpr nodes b za hr
        else checkExpr nodes a za hl && checkExpr nodes b zb hr
      | _ => false
    | .addConst za zb cx cy hl hr =>
      isConstNode nodes za cx && isConstNode nodes zb cy && isConstNode nodes z (cx + cy) &&
        checkExpr nodes a za hl && checkExpr nodes b zb hr
    | .addZeroL za hl hr =>
      isConstNode nodes za 0 && checkExpr nodes a za hl && checkExpr nodes b z hr
    | .addZeroR zb hl hr =>
      isConstNode nodes zb 0 && checkExpr nodes a z hl && checkExpr nodes b zb hr
    | _ => false
  | .sub a b =>
    match h with
    | .sub hl hr =>
      match nodes[z]? with
      | some (.sub za zb) => checkExpr nodes a za hl && checkExpr nodes b zb hr
      | _ => false
    | .subConst za zb cx cy hl hr =>
      isConstNode nodes za cx && isConstNode nodes zb cy && isConstNode nodes z (cx - cy) &&
        checkExpr nodes a za hl && checkExpr nodes b zb hr
    | .subSame id hl hr =>
      isConstNode nodes z 0 && checkExpr nodes a id hl && checkExpr nodes b id hr
    | .subZeroR zb hl hr =>
      isConstNode nodes zb 0 && checkExpr nodes a z hl && checkExpr nodes b zb hr
    | .subZeroL za hl hr =>
      match nodes[z]? with
      | some (.neg zb) =>
        isConstNode nodes za 0 && checkExpr nodes a za hl && checkExpr nodes b zb hr
      | _ => false
    | .subZeroLCancel za ib hl hr =>
      isConstNode nodes za 0 && decide (nodes[ib]? = some (.neg z)) &&
        checkExpr nodes a za hl && checkExpr nodes b ib hr
    | _ => false
  | .mul a b =>
    match h with
    | .mul hl hr comm =>
      match nodes[z]? with
      | some (.mul za zb) =>
        if comm then checkExpr nodes a zb hl && checkExpr nodes b za hr
        else checkExpr nodes a za hl && checkExpr nodes b zb hr
      | _ => false
    | .mulConst za zb cx cy hl hr =>
      isConstNode nodes za cx && isConstNode nodes zb cy && isConstNode nodes z (cx * cy) &&
        checkExpr nodes a za hl && checkExpr nodes b zb hr
    | .mulZeroL za hl =>
      isConstNode nodes za 0 && isConstNode nodes z 0 && checkExpr nodes a za hl
    | .mulZeroR zb hr =>
      isConstNode nodes zb 0 && isConstNode nodes z 0 && checkExpr nodes b zb hr
    | .mulOneL za hl hr =>
      isConstNode nodes za 1 && checkExpr nodes a za hl && checkExpr nodes b z hr
    | .mulOneR zb hl hr =>
      isConstNode nodes zb 1 && checkExpr nodes a z hl && checkExpr nodes b zb hr
    | _ => false
  | .neg a =>
    match h with
    | .neg ha =>
      match nodes[z]? with
      | some (.neg za) => checkExpr nodes a za ha
      | _ => false
    | .negConst za cx ha =>
      isConstNode nodes za cx && isConstNode nodes z (-cx) && checkExpr nodes a za ha
    | .negCancel ia ha =>
      decide (nodes[ia]? = some (.neg z)) && checkExpr nodes a ia ha
    | _ => false

theorem checkExpr_sound {R : Type} [CommRing R] {ι : Goldilocks → R} {embed : Fp →+* R}
    (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (ht : topoOk nodes = true) :
    ∀ (e : AirExpr Fp) (z : Nat) (h : ExprHint),
      checkExpr nodes e z h = true →
      (sweep ι nodes v).getD z 0 = rowEval embed v e := by
  intro e
  induction e with
  | const c =>
    intro z h hc
    unfold checkExpr at hc
    cases h <;> try cases hc
    simpa [rowEval, AirExpr.map, AirExpr.eval] using isConstNode_sem hι ht hc
  | main col =>
    intro z h hc
    unfold checkExpr at hc
    cases h <;> try cases hc
    rw [topoOk_sem ι v ht (of_decide_eq_true hc)]
    simp [nodeVal, varVal, rowEval, AirExpr.map, AirExpr.eval]
  | mainNext col =>
    intro z h hc
    unfold checkExpr at hc
    cases h <;> try cases hc
    rw [topoOk_sem ι v ht (of_decide_eq_true hc)]
    simp [nodeVal, varVal, rowEval, AirExpr.map, AirExpr.eval]
  | preprocessed col =>
    intro z h hc
    unfold checkExpr at hc
    cases h <;> try cases hc
    rw [topoOk_sem ι v ht (of_decide_eq_true hc)]
    simp [nodeVal, varVal, rowEval, AirExpr.map, AirExpr.eval]
  | isFirstRow =>
    intro z h hc
    unfold checkExpr at hc
    cases h <;> try cases hc
    rw [topoOk_sem ι v ht (of_decide_eq_true hc)]
    simp [nodeVal, rowEval, AirExpr.map, AirExpr.eval]
  | isLastRow =>
    intro z h hc
    unfold checkExpr at hc
    cases h <;> try cases hc
    rw [topoOk_sem ι v ht (of_decide_eq_true hc)]
    simp [nodeVal, rowEval, AirExpr.map, AirExpr.eval]
  | isTransition =>
    intro z h hc
    unfold checkExpr at hc
    cases h <;> try cases hc
    rw [topoOk_sem ι v ht (of_decide_eq_true hc)]
    simp [nodeVal, rowEval, AirExpr.map, AirExpr.eval]
  | add a b iha ihb =>
    intro z h hc
    unfold checkExpr at hc
    cases h with
    | add hl hr comm =>
      dsimp only at hc
      cases hg : nodes[z]? with
      | none => simp [hg] at hc
      | some n =>
        cases n with
        | add za zb =>
          simp only [hg] at hc
          rw [topoOk_sem ι v ht hg]
          simp only [nodeVal, rowEval, AirExpr.map, AirExpr.eval]
          cases comm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
            rw [iha za hl hc.1, ihb zb hr hc.2]
          | true =>
            simp only [↓reduceIte, Bool.and_eq_true] at hc
            rw [ihb za hr hc.2, iha zb hl hc.1, add_comm]
        | _ => simp [hg] at hc
    | addConst za zb cx cy hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hca, hcb⟩, hcz⟩, ha⟩, hb⟩ := hc
      have h1 := isConstNode_sem (v := v) hι ht hca
      have h2 := isConstNode_sem (v := v) hι ht hcb
      have h3 := isConstNode_sem (v := v) hι ht hcz
      have h4 := iha za hl ha
      have h5 := ihb zb hr hb
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h4 h5 ⊢
      rw [← h4, ← h5, h1, h2, h3, map_add]
    | addZeroL za hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcz, ha⟩, hb⟩ := hc
      have h0 : rowEval embed v a = 0 := by
        rw [← iha za hl ha, isConstNode_sem hι ht hcz, map_zero]
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h0 ⊢
      rw [h0, zero_add, ihb z hr hb]
    | addZeroR zb hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcz, ha⟩, hb⟩ := hc
      have h0 : rowEval embed v b = 0 := by
        rw [← ihb zb hr hb, isConstNode_sem hι ht hcz, map_zero]
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h0 ⊢
      rw [h0, add_zero, iha z hl ha]
    | _ => cases hc
  | sub a b iha ihb =>
    intro z h hc
    unfold checkExpr at hc
    cases h with
    | sub hl hr =>
      dsimp only at hc
      cases hg : nodes[z]? with
      | none => simp [hg] at hc
      | some n =>
        cases n with
        | sub za zb =>
          simp only [hg, Bool.and_eq_true] at hc
          rw [topoOk_sem ι v ht hg]
          simp only [nodeVal, rowEval, AirExpr.map, AirExpr.eval]
          rw [iha za hl hc.1, ihb zb hr hc.2]
        | _ => simp [hg] at hc
    | subConst za zb cx cy hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hca, hcb⟩, hcz⟩, ha⟩, hb⟩ := hc
      have h1 := isConstNode_sem (v := v) hι ht hca
      have h2 := isConstNode_sem (v := v) hι ht hcb
      have h3 := isConstNode_sem (v := v) hι ht hcz
      have h4 := iha za hl ha
      have h5 := ihb zb hr hb
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h4 h5 ⊢
      rw [← h4, ← h5, h1, h2, h3, map_sub]
    | subSame id hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcz, ha⟩, hb⟩ := hc
      have h1 := iha id hl ha
      have h2 := ihb id hr hb
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h1 h2 ⊢
      rw [← h1, ← h2, sub_self, isConstNode_sem hι ht hcz, map_zero]
    | subZeroR zb hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcz, ha⟩, hb⟩ := hc
      have h0 : rowEval embed v b = 0 := by
        rw [← ihb zb hr hb, isConstNode_sem hι ht hcz, map_zero]
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h0 ⊢
      rw [h0, sub_zero, iha z hl ha]
    | subZeroL za hl hr =>
      dsimp only at hc
      cases hg : nodes[z]? with
      | none => simp [hg] at hc
      | some n =>
        cases n with
        | neg zb =>
          simp only [hg, Bool.and_eq_true] at hc
          obtain ⟨⟨hcz, ha⟩, hb⟩ := hc
          have h0 : rowEval embed v a = 0 := by
            rw [← iha za hl ha, isConstNode_sem hι ht hcz, map_zero]
          rw [topoOk_sem ι v ht hg]
          simp only [nodeVal, rowEval, AirExpr.map, AirExpr.eval] at h0 ⊢
          rw [h0, zero_sub, ihb zb hr hb]
        | _ => simp [hg] at hc
    | subZeroLCancel za ib hl hr =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hcz, hg⟩, ha⟩, hb⟩ := hc
      have h0 : rowEval embed v a = 0 := by
        rw [← iha za hl ha, isConstNode_sem hι ht hcz, map_zero]
      have h1 := ihb ib hr hb
      rw [topoOk_sem ι v ht hg] at h1
      simp only [nodeVal, rowEval, AirExpr.map, AirExpr.eval] at h0 h1 ⊢
      rw [h0, zero_sub, ← h1, neg_neg]
    | _ => cases hc
  | mul a b iha ihb =>
    intro z h hc
    unfold checkExpr at hc
    cases h with
    | mul hl hr comm =>
      dsimp only at hc
      cases hg : nodes[z]? with
      | none => simp [hg] at hc
      | some n =>
        cases n with
        | mul za zb =>
          simp only [hg] at hc
          rw [topoOk_sem ι v ht hg]
          simp only [nodeVal, rowEval, AirExpr.map, AirExpr.eval]
          cases comm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
            rw [iha za hl hc.1, ihb zb hr hc.2]
          | true =>
            simp only [↓reduceIte, Bool.and_eq_true] at hc
            rw [ihb za hr hc.2, iha zb hl hc.1, mul_comm]
        | _ => simp [hg] at hc
    | mulConst za zb cx cy hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hca, hcb⟩, hcz⟩, ha⟩, hb⟩ := hc
      have h1 := isConstNode_sem (v := v) hι ht hca
      have h2 := isConstNode_sem (v := v) hι ht hcb
      have h3 := isConstNode_sem (v := v) hι ht hcz
      have h4 := iha za hl ha
      have h5 := ihb zb hr hb
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h4 h5 ⊢
      rw [← h4, ← h5, h1, h2, h3, map_mul]
    | mulZeroL za hl =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hca, hcz⟩, ha⟩ := hc
      have h0 : rowEval embed v a = 0 := by
        rw [← iha za hl ha, isConstNode_sem hι ht hca, map_zero]
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h0 ⊢
      rw [h0, zero_mul, isConstNode_sem hι ht hcz, map_zero]
    | mulZeroR zb hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcb, hcz⟩, hb⟩ := hc
      have h0 : rowEval embed v b = 0 := by
        rw [← ihb zb hr hb, isConstNode_sem hι ht hcb, map_zero]
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h0 ⊢
      rw [h0, mul_zero, isConstNode_sem hι ht hcz, map_zero]
    | mulOneL za hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hca, ha⟩, hb⟩ := hc
      have h1 : rowEval embed v a = 1 := by
        rw [← iha za hl ha, isConstNode_sem hι ht hca, map_one]
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h1 ⊢
      rw [h1, one_mul, ihb z hr hb]
    | mulOneR zb hl hr =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcb, ha⟩, hb⟩ := hc
      have h1 : rowEval embed v b = 1 := by
        rw [← ihb zb hr hb, isConstNode_sem hι ht hcb, map_one]
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h1 ⊢
      rw [h1, mul_one, iha z hl ha]
    | _ => cases hc
  | neg a iha =>
    intro z h hc
    unfold checkExpr at hc
    cases h with
    | neg ha =>
      dsimp only at hc
      cases hg : nodes[z]? with
      | none => simp [hg] at hc
      | some n =>
        cases n with
        | neg za =>
          simp only [hg] at hc
          rw [topoOk_sem ι v ht hg]
          simp only [nodeVal, rowEval, AirExpr.map, AirExpr.eval]
          rw [iha za ha hc]
        | _ => simp [hg] at hc
    | negConst za cx ha =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hca, hcz⟩, ha'⟩ := hc
      have h1 := isConstNode_sem (v := v) hι ht hca
      have h2 := isConstNode_sem (v := v) hι ht hcz
      have h3 := iha za ha ha'
      simp only [rowEval, AirExpr.map, AirExpr.eval] at h3 ⊢
      rw [← h3, h1, h2, map_neg]
    | negCancel ia ha =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hg, ha'⟩ := hc
      have h1 := iha ia ha ha'
      rw [topoOk_sem ι v ht hg] at h1
      simp only [nodeVal, rowEval, AirExpr.map, AirExpr.eval] at h1 ⊢
      rw [← h1, neg_neg]
    | _ => cases hc

/-! ## Section 3: Per-Circuit Certificate Checker & `CircuitRefines` Soundness -/

/-- Witness for one lowered constraint `e ∈ c.constraints`: either `e.ofOps` simplifies to
constant `0` (or sweeps to a constant-`0` node `z`), or it matches `kc.graph.zeros[idx]`. -/
inductive ConstraintCert where
  | constZero (z : Nat) (hint : ExprHint)
  | zeroIdx (idx : Nat) (hint : ExprHint)
  | trivialZero
  deriving Repr, DecidableEq, Inhabited

/-- Witness for one lowered lookup `(multiplicity, args)` matching a key lookup in order. -/
structure LookupCert where
  mult : ExprHint
  args : List ExprHint
  deriving Repr, DecidableEq, Inhabited

/-- Complete per-circuit refinement certificate tying one `KeyCircuit` to one `CompiledCircuit Fp`. -/
structure CircuitRefinesCert where
  constraints : List ConstraintCert
  lookups : List LookupCert
  deriving Repr, DecidableEq, Inhabited

/-- Check a single constraint witness. -/
def checkConstraint (nodes : Array (Node Goldilocks)) (zeros : Array Nat)
    (e : AirExpr Fp) : ConstraintCert → Bool
  | .trivialZero => decide (e.ofOps = .const 0)
  | .constZero z hint => isConstNode nodes z 0 && checkExpr nodes e.ofOps z hint
  | .zeroIdx idx hint =>
    match zeros[idx]? with
    | some z => checkExpr nodes e.ofOps z hint
    | none => false

/-- Check a list of expressions against a list of node IDs and hints in lockstep. -/
def checkExprList (nodes : Array (Node Goldilocks)) :
    List (AirExpr Fp) → List Nat → List ExprHint → Bool
  | [], [], [] => true
  | e :: es, z :: zs, h :: hs =>
    checkExpr nodes e.ofOps z h && checkExprList nodes es zs hs
  | _, _, _ => false

/-- Check a list of lowered lookups against key graph lookups in lockstep. -/
def checkLookupList (nodes : Array (Node Goldilocks)) :
    List (AirLookup Fp) → List Cryptix.CertiFRI.Stark.Lookup → List LookupCert → Bool
  | [], [], [] => true
  | l :: ls, lk :: lks, c :: cs =>
    checkExpr nodes l.multiplicity.ofOps lk.multiplicity c.mult &&
      checkExprList nodes l.args lk.args.toList c.args &&
      checkLookupList nodes ls lks cs
  | _, _, _ => false

/-- Check every constraint witness in lockstep with `c.constraints`. -/
def checkConstraintList (nodes : Array (Node Goldilocks)) (zeros : Array Nat) :
    List (AirExpr Fp) → List ConstraintCert → Bool
  | [], [] => true
  | e :: es, cc :: ccs =>
    checkConstraint nodes zeros e cc && checkConstraintList nodes zeros es ccs
  | _, _ => false

/-- Mark every `zeroIdx` covered by `certs` and verify all indices `0 .. nZeros - 1` are hit. -/
def zerosCoveredOk (nZeros : Nat) (certs : List ConstraintCert) : Bool :=
  let cov := certs.foldl (init := Array.replicate nZeros false) fun acc cc =>
    match cc with
    | .zeroIdx idx _ => if idx < acc.size then acc.set! idx true else acc
    | _ => acc
  cov.all id

/-- **Per-circuit input-level kernel-checkable refinement checker (`O(|circuit|)`, zero `HashMap`):**
verifies all shape fields against `(inp, cLookups, cLookupGroupSize)`, `checkCertiFriPlainOk`,
`topoOk`, forward constraint matching directly against `inp.constraints` + surjectivity onto
`kc.graph.zeros`, and ordered lookup matching against `cLookups`.
Avoids re-running `AirExpr.fold` / `List.dedup` in the kernel (`KeyGraph.lowerInput_constraints_iff`
lifts `inp.constraints` to `(KeyGraph.lowerInput lb ext inp).constraints`). -/
def checkCircuitRefinesInput (kc : KeyCircuit) (inp : CircuitInput Fp)
    (cLookups : List (AirLookup Fp)) (cLookupGroupSize : Nat)
    (cert : CircuitRefinesCert) : Bool :=
  (kc.mainWidth == inp.mainWidth) &&
  (kc.preprocessedWidth == inp.preprocessed.width) &&
  (kc.preprocessedHeight == inp.preprocessed.height) &&
  (kc.lookupGroupSize == cLookupGroupSize) &&
  checkCertiFriPlainOk kc.toCircuit &&
  topoOk kc.graph.nodes &&
  checkConstraintList kc.graph.nodes kc.graph.zeros inp.constraints cert.constraints &&
  zerosCoveredOk kc.graph.zeros.size cert.constraints &&
  checkLookupList kc.graph.nodes cLookups kc.graph.lookups.toList cert.lookups

/-- **Per-circuit kernel-checkable refinement checker (`O(|circuit|)`, zero `HashMap`):**
verifies all shape fields, `checkCertiFriPlainOk`, `topoOk`, forward constraint matching +
surjectivity onto `kc.graph.zeros`, and ordered lookup matching. -/
def checkCircuitRefines (kc : KeyCircuit) (c : CompiledCircuit Fp)
    (cert : CircuitRefinesCert) : Bool :=
  (kc.mainWidth == c.mainWidth) &&
  (kc.preprocessedWidth == c.preprocessed.width) &&
  (kc.preprocessedHeight == c.preprocessed.height) &&
  (kc.lookupGroupSize == c.lookupGroupSize) &&
  checkCertiFriPlainOk kc.toCircuit &&
  topoOk kc.graph.nodes &&
  checkConstraintList kc.graph.nodes kc.graph.zeros c.constraints cert.constraints &&
  zerosCoveredOk kc.graph.zeros.size cert.constraints &&
  checkLookupList kc.graph.nodes c.lookups kc.graph.lookups.toList cert.lookups

private theorem rowEval_negOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a : AirExpr Fp) : rowEval embed v a.negOp = -(rowEval embed v a) := by
  cases a <;> simp [AirExpr.negOp, rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_addOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.addOp b) = rowEval embed v a + rowEval embed v b := by
  unfold AirExpr.addOp
  split <;> (try split_ifs) <;> simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_subOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.subOp b) = rowEval embed v a - rowEval embed v b := by
  unfold AirExpr.subOp
  split <;> (try split_ifs)
  all_goals try (rw [rowEval_negOp]; simp_all [rowEval, AirExpr.map, AirExpr.eval])
  all_goals simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_mulOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.mulOp b) = rowEval embed v a * rowEval embed v b := by
  unfold AirExpr.mulOp
  split <;> (try split_ifs) <;> simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_ofOps {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (e : AirExpr Fp) : rowEval embed v e.ofOps = rowEval embed v e := by
  induction e with
  | add a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_addOp, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | sub a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_subOp, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | mul a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_mulOp, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | neg a iha =>
    simp only [AirExpr.ofOps, rowEval_negOp, iha, rowEval, AirExpr.map, AirExpr.eval]
  | _ => rfl

private theorem checkExprList_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (ht : topoOk nodes = true) :
    ∀ {es : List (AirExpr Fp)} {zs : List Nat} {hs : List ExprHint},
      checkExprList nodes es zs hs = true →
      zs.map (fun z => (sweep ι nodes v).getD z 0) = es.map (rowEval embed v)
  | [], [], [], _ => rfl
  | e :: es, z :: zs, h :: hs, hc => by
    simp only [checkExprList, Bool.and_eq_true] at hc
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, checkExprList_sound hι ht hc.2⟩
    rw [checkExpr_sound hι ht _ _ _ hc.1, rowEval_ofOps]
  | [], _ :: _, _, hc | _ :: _, [], _, hc | _ :: _, _ :: _, [], hc | [], [], _ :: _, hc => by
    simp [checkExprList] at hc

private theorem checkLookupList_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (ht : topoOk nodes = true) :
    ∀ {ls : List (AirLookup Fp)} {lks : List Cryptix.CertiFRI.Stark.Lookup} {cs : List LookupCert},
      checkLookupList nodes ls lks cs = true →
      lks.map (fun lk =>
          ((sweep ι nodes v).getD lk.multiplicity 0,
            lk.args.toList.map fun a => (sweep ι nodes v).getD a 0)) =
        ls.map fun l => (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))
  | [], [], [], _ => rfl
  | l :: ls, lk :: lks, c :: cs, hc => by
    simp only [checkLookupList, Bool.and_eq_true] at hc
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
    refine ⟨⟨?_, checkExprList_sound hι ht hc.1.2⟩, checkLookupList_sound hι ht hc.2⟩
    rw [checkExpr_sound hι ht _ _ _ hc.1.1, rowEval_ofOps]
  | [], _ :: _, _, hc | _ :: _, [], _, hc | _ :: _, _ :: _, [], hc | [], [], _ :: _, hc => by
    simp [checkLookupList] at hc

private theorem checkConstraint_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (ht : topoOk nodes = true) {zeros : Array Nat}
    {e : AirExpr Fp} {cc : ConstraintCert} (hc : checkConstraint nodes zeros e cc = true) :
    match cc with
    | .trivialZero => rowEval embed v e = 0
    | .constZero _ _ => rowEval embed v e = 0
    | .zeroIdx idx _ =>
      ∃ z, zeros[idx]? = some z ∧ (sweep ι nodes v).getD z 0 = rowEval embed v e := by
  cases cc with
  | trivialZero =>
    simp only [checkConstraint, decide_eq_true_eq] at hc
    rw [← rowEval_ofOps embed v e, hc]
    simp [rowEval, AirExpr.map, AirExpr.eval]
  | constZero z hint =>
    simp only [checkConstraint, Bool.and_eq_true] at hc
    rw [← rowEval_ofOps embed v e, ← checkExpr_sound hι ht _ _ _ hc.2,
      isConstNode_sem hι ht hc.1, map_zero]
  | zeroIdx idx hint =>
    simp only [checkConstraint] at hc
    cases hz : zeros[idx]? with
    | none => simp [hz] at hc
    | some z =>
      simp only [hz] at hc
      exact ⟨z, hz, (checkExpr_sound hι ht _ _ _ hc).trans (rowEval_ofOps embed v e)⟩

private theorem checkConstraintList_mem_left {nodes : Array (Node Goldilocks)} {zeros : Array Nat} :
    ∀ {es : List (AirExpr Fp)} {ccs : List ConstraintCert},
      checkConstraintList nodes zeros es ccs = true →
      ∀ e ∈ es, ∃ cc ∈ ccs, checkConstraint nodes zeros e cc = true
  | [], [], _, _, he => by cases he
  | e :: es, cc :: ccs, hc, e', he' => by
    simp only [checkConstraintList, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp he' with rfl | htl
    · exact ⟨cc, List.mem_cons_self, hc.1⟩
    · obtain ⟨cc', hmem, hok⟩ := checkConstraintList_mem_left hc.2 e' htl
      exact ⟨cc', List.mem_cons_of_mem _ hmem, hok⟩
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkConstraintList] at hc

private theorem checkConstraintList_mem_right {nodes : Array (Node Goldilocks)} {zeros : Array Nat} :
    ∀ {es : List (AirExpr Fp)} {ccs : List ConstraintCert},
      checkConstraintList nodes zeros es ccs = true →
      ∀ cc ∈ ccs, ∃ e ∈ es, checkConstraint nodes zeros e cc = true
  | [], [], _, _, hcc => by cases hcc
  | e :: es, cc :: ccs, hc, cc', hcc' => by
    simp only [checkConstraintList, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hcc' with rfl | htl
    · exact ⟨e, List.mem_cons_self, hc.1⟩
    · obtain ⟨e', hmem, hok⟩ := checkConstraintList_mem_right hc.2 cc' htl
      exact ⟨e', List.mem_cons_of_mem _ hmem, hok⟩
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkConstraintList] at hc

private theorem zerosCovered_foldl_inv (certs : List ConstraintCert) (acc : Array Bool) :
    let res := certs.foldl (init := acc) fun a cc =>
      match cc with
      | .zeroIdx idx _ => if idx < a.size then a.set! idx true else a
      | _ => a
    res.size = acc.size ∧
      ∀ j, res[j]? = some true →
        acc[j]? = some true ∨ ∃ hint, ConstraintCert.zeroIdx j hint ∈ certs := by
  induction certs generalizing acc with
  | nil =>
    exact ⟨rfl, fun _ hj => Or.inl hj⟩
  | cons cc ccs ih =>
    dsimp only [List.foldl_cons]
    let step : Array Bool :=
      match cc with
      | .zeroIdx idx _ => if idx < acc.size then acc.set! idx true else acc
      | _ => acc
    have hstepSz : step.size = acc.size := by
      dsimp only [step]
      cases cc with
      | zeroIdx idx hint =>
        dsimp only
        split_ifs
        · simp [Array.set!_eq_setIfInBounds]
        · rfl
      | _ => rfl
    obtain ⟨hsz, hinv⟩ := ih step
    refine ⟨hsz.trans hstepSz, fun j htrue => ?_⟩
    rcases hinv j htrue with hstepTrue | ⟨hint, hmem⟩
    · dsimp only [step] at hstepTrue
      cases cc with
      | zeroIdx idx hint =>
        dsimp only at hstepTrue
        by_cases hlt : idx < acc.size
        · simp only [hlt, ↓reduceIte, Array.set!_eq_setIfInBounds] at hstepTrue
          by_cases hjeq : j = idx
          · subst hjeq
            exact Or.inr ⟨hint, List.mem_cons_self⟩
          · have hjLt : j < acc.size := by
              by_contra hge
              rw [Array.getElem?_eq_none (by simp; omega)] at hstepTrue
              cases hstepTrue
            have hset := Array.getElem_setIfInBounds_ne (xs := acc) (a := true) (i := idx) (j := j)
              (hj := hjLt) (h := Ne.symm hjeq)
            rw [Array.getElem?_eq_getElem (by simp; exact hjLt), hset,
              ← Array.getElem?_eq_getElem hjLt] at hstepTrue
            exact Or.inl hstepTrue
        · simp only [hlt, ↓reduceIte] at hstepTrue
          exact Or.inl hstepTrue
      | _ => exact Or.inl hstepTrue
    · exact Or.inr ⟨hint, List.mem_cons_of_mem _ hmem⟩

private theorem zerosCoveredOk_spec {nZeros : Nat} {certs : List ConstraintCert}
    (h : zerosCoveredOk nZeros certs = true) :
    ∀ j < nZeros, ∃ hint, ConstraintCert.zeroIdx j hint ∈ certs := by
  unfold zerosCoveredOk at h
  have hinv := zerosCovered_foldl_inv certs (Array.replicate nZeros false)
  intro j hj
  have hj' : j < (certs.foldl (init := Array.replicate nZeros false) fun acc cc =>
      match cc with
      | .zeroIdx idx _ => if idx < acc.size then acc.set! idx true else acc
      | _ => acc).size := by
    rw [hinv.1, Array.size_replicate]
    exact hj
  have htrue : (certs.foldl (init := Array.replicate nZeros false) fun acc cc =>
      match cc with
      | .zeroIdx idx _ => if idx < acc.size then acc.set! idx true else acc
      | _ => acc)[j]? = some true := by
    rw [Array.getElem?_eq_getElem hj']
    have hall := Array.all_eq_true.mp h j hj'
    simpa using hall
  rcases hinv.2 j htrue with hfalse | hex
  · rw [Array.getElem?_eq_getElem (by simpa using hj), Array.getElem_replicate] at hfalse
    cases hfalse
  · exact hex

/-- **Per-Circuit Certificate Soundness Theorem (`W7` / Phase C2):**
a single linear-time `checkCircuitRefines kc c cert = true` check establishes
`FormalKey.CircuitRefines kc c` with zero `HashMap` or `compileGraph` execution in the kernel. -/
theorem circuitRefines_of_check {kc : KeyCircuit} {c : CompiledCircuit Fp}
    {cert : CircuitRefinesCert} (h : checkCircuitRefines kc c cert = true) :
    CircuitRefines kc c := by
  unfold checkCircuitRefines at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmw, hpw⟩, hph⟩, hlgs⟩, hplain⟩, htopo⟩, hcons⟩, hcov⟩, hlks⟩ := h
  refine ⟨hmw, hpw, hph, hlgs, hplain, ?_, ?_⟩
  · intro R _ ι embed hι v
    constructor
    · intro hz e he
      obtain ⟨cc, -, hcc⟩ := checkConstraintList_mem_left hcons e he
      have hcs := checkConstraint_sound (v := v) hι htopo hcc
      cases cc with
      | trivialZero => exact hcs
      | constZero _ _ => exact hcs
      | zeroIdx idx _ =>
        obtain ⟨z, hget, heq⟩ := hcs
        have hmem : z ∈ kc.graph.zeros := by
          have hlt : idx < kc.graph.zeros.size := by
            by_contra hge
            rw [Array.getElem?_eq_none (by omega)] at hget
            cases hget
          rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
          subst hget
          exact Array.getElem_mem hlt
        rw [← heq]
        exact hz z hmem
    · intro he z hz
      obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hz
      obtain ⟨hint, hccMem⟩ := zerosCoveredOk_spec hcov idx hidx
      obtain ⟨e, heMem, hcc⟩ := checkConstraintList_mem_right hcons _ hccMem
      obtain ⟨z', hget, hval⟩ := checkConstraint_sound (v := v) hι htopo hcc
      rw [Array.getElem?_eq_getElem hidx, Option.some.injEq] at hget
      subst hget
      rw [hval]
      exact he e heMem
  · intro R _ ι embed hι v
    exact checkLookupList_sound hι htopo hlks

/-- **Per-Circuit Input-Level Certificate Soundness Theorem (`W7` / Phase C2):**
a single linear-time `checkCircuitRefinesInput kc inp c.lookups c.lookupGroupSize cert = true`
check (where `c = KeyGraph.lowerInput lb ext inp`) establishes `FormalKey.CircuitRefines kc c`
directly on `inp.constraints` via `KeyGraph.lowerInput_constraints_iff`, with 100% completeness
on every circuit regardless of `AirExpr.fold` / `List.dedup` deduplication. -/
theorem circuitRefines_of_checkInput {kc : KeyCircuit} {inp : CircuitInput Fp}
    {lb ext : Nat} {cert : CircuitRefinesCert}
    (h : checkCircuitRefinesInput kc inp
      (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookups
      (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookupGroupSize cert = true) :
    CircuitRefines kc (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp) := by
  unfold checkCircuitRefinesInput at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmw, hpw⟩, hph⟩, hlgs⟩, hplain⟩, htopo⟩, hcons⟩, hcov⟩, hlks⟩ := h
  have hret := Aiur.MultiStarkSpec.retune_lookups_perm
    (Aiur.MultiStarkSpec.compileCircuit inp ext) (2 ^ lb) ext
  have hmw' : kc.mainWidth = (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).mainWidth := by
    simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
      hmw.trans hret.2.1.symm
  have hpw' : kc.preprocessedWidth =
      (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).preprocessed.width := by
    simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
      hpw.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.width hret.2.2.1.symm)
  have hph' : kc.preprocessedHeight =
      (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).preprocessed.height := by
    simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
      hph.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.height hret.2.2.1.symm)
  refine ⟨hmw', hpw', hph', hlgs, hplain, ?_, ?_⟩
  · intro R _ ι embed hι v
    have hiff : (∀ z ∈ kc.graph.zeros, (sweep ι kc.graph.nodes v).getD z 0 = 0) ↔
        ∀ e ∈ inp.constraints, rowEval embed v e = 0 := by
      constructor
      · intro hz e he
        obtain ⟨cc, -, hcc⟩ := checkConstraintList_mem_left hcons e he
        have hcs := checkConstraint_sound (v := v) hι htopo hcc
        cases cc with
        | trivialZero => exact hcs
        | constZero _ _ => exact hcs
        | zeroIdx idx _ =>
          obtain ⟨z, hget, heq⟩ := hcs
          have hmem : z ∈ kc.graph.zeros := by
            have hlt : idx < kc.graph.zeros.size := by
              by_contra hge
              rw [Array.getElem?_eq_none (by omega)] at hget
              cases hget
            rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
            subst hget
            exact Array.getElem_mem hlt
          rw [← heq]
          exact hz z hmem
      · intro he z hz
        obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hz
        obtain ⟨hint, hccMem⟩ := zerosCoveredOk_spec hcov idx hidx
        obtain ⟨e, heMem, hcc⟩ := checkConstraintList_mem_right hcons _ hccMem
        obtain ⟨z', hget, hval⟩ := checkConstraint_sound (v := v) hι htopo hcc
        rw [Array.getElem?_eq_getElem hidx, Option.some.injEq] at hget
        subst hget
        rw [hval]
        exact he e heMem
    have hlow := Ix.Cert.MultiStark.KeyGraph.lowerInput_constraints_iff embed v lb ext inp
    unfold Ix.Cert.MultiStark.KeyGraph.evalA at hlow
    exact hiff.trans hlow.symm
  · intro R _ ι embed hι v
    exact checkLookupList_sound hι htopo hlks

/-! ## Section 4: Compositional Multi-Circuit Assembly (`KeyGraphRefinesLowering` & `KeyGraphSem`) -/

/-- **Compositional Input-Level Key-to-Program Refinement Theorem:**
assembles `N` independently kernel-checked per-circuit input certificates into
`KeyGraphRefinesLowering key (inputs.map (KeyGraph.lowerInput lb ext))`. -/
theorem keyGraphRefinesLowering_of_perCircuitInput {key : Key} {inputs : List (CircuitInput Fp)}
    {lb ext : Nat} {certs : List CircuitRefinesCert}
    (hlen : key.circuits.size = inputs.length)
    (hlenC : certs.length = inputs.length)
    (hall : ∀ (i : Nat) (h1 : i < key.circuits.size) (h2 : i < inputs.length)
        (h3 : i < certs.length),
      checkCircuitRefinesInput key.circuits[i] inputs[i]
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inputs[i]).lookups
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inputs[i]).lookupGroupSize
        certs[i] = true) :
    KeyGraphRefinesLowering key (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext)) := by
  unfold KeyGraphRefinesLowering
  rw [List.forall₂_iff_get]
  refine ⟨by simpa using hlen, fun i h1 h2 => ?_⟩
  have h1' : i < key.circuits.size := by simpa using h1
  have h2' : i < inputs.length := by simpa using h2
  have h3 : i < certs.length := by omega
  simpa using circuitRefines_of_checkInput (hall i h1' h2' h3)

/-- **Compositional Key-to-Program Refinement Theorem:**
assembles `N` independently kernel-checked per-circuit certificates into
`KeyGraphRefinesLowering key lowered`. -/
theorem keyGraphRefinesLowering_of_perCircuit {key : Key} {lowered : List (CompiledCircuit Fp)}
    {certs : List CircuitRefinesCert}
    (hlen : key.circuits.size = lowered.length)
    (hlenC : certs.length = lowered.length)
    (hall : ∀ (i : Nat) (h1 : i < key.circuits.size) (h2 : i < lowered.length)
        (h3 : i < certs.length),
      checkCircuitRefines key.circuits[i] lowered[i] certs[i] = true) :
    KeyGraphRefinesLowering key lowered := by
  unfold KeyGraphRefinesLowering
  rw [List.forall₂_iff_get]
  refine ⟨by simpa using hlen, fun i h1 h2 => ?_⟩
  have h1' : i < key.circuits.size := by simpa using h1
  have h3 : i < certs.length := by omega
  simpa using circuitRefines_of_check (hall i h1' h2 h3)

/-- **Compositional `KeyGraphSem` Assembly Theorem:**
directly produces `Ix.Cert.IxVMBridge.KeyGraphSem sys lowered` (the `sem` field of `ProgramLink`)
from `N` independently kernel-checked per-circuit certificates + `key.toPinnedSystem = some sys`. -/
theorem keyGraphSem_of_perCircuit {key : Key} {lowered : List (CompiledCircuit Fp)}
    {sys : System Goldilocks Digest} {certs : List CircuitRefinesCert}
    (hsys : key.toPinnedSystem = some sys)
    (hlen : key.circuits.size = lowered.length)
    (hlenC : certs.length = lowered.length)
    (hall : ∀ (i : Nat) (h1 : i < key.circuits.size) (h2 : i < lowered.length)
        (h3 : i < certs.length),
      checkCircuitRefines key.circuits[i] lowered[i] certs[i] = true) :
    Ix.Cert.IxVMBridge.KeyGraphSem sys lowered := by
  have hsem := keyGraphSem_of_refines
    (keyGraphRefinesLowering_of_perCircuit hlen hlenC hall) hsys
  unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
    Ix.Cert.IxVMBridge.loweredExprVal
  unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
    Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
  exact hsem

/-- **Per-Circuit `FixedTableSem` Theorem (ZERO `formalKeyOf` / ZERO `FixedKeygen.fixedRoot`):**
derives `FixedTableSem` directly from `KeyGraphRefinesLowering` + `key.preprocessedIndices =
prepIndices key.circuits` + `Source.shapeOk` + `Source.claimsCoveredB`, eliminating monolithic
`formalKeyOf` and fixed-root LDE/Merkle hashing from `ProgramLink` construction. -/
theorem fixedTableSem_of_refines {psrc : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {callableId : String → Nat}
    {plan : Aiur.Optimized.Grouping.Plan psrc id} {b : Aiur.Execution.Bytecode Nat}
    {romWidths : List Nat} {lb : Nat} {segmented : Bool} {romLayout : RomLayout} {key : Key}
    {sys : System Goldilocks Digest} (source : Aiur.Circuit.System Fp)
    (href : KeyGraphRefinesLowering key
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan (Ix.Cert.MultiStark.FixedTables.fixedMapsOfBytecode b)
        romWidths lb segmented 3 romLayout))
    (hidx : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).shapeOk = true)
    (hclaims : (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).claimsCoveredB b.functions.length source callableId = true) :
    Ix.Cert.MultiStark.FormalKey.FixedTableSem sys
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).fixedTables)
      source callableId (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered callableId plan).length
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) (Ix.Cert.MultiStark.FixedTables.fixedMapsOfBytecode b) lb) := by
  open Ix.Cert.MultiStark.FormalKey Ix.Cert.MultiStark.FixedTables in
  set s := Source.ofBytecode b with hs
  set tables := s.fixedTables with htables
  set fns := Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered callableId plan with hfns
  set tbls := Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) (fixedMapsOfBytecode b) lb with htbls
  set roms := Aiur.MultiStarkSpec.lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout with hroms
  have hks : key.circuits.toList.map (fun kc => (kc.preprocessedWidth, kc.preprocessedHeight)) =
      (fns ++ tbls ++ roms).map (fun inp => (inp.preprocessed.width, inp.preprocessed.height)) := by
    rw [lowerFullSystem_eq_map_lowerInput] at href
    have hinputs : lowerFullInputs callableId plan (fixedMapsOfBytecode b) romWidths lb segmented
        romLayout = fns ++ tbls ++ roms := rfl
    rw [hinputs] at href
    have hmap := List.forall₂_map_right_iff.mp href
    clear hinputs
    generalize (fns ++ tbls ++ roms) = xs at hmap ⊢
    generalize key.circuits.toList = ks at hmap ⊢
    induction hmap with
    | nil => rfl
    | @cons kc inp _ _ h _ ih =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
      have hprep : (Ix.Cert.MultiStark.KeyGraph.lowerInput lb 3 inp).preprocessed = inp.preprocessed :=
        (Aiur.MultiStarkSpec.retune_lookups_perm (Aiur.MultiStarkSpec.compileCircuit inp 3) (2 ^ lb) 3).2.2.1
      exact ⟨⟨h.preprocessedWidth.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.width hprep),
        h.preprocessedHeight.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.height hprep)⟩, ih⟩
  intro i hi hpos
  have hgroupsT : tbls = s.groups.toList.map fun g =>
      lowerGroupCircuit lb (groupView b g) := by
    rw [htbls, lowerFixedTables_eq, groupFixedMaps_fixedMapsOfBytecode, List.map_map]
    rfl
  have hgi : i < s.groups.size := by
    have := hi; rw [hgroupsT] at this; simpa using this
  set g := s.groups[i] with hg
  have hgmem : g ∈ s.groups := Array.getElem_mem hgi
  have htbl_i : tbls[i] = lowerGroupCircuit lb (groupView b g) := by
    simp only [hgroupsT, List.getElem_map, Array.getElem_toList, hg]
  have hreal : s.rowCount g.1 ≠ 0 := by
    intro hreal
    rw [htbl_i] at hpos
    simp [lowerGroupCircuit, groupView, ← hs, hreal, nextPow2] at hpos
  obtain ⟨hprepShape, hlookups⟩ := lowerGroupCircuit_lookups (F := Fp) b lb hgmem hreal
  have htabSize : tables.size = s.groups.size := by
    simp [htables, Source.fixedTables_eq]
  have hiT : i < tables.size := by omega
  have htab_i : tables[i] = s.groupTable g := by
    simp only [htables, Source.fixedTables_eq, Array.getElem_map, hg]
  obtain ⟨htw, hth⟩ := s.groupTable_shape g
  simp only [hreal, ↓reduceIte] at htw hth
  have hlenK : key.circuits.size = fns.length + tbls.length + roms.length := by
    have := congrArg List.length hks
    simp at this
    omega
  have hci : fns.length + i < key.circuits.size := by omega
  have hkc : (key.circuits[fns.length + i].preprocessedWidth,
      key.circuits[fns.length + i].preprocessedHeight) =
      ((s.columns g.2).2, (s.rowCount g.1).nextPowerOfTwo) := by
    have := congrArg (·[fns.length + i]?) hks
    simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hci,
      Option.map_some, List.append_assoc] at this
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi, htbl_i] at this
    simp only [Option.map_some, Option.some.injEq, hprepShape] at this
    exact this
  simp only [Prod.mk.injEq] at hkc
  obtain ⟨hkw, hkh⟩ := hkc
  obtain ⟨hsc, hsi, -⟩ := toPinnedSystem_fields hsys
  have hsi' : sys.preprocessedIndices = prepIndices key.circuits := hsi.trans hidx
  have hsysc : sys.circuits.getD (fns.length + i) default =
      key.circuits[fns.length + i].toCircuit := by
    rw [hsc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hci]
    rfl
  have hpow : 0 < (s.rowCount g.1).nextPowerOfTwo := Nat.pos_of_ne_zero (by
    have := Nat.le_nextPowerOfTwo (s.rowCount g.1); omega)
  have hq : ∀ j (hj : j < key.circuits.size),
      (sys.preprocessedIndices.getD j none).isSome =
        ((key.circuits.toList.getD j default).preprocessedHeight != 0) := by
    intro j hj
    rw [hsi', prepIndices_getD_isSome _ hj, List.getD_eq_getElem?_getD,
      Array.getElem?_toList, Array.getElem?_eq_getElem hj, Option.getD_some]
  have hsome : (sys.preprocessedIndices.getD (fns.length + i) none).isSome = true := by
    rw [hq _ hci, List.getD_eq_getElem?_getD, Array.getElem?_toList,
      Array.getElem?_eq_getElem hci, Option.getD_some, hkh]
    simpa using hpow.ne'
  have hcount : (List.range (fns.length + i)).countP
      (fun j => (sys.preprocessedIndices.getD j none).isSome) =
      (tables.toList.take i).countP (·.height != 0) := by
    rw [List.countP_congr (q := fun j =>
      (fun c : KeyCircuit => c.preprocessedHeight != 0) (key.circuits.toList.getD j default))
      (fun j hj => by
        rw [List.mem_range] at hj
        rw [hq j (by omega)])]
    refine (countP_range_getD key.circuits.toList default
      (fun c : KeyCircuit => c.preprocessedHeight != 0) (by simp; omega)).trans ?_
    have hh := congrArg (List.map Prod.snd) hks
    simp only [List.map_map] at hh
    have hcp : (key.circuits.toList.take (fns.length + i)).countP
        (fun c : KeyCircuit => c.preprocessedHeight != 0) =
        ((key.circuits.toList.map (Prod.snd ∘ fun kc : KeyCircuit =>
          (kc.preprocessedWidth, kc.preprocessedHeight))).take (fns.length + i)).countP
          (· != 0) := by
      rw [← List.map_take, List.countP_map]; rfl
    rw [hcp, hh, List.map_append, List.map_append, List.append_assoc,
      List.take_append (l₁ := fns.map _), List.length_map, List.countP_append,
      List.take_of_length_le (by simp), Nat.add_sub_cancel_left]
    have hz : (fns.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))).countP (· != 0) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      simp [lowerPlanFunctionsOrdered_preprocessed callableId plan c hc]
    rw [hz, Nat.zero_add, List.take_append_of_le_length (by simp; omega)]
    have hshapeL := lowerFixedTables_shape (F := Fp) b lb
    have hT := congrArg (List.map Prod.snd) hshapeL
    simp only [List.map_map] at hT
    rw [show (tbls.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))) =
        tables.toList.map (Prod.snd ∘ fun t : Table => (t.width, t.height)) from hT,
      ← List.map_take, List.countP_map]
    rfl
  have hrows : Cryptix.CertiFRI.Exec.Stark.fixedRows (fixedTrace sys tables) (fns.length + i) =
      tables[i].rows := by
    have hci' : fns.length + i < sys.circuits.size := by rw [hsc, Array.size_map]; exact hci
    rw [fixedTrace_eq]
    unfold Cryptix.CertiFRI.Exec.Stark.fixedRows
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hci', Option.map_some, Option.getD_some]
    simp only [hsome, ↓reduceIte]
    rw [hcount, Array.getD_eq_getD_getElem?]
    have hpi : (tables.toList[i]'(by simpa using hiT)).height != 0 := by
      simp only [Array.getElem_toList, htab_i, hth]
      simpa using hpow.ne'
    have hf := getElem?_filter_countP (fun t : Table => t.height != 0) tables.toList i
      (by simpa using hiT) hpi
    rw [← Array.getElem?_toList, Array.toList_filter, hf, Option.getD_some,
      Array.getElem_toList]
  have hkh' : (sys.circuits.getD (fns.length + i) default).preprocessedHeight =
      (s.rowCount g.1).nextPowerOfTwo := by
    rw [hsysc]; exact hkh
  have hkw' : (sys.circuits.getD (fns.length + i) default).preprocessedWidth =
      (s.columns g.2).2 := by
    rw [hsysc]; exact hkw
  have hord : ((Goldilocks.order : Nat) : Fp) = 0 := ZMod.natCast_self Goldilocks.order
  refine ⟨hsome, hkh' ▸ hpow, ?_⟩
  intro tr htr hprep r hr l hl
  rw [hkh'] at htr
  have hr' : r < (s.rowCount g.1).nextPowerOfTwo := htr ▸ hr
  have hsize := Source.groupTable_row_size hshape hgmem hreal hr'
  have hcells : ∀ j, tr.prepRow r j = ((s.groupTable g).cell r j : Fp) := by
    intro j
    rw [hprep r hr]
    unfold fixedRowFp
    rw [hrows, htab_i, hkw', ← htw]
    exact row_read_eq_cell _ (by rw [hsize, htw]) j
  rw [htbl_i, hlookups] at hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  rw [fixedLookup_eval s _ hshape hord hgmem hreal tr hr' hcells hx]
  have hmi : x.1 ∈ g.2 := by
    have := List.mem_zipIdx_iff_getElem?.mp hx
    exact Array.mem_toList_iff.mp (List.mem_of_getElem? this)
  obtain ⟨hmiLt, hmiRows⟩ := s.groups_mem hgmem hmi
  exact (Source.claimsCoveredB_spec hclaims) x.1 hmiLt _ (by rw [hmiRows]; split <;> omega)

/-- **Full `ProgramLink` Construction from Per-Circuit Certificates (`W7` / Phase C2):**
constructs a complete `ProgramLink source entry key sys T entryIdx argsOf wordsOf` (with
`L.result = R.result` and `(⟨L.id, L.cert⟩ = ⟨id, cert⟩)`) purely from:
1. `N` independently kernel-checked per-circuit `checkCircuitRefines` proofs,
2. `key.preprocessedIndices = prepIndices key.circuits` (`O(N)`),
3. `planKeyCheck` (`O(N)`), `fixedMapsOf`, and `fixedTablesCheck`,
4. `RootFactsOf` (`rootChecksOfB` / `rootChecksFields8B`),
with **zero `formalKeyOf` and zero `FixedKeygen.fixedRoot` computation in the Lean kernel**. -/
theorem programLink_of_perCircuit_certs
    {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {fixedMaps : List FixedMapMeta} {certs : List CircuitRefinesCert}
    {Pub : Type} {argsOf : Pub → List (Aiur.SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf (certBytecodeOf cert ex))
    (hsys : key.toPinnedSystem = some sys)
    (hidx : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits)
    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hplan : Ix.Cert.MultiStark.FormalKey.planKeyCheck key cert.plan
      (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
      ((Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
          (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length +
        (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length) = true)
    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) = true)
    (hlen : key.circuits.size =
      (loweredOfCert cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
        fixedMaps
        (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)).length)
    (hlenC : certs.length =
      (loweredOfCert cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
        fixedMaps
        (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)).length)
    (hall : ∀ (i : Nat) (h1 : i < key.circuits.size)
        (h2 : i < (loweredOfCert cert
          (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
          fixedMaps
          (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)).length)
        (h3 : i < certs.length),
      checkCircuitRefines key.circuits[i]
        ((loweredOfCert cert
          (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
          fixedMaps
          (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan))[i]'h2)
        (certs[i]'h3) = true)
    (R : RootFactsOf cert
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf,
      L.result = R.result ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  have href := keyGraphRefinesLowering_of_perCircuit hlen hlenC hall
  have hP := Ix.Cert.MultiStark.FormalKey.planKeyCheck_sound hplan href
  have hsem := keyGraphSem_of_perCircuit hsys hlen hlenC hall
  have hfmEq := Ix.Cert.MultiStark.FormalKey.fixedMapsOf_ok hfm
  unfold Ix.Cert.MultiStark.FormalKey.fixedTablesCheck at hft
  rw [Bool.and_eq_true] at hft
  have hfix : Ix.Cert.MultiStark.FormalKey.FixedTableSem sys T
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2) := by
    have hsrc : Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex) =
        Ix.Cert.MultiStark.FixedTables.Source.ofBytecode
          (Ix.Cert.MultiStark.FormalKey.natView ZMod.val (certBytecodeOf cert ex)) :=
      Ix.Cert.MultiStark.FormalKey.fixedSourceOf_eq_natView ZMod.val (certBytecodeOf cert ex)
    dsimp only [T]
    rw [hsrc, hfmEq, ← Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView ZMod.val]
    refine fixedTableSem_of_refines (b := Ix.Cert.MultiStark.FormalKey.natView ZMod.val (certBytecodeOf cert ex))
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (by rwa [Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView, ← hfmEq])
      hidx hsys (by rw [← hsrc]; exact hft.1)
      (by rw [Ix.Cert.MultiStark.FormalKey.natView_functions_length, ← hsrc]; exact hft.2)
  refine ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := fun x n h => Ix.Cert.MultiStark.FormalKey.buildIdOf_ok (hid ▸ h)
    fixedMaps := fixedMaps
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := hP.names
    romNodup := hP.romNodup
    romWidthsLt := hP.romWidthsLt
    memWidth := hP.memWidth
    enables := hP.enables
    keyRom := hP.keyRom
    sem := hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := hP.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩

/-! ## Section 5: Offline `O(|circuit|)` Certificate Emitter (Untrusted Producer) -/

section Emitter

open Ix.Cert.MultiStark.KeyGraph

/-- Compile an `AirExpr Fp` inside `Interner Fp` while emitting its exact `ExprHint`. -/
def compileExprWithHint (mainWidth prepWidth : Nat) (ctx : Context) :
    AirExpr Fp → Interner Fp → Except String (Interner Fp × Nat × ExprHint)
  | .const c, s =>
    let (s, id) := s.constant c
    .ok (s, id, .leaf)
  | .main col, s =>
    if col < mainWidth then
      let (s, id) := s.intern (.var ⟨.main, false, col⟩)
      .ok (s, id, .leaf)
    else .error s!"main column {col} out of range {mainWidth}"
  | .mainNext col, s =>
    if col < mainWidth then
      let (s, id) := s.intern (.var ⟨.main, true, col⟩)
      .ok (s, id, .leaf)
    else .error s!"main column {col} out of range {mainWidth}"
  | .preprocessed col, s =>
    if col < prepWidth then
      let (s, id) := s.intern (.var ⟨.preprocessed, false, col⟩)
      .ok (s, id, .leaf)
    else .error s!"preprocessed column {col} out of range {prepWidth}"
  | .isFirstRow, s =>
    if ctx = .lookup then .error "row selector in a lookup"
    else let (s, id) := s.intern .isFirstRow; .ok (s, id, .leaf)
  | .isLastRow, s =>
    if ctx = .lookup then .error "row selector in a lookup"
    else let (s, id) := s.intern .isLastRow; .ok (s, id, .leaf)
  | .isTransition, s =>
    if ctx = .lookup then .error "row selector in a lookup"
    else let (s, id) := s.intern .isTransition; .ok (s, id, .leaf)
  | .add a b, s => do
    let (s, ia, ha) ← compileExprWithHint mainWidth prepWidth ctx a s
    let (s, ib, hb) ← compileExprWithHint mainWidth prepWidth ctx b s
    match s.asConst ia, s.asConst ib with
    | some x, some y =>
      let (s, id) := s.constant (x + y)
      pure (s, id, .addConst ia ib x y ha hb)
    | some x, none =>
      if x = 0 then pure (s, ib, .addZeroL ia ha hb)
      else
        let comm := decide (ib < ia)
        let (s, id) := s.intern (.add (min ia ib) (max ia ib))
        pure (s, id, .add ha hb comm)
    | none, some y =>
      if y = 0 then pure (s, ia, .addZeroR ib ha hb)
      else
        let comm := decide (ib < ia)
        let (s, id) := s.intern (.add (min ia ib) (max ia ib))
        pure (s, id, .add ha hb comm)
    | none, none =>
      let comm := decide (ib < ia)
      let (s, id) := s.intern (.add (min ia ib) (max ia ib))
      pure (s, id, .add ha hb comm)
  | .sub a b, s => do
    let (s, ia, ha) ← compileExprWithHint mainWidth prepWidth ctx a s
    let (s, ib, hb) ← compileExprWithHint mainWidth prepWidth ctx b s
    if ia = ib then
      let (s, id) := s.constant 0
      pure (s, id, .subSame ia ha hb)
    else
      match s.asConst ia, s.asConst ib with
      | some x, some y =>
        let (s, id) := s.constant (x - y)
        pure (s, id, .subConst ia ib x y ha hb)
      | none, some y =>
        if y = 0 then pure (s, ia, .subZeroR ib ha hb)
        else let (s, id) := s.intern (.sub ia ib); pure (s, id, .sub ha hb)
      | some x, none =>
        if x = 0 then
          match s.nodes[ib]? with
          | some (.neg inner) => pure (s, inner, .subZeroLCancel ia ib ha hb)
          | _ =>
            let (s, id) := s.neg ib
            pure (s, id, .subZeroL ia ha hb)
        else let (s, id) := s.intern (.sub ia ib); pure (s, id, .sub ha hb)
      | none, none =>
        let (s, id) := s.intern (.sub ia ib)
        pure (s, id, .sub ha hb)
  | .mul a b, s => do
    let (s, ia, ha) ← compileExprWithHint mainWidth prepWidth ctx a s
    let (s, ib, hb) ← compileExprWithHint mainWidth prepWidth ctx b s
    match s.asConst ia, s.asConst ib with
    | some x, some y =>
      let (s, id) := s.constant (x * y)
      pure (s, id, .mulConst ia ib x y ha hb)
    | some x, none =>
      if x = 0 then pure (s, ia, .mulZeroL ia ha)
      else if x = 1 then pure (s, ib, .mulOneL ia ha hb)
      else
        let comm := decide (ib < ia)
        let (s, id) := s.intern (.mul (min ia ib) (max ia ib))
        pure (s, id, .mul ha hb comm)
    | none, some y =>
      if y = 0 then pure (s, ib, .mulZeroR ib hb)
      else if y = 1 then pure (s, ia, .mulOneR ib ha hb)
      else
        let comm := decide (ib < ia)
        let (s, id) := s.intern (.mul (min ia ib) (max ia ib))
        pure (s, id, .mul ha hb comm)
    | none, none =>
      let comm := decide (ib < ia)
      let (s, id) := s.intern (.mul (min ia ib) (max ia ib))
      pure (s, id, .mul ha hb comm)
  | .neg a, s => do
    let (s, ia, ha) ← compileExprWithHint mainWidth prepWidth ctx a s
    match s.asConst ia with
    | some x =>
      let (s, id) := s.constant (-x)
      pure (s, id, .negConst ia x ha)
    | none =>
      match s.nodes[ia]? with
      | some (.neg inner) => pure (s, inner, .negCancel ia ha)
      | _ =>
        let (s, id) := s.intern (.neg ia)
        pure (s, id, .neg ha)

private def compileExprsWithHint (mainWidth prepWidth : Nat) (ctx : Context) :
    List (AirExpr Fp) → Interner Fp → Except String (Interner Fp × List (Nat × ExprHint))
  | [], s => .ok (s, [])
  | e :: es, s => do
    let (s, id, h) ← compileExprWithHint mainWidth prepWidth ctx e s
    let (s, rest) ← compileExprsWithHint mainWidth prepWidth ctx es s
    pure (s, (id, h) :: rest)

private def compileLookupsWithHint (mainWidth prepWidth : Nat) :
    List (AirLookup Fp) → Interner Fp → Except String (Interner Fp × List (Nat × List Nat × LookupCert))
  | [], s => .ok (s, [])
  | l :: ls, s => do
    let (s, m, hm) ← compileExprWithHint mainWidth prepWidth .lookup l.multiplicity.ofOps s
    let (s, as) ← compileExprsWithHint mainWidth prepWidth .lookup (l.args.map AirExpr.ofOps) s
    let (s, rest) ← compileLookupsWithHint mainWidth prepWidth ls s
    pure (s, (m, as.map Prod.fst, ⟨hm, as.map Prod.snd⟩) :: rest)

private def compileZerosWithHint (mainWidth prepWidth : Nat) :
    List (AirExpr Fp) → Interner Fp → Except String (Interner Fp × List (Option Nat × Nat × ExprHint))
  | [], s => .ok (s, [])
  | e :: es, s => do
    let (s, r, h) ← compileExprWithHint mainWidth prepWidth .base e.ofOps s
    let root ← rootOf s r
    let (s, rest) ← compileZerosWithHint mainWidth prepWidth es s
    pure (s, (root, r, h) :: rest)

/-- **Offline `O(|circuit|)` per-circuit certificate emitter:**
given `(inp, c, kc)`, emits a `CircuitRefinesCert` and validates it with `checkCircuitRefines`. -/
def emitCircuitRefinesCert (inp : CircuitInput Fp) (c : CompiledCircuit Fp) (kc : KeyCircuit) :
    Except String CircuitRefinesCert := do
  let (s, lks) ← compileLookupsWithHint inp.mainWidth inp.preprocessed.width inp.lookups Interner.empty
  let (_s, zinfo) ← compileZerosWithHint inp.mainWidth inp.preprocessed.width inp.constraints s
  -- Build index map from zero node ID to position in `kc.graph.zeros`.
  let mut zeroPos : Std.HashMap Nat Nat := {}
  for h : j in [:kc.graph.zeros.size] do
    zeroPos := zeroPos.insert kc.graph.zeros[j] j
  let mut ccerts : List ConstraintCert := []
  for (root?, r, hint) in zinfo do
    match root? with
    | none => ccerts := ccerts ++ [.constZero r hint]
    | some z =>
      match zeroPos[z]? with
      | some idx => ccerts := ccerts ++ [.zeroIdx idx hint]
      | none => throw s!"zero node {z} not found in kc.graph.zeros"
  let mut lcerts : List LookupCert := []
  for l in c.lookups do
    match (inp.lookups.zip lks).find? (fun p => decide (p.1 = l)) with
    | some (_, (_, _, lc)) => lcerts := lcerts ++ [lc]
    | none => throw "lowered lookup not found in input lookups"
  let cert : CircuitRefinesCert := ⟨ccerts, lcerts⟩
  unless checkCircuitRefinesInput kc inp c.lookups c.lookupGroupSize cert do
    throw "emitted CircuitRefinesCert failed checkCircuitRefinesInput"
  pure cert

end Emitter

/-! ## Section 5b: `O(N log N)` Kernel-Fast Binary-Trie Checker (`BinTrie`)

In the Lean 4 kernel, `Array α` reduces via `List α`, so indexed lookups `nodes[z]?` and
`Array.all`/`Array.set!` are `O(N)` per step (`O(N^2)` per circuit). The definitions below
replace every `Array` index with a balanced binary trie `BinTrie` (`O(log N)` per lookup, depth
`≤ 14` for `N ≤ 16384`) and structural `List` recursion (`O(N)` for `topoOkList` and
`plainOkFast`), then prove exact equivalence to `checkCircuitRefinesInput`. -/

section FastKernel

/-- Balanced binary trie indexed by natural numbers (`O(log n)` lookup in the Lean 4 kernel). -/
inductive BinTrie (α : Type) where
  | leaf
  | node (val : Option α) (l r : BinTrie α)
  deriving Repr, DecidableEq, Inhabited

/-- Look up index `n` in `O(log n)` kernel steps (structural recursion on `t`, zero WF). -/
def BinTrie.get {α : Type} : BinTrie α → Nat → Option α
  | .leaf, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, n + 1 =>
    if n % 2 == 0 then l.get (n / 2) else r.get (n / 2)
termination_by structural t => t

/-- Structural-recursion update of index `n` in `O(log n)` kernel steps (for `n < 2 ^ fuel - 1`). -/
def BinTrie.setAux {α : Type} : Nat → BinTrie α → Nat → α → BinTrie α
  | 0, t, _, a =>
    match t with
    | .leaf => .node (some a) .leaf .leaf
    | .node _ l r => .node (some a) l r
  | _ + 1, t, 0, a =>
    match t with
    | .leaf => .node (some a) .leaf .leaf
    | .node _ l r => .node (some a) l r
  | fuel + 1, t, n + 1, a =>
    let k := n / 2
    match t with
    | .leaf =>
      if n % 2 == 0 then .node none (BinTrie.setAux fuel .leaf k a) .leaf
      else .node none .leaf (BinTrie.setAux fuel .leaf k a)
    | .node v l r =>
      if n % 2 == 0 then .node v (BinTrie.setAux fuel l k a) r
      else .node v l (BinTrie.setAux fuel r k a)

/-- Maximum index capacity `2^20 - 1` (`1,048,575` nodes) for structural `BinTrie.set`. -/
abbrev BIN_TRIE_DEPTH : Nat := 20

/-- Update index `i` in `O(log i)` kernel steps (pure structural recursion, exact for `i < 2^20 - 1`). -/
def BinTrie.set {α : Type} (t : BinTrie α) (i : Nat) (a : α) : BinTrie α :=
  BinTrie.setAux BIN_TRIE_DEPTH t i a

theorem BinTrie.get_leaf {α : Type} (j : Nat) : (BinTrie.leaf : BinTrie α).get j = none := by
  cases j <;> rfl

theorem BinTrie.get_setAux {α : Type} :
    ∀ (fuel : Nat) (t : BinTrie α) (i j : Nat) (a : α),
      i + 1 < 2 ^ (fuel + 1) →
      (BinTrie.setAux fuel t i a).get j = if j = i then some a else t.get j := by
  intro fuel
  induction fuel with
  | zero =>
    intro t i j a hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases j with
    | zero => cases t <;> simp [BinTrie.setAux, BinTrie.get]
    | succ m =>
      cases t <;> simp only [BinTrie.setAux, BinTrie.get, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs <;> rfl
  | succ fuel ih =>
    intro t i j a hi
    cases i with
    | zero =>
      cases j with
      | zero => cases t <;> simp [BinTrie.setAux, BinTrie.get]
      | succ m =>
        cases t <;> simp only [BinTrie.setAux, BinTrie.get, Nat.succ_ne_zero, ↓reduceIte]
        split_ifs <;> rfl
    | succ n =>
      cases j with
      | zero =>
        cases t <;> simp only [BinTrie.setAux, Nat.zero_ne_add_one, ↓reduceIte] <;>
          (split_ifs <;> rfl)
      | succ m =>
        have hpow : n / 2 + 1 < 2 ^ (fuel + 1) := by
          have : 2 ^ (fuel + 2) = 2 * 2 ^ (fuel + 1) := by rw [Nat.pow_succ]; omega
          omega
        cases t with
        | leaf =>
          simp only [BinTrie.setAux, BinTrie.get_leaf]
          by_cases hn : n % 2 == 0
          · simp only [hn, ↓reduceIte, BinTrie.get]
            by_cases hm : m % 2 == 0
            · simp only [hm, ↓reduceIte, ih .leaf (n / 2) (m / 2) a hpow, BinTrie.get_leaf]
              have hiff : (m / 2 = n / 2) ↔ (m + 1 = n + 1) := by
                simp only [beq_iff_eq] at hn hm; omega
              by_cases hdiv : m / 2 = n / 2
              · simp only [hdiv, hiff.mp hdiv, ↓reduceIte]
              · simp only [hdiv, mt hiff.mpr hdiv, ↓reduceIte]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte]
              have hne : m + 1 ≠ n + 1 := by
                simp only [beq_iff_eq] at hn hm; omega
              simp only [hne, ↓reduceIte]
          · simp only [hn, Bool.false_eq_true, ↓reduceIte, BinTrie.get]
            by_cases hm : m % 2 == 0
            · simp only [hm, ↓reduceIte]
              have hne : m + 1 ≠ n + 1 := by
                simp only [beq_iff_eq] at hn hm; omega
              simp only [hne, ↓reduceIte]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte, ih .leaf (n / 2) (m / 2) a hpow,
                BinTrie.get_leaf]
              have hiff : (m / 2 = n / 2) ↔ (m + 1 = n + 1) := by
                simp only [beq_iff_eq] at hn hm; omega
              by_cases hdiv : m / 2 = n / 2
              · simp only [hdiv, hiff.mp hdiv, ↓reduceIte]
              · simp only [hdiv, mt hiff.mpr hdiv, ↓reduceIte]
        | node v l r =>
          simp only [BinTrie.setAux]
          by_cases hn : n % 2 == 0
          · simp only [hn, ↓reduceIte, BinTrie.get]
            by_cases hm : m % 2 == 0
            · simp only [hm, ↓reduceIte, ih l (n / 2) (m / 2) a hpow]
              have hiff : (m / 2 = n / 2) ↔ (m + 1 = n + 1) := by
                simp only [beq_iff_eq] at hn hm; omega
              by_cases hdiv : m / 2 = n / 2
              · simp only [hdiv, hiff.mp hdiv, ↓reduceIte]
              · simp only [hdiv, mt hiff.mpr hdiv, ↓reduceIte]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte]
              have hne : m + 1 ≠ n + 1 := by
                simp only [beq_iff_eq] at hn hm; omega
              simp only [hne, ↓reduceIte]
          · simp only [hn, Bool.false_eq_true, ↓reduceIte, BinTrie.get]
            by_cases hm : m % 2 == 0
            · simp only [hm, ↓reduceIte]
              have hne : m + 1 ≠ n + 1 := by
                simp only [beq_iff_eq] at hn hm; omega
              simp only [hne, ↓reduceIte]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte, ih r (n / 2) (m / 2) a hpow]
              have hiff : (m / 2 = n / 2) ↔ (m + 1 = n + 1) := by
                simp only [beq_iff_eq] at hn hm; omega
              by_cases hdiv : m / 2 = n / 2
              · simp only [hdiv, hiff.mp hdiv, ↓reduceIte]
              · simp only [hdiv, mt hiff.mpr hdiv, ↓reduceIte]

theorem BinTrie.get_set {α : Type} (t : BinTrie α) (i j : Nat) (a : α)
    (hi : i < 2 ^ BIN_TRIE_DEPTH) :
    (t.set i a).get j = if j = i then some a else t.get j :=
  BinTrie.get_setAux BIN_TRIE_DEPTH t i j a (by unfold BIN_TRIE_DEPTH at *; omega)

def BinTrie.ofListAux {α : Type} : List α → Nat → BinTrie α → BinTrie α
  | [], _, t => t
  | a :: as, i, t => ofListAux as (i + 1) (t.set i a)

/-- Build a `BinTrie` from a `List` in `O(n log n)` kernel steps. -/
def BinTrie.ofList {α : Type} (xs : List α) : BinTrie α :=
  ofListAux xs 0 .leaf

theorem BinTrie.get_ofListAux {α : Type} (xs : List α) :
    ∀ (k : Nat) (t : BinTrie α) (j : Nat),
      k + xs.length ≤ 2 ^ BIN_TRIE_DEPTH →
      (BinTrie.ofListAux xs k t).get j =
        if k ≤ j ∧ j < k + xs.length then xs[j - k]? else t.get j := by
  induction xs with
  | nil =>
    intro k t j _
    simp [BinTrie.ofListAux]
  | cons a as ih =>
    intro k t j hlen
    simp only [List.length_cons] at hlen ⊢
    simp only [BinTrie.ofListAux, ih (k + 1) (t.set k a) j (by omega),
      BinTrie.get_set t k j a (by omega)]
    by_cases h1 : k + 1 ≤ j ∧ j < k + 1 + as.length
    · have h2 : k ≤ j ∧ j < k + (as.length + 1) := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have hsub : j - k = (j - (k + 1)) + 1 := by omega
      rw [hsub]
      rfl
    · simp only [h1, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hnot : ¬ (k ≤ j ∧ j < k + (as.length + 1)) := by omega
        simp [hjk, hnot]

theorem BinTrie.get_ofList {α : Type} (xs : List α) (hxs : xs.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (j : Nat) :
    (BinTrie.ofList xs).get j = xs[j]? := by
  unfold BinTrie.ofList
  rw [BinTrie.get_ofListAux xs 0 .leaf j (by omega)]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  by_cases h : j < xs.length
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, BinTrie.get_leaf]
    exact (List.getElem?_eq_none (by omega)).symm

/-- `O(N)` structural `List` topological order check (avoids `Array` `O(N^2)` indexing). -/
def topoOkList {F : Type} : Nat → List (Node F) → Bool
  | _, [] => true
  | i, n :: ns => childrenLtB i n && topoOkList (i + 1) ns

private theorem topoOkList_childrenLt {F : Type} (xs : List (Node F)) :
    ∀ (k : Nat), topoOkList k xs = true →
      ∀ (j : Nat) (n : Node F), xs[j]? = some n → childrenLtB (k + j) n = true := by
  induction xs with
  | nil => intro k _ j n h; simp at h
  | cons x xs ih =>
    intro k h j n hj
    simp only [topoOkList, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simpa using h.1
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have := ih (k + 1) h.2 j n hj
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem topoOk_of_topoOkList {F : Type} {nodes : Array (Node F)}
    (h : topoOkList 0 nodes.toList = true) : topoOk nodes = true := by
  unfold topoOk
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [Array.getElem?_eq_getElem hi]
  have hcl := topoOkList_childrenLt nodes.toList 0 h i nodes[i] (by
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hi])
  simpa using hcl

/-- `O(N)` structural `List` plain-node check (proves `checkCertiFriPlainOk kc.toCircuit = true`). -/
def plainOkFast (kc : KeyCircuit) : Bool :=
  let n := kc.graph.nodes.toList.length
  kc.graph.nodes.toList.all Ix.Cert.MultiStark.certiFriNodeIsPlain &&
  kc.graph.zeros.toList.all (fun z => decide (z < n)) &&
  kc.graph.lookups.toList.all (fun l =>
    decide (l.multiplicity < n) && l.args.toList.all (fun a => decide (a < n)))

theorem checkCertiFriPlainOk_of_plainOkFast {kc : KeyCircuit}
    (h : plainOkFast kc = true) :
    Ix.Cert.MultiStark.checkCertiFriPlainOk kc.toCircuit = true := by
  unfold plainOkFast at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnodes, hzeros⟩, hlookups⟩ := h
  have hallPlain : ∀ i < kc.graph.nodes.size, ∀ node, kc.graph.nodes[i]? = some node →
      Ix.Cert.MultiStark.certiFriNodeIsPlain node = true := by
    intro i hi node hget
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hget
    subst hget
    exact hnodes kc.graph.nodes[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have hpref : Ix.Cert.MultiStark.certiFriPlainPrefixLen kc.graph.nodes = kc.graph.nodes.size :=
    Ix.Cert.MultiStark.certiFriPlainPrefixLen_eq_size_of_all kc.graph.nodes hallPlain
  unfold Ix.Cert.MultiStark.checkCertiFriPlainOk
  simp only [KeyCircuit.toCircuit, hpref, Bool.and_eq_true]
  constructor
  · rw [Array.all_eq_true_iff_forall_mem]
    intro z hz
    exact decide_eq_true (hzeros z (Array.mem_toList_iff.mpr hz))
  · rw [Array.all_eq_true_iff_forall_mem]
    intro l hl
    have hl' := hlookups l (Array.mem_toList_iff.mpr hl)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hl'.1, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro a ha
    exact decide_eq_true (hl'.2 a (Array.mem_toList_iff.mpr ha))

/-- `O(Z log Z)` trie-based zero coverage check (marks indices `< 2 ^ BIN_TRIE_DEPTH`). -/
def markZerosTrie (certs : List ConstraintCert) : BinTrie Bool :=
  certs.foldl (init := .leaf) fun t cc =>
    match cc with
    | .zeroIdx idx _ => if idx < 2 ^ BIN_TRIE_DEPTH then t.set idx true else t
    | _ => t

def allMarkedFrom (t : BinTrie Bool) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => (t.get i == some true) && allMarkedFrom t (i + 1) n

def zerosCoveredFast (nZeros : Nat) (certs : List ConstraintCert) : Bool :=
  allMarkedFrom (markZerosTrie certs) 0 nZeros

private theorem markZerosTrie_foldl_inv (certs : List ConstraintCert) (t : BinTrie Bool) :
    ∀ j, (certs.foldl (init := t) fun acc cc =>
      match cc with
      | .zeroIdx idx _ => if idx < 2 ^ BIN_TRIE_DEPTH then acc.set idx true else acc
      | _ => acc).get j = some true →
    t.get j = some true ∨ ∃ hint, ConstraintCert.zeroIdx j hint ∈ certs := by
  induction certs generalizing t with
  | nil => intro j hj; exact Or.inl hj
  | cons cc ccs ih =>
    intro j hj
    dsimp only [List.foldl_cons] at hj
    rcases ih _ j hj with hstep | ⟨hint, hmem⟩
    · cases cc with
      | zeroIdx idx hint =>
        dsimp only at hstep
        by_cases hlt : idx < 2 ^ BIN_TRIE_DEPTH
        · simp only [hlt, ↓reduceIte] at hstep
          rw [BinTrie.get_set _ _ _ _ hlt] at hstep
          by_cases hjeq : j = idx
          · subst hjeq; exact Or.inr ⟨hint, List.mem_cons_self⟩
          · simp only [hjeq, ↓reduceIte] at hstep; exact Or.inl hstep
        · simp only [hlt, ↓reduceIte] at hstep; exact Or.inl hstep
      | _ => exact Or.inl hstep
    · exact Or.inr ⟨hint, List.mem_cons_of_mem _ hmem⟩

private theorem allMarkedFrom_spec (t : BinTrie Bool) :
    ∀ k n, allMarkedFrom t k n = true → ∀ j, k ≤ j → j < k + n → t.get j = some true := by
  intro k n
  induction n generalizing k with
  | zero => intro _ j hlo hhi; omega
  | succ n ih =>
    intro h j hlo hhi
    simp only [allMarkedFrom, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : j = k
    · subst heq; exact h.1
    · exact ih (k + 1) h.2 j (by omega) (by omega)

theorem zerosCoveredFast_spec {nZeros : Nat} {certs : List ConstraintCert}
    (h : zerosCoveredFast nZeros certs = true) :
    ∀ j < nZeros, ∃ hint, ConstraintCert.zeroIdx j hint ∈ certs := by
  intro j hj
  have hget := allMarkedFrom_spec (markZerosTrie certs) 0 nZeros h j (Nat.zero_le _) (by omega)
  rcases markZerosTrie_foldl_inv certs .leaf j hget with hleaf | hex
  · rw [BinTrie.get_leaf] at hleaf; cases hleaf
  · exact hex

/-- `O(log N)` trie-backed constant node check. -/
def isConstNodeFast (nt : BinTrie (Node Goldilocks)) (z : Nat) (c : Fp) : Bool :=
  match nt.get z with
  | some (.const g) => decide (g = toFelt c)
  | _ => false

private theorem isConstNodeFast_eq (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) (z : Nat) (c : Fp) :
    isConstNodeFast (BinTrie.ofList nodes.toList) z c = isConstNode nodes z c := by
  unfold isConstNodeFast isConstNode
  rw [BinTrie.get_ofList _ hnodes, Array.getElem?_toList]

/-- `O(|e| log N)` trie-backed expression checker (exact mirror of `checkExpr`). -/
def checkExprFast (nt : BinTrie (Node Goldilocks)) (e : AirExpr Fp) (z : Nat) (h : ExprHint) : Bool :=
  match e with
  | .const c =>
    match h with
    | .leaf => isConstNodeFast nt z c
    | _ => false
  | .main col =>
    match h with
    | .leaf => decide (nt.get z = some (.var ⟨.main, false, col⟩))
    | _ => false
  | .mainNext col =>
    match h with
    | .leaf => decide (nt.get z = some (.var ⟨.main, true, col⟩))
    | _ => false
  | .preprocessed col =>
    match h with
    | .leaf => decide (nt.get z = some (.var ⟨.preprocessed, false, col⟩))
    | _ => false
  | .isFirstRow =>
    match h with
    | .leaf => decide (nt.get z = some .isFirstRow)
    | _ => false
  | .isLastRow =>
    match h with
    | .leaf => decide (nt.get z = some .isLastRow)
    | _ => false
  | .isTransition =>
    match h with
    | .leaf => decide (nt.get z = some .isTransition)
    | _ => false
  | .add a b =>
    match h with
    | .add hl hr comm =>
      match nt.get z with
      | some (.add za zb) =>
        if comm then checkExprFast nt a zb hl && checkExprFast nt b za hr
        else checkExprFast nt a za hl && checkExprFast nt b zb hr
      | _ => false
    | .addConst za zb cx cy hl hr =>
      isConstNodeFast nt za cx && isConstNodeFast nt zb cy && isConstNodeFast nt z (cx + cy) &&
        checkExprFast nt a za hl && checkExprFast nt b zb hr
    | .addZeroL za hl hr =>
      isConstNodeFast nt za 0 && checkExprFast nt a za hl && checkExprFast nt b z hr
    | .addZeroR zb hl hr =>
      isConstNodeFast nt zb 0 && checkExprFast nt a z hl && checkExprFast nt b zb hr
    | _ => false
  | .sub a b =>
    match h with
    | .sub hl hr =>
      match nt.get z with
      | some (.sub za zb) => checkExprFast nt a za hl && checkExprFast nt b zb hr
      | _ => false
    | .subConst za zb cx cy hl hr =>
      isConstNodeFast nt za cx && isConstNodeFast nt zb cy && isConstNodeFast nt z (cx - cy) &&
        checkExprFast nt a za hl && checkExprFast nt b zb hr
    | .subSame id hl hr =>
      isConstNodeFast nt z 0 && checkExprFast nt a id hl && checkExprFast nt b id hr
    | .subZeroR zb hl hr =>
      isConstNodeFast nt zb 0 && checkExprFast nt a z hl && checkExprFast nt b zb hr
    | .subZeroL za hl hr =>
      match nt.get z with
      | some (.neg zb) =>
        isConstNodeFast nt za 0 && checkExprFast nt a za hl && checkExprFast nt b zb hr
      | _ => false
    | .subZeroLCancel za ib hl hr =>
      isConstNodeFast nt za 0 && decide (nt.get ib = some (.neg z)) &&
        checkExprFast nt a za hl && checkExprFast nt b ib hr
    | _ => false
  | .mul a b =>
    match h with
    | .mul hl hr comm =>
      match nt.get z with
      | some (.mul za zb) =>
        if comm then checkExprFast nt a zb hl && checkExprFast nt b za hr
        else checkExprFast nt a za hl && checkExprFast nt b zb hr
      | _ => false
    | .mulConst za zb cx cy hl hr =>
      isConstNodeFast nt za cx && isConstNodeFast nt zb cy && isConstNodeFast nt z (cx * cy) &&
        checkExprFast nt a za hl && checkExprFast nt b zb hr
    | .mulZeroL za hl =>
      isConstNodeFast nt za 0 && isConstNodeFast nt z 0 && checkExprFast nt a za hl
    | .mulZeroR zb hr =>
      isConstNodeFast nt zb 0 && isConstNodeFast nt z 0 && checkExprFast nt b zb hr
    | .mulOneL za hl hr =>
      isConstNodeFast nt za 1 && checkExprFast nt a za hl && checkExprFast nt b z hr
    | .mulOneR zb hl hr =>
      isConstNodeFast nt zb 1 && checkExprFast nt a z hl && checkExprFast nt b zb hr
    | _ => false
  | .neg a =>
    match h with
    | .neg ha =>
      match nt.get z with
      | some (.neg za) => checkExprFast nt a za ha
      | _ => false
    | .negConst za cx ha =>
      isConstNodeFast nt za cx && isConstNodeFast nt z (-cx) && checkExprFast nt a za ha
    | .negCancel ia ha =>
      decide (nt.get ia = some (.neg z)) && checkExprFast nt a ia ha
    | _ => false

private theorem checkExprFast_eq (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ (e : AirExpr Fp) (z : Nat) (h : ExprHint),
      checkExprFast (BinTrie.ofList nodes.toList) e z h = checkExpr nodes e z h := by
  intro e
  induction e with
  | const c =>
    intro z h; unfold checkExprFast checkExpr
    cases h <;> try rfl
    exact isConstNodeFast_eq nodes hnodes z c
  | main col | mainNext col | preprocessed col | isFirstRow | isLastRow | isTransition =>
    intro z h; unfold checkExprFast checkExpr
    cases h <;> try rfl
    all_goals rw [BinTrie.get_ofList _ hnodes, Array.getElem?_toList]
  | add a b iha ihb =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | add hl hr comm =>
      rw [BinTrie.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | add za zb =>
          cases comm <;> simp [iha, ihb]
        | _ => rfl
    | addConst za zb cx cy hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | addZeroL za hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | addZeroR zb hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | _ => rfl
  | sub a b iha ihb =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | sub hl hr =>
      rw [BinTrie.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | sub za zb => simp [iha, ihb]
        | _ => rfl
    | subConst za zb cx cy hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | subSame id hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | subZeroR zb hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | subZeroL za hl hr =>
      rw [BinTrie.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | neg zb => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
        | _ => rfl
    | subZeroLCancel za ib hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, BinTrie.get_ofList _ hnodes, Array.getElem?_toList, iha, ihb]
    | _ => rfl
  | mul a b iha ihb =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | mul hl hr comm =>
      rw [BinTrie.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | mul za zb =>
          cases comm <;> simp [iha, ihb]
        | _ => rfl
    | mulConst za zb cx cy hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | mulZeroL za hl =>
      simp only [isConstNodeFast_eq _ hnodes, iha]
    | mulZeroR zb hr =>
      simp only [isConstNodeFast_eq _ hnodes, ihb]
    | mulOneL za hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | mulOneR zb hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | _ => rfl
  | neg a iha =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | neg ha =>
      rw [BinTrie.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | neg za => simp [iha]
        | _ => rfl
    | negConst za cx ha =>
      simp only [isConstNodeFast_eq _ hnodes, iha]
    | negCancel ia ha =>
      simp only [BinTrie.get_ofList _ hnodes, Array.getElem?_toList, iha]
    | _ => rfl

def checkConstraintFast (nt : BinTrie (Node Goldilocks)) (zt : BinTrie Nat)
    (e : AirExpr Fp) : ConstraintCert → Bool
  | .trivialZero => decide (e.ofOps = .const 0)
  | .constZero z hint => isConstNodeFast nt z 0 && checkExprFast nt e.ofOps z hint
  | .zeroIdx idx hint =>
    match zt.get idx with
    | some z => checkExprFast nt e.ofOps z hint
    | none => false

private theorem checkConstraintFast_eq (nodes : Array (Node Goldilocks)) (zeros : Array Nat)
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (hzeros : zeros.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (e : AirExpr Fp) (cc : ConstraintCert) :
    checkConstraintFast (BinTrie.ofList nodes.toList) (BinTrie.ofList zeros.toList) e cc =
      checkConstraint nodes zeros e cc := by
  cases cc with
  | trivialZero => rfl
  | constZero z hint =>
    simp only [checkConstraintFast, checkConstraint, isConstNodeFast_eq _ hnodes,
      checkExprFast_eq _ hnodes]
  | zeroIdx idx hint =>
    simp only [checkConstraintFast, checkConstraint, BinTrie.get_ofList _ hzeros,
      Array.getElem?_toList]
    cases zeros[idx]? <;> simp [checkExprFast_eq _ hnodes]

def checkConstraintListFast (nt : BinTrie (Node Goldilocks)) (zt : BinTrie Nat) :
    List (AirExpr Fp) → List ConstraintCert → Bool
  | [], [] => true
  | e :: es, cc :: ccs =>
    checkConstraintFast nt zt e cc && checkConstraintListFast nt zt es ccs
  | _, _ => false

private theorem checkConstraintListFast_eq (nodes : Array (Node Goldilocks)) (zeros : Array Nat)
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (hzeros : zeros.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ es ccs,
      checkConstraintListFast (BinTrie.ofList nodes.toList) (BinTrie.ofList zeros.toList) es ccs =
        checkConstraintList nodes zeros es ccs
  | [], [] => rfl
  | e :: es, cc :: ccs => by
    simp only [checkConstraintListFast, checkConstraintList,
      checkConstraintFast_eq _ _ hnodes hzeros, checkConstraintListFast_eq _ _ hnodes hzeros]
  | [], _ :: _ | _ :: _, [] => rfl

def checkExprListFast (nt : BinTrie (Node Goldilocks)) :
    List (AirExpr Fp) → List Nat → List ExprHint → Bool
  | [], [], [] => true
  | e :: es, z :: zs, h :: hs =>
    checkExprFast nt e.ofOps z h && checkExprListFast nt es zs hs
  | _, _, _ => false

private theorem checkExprListFast_eq (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ es zs hs,
      checkExprListFast (BinTrie.ofList nodes.toList) es zs hs = checkExprList nodes es zs hs
  | [], [], [] => rfl
  | e :: es, z :: zs, h :: hs => by
    simp only [checkExprListFast, checkExprList, checkExprFast_eq _ hnodes,
      checkExprListFast_eq _ hnodes]
  | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] | [], [], _ :: _ => rfl

def checkLookupListFast (nt : BinTrie (Node Goldilocks)) :
    List (AirLookup Fp) → List Cryptix.CertiFRI.Stark.Lookup → List LookupCert → Bool
  | [], [], [] => true
  | l :: ls, lk :: lks, c :: cs =>
    checkExprFast nt l.multiplicity.ofOps lk.multiplicity c.mult &&
      checkExprListFast nt l.args lk.args.toList c.args &&
      checkLookupListFast nt ls lks cs
  | _, _, _ => false

private theorem checkLookupListFast_eq (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ ls lks cs,
      checkLookupListFast (BinTrie.ofList nodes.toList) ls lks cs = checkLookupList nodes ls lks cs
  | [], [], [] => rfl
  | l :: ls, lk :: lks, c :: cs => by
    simp only [checkLookupListFast, checkLookupList, checkExprFast_eq _ hnodes,
      checkExprListFast_eq _ hnodes, checkLookupListFast_eq _ hnodes]
  | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] | [], [], _ :: _ => rfl

/-- **`O(N log N)` Kernel-Fast Per-Circuit Refinement Checker (`W7` / Phase C2):**
eliminates every `O(N^2)` `Array` lookup and all well-founded recursion in Lean 4 kernel
reduction by replacing `nodes[z]?`, `zeros[idx]?`, `topoOk`, `checkCertiFriPlainOk`, and
`zerosCoveredOk` with structurally recursive balanced `BinTrie` lookups and `List` passes. -/
def checkCircuitRefinesInputFast (kc : KeyCircuit) (inp : CircuitInput Fp)
    (cLookups : List (AirLookup Fp)) (cLookupGroupSize : Nat)
    (cert : CircuitRefinesCert) : Bool :=
  let nLen := kc.graph.nodes.toList.length
  let zLen := kc.graph.zeros.toList.length
  if decide (nLen ≤ 2 ^ BIN_TRIE_DEPTH) && decide (zLen ≤ 2 ^ BIN_TRIE_DEPTH) then
    let nt := BinTrie.ofList kc.graph.nodes.toList
    let zt := BinTrie.ofList kc.graph.zeros.toList
    (kc.mainWidth == inp.mainWidth) &&
    (kc.preprocessedWidth == inp.preprocessed.width) &&
    (kc.preprocessedHeight == inp.preprocessed.height) &&
    (kc.lookupGroupSize == cLookupGroupSize) &&
    plainOkFast kc &&
    topoOkList 0 kc.graph.nodes.toList &&
    checkConstraintListFast nt zt inp.constraints cert.constraints &&
    zerosCoveredFast zLen cert.constraints &&
    checkLookupListFast nt cLookups kc.graph.lookups.toList cert.lookups
  else
    false

/-- **Soundness of `checkCircuitRefinesInputFast` (`O(N log N)` kernel checker -> `CircuitRefines`):**
establishes `FormalKey.CircuitRefines kc (KeyGraph.lowerInput lb ext inp)` with strictly
`O(N log N)` structurally recursive kernel reduction work. -/
theorem circuitRefines_of_checkInputFast {kc : KeyCircuit} {inp : CircuitInput Fp}
    {lb ext : Nat} {cert : CircuitRefinesCert}
    (h : checkCircuitRefinesInputFast kc inp
      (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookups
      (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookupGroupSize cert = true) :
    CircuitRefines kc (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp) := by
  unfold checkCircuitRefinesInputFast at h
  dsimp only at h
  split_ifs at h with hcap
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    obtain ⟨hnodes, hzeros⟩ := hcap
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmw, hpw⟩, hph⟩, hlgs⟩, hplain⟩, htopo⟩, hcons⟩, hcov⟩, hlks⟩ := h
    rw [checkConstraintListFast_eq _ _ hnodes hzeros] at hcons
    rw [checkLookupListFast_eq _ hnodes] at hlks
    have hplain' := checkCertiFriPlainOk_of_plainOkFast hplain
    have htopo' := topoOk_of_topoOkList htopo
    have hcov' : ∀ j < kc.graph.zeros.size, ∃ hint, ConstraintCert.zeroIdx j hint ∈ cert.constraints :=
      fun j hj => zerosCoveredFast_spec hcov j (by simpa using hj)
    have hret := Aiur.MultiStarkSpec.retune_lookups_perm
      (Aiur.MultiStarkSpec.compileCircuit inp ext) (2 ^ lb) ext
    have hmw' : kc.mainWidth = (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).mainWidth := by
      simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
        hmw.trans hret.2.1.symm
    have hpw' : kc.preprocessedWidth =
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).preprocessed.width := by
      simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
        hpw.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.width hret.2.2.1.symm)
    have hph' : kc.preprocessedHeight =
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).preprocessed.height := by
      simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
        hph.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.height hret.2.2.1.symm)
    refine ⟨hmw', hpw', hph', hlgs, hplain', ?_, ?_⟩
    · intro R _ ι embed hι v
      have hiff : (∀ z ∈ kc.graph.zeros, (sweep ι kc.graph.nodes v).getD z 0 = 0) ↔
          ∀ e ∈ inp.constraints, rowEval embed v e = 0 := by
        constructor
        · intro hz e he
          obtain ⟨cc, -, hcc⟩ := checkConstraintList_mem_left hcons e he
          have hcs := checkConstraint_sound (v := v) hι htopo' hcc
          cases cc with
          | trivialZero => exact hcs
          | constZero _ _ => exact hcs
          | zeroIdx idx _ =>
            obtain ⟨z, hget, heq⟩ := hcs
            have hmem : z ∈ kc.graph.zeros := by
              have hlt : idx < kc.graph.zeros.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hget
                cases hget
              rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
              subst hget
              exact Array.getElem_mem hlt
            rw [← heq]
            exact hz z hmem
        · intro he z hz
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hz
          obtain ⟨hint, hccMem⟩ := hcov' idx hidx
          obtain ⟨e, heMem, hcc⟩ := checkConstraintList_mem_right hcons _ hccMem
          obtain ⟨z', hget, hval⟩ := checkConstraint_sound (v := v) hι htopo' hcc
          rw [Array.getElem?_eq_getElem hidx, Option.some.injEq] at hget
          subst hget
          rw [hval]
          exact he e heMem
      have hlow := Ix.Cert.MultiStark.KeyGraph.lowerInput_constraints_iff embed v lb ext inp
      unfold Ix.Cert.MultiStark.KeyGraph.evalA at hlow
      exact hiff.trans hlow.symm
    · intro R _ ι embed hι v
      exact checkLookupList_sound hι htopo' hlks

/-- Compositional `O(N log N)` kernel-fast multi-circuit assembly. -/
theorem keyGraphRefinesLowering_of_perCircuitInputFast {key : Key}
    {inputs : List (CircuitInput Fp)} {lb ext : Nat} {certs : List CircuitRefinesCert}
    (hlen : key.circuits.size = inputs.length)
    (hlenC : certs.length = inputs.length)
    (hall : ∀ (i : Nat) (h1 : i < key.circuits.size) (h2 : i < inputs.length)
        (h3 : i < certs.length),
      checkCircuitRefinesInputFast key.circuits[i] inputs[i]
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inputs[i]).lookups
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inputs[i]).lookupGroupSize
        certs[i] = true) :
    KeyGraphRefinesLowering key (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext)) := by
  unfold KeyGraphRefinesLowering
  rw [List.forall₂_iff_get]
  refine ⟨by simpa using hlen, fun i h1 h2 => ?_⟩
  have h1' : i < key.circuits.size := by simpa using h1
  have h2' : i < inputs.length := by simpa using h2
  have h3 : i < certs.length := by omega
  simpa using circuitRefines_of_checkInputFast (hall i h1' h2' h3)

end FastKernel

/-! ## Section 6: Axiom Fences -/

section AxiomFences

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.topoOk_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms topoOk_sem

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.checkExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkExpr_sound

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.circuitRefines_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitRefines_of_check

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.circuitRefines_of_checkInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitRefines_of_checkInput

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.keyGraphRefinesLowering_of_perCircuitInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyGraphRefinesLowering_of_perCircuitInput

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.keyGraphRefinesLowering_of_perCircuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyGraphRefinesLowering_of_perCircuit

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.keyGraphSem_of_perCircuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyGraphSem_of_perCircuit

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.fixedTableSem_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedTableSem_of_refines

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.circuitRefines_of_checkInputFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitRefines_of_checkInputFast

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.keyGraphRefinesLowering_of_perCircuitInputFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyGraphRefinesLowering_of_perCircuitInputFast

/-- info: 'Ix.Cert.ProgramBridge.CircuitCert.programLink_of_perCircuit_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms programLink_of_perCircuit_certs

end AxiomFences

end Ix.Cert.ProgramBridge.CircuitCert
