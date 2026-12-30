import IxCCAiur.Compression.Refine.Aggr.FixedNode
import IxCCAiur.Compression.Refine.StarkVerifier.OodEval

/-! # Out-of-domain evaluation from the prepared node table

The fixed evaluator uses a flat table instead of a heap list for the
constraint graph. Its recursive operands remain inside the same circuit
because each operand strictly precedes the node that references it.
The row reads and extension operations transfer to the shared library.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::eval_at_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed evaluation function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedEval.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed evaluation paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedEval."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedEval.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed evaluation paths" paths

namespace Refine.Aggr.FixedEval

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure Refine.StarkVerifier
open MultiStarkSource.Transfer MultiStarkSource.Aggregate.Obs.Names
open FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := [«Lists::lookup<[Field; 3]>», "Pcs::eg3_add", "Pcs::eg3_sub",
  "Pcs::eg3_mul", "Pcs::eg3_neg"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::eval_at_fixed" Code.FixedIxvmKey.eval_at_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

private theorem transfer {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers) = true)
    (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn MultiStarkSource.Aggregate.W name args h r t cs :=
  obs_of_sharedCalls ok (List.mem_append_left _ mem) ob

/-- Every observed call on a local node returns the mirror value. The
operand ordering supplies both the induction measure and the fuel bound. -/
theorem result {s : Source F} {base : Nat} {ns : SysNodeList} {ctx : EvalCtx}
    {vctx : List (SourceValue F)} (ok : check s = true) (reads : FixedNode.Reads s base ns)
    (i : Nat) {f : Nat} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hi : i < sysNodeListLen ns) (hf : sysNodeListLen ns ≤ f ∨ i < f) (hc : RepCtx h ctx vctx)
    (ob : ObsFn s.world "FixedIxvmKey::eval_at_fixed" (natV base :: natV i :: vctx) h r h' cs) :
    h' = h ∧ Refine.RepExt h (evalAtFuel ns ctx f i) r := by
  obtain ⟨code, shared⟩ := Bool.and_eq_true_iff.mp ok
  revert hi hf hc ob
  revert f r h h' cs
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro f r h h' cs hi hif hc ob
  have hc' := hc
  obtain ⟨vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt, rfl, hm, hmn, hp, hpn, hs2, hs2n, hpub,
    hf, hl, ht⟩ := hc
  rcases Paths.«FixedIxvmKey::eval_at_fixed».obs (lookup_of_match code) ob with
    ⟨m, _, _, x_c, addr, el, hr, hh, -⟩ |
    ⟨m, _, _, x_s, x_o, x_i, x_w, _, addr, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, _, x_s, x_o, x_i, x_w, _, addr, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, _, x_s, x_o, x_i, x_w, _, addr, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, _, x_s, x_o, x_i, x_w, _, addr, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, _, x_s, x_o, x_i, x_w, _, addr, el, ha1, ha2, e2, -⟩ |
    ⟨m, _, _, x_s, x_o, x_i, x_v, x_w, _, addr, el, ha1, ha2, n0, n1, n2, n3, n4, e2, -⟩ |
    ⟨m, _, _, x_i, _, addr, el, e2, -⟩ |
    ⟨m, _, _, addr, el, hr, hh, -⟩ | ⟨m, _, _, addr, el, hr, hh, -⟩ | ⟨m, _, _, addr, el, hr, hh, -⟩ |
    ⟨m, _, _, x_a, x_b, _, va, vb, ma, _, mb, _, addr, el, ea, eb, e3, -⟩ |
    ⟨m, _, _, x_a, x_b, _, va, vb, ma, _, mb, _, addr, el, ea, eb, e3, -⟩ |
    ⟨m, _, _, x_a, x_b, _, va, vb, ma, _, mb, _, addr, el, ea, eb, e3, -⟩ |
    ⟨m, _, _, x_a, _, va, ma, _, addr, el, ea, e3, -⟩
  all_goals
    rw [byte_add_natV addr] at el
    obtain ⟨hmh, hnd, hok⟩ := reads hi el
    subst m
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hrec := fun {a : Nat} {va : SourceValue F} {ma : Heap F} {csa : List (Call F)}
        (hai : a < i)
        (ea : ObsFn s.world "FixedIxvmKey::eval_at_fixed"
          (natV base :: natV a :: [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]) h va ma csa) =>
      ih a hai (f := g) (lt_trans hai hi) (.inr (by omega)) hc' ea
    simp only [evalAtFuel]
  -- Const
  · subst r h'
    obtain ⟨c, hk, rfl, hc⟩ := node_const hnd
    refine ⟨rfl, ?_⟩
    simp only [hk]
    rw [← extV_ofBase]
    exact ⟨rfl, extOfBase_ok hc⟩
  -- Var: the selector `src + src + off` picks one of the six rows
  all_goals first
    | (obtain ⟨s, o, idx, hk, rfl, rfl, rfl, hidx⟩ := node_var hnd
       rw [hk] at hok
       obtain ⟨hs3, ho2⟩ := hok
       have hsel := var_sel ha1 ha2)
    | skip
  · have h0 := sel_lit (n := s + s + o) (k := 0) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hp hidx (transfer shared e2 (by decide +kernel))
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, beq_self_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 1) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hpn hidx (transfer shared e2 (by decide +kernel))
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 2) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hm hidx (transfer shared e2 (by decide +kernel))
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 3) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hmn hidx (transfer shared e2 (by decide +kernel))
    refine ⟨rfl, ?_⟩
    simp only [hk, h0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have h0 := sel_lit (n := s + s + o) (k := 4) (by omega) (by omega) (by rw [← hsel]; simp)
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hs2 hidx (transfer shared e2 (by decide +kernel))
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
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hs2n hidx (transfer shared e2 (by decide +kernel))
    refine ⟨rfl, ?_⟩
    simp only [hk, h5, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact hr
  -- Public
  · obtain ⟨c, hk, rfl, hc⟩ := node_pub hnd
    obtain ⟨rfl, -, hr⟩ := lookup_ext_refines hpub hc (transfer shared e2 (by decide +kernel))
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
    | (obtain ⟨a, b, hk, rfl, rfl, -, -⟩ := node_add hnd
       rw [hk] at hok
       obtain ⟨hai, hbi⟩ := hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hai ea
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hbi eb
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_add_refines (transfer shared e3 (by decide +kernel)).erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)
    | (obtain ⟨a, b, hk, rfl, rfl, -, -⟩ := node_sub hnd
       rw [hk] at hok
       obtain ⟨hai, hbi⟩ := hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hai ea
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hbi eb
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_sub_refines (transfer shared e3 (by decide +kernel)).erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)
    | (obtain ⟨a, b, hk, rfl, rfl, -, -⟩ := node_mul hnd
       rw [hk] at hok
       obtain ⟨hai, hbi⟩ := hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hai ea
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hbi eb
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_mul_refines (transfer shared e3 (by decide +kernel)).erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)
    | (obtain ⟨a, hk, rfl, -⟩ := node_neg hnd
       rw [hk] at hok
       obtain ⟨rfl, ⟨rfl, -⟩⟩ := hrec hok ea
       obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_neg_refines (transfer shared e3 (by decide +kernel)).erase
       refine ⟨rfl, ?_⟩
       simp only [hk]
       exact hr)

/-- info: 'Refine.Aggr.FixedEval.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedEval
