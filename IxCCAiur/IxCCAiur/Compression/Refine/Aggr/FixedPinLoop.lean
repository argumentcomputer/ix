import IxCCAiur.Compression.Refine.Aggr.FixedBudget
import IxCCAiur.Compression.Refine.StarkVerifier.BatchPins

/-! # Check the fixed verifier's batch pin shape loop in the prepared source -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let name := "FixedIxvmKey::assert_batch_pins_shape_fixed"
  let all := [name]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => all.contains f.name
  unless selected.length == all.length do throwError "missing fixed pin shape function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedPinLoop.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] }
    [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let _ : Target MultiStark.F := extTarget [name]
  let run := ObsExt.run nt src (· == name)
  unless run.derived.size == 1 do throwError "missing pin shape paths {repr run.skipped}"
  let paths := (adapt (extText [name] run) [name]).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedPinLoop."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedPinLoop.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  let [before, after] := paths.splitOn ".global_literal_inv Names."
    | throwError "expected one fixed pin shape literal"
  let paths := before ++ ".global_literal_inv literal\n" ++
    String.intercalate "\n" ((after.splitOn "\n").drop 1)
  let global := "CIRCUITS"
  let arg := "x_active"
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "variable {s : Aiur.Generic.Source F} {constant : F}"
  let paths := paths.replace ("(Value.field 0), " ++ arg) ("(Value.field constant), " ++ arg)
  let paths := paths.replace ".Path (s := s)" ".Path (s := s) (constant := constant)"
  let paths := paths.replace ".obs (lookup :"
    (".obs (literal : s.world.constant \"FixedIxvmKey::" ++ global ++ "\" " ++
      "(Aiur.Generic.Ty.subst [] .field) = .ok (.literal constant)) (lookup :")
  elabText "fixed pin shape" paths

namespace Refine.Aggr.FixedPinLoop

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure Refine.StarkVerifier
open Refine.ProofDes (headersL roundL countBound)
open FixedDispatch (matchesFunction lookup_of_match)

def check (s : Source F) (C : SysCircuitList) : Bool :=
  matchesFunction s "FixedIxvmKey::assert_batch_pins_shape_fixed"
    Code.FixedIxvmKey.assert_batch_pins_shape_fixed &&
  isLiteral (s.world.constant "FixedIxvmKey::CIRCUITS" (Generic.Ty.subst [] .field))
    (sysCircuitListLen C : F) && decide (sysCircuitListLen C < p)

/-- A successful per-shard assertion gives the mirror's pin shape check. -/
def Shard (s : Source F) (C : SysCircuitList) (I : OptIdxList) : Prop :=
  ∀ {A : NatList} {pins : ExtGlListList} {av nv : SourceValue F}
    {h t : Heap F} {cs : List (Call F)},
    RepNatList h A av → StarkVerifier.RepExtListList h pins nv → ProofDes.ExtListListWf countBound pins →
    ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed"
      [.field 0, natV (sysCircuitListLen C), av, nv] h (.field 1) t cs →
    t = h ∧ shardPinsOk C I A pins = 1

/-- The observed loop consumes both lists together and rejects an unmatched final shard. -/
theorem result {s : Source F} {C : SysCircuitList} {I : OptIdxList}
    {H : ShardHeaderList} {P : OpenedRound} {hv pv r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)}
    (ok : check s C = true) (leaf : Shard s C I)
    (hH : RepHeaders h H hv) (hP : RepRound h P pv) (wf : ProofDes.OpenedRoundWf countBound P)
    (ob : ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs) :
    t = h ∧ r = .field 1 ∧ pinsOk C I H P = 1 := by
  simp only [check, Bool.and_eq_true] at ok
  have literal := eq_of_isLiteral ok.1.2
  have lookup := lookup_of_match ok.1.1
  induction H generalizing P hv pv cs with
  | nil =>
    cases Paths.«FixedIxvmKey::assert_batch_pins_shape_fixed».obs literal lookup ob with
    | Nil _ ldP ret heap _ =>
      rw [← roundNodeEnum_eq] at ldP
      have empty := round_eq_nil (repList_nil hP ldP)
      subst P
      exact ⟨heap, ret, rfl⟩
    | Cons =>
      rename_i ldH _ _ _ _ _
      rw [← headerNodeEnum_eq] at ldH
      obtain ⟨_, _, e, _⟩ := repList_cons hH ldH
      simp [headersL] at e
  | cons hd tail ih =>
    cases Paths.«FixedIxvmKey::assert_batch_pins_shape_fixed».obs literal lookup ob with
    | Nil ldH =>
      rw [← headerNodeEnum_eq] at ldH
      have e := repList_nil hH ldH
      simp [headersL] at e
    | Cons hr sp pr act _ _ _ _ m _ _ ldH ldP shard one nextCall _ =>
      rw [← headerNodeEnum_eq] at ldH
      rw [← roundNodeEnum_eq] at ldP
      obtain ⟨_, _, e, head, rest⟩ := repList_cons hH ldH
      simp only [headersL, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨pins, _, eP, reps, more⟩ := repList_cons hP ldP
      obtain ⟨Pr, rfl, ePr⟩ := round_eq_cons eP
      obtain ⟨_, _, _, _, mk, active, _⟩ := head
      simp only [Value.construct.injEq, List.cons.injEq, true_and] at mk
      obtain ⟨rfl, _⟩ := mk
      have wfp : ProofDes.ExtListListWf countBound pins := wf.2 pins (by simp [roundL])
      rw [one] at shard
      obtain ⟨same, good⟩ := leaf active reps wfp shard
      rw [same] at nextCall
      have restPins : RepRound h Pr pr := by unfold RepRound; rw [ePr]; exact more
      have wf' : ProofDes.OpenedRoundWf countBound Pr :=
        ⟨by have := wf.1; simp [roundL] at this; omega,
          fun xs mem => wf.2 xs (by simp [roundL]; exact .inr mem)⟩
      simpa [pinsOk, good] using ih rest restPins wf' nextCall

/-- info: 'Refine.Aggr.FixedPinLoop.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedPinLoop
