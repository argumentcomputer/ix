import IxCCAiur.Compression.Refine.Aggr.FixedNode

/-! # Lookup fingerprints from fixed key identifiers -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::logup_fingerprint_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed fingerprint function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedFingerprint.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed fingerprint paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedFingerprint."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedFingerprint.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed fingerprint paths" paths

namespace Refine.Aggr.FixedFingerprint

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open Refine.StarkVerifier
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := ["StarkVerifier::triple_mul", "Pcs::eg3_add"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::logup_fingerprint_fixed" Code.FixedIxvmKey.logup_fingerprint_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

/-- The fixed argument range matches the decoded arguments in order. Each
identifier is evaluated in the circuit's node range. -/
theorem result {s : Source F} {ns : SysNodeList} {ctx : EvalCtx}
    {vctx : List (SourceValue F)} {start base fuel : Nat} {args : NatList}
    {gv : ExtTriple} {vg0 vg1 vg2 r : SourceValue F} {h t : Heap F} {cs : List (Call F)}
    (ok : check s = true)
    (sl : Canon (start + natListLen args) ∧
      ∀ {j i : Nat} {u v out trace}, args.toL[j]? = some i →
        ObsFn s.world "FixedIxvmKey::key_id" [natV (start + j)] u out v trace →
        v = u ∧ out = natV i)
    (below : vkIdsBelow args (sysNodeListLen ns) = true)
    (eval : ∀ i {out v trace}, i < sysNodeListLen ns →
      ObsFn s.world "FixedIxvmKey::eval_at_fixed" (natV base :: natV i :: vctx) h out v trace →
      v = h ∧ Refine.RepExt h (evalAtFuel ns ctx fuel i) out)
    (hc : RepCtx h ctx vctx)
    (hg0 : StarkVerifier.RepExt h gv.e0 vg0) (hg1 : StarkVerifier.RepExt h gv.e1 vg1)
    (hg2 : StarkVerifier.RepExt h gv.e2 vg2)
    (ob : ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed"
      (natV start :: natV (natListLen args) :: vg0 :: vg1 :: vg2 :: natV base :: vctx) h r t cs) :
    t = h ∧ RepTriple h (logupFingerprint args gv ns ctx fuel) r := by
  obtain ⟨code, shared⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := hc
  obtain ⟨rfl, _⟩ := hg0
  obtain ⟨rfl, _⟩ := hg1
  obtain ⟨rfl, _⟩ := hg2
  induction args generalizing start r t cs with
  | nil =>
    rw [natListLen] at ob
    cases Paths.«FixedIxvmKey::logup_fingerprint_fixed».obs (lookup_of_match code) ob with
    | n0 _ hr ht _ =>
      refine ⟨ht, ?_, Refine.Pcs.extZero_ok, Refine.Pcs.extZero_ok, Refine.Pcs.extZero_ok⟩
      simp [hr, logupFingerprint, extV_zero]
    | other => exact absurd natV_zero (by assumption)
  | cons i rest ih =>
    simp only [vkIdsBelow, Bool.and_eq_true, decide_eq_true_eq] at below
    obtain ⟨bound, read⟩ := sl
    rw [natListLen, Nat.add_comm 1] at bound ob
    cases Paths.«FixedIxvmKey::logup_fingerprint_fixed».obs (lookup_of_match code) ob with
    | n0 eq => exact absurd eq (SysDes.natV_succ_ne_zero (by unfold Canon at bound ⊢; omega))
    | other =>
      rename_i _ inc dec recur mul key node hr add ht _
      rw [natV_add_one inc, SysDes.natV_sub_one dec] at recur
      obtain ⟨rfl, hf, _⟩ := ih (start := start + 1)
        ⟨by unfold Canon at bound ⊢; omega, by
          intro j k u v out trace hit call
          rw [show start + 1 + j = start + (j + 1) by omega] at call
          exact read (j := j + 1) hit call⟩ below.2 recur
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hf
      have tm := obs_of_sharedCalls shared List.mem_cons_self mul
      obtain ⟨rfl, hm, _, hm1, hm2⟩ := triple_mul_refines
        (a := logupFingerprint rest gv ns ctx fuel) (b := gv) tm.erase
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hm
      obtain ⟨rfl, rfl⟩ := read (j := 0) (i := i) rfl key
      obtain ⟨rfl, rfl, _⟩ := eval i below.1 node
      have plus := obs_of_sharedCalls shared (List.mem_cons_of_mem _ List.mem_cons_self) add
      obtain ⟨rfl, rfl, _⟩ := Refine.Pcs.eg3_add_refines plus.erase
      exact ⟨ht, hr, Refine.Pcs.extAdd_ok _ _, hm1, hm2⟩

/-- info: 'Refine.Aggr.FixedFingerprint.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedFingerprint
