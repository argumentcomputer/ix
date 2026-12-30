import IxCCAiur.Compression.Refine.Aggr.FixedBudget

/-! # Transcript limbs of the populated fixed key

Compare the limb table with the decoded key once, then follow the
observed list construction in order. Each word passes through four
byte-pair checks before becoming a list element. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::u64_from_fields", "FixedIxvmKey::fixed_tlimbs"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed limb functions"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedLimbs.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed limb paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedLimbs."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedLimbs.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed limb paths" paths

namespace Refine.Aggr.FixedLimbs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open Aiur.Library.List (RepList)

variable {s : Source F} {tl : U64List} {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}

/-- The conversion uses a pair of fields at a time and the shared range table. -/
def conversion (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::u64_from_fields" Code.FixedIxvmKey.u64_from_fields &&
  sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::from_fields", "UInt8::range_pair"]

private def byteWord (x : U64Bytes) : Bool :=
  decide (x.b0 < 256 ∧ x.b1 < 256 ∧ x.b2 < 256 ∧ x.b3 < 256 ∧
    x.b4 < 256 ∧ x.b5 < 256 ∧ x.b6 < 256 ∧ x.b7 < 256)

/-- Match the populated table's length and entries against the verifier's
transcript. The byte bounds exclude noncanonical encodings. -/
def check (s : Source F) (tl : U64List) : Bool :=
  conversion s &&
  matchesFunction s "FixedIxvmKey::fixed_tlimbs" Code.FixedIxvmKey.fixed_tlimbs &&
  isLiteral (s.world.constant "FixedIxvmKey::TLIMBS" (Generic.Ty.subst [] .field))
    (tl.toL.length : F) &&
  decide (tl.toL.length < p) && tl.toL.all byteWord &&
  FixedMaps.checkMap s "FixedIxvmKey::key_tlimb" tl.toL.toArray u64V

theorem literal (ok : check s tl = true) :
    s.world.constant "FixedIxvmKey::TLIMBS" (Generic.Ty.subst [] .field) =
      .ok (.literal (tl.toL.length : F)) := by
  simp only [check, Bool.and_eq_true] at ok
  exact eq_of_isLiteral ok.1.1.1.2

private theorem pair {x y a b : SourceValue F} (ok : conversion s = true)
    (ob : ObsFn s.world "UInt8::from_fields" [x, y] h (.tuple [a, b]) t cs) :
    t = h ∧ a = x ∧ b = y := by
  obtain ⟨_, _, rfl, rfl, eq, rfl⟩ := SysDes.fromFields_obs
    (obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (by simp) ob)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  exact ⟨rfl, eq⟩

theorem u64_from_fields {x : U64Bytes} (ok : conversion s = true)
    (ob : ObsFn s.world "FixedIxvmKey::u64_from_fields" [u64V x] h out t cs) :
    t = h ∧ out = u64V x := by
  cases Paths.«FixedIxvmKey::u64_from_fields».obs
      (lookup_of_match (Bool.and_eq_true_iff.mp ok).1) ob with
  | run =>
    rename_i a b p01 c d p23 e f p45 g i p67 hr ht _
    obtain ⟨rfl, rfl, rfl⟩ := pair ok p01
    obtain ⟨rfl, rfl, rfl⟩ := pair ok p23
    obtain ⟨rfl, rfl, rfl⟩ := pair ok p45
    obtain ⟨rfl, rfl, rfl⟩ := pair ok p67
    simp only [u64V, projectValue, List.getElem?_cons_zero, List.getElem?_cons_succ,
      pure, Except.pure, Except.ok.injEq] at a b c d e f g i
    exact ⟨ht, by rw [hr, ← a, ← b, ← c, ← d, ← e, ← f, ← g, ← i]; rfl⟩

/-- At cursor `i` the newly allocated list holds exactly the suffix of
the decoded transcript beginning at `i`. -/
theorem suffix (ok : check s tl = true) {i rem : Nat} (endIdx : i + rem = tl.toL.length)
    (ob : ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [natV i, natV rem] h out t cs) :
    RepList u64NodeEnum RepU64 t (tl.toL.drop i) out := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨conv, code⟩, _⟩, bound⟩, bytes⟩, table⟩ := ok
  have size : tl.toL.length < p := of_decide_eq_true bound
  rw [u64NodeEnum_eq]
  induction rem generalizing i h t out cs with
  | zero =>
    cases Paths.«FixedIxvmKey::fixed_tlimbs».obs (lookup_of_match code) ob with
    | n0 _ hr ht _ =>
      rw [hr, ht, List.drop_eq_nil_of_le (by omega)]
      exact SysDes.repList_nil_snoc _ _ _
    | other =>
      exact absurd StarkVerifier.natV_zero (by assumption)
  | succ rem ih =>
    cases Paths.«FixedIxvmKey::fixed_tlimbs».obs (lookup_of_match code) ob with
    | n0 eq => exact absurd eq (SysDes.natV_succ_ne_zero (by unfold Canon; omega))
    | other =>
      rename_i _ read convert hr ht inc dec tail _
      have hi : i < tl.toL.length := by omega
      obtain ⟨_, x, found, rfl⟩ := FixedMaps.read table (lt_trans hi size) read
      rw [List.getElem?_toArray, List.getElem?_eq_getElem hi] at found
      obtain rfl := Option.some.inj found
      have good : U64Ok tl.toL[i] := by
        simpa only [byteWord, U64Ok, decide_eq_true_eq] using
          List.all_eq_true.mp bytes _ (List.getElem_mem hi)
      obtain ⟨_, rfl⟩ := u64_from_fields conv convert
      rw [StarkVerifier.natV_add_one inc, SysDes.natV_sub_one dec] at tail
      have rest := ih (i := i + 1) (by omega) tail
      rw [hr, ht, List.drop_eq_getElem_cons hi]
      exact SysDes.repList_cons_snoc repU64_mono ⟨rfl, good⟩ rest

/-- The actual fixed verifier passes the decoded key's limb list to the
Fiat–Shamir challenger in an extension of the caller's heap. -/
theorem result (checked : check s tl = true)
    (ob : ObsFn s.world "FixedIxvmKey::fixed_tlimbs"
      [.field 0, natV tl.toL.length] h out t cs) :
    Heap.Extends h t ∧ RepU64List t tl out := by
  refine ⟨ob.heap_extends, ?_⟩
  rw [← StarkVerifier.natV_zero] at ob
  exact suffix checked (Nat.zero_add _) ob

/-- info: 'Refine.Aggr.FixedLimbs.u64_from_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u64_from_fields

/-- info: 'Refine.Aggr.FixedLimbs.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedLimbs
