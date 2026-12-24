import IxCCAiur.Compression.Refine.Aggr.FixedClaims
import Ix.Cert.MultiStarkSource.Obs.ExtDerive
import MultiStark.FixedIxvmKey

/-! # The prepared fixed controller

Quote the two aggregation overrides and two batch functions. Check their
lookup in the actual source separately, so no table contents are assumed when
deriving the observations of their calls.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedDispatch

open Aiur Aiur.Generic Aiur.Generic.Derive MultiStarkSource.Derive
open MultiStark (F)

def closureOf (f : Aiur.Generic.Function F) : SourceFunction F :=
  { types := [], params := f.params.map fun p => (p.1, p.2.toCore), body := f.body }

/-- ObsExt normally targets one closed source. Generalize its emitted
path lemmas over a prepared source and supply its function lookup explicitly.
The generated statements and proofs are elaborated together below. -/
private def adapt (input : String) (names : List String) : String := Id.run do
  let mut t := input.replace "MultiStarkSource.Aggregate.Obs" "Refine.Aggr.FixedDispatch.Paths"
  t := t.replace "open MultiStark (F)"
    "open MultiStark (F)\nopen MultiStarkSource.Aggregate.Obs\nvariable {s : Aiur.Generic.Source F}"
  for modName in ["Aggregation", "FixedIxvmKey"] do
    t := t.replace ("MultiStarkSource.Aggregate." ++ modName ++ ".")
      ("Refine.Aggr.FixedDispatch.Code." ++ modName ++ ".")
  t := t.replace "ObsFn W " "ObsFn s.world "
  t := t.replace "ObsExpr W " "ObsExpr s.world "
  t := t.replace "W.typed " "s.world.typed "
  -- Each generated path type has the source as an implicit parameter.
  for decl in (input.splitOn "inductive ").drop 1 do
    let some id := (decl.splitOn " ").head? | continue
    for initial in [" e", " x"] do
      t := t.replace (id ++ initial) (id ++ " (s := s)" ++ initial)
  for name in names do
    let f := "Refine.Aggr.FixedDispatch.Code." ++ name.replace "::" "."
    t := t.replace ("theorem «" ++ name ++ "».obs ")
      ("theorem «" ++ name ++ "».obs (lookup : s.program.sourceFunction? \"" ++ name ++
        "\" = some (Refine.Aggr.FixedDispatch.closureOf " ++ f ++ ")) ")
    t := t.replace ("(s := MultiStarkSource.Aggregate.source) " ++ f ++ ".lookup")
      "(s := s) lookup"
    t := t.replace ("simp [" ++ f ++ ", ControlLower.hasControl]") ("simp [closureOf, " ++ f ++ ", ControlLower.hasControl]")
    t := t.replace ("simp only [" ++ f ++ "] at d0") ("simp only [closureOf, " ++ f ++ "] at d0")
  return t

end Refine.Aggr.FixedDispatch

open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["Aggregation::aggr_child_check_env_digest", "Aggregation::aggr_verify_child_fixed",
    "FixedIxvmKey::verify_batch_at_fixed", "FixedIxvmKey::verify_batch_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed functions"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedDispatch.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed paths"
  elabText "fixed controller paths" (Refine.Aggr.FixedDispatch.adapt (extText names run) names)

namespace Refine.Aggr.FixedDispatch

open Aiur.Generic
open MultiStark (F)

/-- Match the parameters, type instantiation and body in the actual source
lookup. The fixed verifier still reads the populated tables at execution. -/
def matchesFunction (s : Source F) (name : String) (f : Aiur.Generic.Function F) : Bool :=
  match s.program.sourceFunction? name with
  | none => false
  | some g =>
    let expected := closureOf f
    decide (g.types = expected.types) && decide (g.params = expected.params) &&
      g.body == expected.body

theorem lookup_of_match {s : Source F} {name : String} {f : Aiur.Generic.Function F}
    (ok : matchesFunction s name f = true) :
    s.program.sourceFunction? name = some (closureOf f) := by
  unfold matchesFunction at ok
  split at ok
  · contradiction
  rename_i g he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨ht, hp⟩, hb⟩ := ok
  rw [he]
  cases g
  simp only [closureOf] at ht hp hb ⊢
  subst_vars
  rfl

/-- The checks distinguish the fixed and generic controllers, even if
the generic program happens to contain the same helper names. -/
def check (s : Source F) : Bool :=
  matchesFunction s "Aggregation::aggr_child_check_env_digest"
    Code.Aggregation.aggr_child_check_env_digest &&
  matchesFunction s "Aggregation::aggr_verify_child_fixed"
    Code.Aggregation.aggr_verify_child_fixed

theorem lookups {s : Source F} (ok : check s = true) :
    s.program.sourceFunction? "Aggregation::aggr_child_check_env_digest" =
      some (closureOf Code.Aggregation.aggr_child_check_env_digest) ∧
    s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" =
      some (closureOf Code.Aggregation.aggr_verify_child_fixed) := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨lookup_of_match a, lookup_of_match b⟩

/-- info: 'Refine.Aggr.FixedDispatch.lookups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lookups

end Refine.Aggr.FixedDispatch

namespace Refine.Aggr.FixedDispatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure WireBridge Refine.Lenient Refine.StarkVerifier
open AggregatePure CompressWrapSpec RecursionEntryPure
open Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrExecution (ChildResult)
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract

/-- A recursive dispatch supplies its own loader, verifier and claim projections.
Restrict both trace bounds to the calls actually made by this dispatch. -/
theorem recursive {s : Source F} {ap : AllowedParams} {ad : Digest32Words}
    {key out : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (code : check s = true)
    (shared : FixedSource.check s = true) (claims : FixedClaims.check s = true)
    (canon : WordsCanon ap.selfVkDigest) (idx : Canon ap.aggrIdx) (adOk : WordsCanon ad)
    (obs : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 1, key, wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest,
        natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] h out h' cs)
    (args : FieldArgsBounded cs callBound) (sample : SampleBound 64 cs) :
    ∃ digest, out = wordsV digest ∧ WordsCanon digest ∧
      ∃ kb cb pb : ByteArray, keyDigest kb.data.toList = ap.selfVkDigest ∧ cb.size = 160 ∧
      BoundClaim ap.aggrIdx (kb, cb, pb) ad digest ∧
      aggrVerifyChildBytes 1 ap.ixvmVkDigest ap.selfVkDigest
        (ofUInt8List kb.data.toList) (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1 ∧
      (kb.size < 2 ^ 40 → pb.size < 2 ^ 40 → ChildResult ap ad (kb, cb, pb)) := by
  have nonzero : (Value.field 1 : SourceValue F) ≠ .field 0 :=
    fun eq => one_ne_zero (Value.field.inj eq)
  cases Paths.«Aggregation::aggr_child_check_env_digest».obs (lookups code).1 obs with
  | n0 => exact (nonzero (by assumption)).elim
  | other v m segCalls cv n chCalls lenV a ls entryV b entryCalls unit e assertCalls
      allowed d digestCalls outCalls seg channel chEq _ len lenEq entry idxEq read compare output trace =>
    subst cv lenV entryV
    cases seg with
    | n0 => exact (nonzero (by assumption)).elim
    | other sys mid loadCalls onlyCalls r child childCalls _ load verify one segTrace =>
      have loads : loadCalls ⊆ cs := by
        intro x hx
        rw [trace, segTrace]
        simp [hx]
      have calls : childCalls ⊆ cs := by
        intro x hx
        rw [trace, segTrace]
        simp [hx]
      exact FixedClaims.recursive shared claims canon idx adOk load verify one channel
        len entry read compare output (args.mono loads) (args.mono calls)
        (sample.mono fun _ hx => calls hx)

/-- info: 'Refine.Aggr.FixedDispatch.recursive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursive

end Refine.Aggr.FixedDispatch

namespace Refine.Aggr.FixedDispatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure WireBridge Refine.Lenient Refine.StarkVerifier
open Refine.SysDes (readClaimsLax)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource
open private nil_of_load from IxCCAiur.Compression.Refine.Aggr.FixedVerifier

private def leafHelpers : List String :=
  ["StarkIO::read_byte_stream", "StarkVerifier::read_claims"]

/-- The fixed child uses the ordinary byte and claim readers. -/
def checkLeaf (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (leafHelpers ++ reachable leafHelpers)

variable {s : Source F} {dv key r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}

private theorem transferLeaf {name : String} {args : List (SourceValue F)}
    (shared : checkLeaf s = true) (mem : name ∈ leafHelpers)
    (ob : ObsFn s.world name args h r h' cs) : ObsFn W name args h r h' cs :=
  obs_of_sharedCalls shared (List.mem_append_left _ mem) ob

/-- The digest assertion and final fixed batch call occur in this order
in the same child execution. Its proof location comes from the hint.
The represented claims are already present at the start of the batch call. -/
def BatchObs (s : Source F) (dv : SourceValue F) (cb : ByteArray) (r : SourceValue F)
    (h h' : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (u : SourceValue F) (a m : Heap F) (i n : F) (ds readers bs : List (Call F)),
    ObsFn s.world "FixedIxvmKey::assert_vk_digest" [dv] h u a ds ∧
    Heap.Extends a m ∧
    RepU64ListList m (readClaimsLax (ofBytes cb.data.toList)).val r ∧
    ObsFn s.world "FixedIxvmKey::verify_batch_at_fixed" [.field i, .field n, r]
      m (.field 1) h' bs ∧
    FieldArgsBounded bs callBound ∧ bs ⊆ cs ∧
    cs = ⟨"FixedIxvmKey::assert_vk_digest", [dv], h⟩ :: (ds ++ readers ++
      ⟨"FixedIxvmKey::verify_batch_at_fixed", [.field i, .field n, r], m⟩ :: bs)

/-- Extract the claim stream and the observed verifier call from the
fixed controller. A successful end-of-stream match excludes trailing bytes. -/
theorem verify_child_fixed
    (lookup : s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" =
      some (closureOf Code.Aggregation.aggr_verify_child_fixed))
    (shared : checkLeaf s = true)
    (ob : ObsFn s.world "Aggregation::aggr_verify_child_fixed" [dv, key] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
      (readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      RepU64ListList h' (readClaimsLax (ofBytes cb.data.toList)).val r ∧
      BatchObs s dv cb r h h' cs := by
  rcases Paths.«Aggregation::aggr_verify_child_fixed».obs lookup ob with
    ⟨u, a, ds, k1, idx, len, k2, ci, cn, v, b, ss, m, rs, claims, rest, z, d, bs,
      digest, ty, pair, _, _, stream, read, ld, batch, rfl, rfl, rfl, rfl⟩
  simp only [Generic.Ty.subst, Generic.Ty.toCore, List.map_cons, List.map_nil] at ty
  obtain ⟨i, n, he⟩ := Refine.Outer.hint_pair_fields (w := s) ty
  have eq := he.symm.trans pair
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨ext₁, l, size, bytes⟩ := Refine.Outer.read_byte_stream_bounded
    (transferLeaf shared (by decide +kernel) stream) (hb.mono fun x hx => by simp [hx])
  obtain ⟨ext₂, ok, _, _, hv, row, tail⟩ :=
    read_claims_refines_lax (transferLeaf shared (by decide +kernel) read)
      (show RepBytes b (ofBytes l) v from ⟨l, rfl, bytes⟩)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  have stop := nil_of_load tail ld
  let cb : ByteArray := ⟨l.toArray⟩
  have hsize : cb.size = l.length := by simp [cb, ByteArray.size]
  have heq : cb.data.toList = l := by simp [cb]
  refine ⟨cb, hsize ▸ size, by rw [heq]; exact ok, by rw [heq]; exact stop,
    by rw [heq]; exact repU64ListList_mono batch.heap_extends row, u, a, m, i, n, ds,
    ⟨"StarkIO::read_byte_stream", [.field 2, ci, cn], a⟩ ::
      (ss ++ ⟨"StarkVerifier::read_claims", [v], b⟩ :: rs), bs, digest, ext₁.trans ext₂,
    by rw [heq]; exact row, batch, hb.mono fun x hx => by simp [hx], ?_, ?_⟩
  · intro x hx
    simp [hx]
  · simp only [List.append_assoc, List.cons_append]

/-- info: 'Refine.Aggr.FixedDispatch.verify_child_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_fixed

open AggregatePure
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)

/-- Kind zero proves the leaf's public claim check and links the exact same
claim stream to a successful fixed batch call. The observed batch still
requires its own refinement to yield the pinned verifier's result. -/
theorem leaf {idx : Nat} {da ai ad out : SourceValue F}
    (code : check s = true)
    (shared : checkLeaf s = true) (claims : FixedClaims.check s = true)
    (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs)
    (hb : FieldArgsBounded cs callBound) :
    ∃ (cb : ByteArray) (c : U64List) (r : SourceValue F) (m : Heap F) (child : List (Call F)),
      cb.size = 96 ∧ checkClaim idx cb = true ∧
      FixedChild.claims cb = .cons c .nil ∧ u64ListLen c = 10 ∧
      out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) ∧
      (readClaims (ofBytes cb.data.toList)).ok = 1 ∧
      RepU64ListList m (.cons c .nil) r ∧
      Heap.Extends m h' ∧ child ⊆ cs ∧ BatchObs s dv cb r h m child := by
  obtain ⟨lookup, childLookup⟩ := lookups code
  rcases Paths.«Aggregation::aggr_child_check_env_digest».obs lookup ob with
    ⟨v, m₁, first, _, m₂, _, _, m₃, _, _, m₄, _, _, seg, channel, rfl, _, len, rfl,
      entry, rfl, output, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, no, _⟩
  · rcases seg with ⟨_, r, m, child, _, verify, one, rfl⟩ | ⟨_, _, _, _, _, _, _, no, _⟩
    · obtain ⟨cb, size, ok, rest, rows, batch⟩ :=
        verify_child_fixed childLookup shared verify (hb.mono fun x hx => by simp [hx])
      obtain ⟨size', check, c, oneRow, width, digest, canon⟩ :=
        FixedClaims.leaf claims index size ok rest rows one channel len entry output
      have strict := Refine.SysDes.readClaims_of_lax ok rest (by
        simpa only [Array.length_toList, ByteArray.size] using
          (show cb.size < 2 ^ 35 by omega))
      rw [← strict] at rows ok
      unfold FixedChild.claims at oneRow
      rw [oneRow] at rows
      exact ⟨cb, c, r, m, child, size', check, oneRow, width, digest, canon, ok, rows,
        one.heap_extends.trans (channel.heap_extends.trans (len.heap_extends.trans
          (entry.heap_extends.trans output.heap_extends))), fun x hx => by simp [hx], batch⟩
    · exact False.elim (no rfl)
  · exact False.elim (no rfl)

/-- info: 'Refine.Aggr.FixedDispatch.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf

end Refine.Aggr.FixedDispatch
