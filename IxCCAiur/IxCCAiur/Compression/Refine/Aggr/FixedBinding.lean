import IxCCAiur.Compression.Refine.Aggr.FixedPair

/-! # Binding, catalog, dynamic and evaluation dispatches in the prepared verifier -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 240000000

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics MultiStark in
def Refine.Aggr.FixedBinding.one (s : Source F) : Option (SourceValue F) :=
  constValue s.world 8 (.global "UInt64::ONE" (some (.array .field 8)))

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["Aggregation::aggr_discharge_binding", "Aggregation::aggr_cross_binding",
    "Aggregation::aggr_catalog_join", "Aggregation::aggr_verify_bridge_cert",
    "Aggregation::aggr_dynamic_link", "Aggregation::aggr_discharge_eval"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed aggregation shape function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedBinding.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  for name in names do
    let _ : Target MultiStark.F := extTarget [name]
    let run := ObsExt.run nt src (· == name)
    unless run.derived.size == 1 do throwError "missing paths {repr run.skipped}"
    let paths := (adapt (extText [name] run) [name]).replace
      "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedBinding."
    let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
      "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
    let paths := paths.replace "Refine.Aggr.FixedBinding.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
    let paths ← if name == "Aggregation::aggr_dynamic_link" || name == "Aggregation::aggr_discharge_eval" then do
      let head :: rest := paths.splitOn ".global_value_inv Names." | throwError "missing global"
      unless rest.length == 1 do throwError "expected one global"
      let paths := head ++ ".global_value_inv oneOk\n" ++
        String.intercalate "\n" (((rest.headD "").splitOn "\n").drop 1)
      pure (paths.replace ".obs (lookup :" (".obs (oneOk : Refine.Aggr.FixedBinding.one s = some (.tuple " ++
        "[.field 1,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0])) (lookup :"))
    else pure paths
    elabText "fixed binding paths" paths

namespace Refine.Aggr.FixedBinding

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Aggr.B2M16 (b2m16KeyDigest pack_hash_b2m16_spec)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers : List String :=
  ["Aggregation::aggr_load_preimage", "Aggregation::aggr_catalog_part",
   "StarkIO::read_byte_stream", "B2M16::hash", "B2M16::pack_digest"]

def check (s : Source F) : Bool :=
  matchesFunction s "Aggregation::aggr_discharge_binding" Code.Aggregation.aggr_discharge_binding &&
  matchesFunction s "Aggregation::aggr_cross_binding" Code.Aggregation.aggr_cross_binding &&
  matchesFunction s "Aggregation::aggr_catalog_join" Code.Aggregation.aggr_catalog_join &&
  matchesFunction s "Aggregation::aggr_dynamic_link" Code.Aggregation.aggr_dynamic_link &&
  matchesFunction s "Aggregation::aggr_verify_bridge_cert" Code.Aggregation.aggr_verify_bridge_cert &&
  matchesFunction s "Aggregation::aggr_discharge_eval" Code.Aggregation.aggr_discharge_eval &&
  decide (one s = some (.tuple [.field 1, .field 0, .field 0, .field 0,
    .field 0, .field 0, .field 0, .field 0])) &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

variable {s : Source F} {kind dv da vi ai ad od r : SourceValue F}
  {h t : Heap F} {cs : List (Call F)}

private theorem move {name : String} {args : List (SourceValue F)}
    (ok : check s = true) (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn W name args h r t cs :=
  obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ mem) ob

private theorem output {idx len b d packed : SourceValue F} {m n : Heap F} {ch cp : List (Call F)}
    (ok : check s = true)
    (read : ObsFn s.world "StarkIO::read_byte_stream" [.field 2, idx, len] h b m cs)
    (hash : ObsFn s.world "B2M16::hash" [b] m d n ch)
    (pack : ObsFn s.world "B2M16::pack_digest" [d] n packed t cp)
    (eq : packed = od) (bound : FieldArgsBounded cs callBound) :
    ∃ o : List UInt8, od = wordsV (b2m16KeyDigest o) ∧ Stream t o b := by
  obtain ⟨_, o, len, st⟩ := Refine.Outer.read_byte_stream_bounded (move ok read (by decide +kernel)) bound
  obtain ⟨ext, digest⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt len (by decide)) st
    (move ok hash (by decide +kernel)) (move ok pack (by decide +kernel))
  exact ⟨o, eq.symm.trans digest, stream_mono ext st⟩

private theorem bit {k x y : SourceValue F}
    (sub : evalBinOp .sub k (.field 1) = .ok x)
    (mul : evalBinOp .mul k x = .ok y) (eq : y = .field 0) :
    ∃ b : Bool, k = .field (if b then 1 else 0) := by
  cases k <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at sub
  subst x y
  simp only [evalBinOp, Except.ok.injEq, Value.field.injEq, mul_eq_zero, sub_eq_zero] at mul
  rcases mul with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Two observed dispatches in the same prepared source, with their checked
claim preimages and the parent's checked output preimage. -/
def Two (s : Source F) (lk rk dv da vi ai ad od : SourceValue F) (h : Heap F)
    (cs : List (Call F)) : Prop :=
  ∃ l r o : List UInt8, ∃ m n cl cr,
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [lk, .field 0, dv, da, vi, ai, ad] h (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [rk, .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o)

set_option hygiene false in
local macro "trace_part" : tactic => `(tactic| (
  intro x hx
  rw [trace]
  repeat first
    | exact hx
    | apply List.mem_cons_of_mem
    | exact List.mem_append_left _ hx
    | apply List.mem_append_right))

private theorem memberBytes {d : SourceValue F}
    (ob : ObsFn W "Aggregation::aggr_catalog_part" [d] h r t cs)
    (bound : FieldArgsBounded cs callBound) : ∃ l : List UInt8, d = wordsV (b2m16KeyDigest l) := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_catalog_part».obs ob with
  | n229 =>
    rename_i load _ _ _ _ _ _ _ _ _ _ _ _ _ trace
    obtain ⟨l, _, e⟩ := FixedPair.preimage load (bound.mono (by trace_part))
    exact ⟨l, e⟩
  | other =>
    rename_i load _ _ _ _ _ trace
    obtain ⟨l, _, e⟩ := FixedPair.preimage load (bound.mono (by trace_part))
    exact ⟨l, e⟩

set_option hygiene false in
local macro "two_parts" : tactic => `(tactic| (
  obtain ⟨l, _, dl⟩ := FixedPair.preimage (move ok loadL (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨r, _, dr⟩ := FixedPair.preimage (move ok loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨o, dout, _⟩ := output ok readO hash pack eqO (bound.mono (by trace_part))
  rw [dl] at left
  rw [dr] at right
  first
    | exact ⟨l, r, o, _, _, _, _, left, right, by trace_part, by trace_part, dout⟩
    | exact ⟨_, l, r, o, _, _, _, _, left, right, by trace_part, by trace_part, dout⟩))

theorem discharge (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_discharge_binding"
      [kind, dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    Two s kind (.field 0) dv da vi ai ad od h cs := by
  have code := ok
  simp only [check, Bool.and_eq_true, and_assoc] at code
  cases Paths.«Aggregation::aggr_discharge_binding».obs (lookup_of_match code.1) ob
  rename_i left right loadL _ _ loadR _ _ _ _ _ _ _ readO hash pack eqO _ _ _ _ _ _ _ _ trace
  two_parts

theorem cross (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_cross_binding"
      [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    Two s (.field 1) (.field 1) dv da vi ai ad od h cs := by
  have code := ok
  simp only [check, Bool.and_eq_true, and_assoc] at code
  cases Paths.«Aggregation::aggr_cross_binding».obs (lookup_of_match code.2.1) ob
  rename_i left right loadL _ loadR _ _ _ _ _ _ _ readO hash pack eqO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ trace
  two_parts

theorem catalog (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_catalog_join"
      [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    Two s (.field 1) (.field 1) dv da vi ai ad od h cs := by
  have code := ok
  simp only [check, Bool.and_eq_true, and_assoc] at code
  cases Paths.«Aggregation::aggr_catalog_join».obs (lookup_of_match code.2.2.1) ob
  rename_i left right loadL loadR _ _ readO hash pack eqO _ _ _ _ _ trace
  obtain ⟨l, dl⟩ := memberBytes (move ok loadL (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨y, dr⟩ := memberBytes (move ok loadR (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨o, dout, _⟩ := output ok readO hash pack eqO (bound.mono (by trace_part))
  rw [dl] at left
  rw [dr] at right
  exact ⟨l, y, o, _, _, _, _, left, right, by trace_part, by trace_part, dout⟩

theorem eval (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    ∃ l r : Bool, ∃ u, Heap.Extends h u ∧ Two s (.field (if l then 1 else 0)) (.field (if r then 1 else 0))
      dv da vi ai ad od u cs := by
  have code := ok
  simp only [check, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at code
  obtain ⟨_, _, _, _, _, functionOk, oneOk, _⟩ := code
  cases Paths.«Aggregation::aggr_discharge_eval».obs oneOk (lookup_of_match functionOk) ob with
  | n228 =>
    rename_i rkb rb0 rb1 _ tf0 tf1 subL mulL eqL subR mulR eqR left right loadL _ _ _
      readO hash pack eqO _ _ _ _ _ _ _ _ _ _ _ _ _ _ loadR
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace
    obtain ⟨b, rfl⟩ := bit subL mulL eqL
    obtain ⟨c, rfl⟩ := bit subR mulR eqR
    refine ⟨b, c, _,
      rkb.heap_extends.trans (rb0.heap_extends.trans (rb1.heap_extends.trans
        (tf0.heap_extends.trans tf1.heap_extends))), ?_⟩
    two_parts
  | n232 =>
    rename_i rkb rb0 rb1 _ tf0 tf1 subL mulL eqL subR mulR eqR left right loadL _ _ _
      readO hash pack eqO _ _ _ _ _ _ _ _ _ _ _ _ _ _ loadR
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace
    obtain ⟨b, rfl⟩ := bit subL mulL eqL
    obtain ⟨c, rfl⟩ := bit subR mulR eqR
    refine ⟨b, c, _,
      rkb.heap_extends.trans (rb0.heap_extends.trans (rb1.heap_extends.trans
        (tf0.heap_extends.trans tf1.heap_extends))), ?_⟩
    two_parts

/-- A bridge certificate is proved in slot one, with kind selected by a
checked bit from the witness. -/
def Bridge (s : Source F) (dv da vi ai ad : SourceValue F) (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (b : Bool) (l : List UInt8) (m n : Heap F) (calls : List (Call F)),
    Heap.Extends h m ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field (if b then 1 else 0), .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest l)) n calls ∧
    calls ⊆ cs

theorem bridge {spec binding cert : SourceValue F} (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_verify_bridge_cert"
      [spec, binding, cert, dv, da, vi, ai, ad] h r t cs)
    (bound : FieldArgsBounded cs callBound) : Bridge s dv da vi ai ad h cs := by
  have code := ok
  simp only [check, Bool.and_eq_true, and_assoc] at code
  cases Paths.«Aggregation::aggr_verify_bridge_cert».obs (lookup_of_match code.2.2.2.2.1) ob with
  | n228 =>
    rename_i rkb rb0 _ tf0 sub mul eq child load
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace
    obtain ⟨b, rfl⟩ := bit sub mul eq
    obtain ⟨l, _, digest⟩ := FixedPair.preimage (move ok load (by decide +kernel))
      (bound.mono (by trace_part))
    rw [digest] at child
    exact ⟨b, l, _, _, _,
      rkb.heap_extends.trans (rb0.heap_extends.trans tf0.heap_extends), child, by trace_part⟩
  | n229 =>
    rename_i rkb rb0 _ tf0 sub mul eq child load
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace
    obtain ⟨b, rfl⟩ := bit sub mul eq
    obtain ⟨l, _, digest⟩ := FixedPair.preimage (move ok load (by decide +kernel))
      (bound.mono (by trace_part))
    rw [digest] at child
    exact ⟨b, l, _, _, _,
      rkb.heap_extends.trans (rb0.heap_extends.trans tf0.heap_extends), child, by trace_part⟩

/-- Dynamic links verify the external proof in slot zero. The output
determines whether slot one must provide a bridge certificate. -/
def Dynamic (s : Source F) (dv da vi ai ad od : SourceValue F) (h : Heap F)
    (cs : List (Call F)) : Prop :=
  ∃ (o : List UInt8) (sys claim : SourceValue F) (m n : Heap F) (external : List (Call F)),
    od = wordsV (b2m16KeyDigest o) ∧ ObsFn s.world "Aggregation::aggr_verify_child"
      [sys, .field 0] m claim n external ∧ external ⊆ cs ∧
    ∃ u v b vk entry ins outs opt calls, Stream u o b ∧
      ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
        (.tuple [vk, entry, ins, outs, opt]) v calls ∧ calls ⊆ cs ∧
      (opt = .construct "Aggregation::AggrOptBridge" "NoBridge" [] ∨
        ((∃ spec binding target codec cert,
          opt = .construct "Aggregation::AggrOptBridge" "SomeBridge"
            [spec, binding, target, codec, cert]) ∧ Bridge s dv da vi ai ad h cs))

theorem dynamic (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) : Dynamic s dv da vi ai ad od h cs := by
  have code := ok
  simp only [check, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at code
  obtain ⟨_, _, _, functionOk, _, _, oneOk, _⟩ := code
  cases Paths.«Aggregation::aggr_dynamic_link».obs oneOk (lookup_of_match functionOk) ob with
  | NoBridge =>
    rename_i external _ _ _ readO hash pack eqO parse _ _ _ _ _ _ _ _ _ trace
    obtain ⟨o, dout, st⟩ := output ok readO hash pack eqO (bound.mono (by trace_part))
    refine ⟨o, _, _, _, _, _, dout, external, by trace_part, _, _, _, _, _, _, _, _, _,
      st, parse, by trace_part, ?_⟩
    exact Or.inl rfl
  | SomeBridge =>
    rename_i e1 e2 e3 _ e4 external e5 _ _ readO hash pack eqO parse
      e6 _ hm1 hm2 e7 e8 _ e9 cert trace
    obtain ⟨o, dout, st⟩ := output ok readO hash pack eqO (bound.mono (by trace_part))
    refine ⟨o, _, _, _, _, _, dout, external, by trace_part, _, _, _, _, _, _, _, _, _,
      st, parse, by trace_part, ?_⟩
    refine Or.inr ⟨⟨_, _, _, _, _, rfl⟩, ?_⟩
    obtain ⟨b, l, m, n, calls, extC, child, part⟩ := bridge ok cert (bound.mono (by trace_part))
    subst hm1 hm2
    have extToCert : Heap.Extends h _ :=
      e1.heap_extends.trans <| e2.heap_extends.trans <| e3.heap_extends.trans <|
      e4.heap_extends.trans <| external.heap_extends.trans <| e5.heap_extends.trans <|
      readO.heap_extends.trans <| hash.heap_extends.trans <| pack.heap_extends.trans <|
      parse.heap_extends.trans <| e6.heap_extends.trans <| e7.heap_extends.trans <|
      (Heap.Extends.snoc _ _).trans <| (Heap.Extends.snoc _ _).trans <|
      e8.heap_extends.trans e9.heap_extends
    exact ⟨b, l, m, n, calls, extToCert.trans extC, child, List.Subset.trans part (by trace_part)⟩

/-- info: 'Refine.Aggr.FixedBinding.discharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discharge

/-- info: 'Refine.Aggr.FixedBinding.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cross

/-- info: 'Refine.Aggr.FixedBinding.catalog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catalog

/-- info: 'Refine.Aggr.FixedBinding.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval

/-- info: 'Refine.Aggr.FixedBinding.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridge

/-- info: 'Refine.Aggr.FixedBinding.dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dynamic

end Refine.Aggr.FixedBinding
