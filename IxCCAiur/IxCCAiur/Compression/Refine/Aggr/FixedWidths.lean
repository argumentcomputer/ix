import IxCCAiur.Compression.Refine.Aggr.FixedTablePaths
import IxCCAiur.Compression.Refine.Aggr.FixedBatchCalls
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsWidths

/-! # Recovering the deduplicated fixed-key ROM widths from source observations -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedRom

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier MultiStarkSource.Transfer
open FixedDispatch

open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers : List String := ["StarkVerifier::field_in_list"]

/-- Check the recursive body and the call closure of its list membership test. -/
def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::system_rom_widths_fixed"
    FixedTable.Code.FixedIxvmKey.system_rom_widths_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

/-- The three circuit fields consumed by the fixed width scan. -/
def width (tbl : FlatIxvmTables) (row : Array Nat) : Option Nat :=
  Ix.Cert.Aggr.circuitMemsegWidthFixedModel tbl
    (row.getD 0 0) (row.getD 5 0) (row.getD 6 0)

/-- In the absent branch the width is never read. In the present branch
the recursive list test compares canonical natural numbers. -/
def WidthMatches (m : Option Nat) (found w : SourceValue F) : Prop :=
  match m with
  | none => found ≠ .field 1
  | some n => found = .field 1 ∧ w = natV n ∧ Canon n

/-- The remaining table and MEMSEG obligations for this scan. -/
structure Rows (s : Source F) (tbl : FlatIxvmTables) (cs : List (Call F)) : Prop where
  key : ∀ {i : Nat} {h h' c calls}, i < tbl.circuits.size → calls ⊆ cs →
    ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h c h' calls →
    ∃ row, tbl.circuits[i]? = some row ∧ row.size = 13 ∧ c = .tuple (row.toList.map natV)
  memseg : ∀ {i : Nat} {row : Array Nat} {h h' found w calls},
    tbl.circuits[i]? = some row → calls ⊆ cs →
    ObsFn s.world "FixedIxvmKey::circuit_memseg_width_fixed"
      [natV (row.getD 0 0), natV (row.getD 5 0), natV (row.getD 6 0)]
      h (.tuple [found, w]) h' calls →
    WidthMatches (width tbl row) found w

variable {s : Source F} {tbl : FlatIxvmTables} {cs : List (Call F)}

private theorem proj {row : Array Nat} {i : Nat} {v : SourceValue F}
    (hi : i < row.size)
    (obs : projectValue (.tuple (row.toList.map natV) : SourceValue F) i = .ok v) :
    v = natV (row.getD i 0) := by
  simp [projectValue, hi] at obs
  simpa [Array.getD_eq_getD_getElem?, hi] using obs.symm

private theorem rowResult (rows : Rows s tbl cs)
    {i : Nat} {c a b d found w : SourceValue F} {h t u : Heap F} {xs ys : List (Call F)}
    (ix : i < tbl.circuits.size)
    (k : ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h c t xs)
    (pa : projectValue c 0 = .ok a) (pb : projectValue c 5 = .ok b)
    (pd : projectValue c 6 = .ok d)
    (m : ObsFn s.world "FixedIxvmKey::circuit_memseg_width_fixed"
      [a, b, d] t (.tuple [found, w]) u ys) (subK : xs ⊆ cs) (subM : ys ⊆ cs) :
    ∃ row, tbl.circuits[i]? = some row ∧ WidthMatches (width tbl row) found w := by
  obtain ⟨row, eq, size, rfl⟩ := rows.key ix subK k
  rw [proj (by omega) pa, proj (by omega) pb, proj (by omega) pd] at m
  exact ⟨row, eq, rows.memseg eq subM m⟩

private theorem present {m : Option Nat} {w : SourceValue F}
    (hm : WidthMatches m (.field 1) w) :
    ∃ n, m = some n ∧ w = natV n ∧ Canon n := by
  cases m with
  | none => exact (hm rfl).elim
  | some n => exact ⟨n, rfl, hm.2⟩

private theorem absent {m : Option Nat} {f w : SourceValue F}
    (hm : WidthMatches m f w) (ne : f ≠ .field 1) : m = none := by
  cases m with
  | none => rfl
  | some n => exact (ne hm.1).elim

private theorem inList {n : Nat} {xs : NatList} {v r : SourceValue F} {h t : Heap F}
    (ok : check s = true) (canon : Canon n) (rep : RepNatList h xs v)
    (ob : ObsFn s.world "StarkVerifier::field_in_list" [v, natV n] h r t cs) :
    t = h ∧ (r = .field 1 ↔ natInList xs n = 1) := by
  have shared := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨e, rfl⟩ := field_in_list_refines _ canon rep
    (obs_of_sharedCalls shared (List.mem_append_left _ (by simp [helpers])) ob)
  refine ⟨e, ?_⟩
  have hb := natInList_le_one xs n
  rcases Nat.eq_zero_or_pos (natInList xs n) with z | hz
  · simp [z, natV]
  · rw [show natInList xs n = 1 by omega]
    simp [natV]

/-- Scan a suffix of the circuit table. Every recursive step uses that
same table row for the lookup and for MEMSEG recognition. Duplicate
widths are suppressed by the shared membership test on the computed tail. -/
theorem widthsFrom (ok : check s = true) (rows : Rows s tbl cs)
    (count : Canon tbl.circuits.size) (rem : Nat) :
    ∀ {i : Nat} {h h' : Heap F} {v : SourceValue F} {calls : List (Call F)},
      i + rem ≤ tbl.circuits.size → calls ⊆ cs →
      ObsFn s.world "FixedIxvmKey::system_rom_widths_fixed" [natV i, natV rem] h v h' calls →
      RepNatList h' (fixedRomWidthsFrom tbl i rem) v := by
  have code := lookup_of_match (Bool.and_eq_true_iff.mp ok).1
  induction rem with
  | zero =>
    intro i h h' v calls _ _ ob
    cases FixedTable.Paths.«FixedIxvmKey::system_rom_widths_fixed».obs code ob with
    | n0 _ e e' _ =>
      subst v h'
      simpa only [fixedRomWidthsFrom] using natL_store_nil h
    | other_n1_n1 | other_n1_other | other_other =>
      exact ((show natV 0 ≠ .field (0 : F) by assumption) (by simp [natV])).elim
  | succ n ih =>
    intro i h h' v calls bound sub ob
    have ix : i < tbl.circuits.size := by omega
    have next : i + 1 + n ≤ tbl.circuits.size := by omega
    cases FixedTable.Paths.«FixedIxvmKey::system_rom_widths_fixed».obs code ob with
    | n0 e =>
      exact (SysDes.natV_succ_ne_zero (lt_of_le_of_lt (by omega) count) e).elim
    | other_n1_n1 =>
      rename_i _ k pa pb pd m add sub1 recObs mem eq heap trace
      obtain ⟨row, atRow, seen⟩ := rowResult rows ix k pa pb pd m
        (fun x hx => sub (by rw [trace]; simp [hx])) (fun x hx => sub (by rw [trace]; simp [hx]))
      obtain ⟨w, hit, rfl, cw⟩ := present seen
      rw [natV_add_one add, SysDes.natV_sub_one sub1] at recObs
      have tail := ih next (fun x hx => sub (by rw [trace]; simp [hx])) recObs
      obtain ⟨rfl, yes⟩ := inList ok cw tail mem
      have hin := yes.mp rfl
      subst v h'
      simp only [width, Array.getD_eq_getD_getElem?] at hit
      simpa [fixedRomWidthsFrom, atRow, hit, hin] using tail
    | other_n1_other =>
      rename_i _ k pa pb pd m add sub1 recObs mem ne eq heap trace
      obtain ⟨row, atRow, seen⟩ := rowResult rows ix k pa pb pd m
        (fun x hx => sub (by rw [trace]; simp [hx])) (fun x hx => sub (by rw [trace]; simp [hx]))
      obtain ⟨w, hit, rfl, cw⟩ := present seen
      rw [natV_add_one add, SysDes.natV_sub_one sub1] at recObs
      have tail := ih next (fun x hx => sub (by rw [trace]; simp [hx])) recObs
      obtain ⟨rfl, yes⟩ := inList ok cw tail mem
      have hmiss := mt yes.mpr ne
      subst v h'
      simp only [width, Array.getD_eq_getD_getElem?] at hit
      simpa [fixedRomWidthsFrom, atRow, hit, hmiss] using natL_store_cons cw tail
    | other_other =>
      rename_i _ k pa pb pd m add sub1 recObs ne eq heap trace
      obtain ⟨row, atRow, seen⟩ := rowResult rows ix k pa pb pd m
        (fun x hx => sub (by rw [trace]; simp [hx])) (fun x hx => sub (by rw [trace]; simp [hx]))
      have hit := absent seen ne
      rw [natV_add_one add, SysDes.natV_sub_one sub1] at recObs
      have tail := ih next (fun x hx => sub (by rw [trace]; simp [hx])) recObs
      subst v h'
      simp only [width, Array.getD_eq_getD_getElem?] at hit
      simpa [fixedRomWidthsFrom, atRow, hit] using tail

/-- A fixed scan of the entire prepared table returns its model list. -/
theorem widths {h h' : Heap F} {out : SourceValue F}
    (ok : check s = true) (count : Canon tbl.circuits.size) (rows : Rows s tbl cs)
    (ob : ObsFn s.world "FixedIxvmKey::system_rom_widths_fixed"
      [.field 0, natV tbl.circuits.size] h out h' cs) :
    RepNatList h' (fixedRomWidths tbl) out := by
  apply widthsFrom ok rows count tbl.circuits.size (i := 0) (h := h)
    (by simp) (List.Subset.refl cs)
  simpa [natV] using ob

/-- info: 'Refine.Aggr.FixedRom.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms widths

end Refine.Aggr.FixedRom

/-! # Closure-width checks in the prepared fixed verifier

The circuit count comes from the populated program. Only its controller
body is shared with the empty template. The observed width scan supplies
the list used in both the membership loop and the pair-count bound. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedWidths

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure Refine.StarkVerifier
open Refine.ProofDes (headersL messagesL)
open Refine.Aggr.FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def roots : List String :=
  ["StarkVerifier::assert_closure_widths_loop", «Lists::length<ProofDeserialize::ShardHeader>»,
   «Lists::length<Field>», "UInt32::less_than_fields"]

private def shared (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (roots ++ reachable roots)

def check (s : Source F) (n : Nat) : Bool :=
  matchesFunction s "FixedIxvmKey::assert_closure_widths_ok_fixed"
    FixedTable.Code.FixedIxvmKey.assert_closure_widths_ok_fixed &&
  decide (n < 2 ^ 32) &&
  isLiteral (s.world.constant "FixedIxvmKey::CIRCUITS" (Aiur.Generic.Ty.subst [] .field)) (n : F) &&
  shared s

private theorem transfer {s : Source F} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : shared s = true) (mem : name ∈ roots)
    (obs : ObsFn s.world name args h r h' cs) : ObsFn W name args h r h' cs :=
  obs_of_sharedCalls ok (List.mem_append_left _ mem) obs

variable {s : Source F} {n : Nat} {hv mv r : SourceValue F} {h t : Heap F} {cs : List (Call F)}

theorem path (checked : check s n = true)
    (ob : ObsFn s.world "FixedIxvmKey::assert_closure_widths_ok_fixed" [hv, mv] h r t cs) :
    FixedTable.Paths.«FixedIxvmKey::assert_closure_widths_ok_fixed».Path (s := s) (count := (n : F))
      hv mv h r t cs := by
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨hfn, _⟩, lit⟩, _⟩ := checked
  exact FixedTable.Paths.«FixedIxvmKey::assert_closure_widths_ok_fixed».obs
    (eq_of_isLiteral lit) (lookup_of_match hfn) ob

/-- The actual width scan is a subtrace of this call. Identifying the
list it returned suffices for both parts of the message-width policy. -/
theorem result {H : ShardHeaderList} {M : BatchMessageList}
    (checked : check s n = true)
    (hh : Refine.RepShardHeaderList h H hv) (hm : Refine.RepBatchMessageList h M mv)
    (hmw : (messagesL M).length < 2 ^ 56)
    (ob : ObsFn s.world "FixedIxvmKey::assert_closure_widths_ok_fixed" [hv, mv] h r t cs) :
    ∃ w m wc, Heap.Extends h m ∧
      ObsFn s.world "FixedIxvmKey::system_rom_widths_fixed" [.field 0, natV n] h w m wc ∧
      wc ⊆ cs ∧ Heap.Extends m t ∧ r = .field 1 ∧
      ∀ ws, RepNatList m ws w → t = m ∧
        (assertClosureWidthsLoop M ws 0).fst = 1 ∧
        (assertClosureWidthsLoop M ws 0).snd ≤ shardHeaderListLen H * natListLen ws := by
  obtain ⟨w, m, wc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, scan, loop, lenh, lenw,
    hmul, hadd, lt, hlt, hr, rfl, trace⟩ := path checked ob
  have sh : shared s = true := (Bool.and_eq_true_iff.mp checked).2
  have ext := scan.heap_extends
  have ext' := ((loop.heap_extends.trans lenh.heap_extends).trans lenw.heap_extends).trans
    lt.heap_extends
  refine ⟨w, m, wc, ext, scan, fun x hx => by rw [trace]; simp [hx], ext', hr, ?_⟩
  intro ws hrw
  replace loop := transfer sh (by decide +kernel) loop
  replace lenh := transfer sh (by decide +kernel) lenh
  replace lenw := transfer sh (by decide +kernel) lenw
  replace lt := transfer sh (by decide +kernel) lt
  rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at loop
  obtain ⟨rfl, h1, rfl, hle⟩ := assert_closure_widths_loop_le _ M (le_refl _)
    (repMessages_mono ext (repMessages_iff_rep.2 hm)) hrw (by simp; rw [p_eq]; omega) loop
  rw [headerLength_name] at lenh
  obtain ⟨rfl, rfl⟩ := listLength_obs _ (repHeaders_mono ext (repHeaders_of_rep hh)) lenh
  rw [fieldLength_name] at lenw
  obtain ⟨rfl, rfl⟩ := listLength_obs _ hrw lenw
  rw [mul_field] at hmul
  cases hmul
  rw [add_field] at hadd
  cases hadd
  obtain ⟨_, _, rfl, he⟩ := less_than_fields lt.erase
  refine ⟨he, h1, ?_⟩
  have hs := flag_one hlt
  have hkc : Canon (assertClosureWidthsLoop M ws 0).snd :=
    canon_of_lt (by omega)
  rw [val_natCast hkc] at hs
  have e : ((headersL H).length : F) * ((ws.toL.length : Nat) : F) + 1 =
      (((headersL H).length * ws.toL.length + 1 : Nat) : F) := by simp
  rw [e, ZMod.val_natCast] at hs
  have hk := lt_of_lt_of_le hs (Nat.mod_le _ _)
  rw [shardHeaderListLen_eq, natListLen_toL]
  omega

/-- info: 'Refine.Aggr.FixedWidths.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms path

/-- info: 'Refine.Aggr.FixedWidths.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

/-- Inside a fixed batch, use its observed scan and no second width
invocation. The scan occurs between the batch's input and output heaps. -/
theorem of_steps {B : BatchProof} (checked : check s n = true)
    (ok : ProofDes.BatchProofOk 1 B) (steps : FixedBatch.Steps s B h t cs) :
    ∃ a w m wc, Heap.Extends h a ∧
      ObsFn s.world "FixedIxvmKey::system_rom_widths_fixed" [.field 0, natV n] a w m wc ∧
      wc ⊆ cs ∧ Heap.Extends m t ∧
      ∀ ws, RepNatList m ws w →
        (assertClosureWidthsLoop B.messages ws 0).fst ≠ 0 ∧
        (assertClosureWidthsLoop B.messages ws 0).snd ≤
          shardHeaderListLen B.headers * natListLen ws := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hh, hm, _, _, bounds, budget, widths, unseg, ch, acc, shards, zero, ext,
    _, _, sub, _⟩ := steps
  have start := bounds.heap_extends.trans budget.heap_extends
  obtain ⟨w, m, wc, _, scan, incl, endScan, _, policy⟩ := result checked
    (repShardHeaderList_mono start hh) (repBatchMessageList_mono start hm) ok.2.1.1 widths
  have finish := ((((unseg.heap_extends.trans ch.heap_extends).trans acc.heap_extends).trans
    shards.heap_extends).trans zero.heap_extends).trans ext
  refine ⟨_, w, m, wc, start, scan, fun _ hx => sub (incl hx), endScan.trans finish, ?_⟩
  intro ws rep
  obtain ⟨_, passed, count⟩ := policy ws rep
  exact ⟨by simp [passed], count⟩

/-- info: 'Refine.Aggr.FixedWidths.of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_steps

end Refine.Aggr.FixedWidths

/-! # Row charges in an observed fixed child verification

Check the controller against the prepared template, with the circuit count
read from the populated world. The representation of the returned weights
remains a separate obligation on the actual nested call.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedRows

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier
open Cryptix.CertiFRI.P3.Wire (Key)
open FixedDispatch (closureOf matchesFunction lookup_of_match)
open FixedTable.Code.FixedIxvmKey (assert_batch_bounds_fixed)

/-- Check both uses of the circuit count against one canonical natural. -/
def check (s : Source F) (n : Nat) : Bool :=
  matchesFunction s "FixedIxvmKey::assert_batch_bounds_fixed" assert_batch_bounds_fixed &&
    decide (n < p) &&
    isLiteral (s.world.constant "FixedIxvmKey::CIRCUITS" (Generic.Ty.subst [] .field)) (n : F)

variable {s : Source F} {n : Nat} {h h' : Heap F} {hv r : SourceValue F} {cs : List (Call F)}

/-- The controller checks lookups, obtains the weight list and passes it
to the shared accumulator with the input headers and a zero initial sum. -/
theorem steps (ok : check s n = true)
    (ob : ObsFn s.world "FixedIxvmKey::assert_batch_bounds_fixed" [hv] h r h' cs) :
    r = .field 1 ∧ Canon n ∧
    ∃ (m t : Heap F) (wv out : SourceValue F) (lc wc rc : List (Call F)),
      ObsFn s.world "FixedIxvmKey::lookups_ok_fixed" [.field 0, natV n] h (.field 1) m lc ∧
      ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [.field 0, natV n] m wv t wc ∧
      ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, natV 0] t out h' rc ∧
      lc ⊆ cs ∧ wc ⊆ cs ∧ rc ⊆ cs := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨hfn, size⟩, lit⟩ := ok
  have body := ObsFn.function_inv (s := s) (lookup_of_match hfn)
    (by simp [closureOf, assert_batch_bounds_fixed, ControlLower.hasControl]) ob
  simp only [closureOf, assert_batch_bounds_fixed] at body
  obtain ⟨_, _, _, _, _, assertion, wild, tail, rfl⟩ := body.letValue_inv
  obtain ⟨_, args, app⟩ := assertion.builtin_inv
  obtain ⟨_, _, m, _, _, rfl, lookup, nextArg, rfl⟩ := args.cons_inv
  obtain ⟨_, _, _, lc, la, checkCall, rfl⟩ := lookup.call_inv
  rw [instanceName_plain_some] at checkCall
  obtain ⟨_, _, _, _, _, rfl, zero, more, rfl⟩ := la.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := zero.literal_inv
  obtain ⟨_, _, _, _, _, rfl, count, last, rfl⟩ := more.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := count.global_literal_inv (eq_of_isLiteral lit)
  obtain ⟨rfl, rfl, rfl⟩ := last.nil_inv
  obtain ⟨_, _, _, _, _, rfl, one, last1, rfl⟩ := nextArg.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := one.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := last1.nil_inv
  obtain ⟨rfl, rfl⟩ := Builtin.assertEq_inv app
  obtain rfl := matchPattern_wildcard_inv wild
  obtain ⟨wv, t, _, _, _, weights, pat, wtail, rfl⟩ := tail.letValue_inv
  obtain ⟨_, _, _, wc, wa, weightCall, rfl⟩ := weights.call_inv
  rw [instanceName_plain_some] at weightCall
  obtain ⟨_, _, _, _, _, rfl, zero2, more2, rfl⟩ := wa.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := zero2.literal_inv
  obtain ⟨_, _, _, _, _, rfl, count2, last2, rfl⟩ := more2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := count2.global_literal_inv (eq_of_isLiteral lit)
  obtain ⟨rfl, rfl, rfl⟩ := last2.nil_inv
  obtain rfl := matchPattern_bind_inv pat
  obtain ⟨out, _, _, _, _, rows, pat2, ret, rfl⟩ := wtail.letValue_inv
  obtain ⟨_, _, _, rc, ra, rowCall, rfl⟩ := rows.call_inv
  rw [instanceName_plain_some] at rowCall
  obtain ⟨_, _, _, _, _, rfl, w, more3, rfl⟩ := ra.cons_inv
  obtain ⟨hw, rfl, rfl⟩ := w.var_inv
  cases hw
  obtain ⟨_, _, _, _, _, rfl, headers, more4, rfl⟩ := more3.cons_inv
  obtain ⟨hh, rfl, rfl⟩ := headers.var_inv
  cases hh
  obtain ⟨_, _, _, _, _, rfl, zero3, last3, rfl⟩ := more4.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := zero3.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := last3.nil_inv
  obtain rfl := matchPattern_bind_inv pat2
  obtain ⟨rfl, rfl, rfl⟩ := ret.literal_inv
  refine ⟨rfl, (show n < p from of_decide_eq_true size), _, _, _, _, lc, wc, rc,
    checkCall, weightCall, rowCall, ?_, ?_, ?_⟩ <;> intro x hx <;> simp [hx]

/-- info: 'Refine.Aggr.FixedRows.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms steps

variable {tbl : FlatIxvmTables} {kb : ByteArray} {k : Key} {ws : NatList}

/-- The observed weights are read in the heap passed to the accumulator.
The shared call then establishes the row check on the fixed charges
including ROM. -/
theorem rows {H : ShardHeaderList} (ok : check s n = true)
    (shared : FixedSource.check s = true) (key : FixedChild.keyChecks tbl kb k = true)
    (hw : fixedRowWeightsWithRom tbl = some ws)
    (headers : RepHeaders h H hv)
    (ob : ObsFn s.world "FixedIxvmKey::assert_batch_bounds_fixed" [hv] h r h' cs)
    (weights : ∀ {a b wv wc}, wc ⊆ cs →
      ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [.field 0, natV n] a wv b wc →
      RepNatList b ws wv) :
    batchRowsOk ws H 0 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, lookup, weight, acc, _, sub, _⟩ := steps ok ob
  have ext := lookup.heap_extends.trans weight.heap_extends
  simp only [FixedChild.keyChecks, Bool.and_eq_true] at key
  obtain ⟨⟨⟨⟨⟨hkey, _⟩, cover⟩, _⟩, _⟩, _⟩ := key
  simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true] at hkey
  exact (fixed_batch_rows_refines hkey.1.2 cover hw (weights sub weight)
    (repHeaders_mono ext headers) (FixedSource.transfer shared (by decide +kernel) acc)).2

/-- Specialize to the bounds call in the fixed verifier's execution. -/
theorem rows_of_steps {B : BatchProof} (ok : check s n = true)
    (shared : FixedSource.check s = true) (key : FixedChild.keyChecks tbl kb k = true)
    (hw : fixedRowWeightsWithRom tbl = some ws)
    (batch : FixedBatch.Steps s B h h' cs)
    (weights : ∀ {a b wv wc}, wc ⊆ cs →
      ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [.field 0, natV n] a wv b wc →
      RepNatList b ws wv) :
    batchRowsOk ws B.headers 0 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hh, _, _, _, bounds, _, _, _, _, _, _, _, _, sub, _⟩ := batch
  refine rows ok shared key hw (repHeaders_of_rep hh) bounds ?_
  intro a b wv wc subset ev
  exact weights (fun _ hx => sub (subset hx)) ev

/-- info: 'Refine.Aggr.FixedRows.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rows

/-- info: 'Refine.Aggr.FixedRows.rows_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rows_of_steps

end Refine.Aggr.FixedRows
