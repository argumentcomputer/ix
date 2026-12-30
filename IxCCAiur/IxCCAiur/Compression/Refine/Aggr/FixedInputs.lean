import IxCCAiur.Compression.Refine.Aggr.FixedLookup

/-! # Node inputs and multiplicity tests on the fixed key -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedInputs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey
open Refine.StarkVerifier
open FixedDispatch (matchesFunction lookup_of_match)
open Ix.Cert.Aggr (nodeIsMainCurFixedModel nodeIsNegMainCurFixedModel)
open MultiStarkSource.Transfer

def nodeOk : SysNodeData → Bool
  | .neg i | .sub i _ => decide (i < 2 ^ 32)
  | .var src off _ => decide (src < p) && decide (off < p)
  | _ => true

def check (s : Source F) (tbl : FlatIxvmTables) : Bool :=
  FixedLookup.check s tbl &&
  tbl.lookups.all (fun lk => decide (lk.multiplicity < 2 ^ 32)) && tbl.nodes.all nodeOk &&
  matchesFunction s "FixedIxvmKey::node_is_main_cur_fixed"
    FixedTable.Code.FixedIxvmKey.node_is_main_cur_fixed &&
  matchesFunction s "FixedIxvmKey::node_is_neg_main_cur_fixed"
    FixedTable.Code.FixedIxvmKey.node_is_neg_main_cur_fixed

variable {s : Source F} {tbl : FlatIxvmTables} {base i : Nat}
  {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}

theorem checked (ok : check s tbl = true) : FixedLookup.check s tbl = true := by
  simp only [check, Bool.and_eq_true] at ok
  exact ok.1.1.1.1

theorem mult {lk : LookupSpan} (ok : check s tbl = true) (hl : tbl.lookups[i]? = some lk) :
    lk.multiplicity < 2 ^ 32 := by
  simp only [check, Bool.and_eq_true] at ok
  exact of_decide_eq_true (Array.all_eq_true'.mp ok.1.1.1.2 _ (Array.mem_of_getElem? hl))

theorem node {nd : SysNodeData} (ok : check s tbl = true) (hn : tbl.nodes[i]? = some nd) :
    nodeOk nd = true := by
  simp only [check, Bool.and_eq_true] at ok
  exact Array.all_eq_true'.mp ok.1.1.2 _ (Array.mem_of_getElem? hn)

theorem read (ok : check s tbl = true) (hb : base < 2 ^ 32) (hi : i < 2 ^ 32)
    (ob : ObsFn s.world "FixedIxvmKey::key_node" [natV (base + i)] h out t cs) :
    ∃ nd, tbl.nodes[base + i]? = some nd ∧ out = sysNodeV (FixedNode.ofNode nd) := by
  have keys := checked ok
  simp only [FixedLookup.check, Bool.and_eq_true] at keys
  have bound : Canon (base + i) := by unfold Canon; rw [p_eq]; omega
  exact (FixedMaps.read keys.1.1.1.2 bound ob).2

private theorem zero {v : F} (ok : check s tbl = true)
    (ob : ObsFn s.world "Fields::is_zero" [.field v] h out t cs) :
    out = .field (if v = 0 then 1 else 0) := by
  have keys := checked ok
  simp only [FixedLookup.check, Bool.and_eq_true] at keys
  have ev := obs_of_sharedCalls keys.2 (List.mem_append_left _ (by exact List.mem_cons_self)) ob
  exact (fields_is_zero ev.erase).1

private theorem current (ok : check s tbl = true) (hb : base < 2 ^ 32) (hi : i < 2 ^ 32)
    (ob : ObsFn s.world "FixedIxvmKey::node_is_main_cur_fixed" [natV base, natV i] h out t cs) :
    out = natV (nodeIsMainCurFixedModel tbl base i) := by
  have code := ok
  simp only [check, Bool.and_eq_true] at code
  rcases FixedTable.Paths.«FixedIxvmKey::node_is_main_cur_fixed».obs (lookup_of_match code.1.2) ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, add, key, sub, src, off, prod, _⟩ |
    ⟨_, _, _, _, add, key, miss, rfl, _, _⟩
  · rw [SysDes.natV_add (a := base) (b := i) add] at key
    obtain ⟨nd, eq, rep⟩ := read ok hb hi key
    have small := node ok eq
    cases nd <;> simp [FixedNode.ofNode, sysNodeV] at rep
    rename_i a b idx
    obtain ⟨rfl, rfl, rfl⟩ := rep
    simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at small
    rw [sub_field] at sub
    cases sub
    rw [zero ok src, zero ok off, mul_field] at prod
    cases prod
    have ha : (a : F) = 1 ↔ a = 1 := by
      exact ⟨fun e => natCast_inj small.1 (lt_p_of_lt32 (by decide)) (by simpa using e),
        by rintro rfl; simp⟩
    have hb' : (b : F) = 0 ↔ b = 0 := by
      exact ⟨fun e => natCast_inj small.2 (lt_p_of_lt32 (by decide)) (by simpa using e),
        by rintro rfl; simp⟩
    simp only [nodeIsMainCurFixedModel, eq, sub_eq_zero, ha, hb']
    by_cases sa : a = 1 <;> by_cases sb : b = 0 <;> simp [natV, sa, sb]
  · rw [SysDes.natV_add (a := base) (b := i) add] at key
    obtain ⟨nd, eq, rfl⟩ := read ok hb hi key
    rw [nodeIsMainCurFixedModel, eq]
    cases nd <;> simp [natV]
    exact (miss _ rfl rfl).elim

theorem negative (ok : check s tbl = true) (hb : base < 2 ^ 32) (hi : i < 2 ^ 32)
    (ob : ObsFn s.world "FixedIxvmKey::node_is_neg_main_cur_fixed" [natV base, natV i] h out t cs) :
    out = natV (nodeIsNegMainCurFixedModel tbl base i) := by
  have code := ok
  simp only [check, Bool.and_eq_true] at code
  rcases FixedTable.Paths.«FixedIxvmKey::node_is_neg_main_cur_fixed».obs (lookup_of_match code.2) ob with
    ⟨_, _, _, _, _, add, key, main, _⟩ | ⟨_, _, _, _, add, key, miss, rfl, _, _⟩
  · rw [SysDes.natV_add (a := base) (b := i) add] at key
    obtain ⟨nd, eq, rep⟩ := read ok hb hi key
    have small := node ok eq
    cases nd <;> simp [FixedNode.ofNode, sysNodeV] at rep
    subst_vars
    rw [nodeIsNegMainCurFixedModel, eq]
    exact current ok hb (of_decide_eq_true small) main
  · rw [SysDes.natV_add (a := base) (b := i) add] at key
    obtain ⟨nd, eq, rfl⟩ := read ok hb hi key
    rw [nodeIsNegMainCurFixedModel, eq]
    cases nd <;> simp [natV]
    exact (miss _ rfl rfl).elim

def callCheck (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::lookup_is_call_pull_fixed"
    FixedTable.Code.FixedIxvmKey.lookup_is_call_pull_fixed

private def select (a : Option Nat) (n : Nat) : Nat :=
  match a with
  | none => 0
  | some c => if c == 1 || c == 2 then n else 0

private theorem model {lk : LookupSpan} {a : Nat} {nd : SysNodeData}
    (hl : tbl.lookups[i]? = some lk) (cnt : lk.argCount ≠ 0)
    (ha : tbl.ids[lk.argBase]? = some a) (hn : tbl.nodes[base + a]? = some nd) :
    Ix.Cert.Aggr.lookupIsCallPullFixedModel tbl base i = select (FixedLookup.payload nd)
      (nodeIsNegMainCurFixedModel tbl base lk.multiplicity) := by
  simp [Ix.Cert.Aggr.lookupIsCallPullFixedModel, hl, cnt, ha, hn]
  cases nd <;> simp [select, FixedLookup.payload]

private theorem flags {a : Option Nat} {n : Nat} {m t' : Heap F} {ds : List (Call F)}
    {x c d e u v total prod : SourceValue F}
    (ok : check s tbl = true) (can : ∀ k, a = some k → Canon k)
    (eq : (Value.tuple [x, c] : SourceValue F) = FixedScan.value a)
    (d1 : evalBinOp .sub c (.field 1) = .ok d) (z1 : ObsFn s.world "Fields::is_zero" [d] h u m cs)
    (d2 : evalBinOp .sub c (.field 2) = .ok e) (z2 : ObsFn s.world "Fields::is_zero" [e] m v t' ds)
    (sum : evalBinOp .add u v = .ok total) (mul : evalBinOp .mul (natV n) x = .ok prod)
    (result : evalBinOp .mul prod total = .ok out) :
    out = natV (select a n) := by
  cases a <;>
    simp only [FixedScan.value, Value.tuple.injEq, List.cons.injEq, and_true] at eq <;>
    obtain ⟨rfl, rfl⟩ := eq <;>
    rw [sub_field] at d1 d2 <;> cases d1 <;> cases d2 <;>
    rw [zero ok z1, zero ok z2, add_field] at sum <;> cases sum <;>
    rw [mul_field] at mul <;> cases mul <;>
    rw [mul_field] at result <;> cases result
  · simp [select, natV]
  rename_i k
  have h1 : (k : F) = 1 ↔ k = 1 := by
    exact ⟨fun q => natCast_inj (can k rfl) (lt_p_of_lt32 (by decide)) (by simpa using q),
      by rintro rfl; simp⟩
  have h2 : (k : F) = 2 ↔ k = 2 := by
    exact ⟨fun q => natCast_inj (can k rfl) (lt_p_of_lt32 (by decide)) (by simpa using q),
      by rintro rfl; simp⟩
  simp only [sub_eq_zero, h1, h2, select]
  by_cases f1 : k = 1 <;> by_cases f2 : k = 2 <;> first | omega | simp [f1, f2, natV]

/-- Resolve the call-pull bit by reading the actual channel constant
and checking that the multiplicity negates a current main column. -/
theorem pull (ok : check s tbl = true) (code : callCheck s = true)
    (hb : base < 2^32) (hi : Canon i)
    (ob : ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [natV base, natV i] h out t cs) :
    out = natV (Ix.Cert.Aggr.lookupIsCallPullFixedModel tbl base i) := by
  have keys := checked ok
  simp only [FixedLookup.check, Bool.and_eq_true] at keys
  have maps := keys.1.1.1.1.1
  unfold callCheck at code
  rcases FixedTable.Paths.«FixedIxvmKey::lookup_is_call_pull_fixed».obs (lookup_of_match code) ob with
    ⟨_, _, _, _, _, get, _, _, proj, rfl, _, _⟩ |
    ⟨_, _, _, mid, arg, count, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      get, pm, pa, pc, ne, idx, constant, neg, d1, z1, d2, z2, add, mul, _, prod, _⟩
  · obtain ⟨lk, hl, _, small, rfl⟩ := FixedMaps.lookup maps hi get
    change Except.ok (natV lk.argCount) = Except.ok (natV 0) at proj
    have cnt : lk.argCount = 0 :=
      natCast_inj (lt_p_of_lt32 small) (lt_p_of_lt32 (by decide)) (Value.field.inj (Except.ok.inj proj))
    simp [Ix.Cert.Aggr.lookupIsCallPullFixedModel, hl, cnt, natV]
  · obtain ⟨lk, hl, argOk, _, rfl⟩ := FixedMaps.lookup maps hi get
    have multEq : mid = natV lk.multiplicity := (Except.ok.inj pm).symm
    have argEq : arg = natV lk.argBase := (Except.ok.inj pa).symm
    have cntEq : count = natV lk.argCount := (Except.ok.inj pc).symm
    subst mid arg count
    have cnt : lk.argCount ≠ 0 := by intro eq; apply ne; simp [natV, eq]
    obtain ⟨a, ha, small, rfl⟩ := FixedMaps.index maps (lt_p_of_lt32 argOk) idx
    obtain ⟨nd, hn, ec⟩ := FixedLookup.node (checked ok) hb small constant
    rw [negative ok hb (mult ok hl) neg] at mul
    rw [model hl cnt ha hn]
    refine flags ok ?_ ec d1 z1 d2 z2 add mul prod
    intro k eq
    cases nd <;> simp [FixedLookup.payload] at eq
    subst k
    exact FixedLookup.constCanon (checked ok) hn

end Refine.Aggr.FixedInputs

/-! # The fixed circuit's count of CALL and ROM receive pulls

Each summand comes from the call at one lookup index. The scan uses
the field cursor from the actual execution throughout. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedPulls

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Ix.Cert.Aggr (lookupIsCallPullFixedModel circuitCallPullsFixedModel
  nodeIsMainCurFixedModel nodeIsNegMainCurFixedModel)
open Refine.Aggr.FixedDispatch (matchesFunction lookup_of_match)
open Refine.StarkVerifier

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::circuit_call_pulls_fixed"
    FixedTable.Code.FixedIxvmKey.circuit_call_pulls_fixed

/-- Each individual lookup can contribute at most one receive pull. -/
theorem bound (tbl : FlatIxvmTables) (base start rem : Nat) :
    circuitCallPullsFixedModel tbl base start rem ≤ rem := by
  induction rem generalizing start with
  | zero => simp [circuitCallPullsFixedModel]
  | succ rem ih =>
    have step : lookupIsCallPullFixedModel tbl base start ≤ 1 := by
      unfold lookupIsCallPullFixedModel
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> try decide
      unfold nodeIsNegMainCurFixedModel
      split <;> try decide
      unfold nodeIsMainCurFixedModel
      split <;> decide
    rw [circuitCallPullsFixedModel]
    have := ih (start + 1)
    omega

/-- The scan on the bounded interval returns its model sum. -/
theorem result {s : Source F} {tbl : FlatIxvmTables} {base start rem : Nat}
    {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}
    (checked : check s = true) (interval : Canon (start + rem))
    (lookup : ∀ {idx : Nat} {a b : Heap F} {r : SourceValue F} {calls : List (Call F)},
      Canon idx →
      ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [natV base, natV idx] a r b calls →
      r = natV (lookupIsCallPullFixedModel tbl base idx))
    (ob : ObsFn s.world "FixedIxvmKey::circuit_call_pulls_fixed"
      [natV base, natV start, natV rem] h out t cs) :
    out = natV (circuitCallPullsFixedModel tbl base start rem) := by
  unfold check at checked
  have fnLookup := lookup_of_match checked
  induction rem generalizing start h out cs with
  | zero =>
    cases FixedTable.Paths.«FixedIxvmKey::circuit_call_pulls_fixed».obs fnLookup ob with
    | n0 => simp [circuitCallPullsFixedModel, natV]; assumption
    | other => exact absurd natV_zero (by assumption)
  | succ rem ih =>
    have live : natV (rem + 1) ≠ (.field 0 : SourceValue F) :=
      SysDes.natV_succ_ne_zero (by unfold Canon at *; omega)
    have idx : Canon start := by unfold Canon at *; omega
    cases FixedTable.Paths.«FixedIxvmKey::circuit_call_pulls_fixed».obs fnLookup ob with
    | n0 => exact absurd (by assumption) live
    | other =>
      rename_i call inc dec nextCall add _
      rw [natV_add_one inc, SysDes.natV_sub_one dec] at nextCall
      rw [lookup idx call, ih (start := start + 1) (by unfold Canon at *; omega) nextCall] at add
      rw [circuitCallPullsFixedModel]
      exact SysDes.natV_add add

/-- info: 'Refine.Aggr.FixedPulls.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

/-- info: 'Refine.Aggr.FixedPulls.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound

end Refine.Aggr.FixedPulls
