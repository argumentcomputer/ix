import IxCCAiur.Compression.Refine.Aggr.FixedTablePaths
import IxCCAiur.Compression.Refine.Aggr.FixedBatchCalls
import IxCCAiur.Compression.Refine.Aggr.FixedMaps

/-! # The constant-node projection in the fixed verifier

The caller supplies the result of the table access at the observed
field index. The match below interprets the returned tagged node.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedNode

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables SysNodeData)
open StarkWire
open FixedDispatch (closureOf matchesFunction lookup_of_match)

/-- Table data translated to the constructors of the wire model. -/
def ofNode : SysNodeData → SysNode
  | .const n => .const n
  | .var s o c => .var s o c
  | .publicInput i => .pub i
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

def result : SysNodeData → SourceValue F
  | .const n => .tuple [.field 1, natV n]
  | _ => .tuple [.field 0, .field 0]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::node_const_opt_fixed" FixedTable.Code.FixedIxvmKey.node_const_opt_fixed

private theorem enumName :
    constructorName [] (.named "SystemDeserialize::SysNode" []) = "SystemDeserialize::SysNode" := by
  simp [constructorName, Generic.Ty.toCore, Instance.symbol]

/-- Observe the table call at the field sum. The successful constant
arm passes through its field value. Every other node returns two zeros. -/
theorem node_const_opt_fixed {tbl : FlatIxvmTables} {s : Source F} {base id : Nat}
    {h h' : Heap F} {out : SourceValue F} {cs : List (Call F)}
    (ok : check s = true)
    (key : ∀ {a b v calls}, ObsFn s.world "FixedIxvmKey::key_node" [natV (base + id)] a v b calls →
      ∃ nd, tbl.nodes[base + id]? = some nd ∧ v = sysNodeV (ofNode nd))
    (ob : ObsFn s.world "FixedIxvmKey::node_const_opt_fixed" [natV base, natV id] h out h' cs) :
    ∃ nd, tbl.nodes[base + id]? = some nd ∧ out = result nd := by
  unfold check at ok
  have body := ObsFn.function_inv (s := s) (lookup_of_match ok)
    (by simp [closureOf, FixedTable.Code.FixedIxvmKey.node_const_opt_fixed, ControlLower.hasControl]) ob
  simp only [closureOf, FixedTable.Code.FixedIxvmKey.node_const_opt_fixed] at body
  obtain ⟨_, _, _, _, _, _, lookup, select, branch, rfl⟩ := body.matchValue_inv
  obtain ⟨_, _, _, _, args, table, rfl⟩ := lookup.call_inv
  rw [instanceName_plain_some] at table
  obtain ⟨_, _, _, _, _, rfl, sum, last, rfl⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, left, right, add, rfl⟩ := sum.binary_inv
  obtain ⟨hb, rfl, rfl⟩ := left.var_inv
  cases hb
  obtain ⟨hi, rfl, rfl⟩ := right.var_inv
  cases hi
  obtain ⟨rfl, rfl, rfl⟩ := last.nil_inv
  rw [SysDes.natV_add (a := base) (b := id) add] at table
  obtain ⟨nd, atNode, represented⟩ := key table
  refine ⟨nd, atNode, ?_⟩
  rcases selectArm_cons_inv select with ⟨mt, rfl⟩ | ⟨miss, more⟩
  · obtain ⟨_, tag, _, fields⟩ := matchPattern_construct_inv mt
    rw [enumName, represented] at tag
    obtain ⟨c, _, _, _, rfl, pat, tail, rfl⟩ := matchListWith_cons_inv fields
    obtain rfl := matchPattern_bind_inv pat
    obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv tail
    obtain ⟨_, vals, rfl⟩ := branch.tuple_inv
    obtain ⟨_, _, _, _, _, rfl, one, rest, rfl⟩ := vals.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := one.literal_inv
    obtain ⟨_, _, _, _, _, rfl, get, doneArgs, rfl⟩ := rest.cons_inv
    obtain ⟨eq, rfl, rfl⟩ := get.var_inv
    cases eq
    obtain ⟨rfl, rfl, rfl⟩ := doneArgs.nil_inv
    cases nd <;> simp [ofNode, sysNodeV] at tag
    subst c
    rfl
  · have neq := matchPattern_construct_none (by trivial) miss
    rw [enumName, represented] at neq
    rcases selectArm_cons_inv more with ⟨_, rfl⟩ | ⟨_, noneLeft⟩
    · obtain ⟨_, vals, rfl⟩ := branch.tuple_inv
      obtain ⟨_, _, _, _, _, rfl, zero, rest, rfl⟩ := vals.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := zero.literal_inv
      obtain ⟨_, _, _, _, _, rfl, zero2, doneArgs, rfl⟩ := rest.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := zero2.literal_inv
      obtain ⟨rfl, rfl, rfl⟩ := doneArgs.nil_inv
      cases nd <;> try rfl
      rename_i n
      exact False.elim (neq [natV n] rfl rfl)
    · exact (selectArm_nil_inv noneLeft).elim

/-- info: 'Refine.Aggr.FixedNode.node_const_opt_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms node_const_opt_fixed

end Refine.Aggr.FixedNode

/-! # The first segmented ROM lookup in one fixed circuit

The range of lookup indices is a natural-number interval. The bound on
its end rules out wrapping the field cursor during the observed scan. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedScan

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Ix.Cert.Aggr (lookupMemsegWidthFixedModel circuitMemsegWidthFixedModel)
open Refine.Aggr.FixedDispatch (matchesFunction lookup_of_match)
open Refine.StarkVerifier

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::circuit_memseg_width_fixed"
    FixedTable.Code.FixedIxvmKey.circuit_memseg_width_fixed

def value (x : Option Nat) : SourceValue F :=
  match x with
  | some w => .tuple [.field 1, natV w]
  | none => .tuple [.field 0, .field 0]

/-- The scan returns the first matching width, or the zero pair after
exhausting the requested range. Only individual lookup results are
required, and each such lookup has a canonical index. -/
theorem result {s : Source F} {tbl : FlatIxvmTables} {base start rem : Nat}
    {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}
    (checked : check s = true) (bound : Canon (start + rem))
    (lookup : ∀ {idx : Nat} {a b : Heap F} {r : SourceValue F} {calls : List (Call F)},
      Canon idx →
      ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [natV base, natV idx] a r b calls →
      r = value (lookupMemsegWidthFixedModel tbl base idx))
    (ob : ObsFn s.world "FixedIxvmKey::circuit_memseg_width_fixed"
      [natV base, natV start, natV rem] h out t cs) :
    out = value (circuitMemsegWidthFixedModel tbl base start rem) := by
  have fnLookup := lookup_of_match (show matchesFunction s
    "FixedIxvmKey::circuit_memseg_width_fixed" FixedTable.Code.FixedIxvmKey.circuit_memseg_width_fixed = true
    from checked)
  induction rem generalizing start h cs with
  | zero =>
    rcases FixedTable.Paths.«FixedIxvmKey::circuit_memseg_width_fixed».obs fnLookup ob with
      ⟨_, eq, _, _⟩ | ⟨_, _, _, ne, _⟩ | ⟨_, _, _, _, _, _, _, ne, _⟩
    · simpa [circuitMemsegWidthFixedModel, value] using eq
    · exact absurd natV_zero ne
    · exact absurd natV_zero ne
  | succ rem ih =>
    have live : natV (rem + 1) ≠ (.field 0 : SourceValue F) :=
      SysDes.natV_succ_ne_zero (by unfold Canon at *; omega)
    have idx : Canon start := by unfold Canon at *; omega
    rcases FixedTable.Paths.«FixedIxvmKey::circuit_memseg_width_fixed».obs fnLookup ob with
      ⟨eq, _⟩ | ⟨_, _, _, _, call, eq, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, call, skip, inc, dec, nextCall, _⟩
    · exact absurd eq live
    · have matched := lookup idx call
      cases e : lookupMemsegWidthFixedModel tbl base start with
      | none => simp [e, value] at matched
      | some w => simpa [circuitMemsegWidthFixedModel, e] using eq.trans matched
    · have matched := lookup idx call
      cases e : lookupMemsegWidthFixedModel tbl base start with
      | some w => simp [e, value] at matched; exact absurd matched.1 skip
      | none =>
        rw [natV_add_one inc, SysDes.natV_sub_one dec] at nextCall
        rw [circuitMemsegWidthFixedModel, e]
        exact ih (start := start + 1) (by unfold Canon at *; omega) nextCall

/-- info: 'Refine.Aggr.FixedScan.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

/-- Each successful scan gets its width from a constant node. The
table's constant bound therefore applies to every returned width. -/
theorem canon_of_nodes {tbl : FlatIxvmTables} {base start rem w : Nat}
    (nodes : ∀ {i c : Nat}, tbl.nodes[i]? = some (.const c) → Canon c)
    (hit : circuitMemsegWidthFixedModel tbl base start rem = some w) : Canon w := by
  induction rem generalizing start with
  | zero => simp [circuitMemsegWidthFixedModel] at hit
  | succ rem ih =>
    rw [circuitMemsegWidthFixedModel] at hit
    cases e : lookupMemsegWidthFixedModel tbl base start with
    | none => rw [e] at hit; exact ih hit
    | some v =>
      rw [e] at hit
      obtain rfl := Option.some.inj hit
      unfold lookupMemsegWidthFixedModel at e
      iterate 5 split at e <;> try contradiction
      obtain rfl := Option.some.inj e
      apply nodes
      assumption

/-- info: 'Refine.Aggr.FixedScan.canon_of_nodes' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms canon_of_nodes

end Refine.Aggr.FixedScan

namespace Refine.Aggr.FixedLookup

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey
open MultiStarkSource.Transfer
open Refine.Aggr.FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := ["Fields::is_zero"]

def check (s : Source F) (tbl : FlatIxvmTables) : Bool :=
  FixedMaps.check s tbl && FixedNode.check s &&
  FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (sysNodeV ∘ FixedNode.ofNode) &&
  tbl.nodes.all (fun n => match n with | .const c => decide (c < p) | _ => true) &&
  matchesFunction s "FixedIxvmKey::lookup_memseg_width_fixed"
    FixedTable.Code.FixedIxvmKey.lookup_memseg_width_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

variable {s : Source F} {tbl : FlatIxvmTables} {base i : Nat}
  {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}

theorem constCanon {c : Nat} (ok : check s tbl = true)
    (hn : tbl.nodes[i]? = some (.const c)) : Canon c := by
  simp only [check, Bool.and_eq_true] at ok
  have h := Array.all_eq_true'.mp ok.1.1.2 _ (Array.mem_of_getElem? hn)
  unfold Canon
  exact of_decide_eq_true h

def payload : SysNodeData → Option Nat
  | .const n => some n
  | _ => none

theorem node (ok : check s tbl = true) (hb : base < 2^32) (hi : i < 2^32)
    (ob : ObsFn s.world "FixedIxvmKey::node_const_opt_fixed" [natV base, natV i] h out t cs) :
    ∃ nd, tbl.nodes[base + i]? = some nd ∧ out = FixedScan.value (payload nd) := by
  simp only [check, Bool.and_eq_true] at ok
  have sum : Canon (base + i) := by
    have : p = 18446744069414584321 := rfl
    unfold Canon
    omega
  obtain ⟨nd, found, eq⟩ := FixedNode.node_const_opt_fixed (tbl := tbl) ok.1.1.1.1.2
    (fun k => (FixedMaps.read ok.1.1.1.2 sum k).2) ob
  refine ⟨nd, found, eq.trans ?_⟩
  cases nd <;> rfl

private def readWidth (a b : Option Nat) : Option Nat :=
  if a = some 16 then b else none

private theorem model {lk : LookupSpan} {a b : Nat} {u v : SysNodeData}
    (hl : tbl.lookups[i]? = some lk) (cnt : lk.argCount = 3)
    (ha : tbl.ids[lk.argBase]? = some a) (hb : tbl.ids[lk.argBase + 1]? = some b)
    (hu : tbl.nodes[base + a]? = some u) (hv : tbl.nodes[base + b]? = some v) :
    Ix.Cert.Aggr.lookupMemsegWidthFixedModel tbl base i = readWidth (payload u) (payload v) := by
  simp only [Ix.Cert.Aggr.lookupMemsegWidthFixedModel, hl, cnt, beq_self_eq_true, ↓reduceIte,
    ha, hb, hu, hv]
  cases u <;> try rfl
  rename_i c
  cases v <;> simp [readWidth, payload]
  rfl

private theorem finish {a b : Option Nat} {x y c w m sub z r rwv : SourceValue F}
    (ok : check s tbl = true) (can : ∀ n, a = some n → Canon n)
    (u : (Value.tuple [x, c] : SourceValue F) = FixedScan.value a)
    (v : (Value.tuple [y, w] : SourceValue F) = FixedScan.value b)
    (mul : evalBinOp .mul x y = .ok m)
    (diff : evalBinOp .sub c (.field 16) = .ok sub)
    (zero : ObsFn s.world "Fields::is_zero" [sub] h z t cs)
    (flag : evalBinOp .mul m z = .ok r)
    (prod : evalBinOp .mul r w = .ok rwv) :
    (Value.tuple [r, rwv] : SourceValue F) = FixedScan.value (readWidth a b) := by
  simp only [check, Bool.and_eq_true] at ok
  have isZero := obs_of_sharedCalls ok.2
    (List.mem_append_left _ (show "Fields::is_zero" ∈ helpers by simp [helpers])) zero
  cases a <;> cases b <;>
    simp only [FixedScan.value, Value.tuple.injEq, List.cons.injEq, and_true] at u v <;>
    obtain ⟨rfl,rfl⟩ := u <;> obtain ⟨rfl,rfl⟩ := v <;>
    simp only [natV, StarkVerifier.mul_field, StarkVerifier.sub_field, Except.ok.injEq] at mul diff <;>
    subst m sub <;> obtain ⟨rfl, _⟩ := StarkVerifier.fields_is_zero isZero.erase <;>
    rw [StarkVerifier.mul_field] at flag <;> cases flag <;>
    rw [StarkVerifier.mul_field] at prod <;> cases prod <;>
    simp [readWidth, FixedScan.value, natV]
  rename_i n m ht
  have iff : (n : F) = 16 ↔ n = 16 := by
    constructor
    · intro he
      exact natCast_inj (can n rfl) (b := 16) (lt_p_of_lt32 (by decide)) (by simpa using he)
    · rintro rfl
      simp
  simp [sub_eq_zero, iff]
  split <;> rfl

theorem lookup (ok : check s tbl = true) (hb : base < 2^32) (hi : Canon i)
    (ob : ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed"
      [natV base, natV i] h out t cs) :
    out = FixedScan.value (Ix.Cert.Aggr.lookupMemsegWidthFixedModel tbl base i) := by
  have checked := ok
  simp only [check, Bool.and_eq_true] at checked
  have maps := checked.1.1.1.1.1
  rcases FixedTable.Paths.«FixedIxvmKey::lookup_memseg_width_fixed».obs (lookup_of_match checked.1.2) ob with
    ⟨lkV, _, _, idx, _, _, _, _, _, _, next, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      get, count, proj, first, add, second, u, v, mul, sub, z, flag, rfl, prod, _, _⟩ |
    ⟨_, _, _, _, get, count, ne, rfl, _, _⟩
  · obtain ⟨lk, hl, arg, small, rfl⟩ := FixedMaps.lookup maps hi get
    have cnt : lk.argCount = 3 := by
      change Except.ok (natV lk.argCount) = Except.ok (natV 3) at count
      exact natCast_inj (lt_p_of_lt32 small) (lt_p_of_lt32 (by decide)) (Value.field.inj (Except.ok.inj count))
    change Except.ok (natV lk.argBase) = Except.ok idx at proj
    cases proj
    have nxt : next = natV (lk.argBase + 1) := by
      simpa [natV, StarkVerifier.add_field, eq_comm] using add
    subst next
    obtain ⟨a, ha, sa, rfl⟩ := FixedMaps.index maps (lt_p_of_lt32 arg) first
    have c : Canon (lk.argBase + 1) := by
      have : p = 18446744069414584321 := rfl
      unfold Canon
      omega
    obtain ⟨b, hbe, sb, rfl⟩ := FixedMaps.index maps c second
    obtain ⟨nd, hu, vu⟩ := node ok hb sa u
    obtain ⟨nd', hv, vv⟩ := node ok hb sb v
    rw [model hl cnt ha hbe hu hv]
    refine finish ok ?_ vu vv mul sub z flag prod
    intro n h
    cases nd <;> simp [payload] at h
    subst n
    exact constCanon ok hu
  · obtain ⟨lk, hl, _, _, rfl⟩ := FixedMaps.lookup maps hi get
    have bad : lk.argCount ≠ 3 := by
      intro e
      apply ne
      simp [FixedMaps.lookupV, projectValue, natV, e] at count
      exact count.symm
    simp [Ix.Cert.Aggr.lookupMemsegWidthFixedModel, hl, bad, FixedScan.value]

/-- info: 'Refine.Aggr.FixedLookup.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lookup

end Refine.Aggr.FixedLookup
