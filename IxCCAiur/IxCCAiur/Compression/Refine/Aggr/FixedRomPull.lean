import IxCCAiur.Compression.Refine.Aggr.FixedLookup

/-! # Arithmetic of a fixed ROM pull

Compare the width to the argument count minus three. This avoids a
no-wrap assumption on the width plus three, even near the field prime. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedRomPull

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open Refine.StarkVerifier

def value : Option Nat → SourceValue F
  | some w => .tuple [.field 1, natV w]
  | none => .tuple [.field 0, .field 0]

private theorem count_eq {k n : Nat} (lo : 3 ≤ n) (hi : n < 2 ^ 32) (ck : Canon k) :
    (k : F) + 3 - (n : F) = 0 ↔ k + 3 = n := by
  have small : Canon (n - 3) := by unfold Canon; rw [p_eq]; omega
  constructor
  · intro eq
    have he : (k : F) = ((n - 3 : Nat) : F) := by
      rw [Nat.cast_sub lo]
      simpa using eq_sub_of_add_eq (sub_eq_zero.mp eq)
    have := natCast_inj ck small he
    omega
  · rintro rfl
    simp

private theorem channel_eq {k : Nat} (ck : Canon k) :
    (k : F) - 2 = 0 ↔ k = 2 := by
  constructor
  · intro eq
    exact natCast_inj ck (by unfold Canon; rw [p_eq]; omega) (by simpa using sub_eq_zero.mp eq)
  · rintro rfl
    simp

theorem finish {a b : Option Nat} {n : Nat}
    {f0 x f1 w fmul sub0 z0 tag w3 sub1 z1 ok payload : SourceValue F}
    {h t u : Heap F} {cs ds : List (Call F)}
    (lo : 3 ≤ n) (hi : n < 2 ^ 32)
    (ca : ∀ k, a = some k → Canon k) (cb : ∀ k, b = some k → Canon k)
    (ea : Value.tuple [f0, x] = value a) (eb : Value.tuple [f1, w] = value b)
    (e1 : evalBinOp .mul f0 f1 = .ok fmul)
    (e2 : evalBinOp .sub x (.field 2) = .ok sub0)
    (e3 : ObsFn W "Fields::is_zero" [sub0] h z0 t cs)
    (e4 : evalBinOp .mul fmul z0 = .ok tag)
    (e5 : evalBinOp .add w (.field 3) = .ok w3)
    (e6 : evalBinOp .sub w3 (natV n) = .ok sub1)
    (e7 : ObsFn W "Fields::is_zero" [sub1] t z1 u ds)
    (e8 : evalBinOp .mul tag z1 = .ok ok)
    (e9 : evalBinOp .mul ok w = .ok payload) :
    Value.tuple [ok, payload] = value
      (if a == some 2 then b.filter (fun k => k + 3 == n) else none) := by
  cases a <;> cases b
  all_goals
    simp [value] at ea eb
    obtain ⟨rfl, rfl⟩ := ea
    obtain ⟨rfl, rfl⟩ := eb
    rw [mul_field] at e1
    cases e1
    rw [sub_field] at e2
    cases e2
    obtain ⟨rfl, -⟩ := fields_is_zero e3.erase
    rw [mul_field] at e4
    cases e4
    rw [add_field] at e5
    cases e5
    rw [sub_field] at e6
    cases e6
    obtain ⟨rfl, -⟩ := fields_is_zero e7.erase
    rw [mul_field] at e8
    cases e8
    rw [mul_field] at e9
    cases e9
  · simp [value]
  · simp [value]
  · simp [value]
  · rename_i c k
    have ch := channel_eq (ca c rfl)
    have count := count_eq lo hi (cb k rfl)
    by_cases hc : c = 2 <;> by_cases hk : k + 3 = n <;>
      simp [ch, count, hc, hk, value, natV, Option.filter]

/-- info: 'Refine.Aggr.FixedRomPull.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finish

end Refine.Aggr.FixedRomPull

/-! # Recovering the unsegmented ROM pulls from source observations -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedRomPull

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier MultiStarkSource.Transfer
open FixedDispatch

open MultiStark.FixedIxvmKey (SysNodeData LookupSpan)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers : List String := ["Fields::is_zero", "UInt32::less_than_fields"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::lookup_rom_pull_width_fixed"
    FixedTable.Code.FixedIxvmKey.lookup_rom_pull_width_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

/-- Two extra offsets used only by the multiplicity test. -/
def bounds (tbl : FlatIxvmTables) : Bool :=
  tbl.lookups.all (fun lk => decide (lk.multiplicity < 2 ^ 32)) &&
    tbl.nodes.all (fun nd => match nd with | .sub z _ => decide (z < 2 ^ 32) | _ => true)

open FixedLookup (payload)
open FixedNode (ofNode)
open FixedMaps (lookupV)

/-- Only the table reads and constant projection are supplied separately. -/
structure Reads (s : Source F) (tbl : FlatIxvmTables) : Prop where
  lookup : ∀ {i : Nat} {h t out cs}, Canon i →
    ObsFn s.world "FixedIxvmKey::key_lookup" [natV i] h out t cs →
    ∃ lk, tbl.lookups[i]? = some lk ∧ lk.argBase < 2 ^ 32 ∧ lk.argCount < 2 ^ 32 ∧
      out = lookupV lk
  index : ∀ {i : Nat} {h t out cs}, Canon i →
    ObsFn s.world "FixedIxvmKey::key_id" [natV i] h out t cs →
    ∃ n, tbl.ids[i]? = some n ∧ n < 2 ^ 32 ∧ out = natV n
  node : ∀ {i : Nat} {h t out cs}, Canon i →
    ObsFn s.world "FixedIxvmKey::key_node" [natV i] h out t cs →
    ∃ nd, tbl.nodes[i]? = some nd ∧ out = sysNodeV (ofNode nd)
  constant : ∀ {base i : Nat} {h t out cs}, base < 2^32 → i < 2^32 →
    ObsFn s.world "FixedIxvmKey::node_const_opt_fixed" [natV base, natV i] h out t cs →
    ∃ nd, tbl.nodes[base + i]? = some nd ∧ out = value (payload nd)
  canon : ∀ {i c : Nat}, tbl.nodes[i]? = some (.const c) → Canon c

variable {s : Source F} {tbl : FlatIxvmTables} {base i : Nat}
  {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}

private theorem transfer {name : String} {args : List (SourceValue F)}
    (ok : check s = true) (mem : name ∈ helpers)
    (ob : ObsFn s.world name args h out t cs) : ObsFn W name args h out t cs :=
  obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ mem) ob

private theorem small (ok : check s = true) {n : Nat} (hn : n < 2 ^ 32)
    (lt : ObsFn s.world "UInt32::less_than_fields" [natV n, .field 3] h out t cs) :
    out = .field 1 ↔ n < 3 := by
  obtain ⟨_, _, rfl, _⟩ := less_than_fields (transfer ok (by decide) lt).erase
  rw [val_natCast (lt_p_of_lt32 hn), show (3 : F).val = 3 by decide]
  split <;> simp_all

private def sign (tbl : FlatIxvmTables) (base : Nat) (nd : SysNodeData) : Option Unit := do
  match nd with
  | .neg _ => pure ()
  | .sub z _ =>
    let .const 0 ← tbl.nodes[base + z]? | none
    pure ()
  | _ => none

private def rest (tbl : FlatIxvmTables) (base : Nat) (lk : LookupSpan) : Option Nat := do
  guard (3 ≤ lk.argCount)
  let a0 ← tbl.ids[lk.argBase]?
  let a1 ← tbl.ids[lk.argBase + 1]?
  let .const 2 ← tbl.nodes[base + a0]? | none
  let .const w ← tbl.nodes[base + a1]? | none
  guard (w + 3 = lk.argCount)
  return w

private theorem decompose {lk : LookupSpan} {nd : SysNodeData}
    (hl : tbl.lookups[i]? = some lk) (hm : tbl.nodes[base + lk.multiplicity]? = some nd) :
    fixedRomPullWidth tbl base i = (sign tbl base nd).bind (fun _ => rest tbl base lk) := by
  simp only [fixedRomPullWidth, hl, Option.bind_eq_bind, Option.bind_some, hm]
  cases nd <;> try rfl
  rename_i off _
  simp only [sign]
  cases ht : tbl.nodes[base + off]? with
  | none => rfl
  | some x =>
    cases x <;> try rfl
    rename_i n
    cases n <;> rfl

private theorem valid {nd : SysNodeData} (reads : Reads s tbl) (found : tbl.nodes[i]? = some nd) :
    ∀ k, payload nd = some k → Canon k := by
  intro k hk
  cases nd <;> simp [payload] at hk
  subst k
  exact reads.canon found

private theorem rest_result {lk : LookupSpan} {a b : Nat} {u v : SysNodeData}
    (ge : 3 ≤ lk.argCount) (ha : tbl.ids[lk.argBase]? = some a)
    (hb : tbl.ids[lk.argBase + 1]? = some b) (hu : tbl.nodes[base + a]? = some u)
    (hv : tbl.nodes[base + b]? = some v) :
    rest tbl base lk =
      if payload u == some 2 then (payload v).filter (fun w => w + 3 == lk.argCount) else none := by
  simp only [rest, ge, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    ha, hb, hu, hv]
  cases u <;> try rfl
  rename_i c
  by_cases eq : c = 2
  · subst c
    cases v <;> try rfl
    rename_i w
    by_cases h : w + 3 = lk.argCount <;> simp [payload, Option.filter, h]
  · simp [payload, eq]

private theorem subSign (ok : check s = true) (reads : Reads s tbl)
    {nd : SysNodeData} {f c z : SourceValue F} {off rhs : Nat}
    (atNode : tbl.nodes[base + off]? = some nd)
    (e : Value.tuple [f, c] = value (payload nd))
    (zero : ObsFn s.world "Fields::is_zero" [c] h z t cs)
    (mul : evalBinOp .mul f z = .ok out) :
    out ≠ .field 0 ↔ sign tbl base (.sub off rhs) = some () := by
  have canon := valid reads atNode
  have test := transfer ok (by decide) zero
  simp only [sign, atNode]
  cases nd <;> simp only [value, payload, Value.tuple.injEq, List.cons.injEq, and_true] at e <;>
    obtain ⟨rfl, rfl⟩ := e <;> obtain ⟨rfl, _⟩ := fields_is_zero test.erase <;>
    rw [mul_field] at mul <;> cases mul
  all_goals try simp
  rename_i n _
  have hc := canon n rfl
  by_cases eq : n = 0
  · subst n; simp
  · have ne : (n : F) ≠ 0 := fun h => eq (natCast_inj hc SysDes.canon_zero (by simpa))
    simp [ne, eq]

private theorem negative (ok : check s = true) (bound : bounds tbl = true)
    (reads : Reads s tbl) (baseOk : base < 2^32)
    {lk : LookupSpan} {cnt arg v idx : SourceValue F}
    (atLookup : tbl.lookups[i]? = some lk)
    (seg : FixedTable.Paths.«FixedIxvmKey::lookup_rom_pull_width_fixed».Seg_imqniyuc (s := s)
      cnt arg (natV lk.multiplicity) v (natV base) idx h out t cs) :
    ∃ nd, tbl.nodes[base + lk.multiplicity]? = some nd ∧
      (out ≠ .field 0 ↔ sign tbl base nd = some ()) := by
  obtain ⟨hs, hz⟩ := Bool.and_eq_true_iff.mp bound
  have mid := of_decide_eq_true
    (Array.all_eq_true'.mp hs _ (Array.mem_of_getElem? atLookup))
  have canon : Canon (base + lk.multiplicity) := by unfold Canon; rw [p_eq]; omega
  cases seg with
  | Neg =>
    rename_i add read eq _ _
    rw [byte_add_natV add] at read
    obtain ⟨nd, found, rep⟩ := reads.node canon read
    refine ⟨nd, found, ?_⟩
    cases nd <;> simp [ofNode, sysNodeV] at rep
    simp [eq, sign]
  | Sub =>
    rename_i add read constObs zero mul _
    rw [byte_add_natV add] at read
    obtain ⟨nd, found, rep⟩ := reads.node canon read
    refine ⟨nd, found, ?_⟩
    cases nd <;> simp [ofNode, sysNodeV] at rep
    rename_i off rhs
    obtain ⟨rfl, rfl⟩ := rep
    have ho : off < 2 ^ 32 := of_decide_eq_true
      (Array.all_eq_true'.mp hz _ (Array.mem_of_getElem? found))
    obtain ⟨_, atNode, ec⟩ := reads.constant baseOk ho constObs
    exact subSign ok reads atNode ec zero mul
  | other =>
    rename_i add read notNeg notSub eq _ _
    rw [byte_add_natV add] at read
    obtain ⟨nd, found, rep⟩ := reads.node canon read
    refine ⟨nd, found, ?_⟩
    subst out
    cases nd <;> try simp [sign]
    · exact (notSub _ rfl rep).elim
    · exact (notNeg _ rfl rep).elim

private theorem lookupArgs (reads : Reads s tbl) (canon : Canon i)
    {mid arg count : SourceValue F}
    (read : ObsFn s.world "FixedIxvmKey::key_lookup" [natV i] h out t cs)
    (pm : projectValue out 0 = .ok mid)
    (pa : projectValue out 1 = .ok arg)
    (pc : projectValue out 2 = .ok count) :
    ∃ lk, tbl.lookups[i]? = some lk ∧ lk.argBase < 2 ^ 32 ∧ lk.argCount < 2 ^ 32 ∧
      mid = natV lk.multiplicity ∧ arg = natV lk.argBase ∧ count = natV lk.argCount := by
  obtain ⟨lk, hl, a, c, rfl⟩ := reads.lookup canon read
  refine ⟨lk, hl, a, c, ?_, ?_, ?_⟩
  · exact (Except.ok.inj pm).symm
  · exact (Except.ok.inj pa).symm
  · exact (Except.ok.inj pc).symm

/-- Read the multiplicity, check the size before reading the first two
arguments, and determine the unsegmented ROM pull width. -/
theorem result (ok : check s = true) (bound : bounds tbl = true) (reads : Reads s tbl)
    (baseOk : base < 2^32) (canon : Canon i)
    (ob : ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [natV base, natV i] h out t cs) :
    out = value (fixedRomPullWidth tbl base i) := by
  have code := lookup_of_match (Bool.and_eq_true_iff.mp ok).1
  cases FixedTable.Paths.«FixedIxvmKey::lookup_rom_pull_width_fixed».obs code ob with
  | n0 =>
    rename_i read pm pa pc seg ret _ _
    obtain ⟨lk, hl, _, _, rfl, rfl, rfl⟩ := lookupArgs reads canon read pm pa pc
    obtain ⟨nd, hm, ne⟩ := negative ok bound reads baseOk hl seg
    have fail : sign tbl base nd = none := by
      cases e : sign tbl base nd with
      | none => rfl
      | some u => exact (ne.mpr e rfl).elim
    rw [decompose hl hm, fail]
    exact ret
  | other_n1 =>
    rename_i read pm pa pc seg yes lt ret _ _
    obtain ⟨lk, hl, _, cnt, rfl, rfl, rfl⟩ := lookupArgs reads canon read pm pa pc
    obtain ⟨nd, hm, ne⟩ := negative ok bound reads baseOk hl seg
    have fail := Nat.not_le.mpr ((small ok cnt lt).mp rfl)
    rw [decompose hl hm, ne.mp yes, Option.bind_some]
    simpa [rest, fail, value] using ret
  | other_other =>
    rename_i read pm pa pc seg yes lt no first add second u v e1 e2 z0 e4 e5 e6 z1 e8 ret e9 _ _
    obtain ⟨lk, hl, arg, cnt, rfl, rfl, rfl⟩ := lookupArgs reads canon read pm pa pc
    obtain ⟨nd, hm, ne⟩ := negative ok bound reads baseOk hl seg
    have ge := Nat.le_of_not_gt (mt (small ok cnt lt).mpr no)
    obtain ⟨a, ha, sa, rfl⟩ := reads.index (lt_p_of_lt32 arg) first
    have idx : Canon (lk.argBase + 1) := by unfold Canon; rw [p_eq]; omega
    rw [natV_add_one add] at second
    obtain ⟨b, hb, sb, rfl⟩ := reads.index idx second
    obtain ⟨_, hu, vu⟩ := reads.constant baseOk sa u
    obtain ⟨_, hv, vv⟩ := reads.constant baseOk sb v
    rw [ret, decompose hl hm, ne.mp yes, Option.bind_some, rest_result ge ha hb hu hv]
    exact finish ge cnt (valid reads hu) (valid reads hv) vu vv e1 e2
      (transfer ok (by decide) z0) e4 e5 e6 (transfer ok (by decide) z1) e8 e9

/-- info: 'Refine.Aggr.FixedRomPull.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRomPull

/-! # Uniform unsegmented ROM widths in the fixed verifier

The range of lookup indices is a natural-number interval. The bound on
its end rules out wrapping the field cursor during the observed scan. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedUnseg

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open WireBridge (fixedRomPullWidth fixedUnsegRomWidth)
open MultiStarkSource.Transfer
open Refine.Aggr.FixedDispatch (matchesFunction lookup_of_match)
open Refine.StarkVerifier

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::circuit_unseg_rom_width_fixed"
    FixedTable.Code.FixedIxvmKey.circuit_unseg_rom_width_fixed &&
  matchesFunction s "FixedIxvmKey::circuit_unseg_rom_width_rest_fixed"
    FixedTable.Code.FixedIxvmKey.circuit_unseg_rom_width_rest_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source ["Fields::is_zero"]

def value (x : Option Nat) : SourceValue F :=
  match x with
  | some w => .tuple [.field 1, natV w]
  | none => .tuple [.field 0, .field 0]

variable {s : Source F} {tbl : FlatIxvmTables} {base start rem w : Nat}
  {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}

/-- Test every lookup of this interval against one fixed width. -/
def uniform (tbl : FlatIxvmTables) (base start rem w : Nat) : Bool :=
  (List.range rem).all fun i => fixedRomPullWidth tbl base (start + i) == some w

private theorem uniform_succ :
    uniform tbl base start (rem + 1) w = true ↔
      fixedRomPullWidth tbl base start = some w ∧ uniform tbl base (start + 1) rem w = true := by
  simp only [uniform, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro all
    refine ⟨all 0 (by omega), fun i hi => ?_⟩
    rw [Nat.add_assoc]
    exact all _ (by omega)
  · rintro ⟨head, tail⟩ (_ | i) hi
    · exact head
    · rw [show start + i.succ = start + 1 + i by omega]
      exact tail i (by omega)

def Lookups (s : Source F) (tbl : FlatIxvmTables) (base : Nat) : Prop :=
  ∀ {idx : Nat} {a b : Heap F} {r : SourceValue F} {calls : List (Call F)},
    Canon idx →
    ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [natV base, natV idx] a r b calls →
    r = value (fixedRomPullWidth tbl base idx)

def WidthsCanon (tbl : FlatIxvmTables) (base : Nat) : Prop :=
  ∀ {idx w}, fixedRomPullWidth tbl base idx = some w → Canon w

private theorem same {ok v d z : SourceValue F}
    (checked : check s = true) (hw : Canon w) (canon : WidthsCanon tbl base)
    (eq : Value.tuple [ok, v] = value (fixedRomPullWidth tbl base start))
    (sub : evalBinOp .sub v (natV w) = .ok d)
    (zero : ObsFn s.world "Fields::is_zero" [d] h z t cs)
    (mul : evalBinOp .mul ok z = .ok out) :
    out = .field 1 ↔ fixedRomPullWidth tbl base start = some w := by
  replace zero := obs_of_sharedCalls (Bool.and_eq_true_iff.mp checked).2 (by simp) zero
  cases e : fixedRomPullWidth tbl base start with
  | none =>
    simp [value, e] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rw [sub_field] at sub
    cases sub
    obtain ⟨rfl, _⟩ := fields_is_zero zero.erase
    rw [mul_field] at mul
    cases mul
    simp
  | some v' =>
    simp [value, e] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rw [sub_field] at sub
    cases sub
    obtain ⟨rfl, _⟩ := fields_is_zero zero.erase
    rw [mul_field] at mul
    cases mul
    have iff : (v' : F) = (w : F) ↔ v' = w := ⟨natCast_inj (canon e) hw, by rintro rfl; rfl⟩
    simp [sub_eq_zero, iff]

/-- An observed scan of the remaining lookups returns one exactly when
every lookup in the interval has the required width. -/
theorem rest (checked : check s = true) (bound : Canon (start + rem))
    (lookup : Lookups s tbl base) (canon : WidthsCanon tbl base) (hw : Canon w)
    (ob : ObsFn s.world "FixedIxvmKey::circuit_unseg_rom_width_rest_fixed"
      [natV base, natV start, natV rem, natV w] h out t cs) :
    out = .field (if uniform tbl base start rem w then 1 else 0) := by
  have code := lookup_of_match (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  induction rem generalizing start h cs with
  | zero =>
    rcases FixedTable.Paths.«FixedIxvmKey::circuit_unseg_rom_width_rest_fixed».obs code ob with
      ⟨_, eq, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ne, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ne, _⟩
    · simpa [uniform] using eq
    · exact absurd natV_zero ne
    · exact absurd natV_zero ne
  | succ rem ih =>
    have live : natV (rem + 1) ≠ (.field 0 : SourceValue F) :=
      SysDes.natV_succ_ne_zero (by unfold Canon at *; omega)
    have idx : Canon start := by unfold Canon at *; omega
    rcases FixedTable.Paths.«FixedIxvmKey::circuit_unseg_rom_width_rest_fixed».obs code ob with
      ⟨eq, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, call, sub, zero, mul, inc, dec, nextCall, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, call, sub, zero, mul, skip, eq, _, _⟩
    · exact absurd eq live
    · have hit := (same checked hw canon (lookup idx call) sub zero mul).mp rfl
      rw [natV_add_one inc, SysDes.natV_sub_one dec] at nextCall
      rw [ih (start := start + 1) (by unfold Canon at *; omega) nextCall]
      simp only [uniform_succ, hit, true_and]
    · have miss := mt (same checked hw canon (lookup idx call) sub zero mul).mpr skip
      simp [uniform_succ, miss, eq]

/-- The second argument of a successful ROM pull is a constant node. -/
theorem widthsCanon_of_nodes
    (nodes : ∀ {i c : Nat}, tbl.nodes[i]? = some (.const c) → Canon c) :
    WidthsCanon tbl base := by
  intro idx width hit
  simp only [fixedRomPullWidth, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
  obtain ⟨lk, _, mult, _, tail⟩ := hit
  split at tail <;> try contradiction
  all_goals
    try
      obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      split at tail <;> try contradiction
    simp only [Option.bind_eq_some_iff] at tail
    obtain ⟨_, _, a0, _, a1, _, arg, _, next⟩ := tail
    split at next <;> try contradiction
    obtain ⟨node, hn, ok⟩ := Option.bind_eq_some_iff.mp next
    split at ok <;> try contradiction
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp ok
    cases last
    exact nodes hn

private theorem guarded (b : Bool) (x : Nat) :
    ((do guard (b = true); pure x) : Option Nat) = if b then some x else none := by
  cases b <;> rfl

private theorem succ_eq :
    fixedUnsegRomWidth tbl base start (rem + 1) =
      match fixedRomPullWidth tbl base start with
      | none => none
      | some x => if uniform tbl base (start + 1) rem x then some x else none := by
  unfold fixedUnsegRomWidth
  cases head : fixedRomPullWidth tbl base start with
  | none => simp
  | some x =>
    exact guarded (uniform tbl base (start + 1) rem x) x

theorem canon_of_widths (canon : WidthsCanon tbl base)
    (hit : fixedUnsegRomWidth tbl base start rem = some w) : Canon w := by
  cases rem with
  | zero => simp [fixedUnsegRomWidth] at hit
  | succ rem =>
    rw [succ_eq] at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    obtain rfl := Option.some.inj hit
    apply canon
    assumption

/-- The first lookup must supply a width. Every subsequent lookup must
agree, otherwise the circuit has no unsegmented ROM charge. -/
theorem result (checked : check s = true) (bound : Canon (start + rem))
    (lookup : Lookups s tbl base) (canon : WidthsCanon tbl base)
    (ob : ObsFn s.world "FixedIxvmKey::circuit_unseg_rom_width_fixed"
      [natV base, natV start, natV rem] h out t cs) :
    out = value (fixedUnsegRomWidth tbl base start rem) := by
  have code := lookup_of_match (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  cases rem with
  | zero =>
    rcases FixedTable.Paths.«FixedIxvmKey::circuit_unseg_rom_width_fixed».obs code ob with
      ⟨_, eq, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ne, _⟩ | ⟨_, _, _, _, ne, _⟩
    · simpa [fixedUnsegRomWidth, value] using eq
    · exact absurd natV_zero ne
    · exact absurd natV_zero ne
  | succ rem =>
    have live : natV (rem + 1) ≠ (.field 0 : SourceValue F) :=
      SysDes.natV_succ_ne_zero (by unfold Canon at *; omega)
    have idx : Canon start := by unfold Canon at *; omega
    rw [succ_eq]
    rcases FixedTable.Paths.«FixedIxvmKey::circuit_unseg_rom_width_fixed».obs code ob with
      ⟨eq, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, call, inc, dec, tail, eq, mul, _, _⟩ |
      ⟨_, _, _, _, _, call, skip, eq, _, _⟩
    · exact absurd eq live
    · have matched := lookup idx call
      cases e : fixedRomPullWidth tbl base start with
      | none => simp [e, value] at matched
      | some x =>
        simp [e, value] at matched
        rw [natV_add_one inc, SysDes.natV_sub_one dec, matched] at tail
        have ht := rest checked (by unfold Canon at *; omega) lookup canon (canon e) tail
        rw [ht, matched, mul_field] at mul
        cases mul
        rw [eq, ht]
        cases test : uniform tbl base (start + 1) rem x <;> simp [test, value, natV]
    · have matched := lookup idx call
      cases e : fixedRomPullWidth tbl base start with
      | none => exact eq
      | some x => simp [e, value] at matched; exact absurd matched.1 skip

/-- info: 'Refine.Aggr.FixedUnseg.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rest

/-- info: 'Refine.Aggr.FixedUnseg.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedUnseg
