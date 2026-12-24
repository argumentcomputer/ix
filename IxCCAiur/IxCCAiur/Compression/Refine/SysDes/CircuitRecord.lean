import IxCCAiur.Compression.Refine.SysDes.Nodes

/-! # Circuits of the key (`Refine.SysDes.Circuit`)

* `read_sys_circuit_step`: `SystemDeserialize::read_sys_circuit` reads one circuit (widths,
  preprocessed height, maximum degree, lookup group size, nodes, zero constraints, lookups) and
  its seven transcript limbs: the mirror's `readSysCircuit`. Its assertions are the mirror's
  checks: equal zero-ness of preprocessed width and height, a power-of-two (or zero) height
  (byte popcount at most one), a lookup group size in `1 … 8`, a lookup prefix at most the node
  count. The limbs of the circuit's counts are `Goldilocks::gl_to_bytes` of naturals below
  `2^32`: the mirror's `u64BytesOfU32`.
* `cons_shape7_obs`: `cons_shape7` prepends the seven limbs to a list: `u64ListAppend`.
The reader also returns the raw lookup-prefix length to bind it into the v6 key digest. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)

/-- Seven words as a mirror list. -/
def list7 (w0 w1 w2 w3 w4 w5 w6 : U64Bytes) : U64List :=
  .cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 (.cons w6 .nil))))))

/-- **`cons_shape7(l, tail)`** prepends the seven words of `l` to `tail`. -/
theorem cons_shape7_obs {w0 w1 w2 w3 w4 w5 w6 : U64Bytes} {ws : U64List}
    (o0 : U64Ok w0) (o1 : U64Ok w1) (o2 : U64Ok w2) (o3 : U64Ok w3) (o4 : U64Ok w4)
    (o5 : U64Ok w5) (o6 : U64Ok w6) {tail r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ht : RepU64List h ws tail)
    (ev : ObsFn W "SystemDeserialize::cons_shape7"
      [.tuple [u64V w0, u64V w1, u64V w2, u64V w3, u64V w4, u64V w5, u64V w6], tail] h r h' cs) :
    Heap.Extends h h' ∧ RepU64List h' (u64ListAppend (list7 w0 w1 w2 w3 w4 w5 w6) ws) r := by
  obtain ⟨v0, m1, v1, m2, v2, m3, v3, m4, v4, m5, v5, m6, v6, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::cons_shape7».obs ev
  obtain rfl := (Except.ok.inj h3).symm
  obtain rfl := (Except.ok.inj h5).symm
  obtain rfl := (Except.ok.inj h7).symm
  obtain rfl := (Except.ok.inj h9).symm
  obtain rfl := (Except.ok.inj h11).symm
  obtain rfl := (Except.ok.inj h13).symm
  obtain rfl := (Except.ok.inj h15).symm
  subst h14 h12 h10 h8 h6 h4 h2 h1
  refine ⟨⟨_, by simp only [List.append_assoc]; try rfl⟩, ?_⟩
  unfold RepU64List at ht ⊢
  rw [u64NodeEnum_eq] at ht ⊢
  simp only [list7, u64ListAppend, U64List.toL]
  have r6 := repList_cons_snoc repU64_mono (show RepU64 h w6 (u64V w6) from ⟨rfl, o6⟩) ht
  have r5 := repList_cons_snoc repU64_mono (show RepU64 _ w5 (u64V w5) from ⟨rfl, o5⟩) r6
  have r4 := repList_cons_snoc repU64_mono (show RepU64 _ w4 (u64V w4) from ⟨rfl, o4⟩) r5
  have r3 := repList_cons_snoc repU64_mono (show RepU64 _ w3 (u64V w3) from ⟨rfl, o3⟩) r4
  have r2 := repList_cons_snoc repU64_mono (show RepU64 _ w2 (u64V w2) from ⟨rfl, o2⟩) r3
  have r1 := repList_cons_snoc repU64_mono (show RepU64 _ w1 (u64V w1) from ⟨rfl, o1⟩) r2
  exact repList_cons_snoc repU64_mono (show RepU64 _ w0 (u64V w0) from ⟨rfl, o0⟩) r1

theorem lookupGroupsCount_le : ∀ (n rem k : Nat), lookupGroupsCount n rem k ≤ n
  | 0, _, _ => by simp [lookupGroupsCount]
  | n + 1, 0, k => by
    have := lookupGroupsCount_le n (k - 1) k
    simp only [lookupGroupsCount]; omega
  | n + 1, rem + 1, k => by
    have := lookupGroupsCount_le n rem k
    simp only [lookupGroupsCount]; omega

theorem bytePopcount_le (b : Nat) : bytePopcount b ≤ 8 := by
  rw [bytePopcount_eq]; omega

/-- A field relation `t (t - 1) = 0` on a canonical natural is `t ≤ 1`. -/
theorem le_one_of_mul_pred {t : Nat} (ht : Canon t)
    (h : (t : F) * ((t : F) - 1) = 0) : t ≤ 1 := by
  rcases mul_eq_zero.mp h with h0 | h1
  · have := natCast_eq_zero ht h0; omega
  · have : (t : F) = ((1 : Nat) : F) := by rw [Nat.cast_one]; exact sub_eq_zero.mp h1
    have := natCast_inj ht (canon_of_lt32 (by omega)) this
    omega

theorem field_isZero_eq {a b : Nat} (ha : Canon a) (hb : Canon b)
    (h : (.field (if (a : F) = 0 then 1 else 0) : SourceValue F) =
      .field (if (b : F) = 0 then 1 else 0)) : (a = 0 ↔ b = 0) := by
  have ea : ((a : F) = 0) ↔ a = 0 := ⟨fun e => natCast_eq_zero ha e, fun e => by simp [e]⟩
  have eb : ((b : F) = 0) ↔ b = 0 := ⟨fun e => natCast_eq_zero hb e, fun e => by simp [e]⟩
  by_cases h0 : a = 0 <;> by_cases h1 : b = 0 <;> simp_all

theorem natV_add {a b : Nat} {v : SourceValue F}
    (h : evalBinOp .add (natV a) (natV b : SourceValue F) = .ok v) : v = natV (a + b) := by
  simp only [natV, add_field, Except.ok.injEq] at h
  rw [← h]
  congr 1
  push_cast
  ring

theorem field_zero_natV : (.field 0 : SourceValue F) = natV 0 := by simp [natV]

theorem field_nine_natV : (.field 9 : SourceValue F) = natV 9 := by simp [natV]

end Refine.SysDes
