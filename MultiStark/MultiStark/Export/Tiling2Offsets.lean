import Aiur.Tiling.PeriodicSound

/-!
# Closed-form sizes and shard offsets of a v2 tiling layout

`tiling_export2` (`MultiStark/Export/TilingExport2.lean`, `run`) reports its bounds and writes the
narrow shard circuits from closed forms instead of the definitions the theorems use, because the
definitions enumerate every physical row and copy key of a shard:

* `keysPer = Σ cap · slots` for `((S.layout k).shadow W).keys.length`,
  `places = Σ cap · rows` for `….places.length`;
* `narrowCircuit W (k * (keysPer + 1)) (k * idsPer)` for `S.circuit k`, where
  `S.circuit k = narrowCircuit S.width (S.labelOffset k) (S.idOffset k)`.

This file proves the closed forms.

* `System.enumerate_length`, `System.keys_length`, `System.places_length`, `System.bound_eq`: the
  lengths as sums over the templates (`System.keyCount`, `System.placeCount`), which a checker can
  evaluate without building the enumerations.
* `Layout.shadow_keyCount`, `Layout.shadow_placeCount`: for the shadow of a layout these sums are
  the exporter's `keysPer` and `places`.
* `Sharded.labelOffset_of_replicate`, `Sharded.idOffset_of_replicate`,
  `Sharded.circuit_of_replicate`, `Sharded.circuit_of_check_replicate`: for
  `S.shards = List.replicate n L` and `k ≤ n` the offsets of shard `k` are `k * (keysPer + 1)` and
  `k * idsPer`. The label offset needs nothing else. The id offset needs
  `L.caps.length = L.templates.length` (one capacity per template): the logical system's
  capacities are the shards' capacity lists concatenated, and they line up with the templates
  only then. `Sharded.check` enforces that equation for every shard, and the exporter writes its
  layout only after `Sharded.check` accepts, so the circuits it writes are `S.circuit k`.

Sorry-free; axioms within `[propext, Classical.choice, Quot.sound]`.
-/

namespace Aiur.Tiling

/-- `Σ_f caps[f] · g ts[f]` over the positions of `ts`, as a sum over `ts.zip caps`. A missing
capacity counts as `0` on the left and drops the template on the right. -/
theorem sum_range_getD_mul {α : Type} (g : α → Nat) (ts : List α) (caps : List Nat) :
    ((List.range ts.length).map fun f => (caps[f]?).getD 0 * ((ts[f]?).map g).getD 0).sum =
      ((ts.zip caps).map fun x => x.2 * g x.1).sum := by
  induction ts generalizing caps with
  | nil => simp
  | cons t ts ih =>
    cases caps with
    | nil => simp
    | cons c caps => simp [List.range_succ_eq_map, Function.comp_def, ih caps]

/-- The first `m` entries of a list of numbers, read with default `0`. -/
theorem map_getD_range_eq_take {l : List Nat} {m : Nat} (h : m ≤ l.length) :
    ((List.range m).map fun f => l.getD f 0) = l.take m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i h1 h2
    have hi : i < l.length := by
      simp only [List.length_map, List.length_range] at h1
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The first `k` copies of `c` in `n ≥ k` concatenated copies. -/
theorem take_flatten_replicate {α : Type} (c : List α) :
    ∀ (n k : Nat), k ≤ n →
      ((List.replicate n c).flatten).take (k * c.length) = (List.replicate k c).flatten
  | _, 0, _ => by simp
  | 0, k + 1, hk => absurd hk (by omega)
  | n + 1, k + 1, hk => by
      have ih := take_flatten_replicate c n k (Nat.le_of_succ_le_succ hk)
      have e : (k + 1) * c.length = c.length + k * c.length := by rw [Nat.succ_mul, Nat.add_comm]
      rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons, e,
        List.take_length_add_append, ih]

theorem sum_flatten_replicate (c : List Nat) (k : Nat) :
    ((List.replicate k c).flatten).sum = k * c.sum := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.sum_append, ih, Nat.succ_mul, Nat.add_comm]

namespace System

variable {F : Type} (sys : System F)

/-- The enumeration of `(f, i, x)` has `Σ_f cap f · count f` entries. -/
theorem enumerate_length (count : Nat → Nat) :
    (sys.enumerate count).length =
      ((List.range sys.templates.length).map fun f => sys.cap f * count f).sum := by
  simp [enumerate, List.length_flatMap]

/-- `keys.length`, without building the keys. -/
def keyCount : Nat := ((List.range sys.templates.length).map fun f => sys.cap f * sys.slotCount f).sum

/-- `places.length`, without building the places. -/
def placeCount : Nat := ((List.range sys.templates.length).map fun f => sys.cap f * sys.rowCount f).sum

theorem keys_length : sys.keys.length = sys.keyCount := sys.enumerate_length _

theorem places_length : sys.places.length = sys.placeCount := sys.enumerate_length _

theorem bound_eq : sys.bound = sys.keyCount + 1 + sys.placeCount * sys.width := by
  rw [bound, keys_length, places_length]

/-- `bound`, without building the keys and places. -/
def boundCount : Nat := sys.keyCount + 1 + sys.placeCount * sys.width

theorem bound_eq_boundCount : sys.bound = sys.boundCount := sys.bound_eq

/-- `(enumerate lookupCount).length`, without building the enumeration. -/
def lookupPartCount : Nat :=
  ((List.range sys.templates.length).map fun f => sys.cap f * sys.lookupCount f).sum

theorem enumerate_lookupCount_length :
    (sys.enumerate sys.lookupCount).length = sys.lookupPartCount := sys.enumerate_length _

end System

namespace Periodic

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- The exporter's `keysPer`: copy keys of one shard of layout `L`. -/
theorem Layout.shadow_keyCount (W : Nat) (L : Layout F) :
    (L.shadow W).keyCount = ((L.templates.zip L.caps).map fun x => x.2 * x.1.slots.length).sum := by
  rw [← sum_range_getD_mul (fun T : Template2 F => T.slots.length) L.templates L.caps]
  simp [System.keyCount, Layout.shadow, System.cap, System.slotCount, Template2.shadow, Function.comp_def]

omit [DecidableEq F] in
/-- The exporter's `places`: physical rows of one shard of layout `L`. -/
theorem Layout.shadow_placeCount (W : Nat) (L : Layout F) :
    (L.shadow W).placeCount = ((L.templates.zip L.caps).map fun x => x.2 * x.1.rows.length).sum := by
  rw [← sum_range_getD_mul (fun T : Template2 F => T.rows.length) L.templates L.caps]
  simp [System.placeCount, Layout.shadow, System.cap, System.rowCount, Template2.shadow, Function.comp_def]

namespace Sharded

variable (S : Sharded F)

omit [DecidableEq F] in
theorem shadow_of_replicate {n : Nat} {L : Layout F} (hS : S.shards = List.replicate n L)
    {k : Nat} (hk : k < n) : S.shadow k = L.shadow S.width := by
  simp [shadow, hS, hk]

/-- Copy labels of shard `k` of `n` equal shards start at `k * (keysPer + 1)`. -/
theorem labelOffset_of_replicate {n : Nat} {L : Layout F} (hS : S.shards = List.replicate n L)
    {k : Nat} (hk : k ≤ n) : S.labelOffset k = k * ((L.shadow S.width).keyCount + 1) := by
  induction k with
  | zero => simp [labelOffset]
  | succ k ih =>
    rw [labelOffset_succ, ih (Nat.le_of_succ_le hk), shadow_of_replicate S hS (Nat.lt_of_succ_le hk),
      System.keys_length, Nat.succ_mul]

omit [Field F] [DecidableEq F] in
theorem base_of_replicate {n : Nat} {L : Layout F} (hS : S.shards = List.replicate n L)
    {k : Nat} (hk : k ≤ n) : S.base k = k * L.templates.length := by
  simp [base, hS, List.take_replicate, Nat.min_eq_left hk]

theorem system_caps_of_replicate {n : Nat} {L : Layout F} (hS : S.shards = List.replicate n L) :
    S.system.caps = (List.replicate n L.caps).flatten := by
  simp [system, hS, List.flatMap_def]

/-- Invocation ids of shard `k` of `n` equal shards start at `k * idsPer`, when the layout has
one capacity per template. -/
theorem idOffset_of_replicate {n : Nat} {L : Layout F} (hS : S.shards = List.replicate n L)
    (hc : L.caps.length = L.templates.length) {k : Nat} (hk : k ≤ n) :
    S.idOffset k = k * L.caps.sum := by
  have hcaps := S.system_caps_of_replicate hS
  have hle : k * L.caps.length ≤ S.system.caps.length := by
    rw [hcaps]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hk
  have htake : ((List.range (k * L.caps.length)).map S.system.cap) =
      S.system.caps.take (k * L.caps.length) := map_getD_range_eq_take hle
  rw [idOffset, System.instId, base_of_replicate S hS hk, Nat.add_zero, ← hc, htake, hcaps,
    take_flatten_replicate _ _ _ hk, sum_flatten_replicate]

/-- **J-4.** The circuit of shard `k` of `n` equal shards of layout `L`, with one capacity per
template, is the narrow circuit at the exporter's closed-form offsets
`k * (keysPer + 1)` and `k * idsPer`. -/
theorem circuit_of_replicate {n : Nat} {L : Layout F} (hS : S.shards = List.replicate n L)
    (hc : L.caps.length = L.templates.length) {k : Nat} (hk : k ≤ n) :
    S.circuit k = narrowCircuit S.width
      (k * (((L.templates.zip L.caps).map fun (T, c) => c * T.slots.length).sum + 1))
      (k * L.caps.sum) := by
  rw [circuit, labelOffset_of_replicate S hS hk, idOffset_of_replicate S hS hc hk,
    Layout.shadow_keyCount]

/-- **J-4 for an accepted layout.** `Sharded.check` gives the one-capacity-per-template
condition, so every shard circuit of an accepted system of `n` equal shards is the one
`tiling_export2` writes. -/
theorem circuit_of_check_replicate (ok : S.check = true) {n : Nat} {L : Layout F}
    (hS : S.shards = List.replicate n L) {k : Nat} (hk : k < n) :
    S.circuit k = narrowCircuit S.width
      (k * (((L.templates.zip L.caps).map fun (T, c) => c * T.slots.length).sum + 1))
      (k * L.caps.sum) := by
  have hL : L ∈ S.shards := by
    rw [hS]
    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  exact circuit_of_replicate S hS ((check_parts ok).2.1 L hL).2 (Nat.le_of_lt hk)

/-- All copy labels of `n` equal shards: the exporter's `shards * (keysPer + 1)`. -/
theorem labelTotal_of_replicate {n : Nat} {L : Layout F} (hS : S.shards = List.replicate n L) :
    S.labelTotal = n * ((L.shadow S.width).keyCount + 1) := by
  have hlen : S.shards.length = n := by rw [hS, List.length_replicate]
  rw [labelTotal, hlen]
  exact labelOffset_of_replicate S hS (Nat.le_refl n)

/-- `labelTotal` for any shards, without building the keys. -/
def labelCount : Nat := ((List.range S.shards.length).map fun k => (S.shadow k).keyCount + 1).sum

omit [DecidableEq F] in
theorem labelTotal_eq : S.labelTotal = S.labelCount := by
  simp [labelTotal, labelOffset, labelCount, System.keys_length]

/-- Decides `∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound` without building
the keys and places. -/
def shadowBoundOk (bound : Nat) : Bool :=
  (List.range S.shards.length).all fun k => decide (((S.layout k).shadow S.width).boundCount ≤ bound)

omit [DecidableEq F] in
theorem shadowBound_of_ok {bound : Nat} (h : S.shadowBoundOk bound = true) :
    ∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound := by
  intro k hk
  rw [System.bound_eq_boundCount]
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

end Sharded

end Periodic

end Aiur.Tiling

/-! ## Axiom audit -/

/-- info: 'Aiur.Tiling.Periodic.Sharded.circuit_of_replicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Tiling.Periodic.Sharded.circuit_of_replicate

/-- info: 'Aiur.Tiling.Periodic.Sharded.circuit_of_check_replicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Tiling.Periodic.Sharded.circuit_of_check_replicate

/-- info: 'Aiur.Tiling.Periodic.Sharded.labelTotal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Tiling.Periodic.Sharded.labelTotal_eq

/-- info: 'Aiur.Tiling.System.bound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Tiling.System.bound_eq
