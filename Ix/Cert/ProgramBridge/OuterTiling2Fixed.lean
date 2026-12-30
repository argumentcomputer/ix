import Ix.Cert.ProgramBridge.OuterTiling2Link

set_option autoImplicit false

/-! # The fixed traces of a `LeanTiling2V1` outer system, by construction

`OuterTiling2MixedLink sys T` and `OuterTiling2SingleLink sys T` ask, per key circuit, that the
fixed trace of the circuit in `T` is a fixed matrix of the Lean tiling description
(`TilingFixedMatch sys T ci rows fixed`). Here `T` is *defined* from those matrices, so the match
holds by construction and nothing has to be compared entry by entry:

* `TilingFixedSpec`: one fixed matrix (rows, width, entries in `Fp`); `tilingFixedRows` its rows as
  canonical Goldilocks words (`fpWord`, a right inverse of `baseToFp`);
* `tiling2FixedTraceOfSpecs specs`: the fixed traces with one matrix per key circuit;
* `tiling2FixedShapeB sys specs`: the check that is left, on the key and on the `rows` and `width`
  of the matrices only (it reads no entry): one matrix per circuit, every circuit has a position
  under the commitment, the key's fixed height is `rows > 0` and its fixed width is `width`;
* `tilingFixedMatch_of_shape`: under that check, `TilingFixedMatch` for every circuit;
* `tiling2MixedFixedSpecs` / `tiling2MixedFixedTrace` (Option B, key order shards, wide units,
  compact tables) with the three fields `shardFixed`, `wideFixed`, `tableFixed` of
  `OuterTiling2MixedLink` (`tiling2Mixed_shardFixed`, `_wideFixed`, `_tableFixed`), and the one
  field `packedFixed` of `OuterTiling2SingleLink` (`tiling2Single_packedFixed`);
* `fixedTraceOk_of_shape`, `fixedTraceOkZk_of_shape`: CertiFRI's shape checks of the fixed traces
  (`KeyChecks.fixedTraceOk`, `fixedTraceOkZk`), hypotheses of every hop on the same `T`, as theorems
  under the shape check and a power-of-two check of the key's heights (`tiling2FixedPow2B`). They
  must not be evaluated on `T`: at the shipped sizes (`2 ^ 24` rows of `105` entries) that would
  materialize the trace.

What ties `T` to the key bytes is the commitment: the hop hypotheses compare the key's
fixed-trace root with `FixedKeygen.fixedRoot sys T` (`Ix.Cert.ProgramBridge.OuterTiling2FixedRoot`).
Nothing here says that a key was generated from `T`. -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.IxVMBridge
open Aiur.Tiling hiding Circuit Lookup System
open Aiur.Tiling.SingleCircuit (compactSystemAirs pack)

/-! ## Words -/

/-- The canonical Goldilocks word of an `Fp` element. -/
def fpWord (x : Fp) : Goldilocks := Goldilocks.ofNat x.val

/-- `fpWord` is a right inverse of the embedding `baseToFp`. -/
theorem baseToFp_fpWord (x : Fp) : baseToFp (fpWord x) = x := by
  have hlt : x.val < Goldilocks.order := ZMod.val_lt (n := Goldilocks.order) x
  have hord : Goldilocks.order < 2 ^ 64 := by decide
  have h1 : (x.val % Goldilocks.order).toUInt64.toNat = x.val := by
    rw [Nat.mod_eq_of_lt hlt, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  unfold fpWord baseToFp Goldilocks.ofNat
  rw [Goldilocks.toZMod_ofUInt64, h1]
  exact ZMod.natCast_zmod_val (n := Goldilocks.order) x

/-! ## One matrix -/

/-- One fixed matrix of a tiling description: `rows` rows of `width` entries, entry `j` of row
`r` being `fixed r j`. -/
structure TilingFixedSpec where
  rows : ℕ
  width : ℕ
  fixed : ℕ → ℕ → Fp

instance : Inhabited TilingFixedSpec := ⟨⟨0, 0, fun _ _ => 0⟩⟩

/-- The rows of a fixed matrix as CertiFRI reads a fixed trace: canonical words. -/
def tilingFixedRows (s : TilingFixedSpec) : Array (Array Goldilocks) :=
  Array.ofFn (n := s.rows) fun r => Array.ofFn (n := s.width) fun j => fpWord (s.fixed r.val j.val)

theorem tilingFixedRows_size (s : TilingFixedSpec) : (tilingFixedRows s).size = s.rows := by
  simp [tilingFixedRows]

theorem tilingFixedRows_row_size (s : TilingFixedSpec) {r : ℕ} (hr : r < s.rows) :
    ((tilingFixedRows s).getD r #[]).size = s.width := by
  simp [tilingFixedRows, Array.getD_eq_getD_getElem?, hr]

theorem tilingFixedRows_getD (s : TilingFixedSpec) {r j : ℕ} (hr : r < s.rows)
    (hj : j < s.width) :
    ((tilingFixedRows s).getD r #[]).getD j 0 = fpWord (s.fixed r j) := by
  simp [tilingFixedRows, Array.getD_eq_getD_getElem?, hr, hj]

/-! ## The trace of a list of matrices -/

/-- **The fixed traces with one matrix per circuit**, in the order of the circuits. -/
def tiling2FixedTraceOfSpecs (specs : List TilingFixedSpec) : FixedTrace Goldilocks :=
  (specs.map tilingFixedRows).toArray

theorem tiling2FixedTraceOfSpecs_size (specs : List TilingFixedSpec) :
    (tiling2FixedTraceOfSpecs specs).size = specs.length := by
  simp [tiling2FixedTraceOfSpecs]

theorem fixedRows_tiling2FixedTraceOfSpecs (specs : List TilingFixedSpec) (ci : ℕ)
    (hci : ci < specs.length) :
    Cryptix.CertiFRI.Exec.Stark.fixedRows (tiling2FixedTraceOfSpecs specs) ci =
      tilingFixedRows (specs[ci]'hci) := by
  simp [Cryptix.CertiFRI.Exec.Stark.fixedRows, tiling2FixedTraceOfSpecs, Array.getD_eq_getD_getElem?, hci]

/-- **The shape check of a key against a list of matrices.** It reads the key and the `rows` and
`width` of the matrices, never an entry: there is one matrix per circuit, and every circuit has a
position under the commitment, the fixed height `rows > 0` and the fixed width `width` of its
matrix. -/
def tiling2FixedShapeB (sys : System Goldilocks Digest) (specs : List TilingFixedSpec) : Bool :=
  specs.length == sys.circuits.size &&
    (List.range specs.length).all fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome &&
        (sys.circuits.getD ci default).preprocessedHeight == (specs.getD ci default).rows &&
        decide (0 < (specs.getD ci default).rows) &&
        (sys.circuits.getD ci default).preprocessedWidth == (specs.getD ci default).width

theorem tiling2FixedShapeB_spec {sys : System Goldilocks Digest} {specs : List TilingFixedSpec}
    (h : tiling2FixedShapeB sys specs = true) :
    specs.length = sys.circuits.size ∧
      ∀ ci (hci : ci < specs.length),
        (sys.preprocessedIndices.getD ci none).isSome = true ∧
        (sys.circuits.getD ci default).preprocessedHeight = (specs[ci]'hci).rows ∧
        0 < (specs[ci]'hci).rows ∧
        (sys.circuits.getD ci default).preprocessedWidth = (specs[ci]'hci).width := by
  simp only [tiling2FixedShapeB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, fun ci hci => ?_⟩
  have hc := hall ci hci
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci, Option.getD_some] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- **The match by construction.** Under the shape check, the fixed trace of every circuit in
`tiling2FixedTraceOfSpecs specs` is its matrix. -/
theorem tilingFixedMatch_of_shape {sys : System Goldilocks Digest} {specs : List TilingFixedSpec}
    (h : tiling2FixedShapeB sys specs = true) (ci : ℕ) (hci : ci < specs.length) :
    TilingFixedMatch sys (tiling2FixedTraceOfSpecs specs) ci (specs[ci]'hci).rows
      (specs[ci]'hci).fixed := by
  obtain ⟨-, hall⟩ := tiling2FixedShapeB_spec h
  obtain ⟨hfix, hheight, hpos, hwidth⟩ := hall ci hci
  refine ⟨hfix, hheight, hpos, fun r hr j hj => ?_⟩
  simp only [fixedRowFp, hj, ↓reduceIte]
  rw [fixedRows_tiling2FixedTraceOfSpecs specs ci hci,
    tilingFixedRows_getD _ hr (hwidth ▸ hj), baseToFp_fpWord]

/-- `tilingFixedMatch_of_shape` at a matrix found by position. -/
theorem tilingFixedMatch_of_getElem? {sys : System Goldilocks Digest}
    {specs : List TilingFixedSpec} (h : tiling2FixedShapeB sys specs = true) {ci : ℕ}
    {s : TilingFixedSpec} (hs : specs[ci]? = some s) :
    TilingFixedMatch sys (tiling2FixedTraceOfSpecs specs) ci s.rows s.fixed := by
  obtain ⟨hci, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  exact tilingFixedMatch_of_shape h ci hci

/-! ## The shape checks of CertiFRI, as theorems -/

/-- The check of the key's fixed heights that `fixedTraceOk` makes besides the shape of the
traces, at the blowup `2 ^ lb`: no more positions than circuits, and every height is a power of
two whose coset, blown up, exists in the field. On the key only. -/
def tiling2FixedPow2B (sys : System Goldilocks Digest) (lb : ℕ) : Bool :=
  decide (sys.preprocessedIndices.size ≤ sys.circuits.size) &&
    (List.range sys.circuits.size).all fun ci =>
      (sys.circuits.getD ci default).preprocessedHeight ==
          2 ^ Nat.log2 (sys.circuits.getD ci default).preprocessedHeight &&
        decide (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight + lb ≤
          TwoAdicOps.twoAdicity (F := Goldilocks))

/-- The shape check of fixed traces at any blowup, for the constructed trace. -/
theorem fixedTraceOk_of_shape_aux {sys sys' : System Goldilocks Digest}
    {specs : List TilingFixedSpec} (h : tiling2FixedShapeB sys specs = true)
    (h2 : tiling2FixedPow2B sys sys'.fri.logBlowup = true)
    (hc : sys'.circuits = sys.circuits) (hi : sys'.preprocessedIndices = sys.preprocessedIndices) :
    Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys' (tiling2FixedTraceOfSpecs specs) = true := by
  obtain ⟨hlen, hall⟩ := tiling2FixedShapeB_spec h
  simp only [tiling2FixedPow2B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h2
  obtain ⟨hidx, hpow⟩ := h2
  unfold Cryptix.CertiFRI.Exec.Stark.fixedTraceOk
  rw [hc, hi]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨?_, hidx⟩, fun ci hci => ?_⟩
  · rw [tiling2FixedTraceOfSpecs_size, hlen]
  · have hci' : ci < specs.length := by rw [hlen]; exact hci
    obtain ⟨hfix, hheight, -, hwidth⟩ := hall ci hci'
    obtain ⟨hp, ht⟩ := hpow ci hci
    simp only [hfix, ↓reduceIte, fixedRows_tiling2FixedTraceOfSpecs specs ci hci']
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨⟨hp, ht⟩, ?_⟩, ?_⟩
    · rw [tilingFixedRows_size, hheight]
    · rw [Array.all_eq_true]
      intro r hr
      rw [tilingFixedRows_size] at hr
      have hsz := tilingFixedRows_row_size (specs[ci]'hci') hr
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [tilingFixedRows_size]; exact hr),
        Option.getD_some] at hsz
      rw [beq_iff_eq, hsz, hwidth]

/-- **`KeyChecks.fixedTraceOk` for the constructed trace**, from the shape check and the
power-of-two check of the key's heights at the key's blowup. -/
theorem fixedTraceOk_of_shape {sys : System Goldilocks Digest} {specs : List TilingFixedSpec}
    (h : tiling2FixedShapeB sys specs = true)
    (h2 : tiling2FixedPow2B sys sys.fri.logBlowup = true) :
    KeyChecks.fixedTraceOk sys (tiling2FixedTraceOfSpecs specs) = true :=
  fixedTraceOk_of_shape_aux h h2 rfl rfl

/-- **`fixedTraceOkZk` for the constructed trace** (a hiding key commits its fixed traces on the
doubled coset): from the shape check and the power-of-two check at one more doubling. -/
theorem fixedTraceOkZk_of_shape {sys : System Goldilocks Digest} {specs : List TilingFixedSpec}
    (h : tiling2FixedShapeB sys specs = true)
    (h2 : tiling2FixedPow2B sys (sys.fri.logBlowup + 1) = true) :
    fixedTraceOkZk sys (tiling2FixedTraceOfSpecs specs) = true :=
  fixedTraceOk_of_shape_aux (sys' := sys.zkFixedView) h h2 rfl rfl

/-! ## Option B (`MixedCompact`): shards, wide units, compact tables -/

section Mixed

variable (S : Periodic.Sharded Fp) (H HT : ℕ → ℕ) (wideUnits : List (Periodic.WideUnit Fp))
  (tables : List (Periodic.Compact Fp))

/-- **The fixed matrices of a mixed layout**, in the order of the key's circuits: shard `k` with
`H k` rows of `Periodic.fixedWidth S.width` entries (`S.fixedAt (S.layout k)`); every wide unit
with its `rows` rows of one entry, the row id `keyBase + r`; compact table `t` with `HT t` rows of
`3 + nFixed` entries (`fixedAt S.buses`). -/
def tiling2MixedFixedSpecs : List TilingFixedSpec :=
  (List.range S.shards.length).map (fun k =>
      ⟨H k, Periodic.fixedWidth S.width, S.fixedAt (S.layout k)⟩) ++
    (wideUnits.map (fun u =>
        ⟨u.rows, 1, fun r j => if j = 0 then ((u.keyBase + r : ℕ) : Fp) else 0⟩) ++
      tables.zipIdx.map (fun p => ⟨HT p.2, 3 + p.1.nFixed, p.1.fixedAt S.buses⟩))

/-- **The fixed traces of a mixed layout.** -/
def tiling2MixedFixedTrace : FixedTrace Goldilocks :=
  tiling2FixedTraceOfSpecs (tiling2MixedFixedSpecs S H HT wideUnits tables)

/-- The shape check of a key against a mixed layout (`tiling2FixedShapeB`). -/
def tiling2MixedFixedShapeB (sys : System Goldilocks Digest) : Bool :=
  tiling2FixedShapeB sys (tiling2MixedFixedSpecs S H HT wideUnits tables)

theorem tiling2MixedFixedSpecs_length :
    (tiling2MixedFixedSpecs S H HT wideUnits tables).length =
      S.shards.length + wideUnits.length + tables.length := by
  simp [tiling2MixedFixedSpecs, Nat.add_assoc]

theorem tiling2MixedFixedSpecs_shard {k : ℕ} (hk : k < S.shards.length) :
    (tiling2MixedFixedSpecs S H HT wideUnits tables)[k]? =
      some ⟨H k, Periodic.fixedWidth S.width, S.fixedAt (S.layout k)⟩ := by
  unfold tiling2MixedFixedSpecs
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [hk]

theorem tiling2MixedFixedSpecs_wide {t : ℕ} (ht : t < wideUnits.length) :
    (tiling2MixedFixedSpecs S H HT wideUnits tables)[S.shards.length + t]? =
      some ⟨(wideUnits[t]'ht).rows, 1,
        fun r j => if j = 0 then (((wideUnits[t]'ht).keyBase + r : ℕ) : Fp) else 0⟩ := by
  unfold tiling2MixedFixedSpecs
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using ht)]
  simp [ht]

theorem tiling2MixedFixedSpecs_table {t : ℕ} (ht : t < tables.length) :
    (tiling2MixedFixedSpecs S H HT wideUnits tables)[S.shards.length + wideUnits.length + t]? =
      some ⟨HT t, 3 + (tables[t]'ht).nFixed, (tables[t]'ht).fixedAt S.buses⟩ := by
  unfold tiling2MixedFixedSpecs
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [show S.shards.length + wideUnits.length + t - S.shards.length = wideUnits.length + t by omega,
    List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  simp [ht]

variable {S H HT wideUnits tables} {sys : System Goldilocks Digest}

/-- **`OuterTiling2MixedLink.shardFixed` by construction.** -/
theorem tiling2Mixed_shardFixed
    (h : tiling2MixedFixedShapeB S H HT wideUnits tables sys = true) :
    ∀ k < S.shards.length,
      TilingFixedMatch sys (tiling2MixedFixedTrace S H HT wideUnits tables) k (H k)
        (S.fixedAt (S.layout k)) :=
  fun _ hk => tilingFixedMatch_of_getElem? h (tiling2MixedFixedSpecs_shard S H HT wideUnits tables hk)

/-- **`OuterTiling2MixedLink.wideFixed` by construction.** -/
theorem tiling2Mixed_wideFixed
    (h : tiling2MixedFixedShapeB S H HT wideUnits tables sys = true) :
    ∀ t (ht : t < wideUnits.length),
      TilingFixedMatch sys (tiling2MixedFixedTrace S H HT wideUnits tables)
        (S.shards.length + t) (wideUnits[t]'ht).rows
        (fun r j => if j = 0 then (((wideUnits[t]'ht).keyBase + r : ℕ) : Fp) else 0) :=
  fun _ ht => tilingFixedMatch_of_getElem? h (tiling2MixedFixedSpecs_wide S H HT wideUnits tables ht)

/-- **`OuterTiling2MixedLink.tableFixed` by construction.** -/
theorem tiling2Mixed_tableFixed
    (h : tiling2MixedFixedShapeB S H HT wideUnits tables sys = true) :
    ∀ t (ht : t < tables.length),
      TilingFixedMatch sys (tiling2MixedFixedTrace S H HT wideUnits tables)
        (S.shards.length + wideUnits.length + t) (HT t)
        ((tables[t]'ht).fixedAt S.buses) :=
  fun _ ht => tilingFixedMatch_of_getElem? h (tiling2MixedFixedSpecs_table S H HT wideUnits tables ht)

/-- `KeyChecks.fixedTraceOk` for the fixed traces of a mixed layout. -/
theorem tiling2Mixed_fixedTraceOk
    (h : tiling2MixedFixedShapeB S H HT wideUnits tables sys = true)
    (h2 : tiling2FixedPow2B sys sys.fri.logBlowup = true) :
    KeyChecks.fixedTraceOk sys (tiling2MixedFixedTrace S H HT wideUnits tables) = true :=
  fixedTraceOk_of_shape h h2

/-- `fixedTraceOkZk` for the fixed traces of a mixed layout. -/
theorem tiling2Mixed_fixedTraceOkZk
    (h : tiling2MixedFixedShapeB S H HT wideUnits tables sys = true)
    (h2 : tiling2FixedPow2B sys (sys.fri.logBlowup + 1) = true) :
    fixedTraceOkZk sys (tiling2MixedFixedTrace S H HT wideUnits tables) = true :=
  fixedTraceOkZk_of_shape h h2

end Mixed

/-! ## Option C (`SingleCircuit`): one packed circuit -/

/-- The one fixed matrix of a packed layout: `rows` rows of `width` entries of
`(pack (compactSystemAirs S H tables HT) rows).fixed`. The width is the key's
(`TilingCircuitSem.fixedWidth_eq` ties it to the packed circuit's). -/
def tiling2SingleFixedSpecs (S : Periodic.Sharded Fp) (H : ℕ → ℕ)
    (tables : List (Periodic.Compact Fp)) (HT : ℕ → ℕ) (rows width : ℕ) : List TilingFixedSpec :=
  [⟨rows, width, (pack (compactSystemAirs S H tables HT) rows).fixed⟩]

/-- **`OuterTiling2SingleLink.packedFixed` by construction.** -/
theorem tiling2Single_packedFixed {sys : System Goldilocks Digest} {S : Periodic.Sharded Fp}
    {H : ℕ → ℕ} {tables : List (Periodic.Compact Fp)} {HT : ℕ → ℕ} {rows width : ℕ}
    (h : tiling2FixedShapeB sys (tiling2SingleFixedSpecs S H tables HT rows width) = true) :
    TilingFixedMatch sys
      (tiling2FixedTraceOfSpecs (tiling2SingleFixedSpecs S H tables HT rows width)) 0 rows
      (pack (compactSystemAirs S H tables HT) rows).fixed :=
  tilingFixedMatch_of_getElem? h (s := ⟨rows, width, _⟩) rfl

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.baseToFp_fpWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseToFp_fpWord

/-- info: 'Ix.Cert.ProgramBridge.tilingFixedMatch_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilingFixedMatch_of_shape

/-- info: 'Ix.Cert.ProgramBridge.fixedTraceOk_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedTraceOk_of_shape

/-- info: 'Ix.Cert.ProgramBridge.fixedTraceOkZk_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedTraceOkZk_of_shape

/-- info: 'Ix.Cert.ProgramBridge.tiling2Mixed_shardFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2Mixed_shardFixed

/-- info: 'Ix.Cert.ProgramBridge.tiling2Mixed_wideFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2Mixed_wideFixed

/-- info: 'Ix.Cert.ProgramBridge.tiling2Mixed_tableFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2Mixed_tableFixed

/-- info: 'Ix.Cert.ProgramBridge.tiling2Single_packedFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2Single_packedFixed


end Ix.Cert.ProgramBridge
