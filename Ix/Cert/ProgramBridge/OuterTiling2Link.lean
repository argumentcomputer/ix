import Ix.Cert.ProgramBridge.OuterTiling2Key
import Ix.Cert.ProgramBridge.OuterConsumer
import Ix.Cert.IxVMBridge.Adapt
import Ix.Cert.IxVMBridge.AdaptZk
import Aiur.Tiling.Claims
import Ix.Cert.AiurCompression.DepthBridge
import Aiur.Tiling.SingleCircuit

set_option autoImplicit false

/-! # Semantic link and consumers for `LeanTiling2V1` outer systems (Options B & C)

Connects a CertiFRI outer system `sys : System Goldilocks Digest` with fixed traces
`T : FixedTrace Goldilocks` directly to BOTH `LeanTiling2V1` backends:

* **Option B (`OuterTiling2MixedLink`):** 4-circuit (or general `shards + wideUnits + tables`)
  mixed narrow-shard + wide-unit + compact-table layout, consumed via
  `Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported`.
* **Option C (`OuterTiling2SingleLink`):** 1-circuit horizontally packed layout
  (`SingleCircuit.pack (SingleCircuit.compactSystemAirs S H tables HT) rows`), consumed via
  `Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported`.

Because `Aiur.Tiling.Circuit` constraints and lookups are purely row-local (no `Next` row and no
`IsFirstRow`/`IsLastRow` selectors), the semantic link (`TilingCircuitSem`, `TilingFixedMatch`) is
directly expressed over `Aiur.Scalar.Circuit.ArithExpr` and `Aiur.Tiling.Lookup`, and handles
transparent field-balance (`OneShardStatementHoldsFieldPlainBase`), transparent integer-balance
(`OneShardStatementHoldsPlainBase` via `oneShardStatementHoldsFieldPlainBase_of_plainBase`), and
hiding (`OneShardStatementHoldsFieldPlainFixedBaseZk`) statements uniformly — delivering both
`EvalFn` and claimed `ObsFn + CallsInROM + ClaimTable + CallsClaimed + FieldArgsBoundedOn (2 ^ 39)`
consumers (with `tiling2RetainedOkB`).

For Option C (`sys.circuits.size = 1`), `trimmed_padded2_request_ne_zero` proves unconditionally
that circuit `0` MUST be active in any accepted proof carrying the request claims — no
`rejectInactivePreprocessed` guard is required. -/

namespace Ix.Cert.ProgramBridge

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Exec.Stark GoldilocksExt3
open CertiFri.Stark.Model (sweep circuitItems)
open Polynomial
open Ix.Cert.MultiStark (Fp baseToFp itemsLedger itemsLedger_append
  trimmed_ledger_zero_of_balanced)
open Ix.Cert.IxVMBridge
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling hiding Circuit Lookup System
open Aiur.Tiling.Bridge (encode unitCircuit unitOk checkEnables)
open Aiur.Tiling.SingleCircuit (compactSystemAirs pack sliceMain)
open Aiur.Generic.SourceSemantics (EvalFn ObsFn CallsInROM ClaimTable CallsClaimed FieldArgsBoundedOn)

/-- The base field `Fp` embedded into `Fp3Model`. -/
local notation "ε" => Ix.Cert.MultiStark.K.embedHom

/-! ## Row-local `Tiling.Circuit` semantics on a CertiFRI row -/

/-- Evaluate a row-local `Aiur.Scalar.Circuit.ArithExpr Fp` on a CertiFRI `RowValues R` for a
tiling circuit of main width `W` (variables `< W` read `v.main`, variables `≥ W` read
`v.preprocessed` at `j - W`, constants are mapped through `φ`). -/
def tilingExprVal {R : Type} [CommRing R] (φ : Fp →+* R) (W : ℕ) (v : RowValues R) :
    Aiur.Scalar.Circuit.ArithExpr Fp → R
  | .const c => φ c
  | .var j => if j < W then v.main.getD j 0 else v.preprocessed.getD (j - W) 0
  | .add l r => tilingExprVal φ W v l + tilingExprVal φ W v r
  | .sub l r => tilingExprVal φ W v l - tilingExprVal φ W v r
  | .mul l r => tilingExprVal φ W v l * tilingExprVal φ W v r

/-- When `e` is in-bounds for `W + FW` and `v.main`/`v.preprocessed` agree with `φ ∘ m` and
`φ ∘ f` below `W` and `FW`, `tilingExprVal` equals `φ` of `ArithExpr.denote` on the combined
row assignment. -/
theorem tilingExprVal_eq_of_inBounds {R : Type} [CommRing R] (φ : Fp →+* R) {W FW : ℕ}
    (v : RowValues R) (m f : ℕ → Fp)
    (hm : ∀ j < W, v.main.getD j 0 = φ (m j))
    (hf : ∀ j < FW, v.preprocessed.getD j 0 = φ (f j)) :
    ∀ {e : Aiur.Scalar.Circuit.ArithExpr Fp}, e.inBounds (W + FW) = true →
      tilingExprVal φ W v e =
        φ (e.denote fun x => if x < W then m x else f (x - W))
  | .const c, _ => rfl
  | .var x, hx => by
    have hlt : x < W + FW := (SingleCircuit.inBounds_var (W + FW) x).mp hx
    simp only [tilingExprVal, Aiur.Scalar.Circuit.ArithExpr.denote]
    by_cases hxw : x < W
    · simp only [hxw, ↓reduceIte]
      exact hm x hxw
    · simp only [hxw, ↓reduceIte]
      exact hf (x - W) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hxw) hlt)
  | .add l r, hlr => by
    obtain ⟨hl, hr⟩ := (SingleCircuit.inBounds_add (W + FW) l r).mp hlr
    simp only [tilingExprVal, Aiur.Scalar.Circuit.ArithExpr.denote, map_add]
    rw [tilingExprVal_eq_of_inBounds φ v m f hm hf hl,
      tilingExprVal_eq_of_inBounds φ v m f hm hf hr]
  | .sub l r, hlr => by
    obtain ⟨hl, hr⟩ := (SingleCircuit.inBounds_sub (W + FW) l r).mp hlr
    simp only [tilingExprVal, Aiur.Scalar.Circuit.ArithExpr.denote, map_sub]
    rw [tilingExprVal_eq_of_inBounds φ v m f hm hf hl,
      tilingExprVal_eq_of_inBounds φ v m f hm hf hr]
  | .mul l r, hlr => by
    obtain ⟨hl, hr⟩ := (SingleCircuit.inBounds_mul (W + FW) l r).mp hlr
    simp only [tilingExprVal, Aiur.Scalar.Circuit.ArithExpr.denote, map_mul]
    rw [tilingExprVal_eq_of_inBounds φ v m f hm hf hl,
      tilingExprVal_eq_of_inBounds φ v m f hm hf hr]

/-- **Semantic agreement between one CertiFRI key circuit `kc` and one `Aiur.Tiling.Circuit Fp` `C`.**
Static identity of the two circuit descriptions as functions of a row `v : RowValues R`. -/
structure TilingCircuitSem (kc : CertiFri.Stark.Circuit Goldilocks)
    (C : Aiur.Tiling.Circuit Fp) : Prop where
  mainWidth_eq : kc.mainWidth = C.width
  fixedWidth_eq : kc.preprocessedWidth = C.fixedWidth
  inBounds : SingleCircuit.Circuit.inBounds C = true
  constraints : ∀ {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R),
    (∀ z ∈ kc.graph.zeros, keyNodeVal φ kc v z = 0) →
    ∀ e ∈ C.constraints, tilingExprVal φ C.width v e = 0
  lookups : ∀ {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R),
    (kc.graph.lookups.toList.map fun lk =>
      (keyNodeVal φ kc v lk.multiplicity,
        lk.args.toList.map (keyNodeVal φ kc v))).Perm
    (C.lookups.map fun l =>
      (tilingExprVal φ C.width v l.multiplicity,
        l.args.map (tilingExprVal φ C.width v)))

/-- **Agreement between circuit `ci`'s fixed trace in `T` and an `Aiur.Tiling` fixed matrix `fixed`
of height `rows > 0`.** -/
structure TilingFixedMatch (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (ci rows : ℕ) (fixed : ℕ → ℕ → Fp) : Prop where
  hasFixed : (sys.preprocessedIndices.getD ci none).isSome = true
  height_eq : (sys.circuits.getD ci default).preprocessedHeight = rows
  rows_pos : 0 < rows
  agree : ∀ r < rows, ∀ j < (sys.circuits.getD ci default).preprocessedWidth,
    fixedRowFp sys T ci r j = fixed r j

/-- The main-column trace read off a CertiFRI stage-1 table `tt` for key circuit `kc`. -/
def tilingMainOfTable (kc : CertiFri.Stark.Circuit Goldilocks) (tt : ℕ → ℕ → Goldilocks) :
    ℕ → ℕ → Fp :=
  fun r j => baseToFp (tt r (kc.preprocessedWidth + j))

/-- The row assignment combining main trace `main` and fixed matrix `fixed` for main width `W`. -/
def tilingAssign (W : ℕ) (fixed : ℕ → ℕ → Fp) (main : ℕ → ℕ → Fp) (r : ℕ) :
    Aiur.Scalar.Circuit.Var → Fp :=
  fun v => if v < W then main r v else fixed r (v - W)

/-- The base-field lookup items emitted by `C` on rows `0 .. H - 1`. -/
def tilingCircuitItems (C : Aiur.Tiling.Circuit Fp) (fixed : ℕ → ℕ → Fp) (main : ℕ → ℕ → Fp)
    (H : ℕ) : List (Fp × List Fp) :=
  (List.range H).flatMap fun r =>
    C.lookups.map fun l =>
      (l.multiplicity.denote (tilingAssign C.width fixed main r),
        l.tuple (tilingAssign C.width fixed main r))

theorem itemsLedger_tilingCircuitItems (C : Aiur.Tiling.Circuit Fp) (fixed : ℕ → ℕ → Fp)
    (main : ℕ → ℕ → Fp) (H : ℕ) :
    itemsLedger (tilingCircuitItems C fixed main H) =
      ∑ r ∈ Finset.range H, C.rowLedger (tilingAssign C.width fixed main r) := by
  unfold tilingCircuitItems
  rw [itemsLedger_flatMap, Aiur.Tiling.System.finset_sum_range_list]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [itemsLedger, Aiur.Tiling.Circuit.rowLedger, Aiur.Tiling.Lookup.entry, List.map_map]
  rfl

/-- **Constraint transfer for one `Tiling.Circuit`**: if the key circuit's zeros vanish on every
row of the base-field table `tt` of height `2^k = rows` and `tt`'s fixed columns equal `T`, then
every constraint of `C` holds on `tilingAssign C.width fixed (tilingMainOfTable kc tt) r`. -/
theorem tilingCircuit_holds_of_zeros {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {ci rows k : ℕ} {C : Aiur.Tiling.Circuit Fp} {fixed : ℕ → ℕ → Fp}
    (hsem : TilingCircuitSem (sys.circuits.getD ci default) C)
    (hfix : TilingFixedMatch sys T ci rows fixed)
    (hpow : 2 ^ k = rows)
    (tt : ℕ → ℕ → Goldilocks)
    (hfixcol : ∀ r < 2 ^ k, ∀ j < (sys.circuits.getD ci default).preprocessedWidth,
      tt r j = ((fixedRows T ci).getD r #[]).getD j 0)
    (hzeros : ∀ r < 2 ^ k, ∀ z ∈ (sys.circuits.getD ci default).graph.zeros,
      (sweep Goldilocks.toZMod (sys.circuits.getD ci default).graph.nodes
        (tableRow (sys.circuits.getD ci default) Goldilocks.toZMod k tt r)).getD z 0 = 0) :
    ∀ r < rows,
      Aiur.Scalar.Circuit.Satisfies C.constraints
        (tilingAssign C.width fixed (tilingMainOfTable (sys.circuits.getD ci default) tt) r) := by
  set kc := sys.circuits.getD ci default
  intro r hr e he
  have hrk : r < 2 ^ k := hpow.symm ▸ hr
  obtain ⟨hm, -, hp⟩ := tableRow_agree kc k tt hrk
  have hm' : ∀ j < C.width,
      (tableRow kc Goldilocks.toZMod k tt r).main.getD j 0 =
        RingHom.id Fp (tilingMainOfTable kc tt r j) := by
    intro j hj
    rw [hm j, tableTrace_mainRow_lt (hsem.mainWidth_eq.symm ▸ hj)]
    rfl
  have hf' : ∀ j < C.fixedWidth,
      (tableRow kc Goldilocks.toZMod k tt r).preprocessed.getD j 0 =
        RingHom.id Fp (fixed r j) := by
    intro j hj
    have hj' : j < kc.preprocessedWidth := hsem.fixedWidth_eq.symm ▸ hj
    rw [hp j, tableTrace_prepRow_lt hj', hfixcol r hrk j hj']
    have hfr := hfix.agree r hr j hj'
    simp only [fixedRowFp] at hfr
    rw [ite_eq_left hj'] at hfr
    exact hfr
  have hval := hsem.constraints (RingHom.id Fp) (tableRow kc Goldilocks.toZMod k tt r)
    (fun z hz => hzeros r hrk z hz) e he
  have hin := SingleCircuit.circuit_inBounds_constraint hsem.inBounds he
  rw [tilingExprVal_eq_of_inBounds (RingHom.id Fp) (tableRow kc Goldilocks.toZMod k tt r)
    (tilingMainOfTable kc tt r) (fixed r) hm' hf' hin] at hval
  exact hval

/-- **Lookup permutation transfer for one `Tiling.Circuit`**: on the trace domain, the CertiFRI
`stage1Items` of circuit `p.1` are a permutation of the `ε`-mapped `tilingCircuitItems` of `C`. -/
theorem tilingCircuit_stage1Items_perm {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {hdr : ShardHeader Goldilocks Digest} {p : ℕ × ℕ} {rows : ℕ}
    {C : Aiur.Tiling.Circuit Fp} {fixed : ℕ → ℕ → Fp}
    (hsem : TilingCircuitSem (sys.circuits.getD p.1 default) C)
    (hfix : TilingFixedMatch sys T p.1 rows fixed)
    (hpow : 2 ^ hdr.logDegrees.getD p.2 0 = rows)
    (hk : hdr.logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → Fp3Model[X])
    (tt : ℕ → ℕ → Goldilocks)
    (hs : ∀ r < 2 ^ hdr.logDegrees.getD p.2 0, ∀ i : Fin (w1 (sys.circuits.getD p.1 default)),
      (s i).eval (GoldilocksExt3.starkModel.gen (hdr.logDegrees.getD p.2 0) ^ r) =
        GoldilocksExt3.starkModel.base.toModel (tt r i))
    (hfixcol : ∀ r < 2 ^ hdr.logDegrees.getD p.2 0,
      ∀ j < (sys.circuits.getD p.1 default).preprocessedWidth,
        tt r j = ((fixedRows T p.1).getD r #[]).getD j 0) :
    (stage1Items GoldilocksExt3.starkModel sys hdr p s).Perm
      ((tilingCircuitItems C fixed (tilingMainOfTable (sys.circuits.getD p.1 default) tt) rows).map
        fun it => (ε it.1, it.2.map ε)) := by
  let kc := sys.circuits.getD p.1 default
  unfold stage1Items colsItems circuitItems tilingCircuitItems
  rw [hpow, List.map_flatMap]
  refine List.Perm.flatMap_left _ fun r hr => ?_
  have hr' : r < rows := List.mem_range.mp hr
  have hrk : r < 2 ^ hdr.logDegrees.getD p.2 0 := hpow.symm ▸ hr'
  obtain ⟨hm, -, hp⟩ := colsPlainRow_agree hdr.logDegrees p hk s tt hs hrk
  have hm' : ∀ j < C.width,
      (colsPlainRow GoldilocksExt3.starkModel sys hdr.logDegrees p
          (colsOfTuple kc 0 s) r).main.getD j 0 =
        ε (tilingMainOfTable kc tt r j) := by
    intro j hj
    rw [hm j, tableTrace_mainRow_lt (hsem.mainWidth_eq.symm ▸ hj)]
    rfl
  have hf' : ∀ j < C.fixedWidth,
      (colsPlainRow GoldilocksExt3.starkModel sys hdr.logDegrees p
          (colsOfTuple kc 0 s) r).preprocessed.getD j 0 =
        ε (fixed r j) := by
    intro j hj
    have hj' : j < kc.preprocessedWidth := hsem.fixedWidth_eq.symm ▸ hj
    rw [hp j, tableTrace_prepRow_lt hj', hfixcol r hrk j hj']
    have hfr := hfix.agree r hr' j hj'
    simp only [fixedRowFp] at hfr
    rw [ite_eq_left hj'] at hfr
    exact congrArg ε hfr
  have hperm := hsem.lookups ε
    (colsPlainRow GoldilocksExt3.starkModel sys hdr.logDegrees p (colsOfTuple kc 0 s) r)
  refine hperm.trans (List.Perm.of_eq ?_)
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  have hlk := SingleCircuit.circuit_inBounds_lookup hsem.inBounds hl
  have hmult := SingleCircuit.lookup_inBounds_mult hlk
  have hargs : ∀ a ∈ l.args, a.inBounds (C.width + C.fixedWidth) = true := by
    simp only [SingleCircuit.Lookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hlk
    exact hlk.2
  simp only [Function.comp_apply, Prod.mk.injEq, Aiur.Tiling.Lookup.tuple]
  refine ⟨tilingExprVal_eq_of_inBounds ε _ _ _ hm' hf' hmult, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left fun a ha =>
    tilingExprVal_eq_of_inBounds ε _ _ _ hm' hf' (hargs a ha)

/-! ## Request claim rows and non-vanishing of the trimmed request ledger -/

/-- The narrow-encoded claim rows of an entry root, matching `requestRows` in
`MultiStark/MultiStark/Export/TilingExport2.lean`. -/
def requestClaimRows (S : Periodic.Sharded Fp) (idOf : String → Nat)
    (root : Aiur.Circuit.Message Fp) : List (List Fp) :=
  let part := Part.request S.width (encode idOf root)
  if part.chunks.isEmpty then [S.encode2 part.tuple]
  else (List.range part.chunks.length).map fun c => S.encode2 (part.chunkTuple c)

private theorem request_weight_eq_one (W : Nat) (t : List Fp) :
    (Part.request W t).weight = 1 ∧ (Part.request W t).cweights = [] := by
  unfold Part.request
  cases t with
  | nil => exact ⟨rfl, rfl⟩
  | cons tag rest =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons sub payload =>
      by_cases h : payload.length + 1 ≤ W <;> simp [h]

/-- **Exact ledger equality between `requestClaimRows` (each with multiplicity `1`) and
`S.padded2 (Part.request S.width (encode idOf root))`.** -/
theorem itemsLedger_requestClaimRows (S : Periodic.Sharded Fp) (idOf : String → Nat)
    (root : Aiur.Circuit.Message Fp) :
    itemsLedger ((requestClaimRows S idOf root).map fun c => ((1 : Fp), c)) =
      S.padded2 (Part.request S.width (encode idOf root)) := by
  set p := Part.request S.width (encode idOf root)
  obtain ⟨hw, hcw⟩ : p.weight = 1 ∧ p.cweights = [] :=
    request_weight_eq_one S.width (encode idOf root)
  unfold requestClaimRows Periodic.Sharded.padded2 Part.narrow
  change itemsLedger ((if p.chunks.isEmpty then [S.encode2 p.tuple]
    else (List.range p.chunks.length).map fun c => S.encode2 (p.chunkTuple c)).map fun c => ((1 : Fp), c)) =
    Finsupp.mapDomain S.encode2 (if p.chunks = [] then p.wide
      else ∑ c ∈ Finset.range p.chunks.length, Finsupp.single (p.chunkTuple c) (p.cweight c))
  by_cases hc : p.chunks = []
  · simp [hc, Part.wide, hw, itemsLedger]
  · have hce : p.chunks.isEmpty = false := by
      cases h : p.chunks with
      | nil => exact absurd h hc
      | cons _ _ => rfl
    simp only [hce, Bool.false_eq_true, ↓reduceIte, hc, itemsLedger, List.map_map,
      Function.comp_def]
    rw [Finsupp.mapDomain_finsetSum, Aiur.Tiling.System.finset_sum_range_list]
    congr 1
    apply List.map_congr_left
    intro c _
    simp [Finsupp.mapDomain_single, Part.cweight, hcw, hw]

/-- `S.Separated bound` holds from `S.check = true` and the standard Goldilocks bounds. -/
theorem sharded_separated_of_check {S : Periodic.Sharded Fp} (ok : S.check = true)
    {bound : Nat} (hbound : bound ≤ 2 ^ 63)
    (codesBound : ∀ e ∈ S.buses, e.2.1 < bound)
    (labels : Periodic.copyKey S.labelTotal < bound) :
    S.Separated bound := by
  obtain ⟨keyed, -, -, nodup, mods⟩ := Periodic.Sharded.check_parts ok
  have hvalid := S.system.valid_of_checkKeyed keyed
  exact {
    small := Aiur.Tiling.Goldilocks.smallCast hbound
    width := by simpa [Periodic.Sharded.system] using hvalid.width.1
    codes := fun e he => ⟨codesBound e he, mods e he⟩
    nodup := nodup
    labels := labels
  }

/-- **The trimmed narrow request ledger never vanishes.** Used in Option C (`SingleCircuit`) to
rule out an inactive circuit `0` without needing `rejectInactivePreprocessed`. -/
theorem trimmed_padded2_request_ne_zero {S : Periodic.Sharded Fp} (ok : S.check = true)
    {bound : Nat} (hbound : bound ≤ 2 ^ 63)
    (codesBound : ∀ e ∈ S.buses, e.2.1 < bound)
    (labels : Periodic.copyKey S.labelTotal < bound)
    {idOf : String → Nat} {root : Aiur.Circuit.Message Fp}
    (req : (Part.request S.width (encode idOf root)).checkRequest S.system
      (encode idOf root) = true)
    (req2 : S.checkRequest2 (Part.request S.width (encode idOf root)) = true) :
    Finsupp.mapDomain trimZeros (S.padded2 (Part.request S.width (encode idOf root))) ≠ 0 := by
  set p := Part.request S.width (encode idOf root)
  obtain ⟨hw, hcw⟩ : p.weight = 1 ∧ p.cweights = [] :=
    request_weight_eq_one S.width (encode idOf root)
  have sep := sharded_separated_of_check ok hbound codesBound labels
  have hReq := Part.Request.of_check req
  by_cases hc : p.chunks = []
  · intro hzero
    have h1 : Finsupp.mapDomain trimZeros (S.padded2 p) =
        Finsupp.single (trimZeros (S.encode2 p.tuple)) (1 : Fp) := by
      simp [Periodic.Sharded.padded2, Part.narrow, hc, Part.wide, hw]
    rw [h1] at hzero
    have h0 := congrArg (fun f => f (trimZeros (S.encode2 p.tuple))) hzero
    simp at h0
  · intro hzero
    have hlen : 2 ≤ p.chunks.length := by
      rcases hReq.formed with ⟨he, _⟩ | ⟨h2, _⟩
      · exact absurd he hc
      · exact h2
    have hpos : 0 < p.chunks.length := by omega
    have hsum : Finsupp.mapDomain trimZeros (S.padded2 p) =
        ∑ c ∈ Finset.range p.chunks.length,
          Finsupp.single (trimZeros (S.encode2 (p.chunkTuple c))) (1 : Fp) := by
      simp only [Periodic.Sharded.padded2, Part.narrow, hc, ↓reduceIte,
        Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
      apply Finset.sum_congr rfl
      intro c _
      simp [Part.cweight, hcw, hw]
    have hshape : ∀ c < p.chunks.length, S.Shape (S.encode2 (p.chunkTuple c)) := by
      intro c hc'
      have hkey : ((p.tag, Aiur.Tiling.chunkSub p.rom p.sub c),
          (p.chunks.getD c []).length + 1) ∈ Periodic.Sharded.rowKeys p := by
        simp only [Periodic.Sharded.rowKeys, hc, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨c, hc', rfl⟩
      have hok := List.all_eq_true.mp req2 _ hkey
      cases hl : S.buses.lookup (p.tag, Aiur.Tiling.chunkSub p.rom p.sub c) with
      | none => simp [hl] at hok
      | some e =>
        obtain ⟨code, lane⟩ := e
        simp only [hl, decide_eq_true_eq] at hok
        refine Or.inl ⟨((p.tag, Aiur.Tiling.chunkSub p.rom p.sub c), code, lane),
          List.mem_of_lookup_eq_some hl, ?_, ?_⟩
        · simp [Periodic.Sharded.encode2, Part.chunkTuple, hl]
        · simp only [Periodic.Sharded.encode2, Part.chunkTuple, hl, List.length_cons,
            List.length_append, List.length_replicate]
          cases lane <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
    have hdistinct : ∀ c < p.chunks.length, c ≠ 0 →
        S.encode2 (p.chunkTuple c) ≠ S.encode2 (p.chunkTuple 0) := by
      intro c hc' hne heq
      have hkey : ∀ j < p.chunks.length, ∃ code lane,
          S.buses.lookup (p.tag, Aiur.Tiling.chunkSub p.rom p.sub j) = some (code, lane) := by
        intro j hj
        have hmem : ((p.tag, Aiur.Tiling.chunkSub p.rom p.sub j),
            (p.chunks.getD j []).length + 1) ∈ Periodic.Sharded.rowKeys p := by
          simp only [Periodic.Sharded.rowKeys, hc, ↓reduceIte, List.mem_map, List.mem_range]
          exact ⟨j, hj, rfl⟩
        have hok := List.all_eq_true.mp req2 _ hmem
        cases hl : S.buses.lookup (p.tag, Aiur.Tiling.chunkSub p.rom p.sub j) with
        | none => simp [hl] at hok
        | some e => exact ⟨e.1, e.2, rfl⟩
      obtain ⟨code_c, lane_c, hlc⟩ := hkey c hc'
      obtain ⟨code_0, lane_0, hl0⟩ := hkey 0 hpos
      have hhead := congrArg List.head? heq
      simp only [Periodic.Sharded.encode2, Part.chunkTuple, hlc, hl0, List.cons_append,
        List.head?_cons, Option.some.injEq] at hhead
      have hm_c := List.mem_of_lookup_eq_some hlc
      have hm_0 := List.mem_of_lookup_eq_some hl0
      have hcode_eq : code_c = code_0 :=
        sep.small.inj (sep.codes _ hm_c).1 (sep.codes _ hm_0).1 hhead
      have hentry_eq := List.inj_on_of_nodup_map sep.nodup hm_c hm_0 hcode_eq
      have hsub_eq : Aiur.Tiling.chunkSub p.rom p.sub c = Aiur.Tiling.chunkSub p.rom p.sub 0 := by
        exact congrArg (fun x => x.1.2) hentry_eq
      have hrole_c := (hReq.rowsIn.2 hc c hc').1
      have hrole_0 := (hReq.rowsIn.2 hc 0 hpos).1
      rw [hsub_eq, hrole_0, Option.some.injEq, Prod.mk.injEq, Option.some.injEq,
        Prod.mk.injEq] at hrole_c
      exact hne hrole_c.2.1.symm
    have hval := congrArg (fun f => f (trimZeros (S.encode2 (p.chunkTuple 0)))) hzero
    rw [hsum, Finsupp.zero_apply, Finsupp.finsetSum_apply] at hval
    have hsingle : (∑ c ∈ Finset.range p.chunks.length,
        Finsupp.single (trimZeros (S.encode2 (p.chunkTuple c))) (1 : Fp)
          (trimZeros (S.encode2 (p.chunkTuple 0)))) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro c hc_mem hne
        have hc' := Finset.mem_range.mp hc_mem
        rw [Finsupp.single_apply, ite_eq_right]
        intro heq
        exact hdistinct c hc' hne (sep.injOn (hshape c hc') (hshape 0 hpos) heq)
      · intro hnot
        exact absurd (Finset.mem_range.mpr hpos) hnot
    rw [hsingle] at hval
    exact one_ne_zero hval

/-! ## Bundled export metadata for `LeanTiling2V1` links -/

/-- Shared static export data for a Goldilocks `LeanTiling2V1` program compilation
(used by both Option B `OuterTiling2MixedLink` and Option C `OuterTiling2SingleLink`). -/
structure Tiling2ExportBase where
  source : Generic.Source Fp
  entries : List String
  specialized : Generic.Specialized source entries
  compiled : GenericArtifact specialized
  prepared : Physical.Prepared compiled.artifact
  cfg : Depth.Config
  certified : Depth.Certified cfg prepared.system ∨ Physical.Prepared.DepthCertified compiled prepared cfg
  id : String → Except String Nat
  plan : Grouping.Plan (Depth.system cfg prepared.system) id
  activated : plan.WellFormedActivation
  callables : List String
  idOf : String → Nat
  hid : idOf = callables.idxOf
  S : Periodic.Sharded Fp
  ok : S.check = true
  units : List (Chip Fp × Option (Aiur.Tiling.Unroll Fp))
  chipsIn : ∀ u ∈ units, u.1 ∈ plan.singles
  unrolled : ∀ u ∈ units, unitOk idOf u = true
  wide : List (Aiur.Tiling.Circuit Fp)
  groups : List (List (List Nat))
  circuits : S.system.circuits = List.zipWith Aiur.Tiling.Circuit.mergeBy wide groups
  wideEq : wide = units.map (unitCircuit idOf)
  lenG : groups.length = wide.length
  merged : ∀ j (hw : j < wide.length) (hg : j < groups.length), wide[j].checkMerge groups[j] = true
  ν : Fp → Nat
  tables : List (Periodic.Compact Fp)
  tablesOk : Periodic.checkTables S ν tables = true
  mapsIn : ∀ T ∈ tables, T.checkMap S = true → ∀ q ∈ T.parts,
    q.tag :: q.sub :: q.payload ∈ (Depth.system cfg prepared.system).mapClaims.map (encode idOf)
  bound : Nat
  hbound : bound ≤ 2 ^ 63
  tags : 3 < bound
  codesBound : ∀ e ∈ S.buses, e.2.1 < bound
  labels : Periodic.copyKey S.labelTotal < bound
  shadowBound : ∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound
  ids : S.system.instances ≤ bound
  hbits : cfg.bits ≤ 24
  enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true

/-- Per-execution root specification for a `Tiling2ExportBase` entry invocation. -/
structure Tiling2RootSpec (B : Tiling2ExportBase) where
  name : String
  entry : name ∈ B.entries
  args : List (SourceValue Fp)
  result : Value Fp
  wires : List (WireValue Fp)
  output : WireValue Fp
  signed : Erasure.Signed B.compiled.system ⟨name, wires, output⟩
  root : Aiur.Circuit.Message Fp
  rooted : Depth.erase B.cfg root = Erasure.message B.compiled.system ⟨name, wires, output⟩
  outside : root.channel ∉ B.cfg.names
  entryPlain : B.cfg.recursive name = false
  arguments : DecodesValues B.specialized.program.enums wires (entryValues args)
  decoded : output.decode B.specialized.program.enums = some result
  req : (Part.request B.S.width (encode B.idOf root)).checkRequest B.S.system
    (encode B.idOf root) = true
  req2 : B.S.checkRequest2 (Part.request B.S.width (encode B.idOf root)) = true
  eids : Aiur.Tiling.Claims.ExportedIds B.compiled B.prepared B.cfg B.callables B.bound root

private theorem Tiling2RootSpec.structuralShape {B : Tiling2ExportBase} (R : Tiling2RootSpec B)
    (h : Physical.Prepared.DepthCertified B.compiled B.prepared B.cfg) :
    Bridge.Shaped.check (Depth.system B.cfg B.prepared.system) B.plan.singles B.idOf R.root B.bound = true ∧
    (Depth.system B.cfg B.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩) R.root = .ok () := by
  have sub := Claims.singles_sub B.plan
  obtain ⟨ids, bounded⟩ := Ix.Cert.AiurCompression.DepthBridge.structural_exportedIds_ids R.eids h sub
  rw [B.hid]
  exact Ix.Cert.AiurCompression.DepthBridge.structural_static_of_compiled B.compiled B.prepared h.1
    sub R.entry R.signed R.rooted R.outside R.entryPlain B.callables.idxOf ids bounded

/-! ## Option B (`MixedCompact`): Shards + Wide Units + Compact Tables -/

/-- **Option B link (`MixedCompact`)**: links a CertiFRI outer system `sys` and fixed traces `T`
to a `LeanTiling2V1` mixed narrow-shard + wide-unit + compact-table layout (circuit order:
shards `0 .. S.shards.length - 1`, wide units `S.shards.length .. + wideUnits.length - 1`,
compact tables `S.shards.length + wideUnits.length .. + tables.length - 1`). -/
structure OuterTiling2MixedLink (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) where
  base : Tiling2ExportBase
  wideUnits : List (Periodic.WideUnit Fp)
  wideIn : ∀ u ∈ wideUnits, u.chip ∈ base.plan.singles
  wideOk : Periodic.checkMixed base.S base.idOf base.ν base.tables wideUnits = true
  capacity : Aiur.Tiling.Bridge.capacityRowsU base.units base.S.system +
    Periodic.mixedRows wideUnits ≤ 2 ^ 39
  lookups : Aiur.Tiling.Bridge.capacityLookupsU base.units base.S.system +
    Periodic.mixedLookups wideUnits < base.bound
  parts : (base.S.system.enumerate base.S.system.lookupCount).length + 1 +
    (base.tables.map (·.parts.length)).sum + Periodic.mixedPartCount wideUnits < base.bound
  H : Nat → Nat
  HT : Nat → Nat
  tall : ∀ k < base.S.shards.length, ((base.S.layout k).shadow base.S.width).places.length ≤ H k
  tallT : ∀ t Tb, base.tables[t]? = some Tb → Tb.rows ≤ HT t
  twoMax : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)
  size_eq : sys.circuits.size = base.S.shards.length + wideUnits.length + base.tables.length
  shardSem : ∀ k < base.S.shards.length,
    TilingCircuitSem (sys.circuits.getD k default) (base.S.circuit k)
  shardFixed : ∀ k < base.S.shards.length,
    TilingFixedMatch sys T k (H k) (base.S.fixedAt (base.S.layout k))
  wideSem : ∀ t (ht : t < wideUnits.length),
    TilingCircuitSem (sys.circuits.getD (base.S.shards.length + t) default)
      ((wideUnits[t]'ht).circuit base.idOf base.S.buses base.S.width)
  wideFixed : ∀ t (ht : t < wideUnits.length),
    TilingFixedMatch sys T (base.S.shards.length + t) (wideUnits[t]'ht).rows
      (fun r j => if j = 0 then (((wideUnits[t]'ht).keyBase + r : Nat) : Fp) else 0)
  tableSem : ∀ t (ht : t < base.tables.length),
    TilingCircuitSem (sys.circuits.getD (base.S.shards.length + wideUnits.length + t) default)
      ((base.tables[t]'ht).circuit base.S.width)
  tableFixed : ∀ t (ht : t < base.tables.length),
    TilingFixedMatch sys T (base.S.shards.length + wideUnits.length + t) (HT t)
      ((base.tables[t]'ht).fixedAt base.S.buses)

private theorem activeIndices_eq_range {act : Array Bool} {n : ℕ}
    (hsz : act.size = n) (hall : ∀ ci < n, act.getD ci false = true) :
    activeIndices act = List.range n := by
  unfold activeIndices
  rw [hsz]
  exact List.filter_eq_self.mpr fun ci hci => hall ci (List.mem_range.mp hci)

private theorem zipIdx_range_eq (n : ℕ) :
    (List.range n).zipIdx = (List.range n).map fun i => (i, i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.zipIdx_append, ih, List.map_append]
    simp

private theorem list_range_add_map (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  rw [List.range_add]

private theorem sum_map_zipIdx_eq_range {α M : Type} [AddCommMonoid M]
    (l : List α) (f : α → ℕ → M) (g : ℕ → M)
    (h : ∀ (i : ℕ) (hi : i < l.length), g i = f (l[i]'hi) i) :
    ((List.range l.length).map g).sum = (l.zipIdx.map fun a => f a.1 a.2).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < l.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add]
    exact h i hi

/-- **Option B (`MixedCompact`) observed/claimed consumer from extracted base-field tables and
balance**: shared core for both transparent (`OneShardStatementHoldsFieldPlainBase`) and hiding
(`OneShardStatementHoldsFieldPlainFixedBaseZk`) one-shard statements, delivering `ObsFn`,
`Represents`, `CallsInROM`, `ClaimTable`, `CallsClaimed`, and `FieldArgsBoundedOn (2 ^ 39)`. -/
theorem outerTiling2Mixed_obsFn_of_tables
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root)
    (w : Selection (K := Fp3Model) sys)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)
    (heval : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
        (w q.1 q.2.2 i).eval (GoldilocksExt3.starkModel.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
          GoldilocksExt3.starkModel.base.toModel (t q r i))
    (hfixcol : ∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
        ∀ i < (sys.circuits.getD q.2.2.1 default).preprocessedWidth,
          t q r i = ((fixedRows T q.2.2.1).getD r #[]).getD i 0)
    (hzeros : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
        (sweep Goldilocks.toZMod (sys.circuits.getD q.2.2.1 default).graph.nodes
          (tableRow (sys.circuits.getD q.2.2.1 default) Goldilocks.toZMod
            (q.2.1.logDegrees.getD q.2.2.2 0) (t q) r)).getD z 0 = 0)
    (hbal : CertiFri.Stark.Model.Balanced (batchItemsJ GoldilocksExt3.starkModel sys pre w)) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  set nS := L.base.S.shards.length
  set nW := L.wideUnits.length
  set nT := L.base.tables.length
  have hallActive : ∀ ci < sys.circuits.size, hdr.active.getD ci false = true := by
    intro ci hci
    have hhdrMem : hdr ∈ pre.headers := by rw [hpre]; simp
    have hhas : (sys.preprocessedIndices.getD ci none).isSome = true := by
      rw [L.size_eq] at hci
      by_cases h1 : ci < nS
      · exact (L.shardFixed ci h1).hasFixed
      · by_cases h2 : ci < nS + nW
        · have ht : ci - nS < nW := by omega
          have heq : L.base.S.shards.length + (ci - nS) = ci := by omega
          have hfx := (L.wideFixed (ci - nS) ht).hasFixed
          rwa [heq] at hfx
        · have ht : ci - (nS + nW) < nT := by omega
          have heq : L.base.S.shards.length + L.wideUnits.length + (ci - (nS + nW)) = ci := by omega
          have hfx := (L.tableFixed (ci - (nS + nW)) ht).hasFixed
          rwa [heq] at hfx
    exact Admissible.fixedActiveOk_spec hfixedAct hdr hhdrMem ci hci (Or.inl hhas)
  have hactIdx : activeIndices hdr.active = List.range sys.circuits.size :=
    activeIndices_eq_range hact hallActive
  have hsp : shardPairs pre = (List.range sys.circuits.size).map fun ci => (0, hdr, (ci, ci)) := by
    rw [shardPairs_eq_of_one hpre, hactIdx, zipIdx_range_eq, List.map_map]
    rfl
  have hmem_sp : ∀ ci < sys.circuits.size, (0, hdr, (ci, ci)) ∈ shardPairs pre := by
    intro ci hci
    rw [hsp]
    exact List.mem_map.mpr ⟨ci, List.mem_range.mpr hci, rfl⟩
  have htwo_ci : ∀ ci < sys.circuits.size,
      hdr.logDegrees.getD ci 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := fun ci hci =>
    (hdeg _ (hmem_sp ci hci)).trans L.twoMax
  have hpow_ci : ∀ ci (hci : ci < sys.circuits.size) (rows : ℕ) (fixed : ℕ → ℕ → Fp),
      TilingFixedMatch sys T ci rows fixed → 2 ^ hdr.logDegrees.getD ci 0 = rows := by
    intro ci hci rows fixed hfm
    have hh := hheights _ (hmem_sp ci hci)
    have hne : (sys.circuits.getD ci default).preprocessedHeight ≠ 0 := by
      rw [hfm.height_eq]; exact Nat.ne_of_gt hfm.rows_pos
    exact (hh.resolve_left hne).trans hfm.height_eq
  -- Read main traces per circuit group from `t`.
  let main : Nat → Nat → Nat → Fp := fun k =>
    tilingMainOfTable (sys.circuits.getD k default) (t (0, hdr, (k, k)))
  let mainW : Nat → Nat → Nat → Fp := fun u =>
    tilingMainOfTable (sys.circuits.getD (nS + u) default) (t (0, hdr, (nS + u, nS + u)))
  let mainT : Nat → Nat → Nat → Fp := fun tb =>
    tilingMainOfTable (sys.circuits.getD (nS + nW + tb) default)
      (t (0, hdr, (nS + nW + tb, nS + nW + tb)))
  -- 1. Shard row constraints.
  have hrows : ∀ k < nS, ∀ p < L.H k,
      Aiur.Scalar.Circuit.Satisfies (L.base.S.circuit k).constraints (L.base.S.assign k (main k) p) := by
    intro k hk
    have hci : k < sys.circuits.size := by rw [L.size_eq]; omega
    have hfm := L.shardFixed k hk
    have hpow := hpow_ci k hci (L.H k) _ hfm
    have hmem := hmem_sp k hci
    exact tilingCircuit_holds_of_zeros (L.shardSem k hk) hfm hpow (t (0, hdr, (k, k)))
      (hfixcol _ hmem hfm.hasFixed) (hzeros _ hmem)
  -- 2. Wide-unit row constraints.
  have hrowsW : ∀ (idx : Nat) (u : Periodic.WideUnit Fp), L.wideUnits[idx]? = some u →
      ∀ r < u.rows, Aiur.Scalar.Circuit.Satisfies (u.circuit L.base.idOf L.base.S.buses L.base.S.width).constraints
        (u.assign (mainW idx) r) := by
    intro idx u hu
    have hidx : idx < nW := by
      cases hlt : decide (idx < nW) with
      | true => exact of_decide_eq_true hlt
      | false =>
        have hge : nW ≤ idx := Nat.le_of_not_lt (of_decide_eq_false hlt)
        rw [List.getElem?_eq_none hge] at hu
        cases hu
    have hu_eq : L.wideUnits[idx]'hidx = u := by
      rw [List.getElem?_eq_getElem hidx] at hu
      exact Option.some.inj hu
    subst hu_eq
    have hci : nS + idx < sys.circuits.size := by rw [L.size_eq]; omega
    have hfm := L.wideFixed idx hidx
    have hpow := hpow_ci (nS + idx) hci (L.wideUnits[idx]'hidx).rows _ hfm
    have hmem := hmem_sp (nS + idx) hci
    have hholds := tilingCircuit_holds_of_zeros (L.wideSem idx hidx) hfm hpow
      (t (0, hdr, (nS + idx, nS + idx))) (hfixcol _ hmem hfm.hasFixed) (hzeros _ hmem)
    intro r hr
    have hassign : (L.wideUnits[idx]'hidx).assign (mainW idx) r =
        tilingAssign ((L.wideUnits[idx]'hidx).circuit L.base.idOf L.base.S.buses L.base.S.width).width
          (fun r j => if j = 0 then (((L.wideUnits[idx]'hidx).keyBase + r : Nat) : Fp) else 0)
          (mainW idx) r := by
      funext v
      simp only [Periodic.WideUnit.assign, Periodic.WideUnit.circuit, tilingAssign]
      by_cases hv : v < (L.wideUnits[idx]'hidx).mainWidth
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        have hge : (L.wideUnits[idx]'hidx).mainWidth ≤ v := Nat.le_of_not_lt hv
        by_cases heq : v = (L.wideUnits[idx]'hidx).mainWidth
        · simp [heq]
        · have hne0 : v - (L.wideUnits[idx]'hidx).mainWidth ≠ 0 := by
            intro h0
            exact heq (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hge)
          simp [heq, hne0]
    rw [hassign]
    exact hholds r hr
  -- 3. Global LogUp ledger balance.
  let circuitItemsOf : ℕ → List (Fp × List Fp) := fun ci =>
    if h1 : ci < nS then
      tilingCircuitItems (L.base.S.circuit ci) (L.base.S.fixedAt (L.base.S.layout ci))
        (main ci) (L.H ci)
    else if h2 : ci < nS + nW then
      let idx := ci - nS
      have hidx : idx < nW := by omega
      tilingCircuitItems ((L.wideUnits[idx]'hidx).circuit L.base.idOf L.base.S.buses L.base.S.width)
        (fun r j => if j = 0 then (((L.wideUnits[idx]'hidx).keyBase + r : Nat) : Fp) else 0)
        (mainW idx) (L.wideUnits[idx]'hidx).rows
    else if h3 : ci < nS + nW + nT then
      let tb := ci - (nS + nW)
      have htb : tb < nT := by omega
      tilingCircuitItems ((L.base.tables[tb]'htb).circuit L.base.S.width)
        ((L.base.tables[tb]'htb).fixedAt L.base.S.buses) (mainT tb) (L.HT tb)
    else []
  let stageBase : List (Fp × List Fp) := (List.range sys.circuits.size).flatMap circuitItemsOf
  let claimBase : List (Fp × List Fp) :=
    (requestClaimRows L.base.S L.base.idOf R.root).map fun c => ((1 : Fp), c)
  let allBase : List (Fp × List Fp) := claimBase ++ stageBase
  have hstagePerm : ((shardPairs pre).flatMap fun q =>
      stage1Items GoldilocksExt3.starkModel sys q.2.1 q.2.2 (w q.1 q.2.2)).Perm
      (stageBase.map fun it => (ε it.1, it.2.map ε)) := by
    rw [hsp, flatMap_map_eq]
    simp only [stageBase, List.map_flatMap]
    refine List.Perm.flatMap_left _ fun ci hci_mem => ?_
    have hci : ci < sys.circuits.size := List.mem_range.mp hci_mem
    have hmem := hmem_sp ci hci
    have htwo := htwo_ci ci hci
    by_cases h1 : ci < nS
    · simp only [circuitItemsOf, dite_eq_left h1]
      have hfm := L.shardFixed ci h1
      exact tilingCircuit_stage1Items_perm (L.shardSem ci h1) hfm (hpow_ci ci hci _ _ hfm) htwo
        (w 0 (ci, ci)) (t (0, hdr, (ci, ci))) (heval _ hmem) (hfixcol _ hmem hfm.hasFixed)
    · by_cases h2 : ci < nS + nW
      · simp only [circuitItemsOf, dite_eq_right h1, dite_eq_left h2]
        set idx := ci - nS
        have hidx : idx < nW := by omega
        have heq : L.base.S.shards.length + idx = ci := by omega
        have hsem : TilingCircuitSem (sys.circuits.getD ci default)
            ((L.wideUnits[idx]'hidx).circuit L.base.idOf L.base.S.buses L.base.S.width) := by
          have hs := L.wideSem idx hidx; rwa [heq] at hs
        have hfm : TilingFixedMatch sys T ci (L.wideUnits[idx]'hidx).rows
            (fun r j => if j = 0 then (((L.wideUnits[idx]'hidx).keyBase + r : Nat) : Fp) else 0) := by
          have hf := L.wideFixed idx hidx; rwa [heq] at hf
        have hmainEq : mainW idx =
            tilingMainOfTable (sys.circuits.getD ci default) (t (0, hdr, (ci, ci))) := by
          simp [mainW, nS, heq]
        rw [hmainEq]
        exact tilingCircuit_stage1Items_perm hsem hfm (hpow_ci ci hci _ _ hfm) htwo
          (w 0 (ci, ci)) (t (0, hdr, (ci, ci))) (heval _ hmem) (hfixcol _ hmem hfm.hasFixed)
      · have h3 : ci < nS + nW + nT := by rw [← L.size_eq]; exact hci
        simp only [circuitItemsOf, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        set tb := ci - (nS + nW)
        have htb : tb < nT := by omega
        have heq : L.base.S.shards.length + L.wideUnits.length + tb = ci := by omega
        have hsem : TilingCircuitSem (sys.circuits.getD ci default)
            ((L.base.tables[tb]'htb).circuit L.base.S.width) := by
          have hs := L.tableSem tb htb; rwa [heq] at hs
        have hfm : TilingFixedMatch sys T ci (L.HT tb)
            ((L.base.tables[tb]'htb).fixedAt L.base.S.buses) := by
          have hf := L.tableFixed tb htb; rwa [heq] at hf
        have hmainEq : mainT tb =
            tilingMainOfTable (sys.circuits.getD ci default) (t (0, hdr, (ci, ci))) := by
          simp [mainT, nS, nW, heq]
        rw [hmainEq]
        exact tilingCircuit_stage1Items_perm hsem hfm (hpow_ci ci hci _ _ hfm) htwo
          (w 0 (ci, ci)) (t (0, hdr, (ci, ci))) (heval _ hmem) (hfixcol _ hmem hfm.hasFixed)
  have hbalBase : CertiFri.Stark.Model.Balanced
      (allBase.map fun it => (ε it.1, it.2.map ε)) := by
    refine balanced_of_perm ?_ hbal
    refine (batchItemsJ_perm pre w).trans ?_
    rw [claimItems_all, hclaims, msgItems_eq]
    have hmsgNil : msgItemsFp pre = [] := by simp [msgItemsFp, hmsgs]
    rw [hmsgNil, List.map_nil, List.append_nil]
    simp only [allBase, claimBase, List.map_append, List.map_map, Function.comp_def, map_one]
    exact List.Perm.append_left _ hstagePerm
  have htrim0 := trimmed_ledger_zero_of_balanced ε allBase hbalBase
  -- Decompose `itemsLedger stageBase` into shards + wideUnits + tables.
  have hstageLedger : itemsLedger stageBase =
      L.base.S.ledger L.H main + Periodic.mixedLedger L.base.S L.base.idOf L.wideUnits mainW +
        Periodic.compactLedger L.base.S L.base.tables L.HT mainT := by
    have hsplit : List.range sys.circuits.size =
        List.range nS ++ (List.range nW).map (nS + ·) ++
          (List.range nT).map (nS + nW + ·) := by
      rw [L.size_eq, list_range_add_map, list_range_add_map]
    simp only [stageBase, hsplit, List.flatMap_append, itemsLedger_append, itemsLedger_flatMap]
    congr 1
    · congr 1
      · -- Shards
        rw [Periodic.Sharded.ledger, Aiur.Tiling.System.finset_sum_range_list]
        congr 1
        apply List.map_congr_left
        intro k hk
        have hk' := List.mem_range.mp hk
        simp only [circuitItemsOf, dite_eq_left hk']
        rw [itemsLedger_tilingCircuitItems]
        rfl
      · -- Wide units
        rw [Periodic.mixedLedger, List.map_map]
        refine sum_map_zipIdx_eq_range L.wideUnits
          (fun u idx => u.ledger L.base.idOf L.base.S.buses L.base.S.width (mainW idx)) _ ?_
        intro idx hidx
        have hnot1 : ¬ (nS + idx < nS) := by omega
        have h2 : nS + idx < nS + nW := by omega
        simp only [Function.comp_apply, circuitItemsOf, dite_eq_right hnot1, dite_eq_left h2,
          Nat.add_sub_cancel_left]
        rw [itemsLedger_tilingCircuitItems, Periodic.WideUnit.ledger]
        apply Finset.sum_congr rfl
        intro r _
        congr 1
        funext v
        simp only [Periodic.WideUnit.assign, Periodic.WideUnit.circuit, tilingAssign]
        by_cases hv : v < (L.wideUnits[idx]'hidx).mainWidth
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          have hge : (L.wideUnits[idx]'hidx).mainWidth ≤ v := Nat.le_of_not_lt hv
          by_cases heq : v = (L.wideUnits[idx]'hidx).mainWidth
          · simp [heq]
          · have hne0 : v - (L.wideUnits[idx]'hidx).mainWidth ≠ 0 := by
              intro h0
              exact heq (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hge)
            simp [heq, hne0]
    · -- Compact tables
      rw [Periodic.compactLedger, List.map_map]
      refine sum_map_zipIdx_eq_range L.base.tables
        (fun T tb => T.ledger L.base.S.width L.base.S.buses (L.HT tb) (mainT tb)) _ ?_
      intro tb htb
      have hnot1 : ¬ (nS + nW + tb < nS) := by omega
      have hnot2 : ¬ (nS + nW + tb < nS + nW) := by omega
      have h3 : nS + nW + tb < nS + nW + nT := by omega
      simp only [Function.comp_apply, circuitItemsOf, dite_eq_right hnot1, dite_eq_right hnot2,
        dite_eq_left h3, Nat.add_sub_cancel_left]
      rw [itemsLedger_tilingCircuitItems, Periodic.Compact.ledger]
      rfl
  have hbalanced : Finsupp.mapDomain trimZeros
      (L.base.S.ledger L.H main + Periodic.compactLedger L.base.S L.base.tables L.HT mainT +
        Periodic.mixedLedger L.base.S L.base.idOf L.wideUnits mainW +
        L.base.S.padded2 (Part.request L.base.S.width (encode L.base.idOf R.root))) = 0 := by
    have hall : itemsLedger allBase =
        L.base.S.padded2 (Part.request L.base.S.width (encode L.base.idOf R.root)) +
          (L.base.S.ledger L.H main + Periodic.mixedLedger L.base.S L.base.idOf L.wideUnits mainW +
            Periodic.compactLedger L.base.S L.base.tables L.HT mainT) := by
      rw [show allBase = claimBase ++ stageBase from rfl, itemsLedger_append,
        itemsLedger_requestClaimRows, hstageLedger]
    rw [hall] at htrim0
    convert htrim0 using 2
    abel
  rcases L.base.certified with hdepth | hdepth
  · exact ⟨mainT, Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported_claimed
    L.base.compiled L.base.prepared hdepth L.base.plan L.base.activated
    R.entry R.signed R.rooted R.outside R.entryPlain R.arguments R.decoded
    L.base.idOf L.base.ok L.base.chipsIn L.base.unrolled L.base.circuits L.base.wideEq
    L.base.lenG L.base.merged L.base.tablesOk L.base.mapsIn L.wideIn L.wideOk
    L.capacity L.base.hbound L.base.tags L.base.codesBound L.base.labels L.base.shadowBound
    L.lookups L.base.ids L.parts L.base.hbits R.req R.req2 L.base.callables L.base.hid
    R.eids L.base.enablesOk L.tall L.tallT hrows hrowsW hbalanced⟩
  · obtain ⟨shaped, context⟩ := R.structuralShape hdepth
    obtain ⟨valid, _, bound, checked⟩ := Periodic.mixed_checkMemo L.base.plan L.base.activated
      L.base.idOf L.base.ok L.base.chipsIn L.base.unrolled L.base.circuits L.base.wideEq
      L.base.lenG L.base.merged L.base.tablesOk L.base.mapsIn L.wideIn L.wideOk L.capacity
      (Aiur.Tiling.Goldilocks.smallCast L.base.hbound) L.base.tags L.base.codesBound L.base.labels
      L.base.shadowBound L.lookups L.base.ids L.parts shaped context R.req R.req2 L.base.enablesOk
      L.tall L.tallT hrows hrowsW hbalanced
    exact ⟨mainT, valid, L.base.prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed
      L.base.compiled hdepth L.base.hbits L.base.plan L.base.activated R.entry valid R.signed
      R.rooted R.outside bound checked R.arguments R.decoded⟩

/-- **Option B (`MixedCompact`) consumer from extracted base-field tables and balance**: shared
core for both transparent (`OneShardStatementHoldsFieldPlainBase`) and hiding
(`OneShardStatementHoldsFieldPlainFixedBaseZk`) one-shard statements. -/
theorem outerTiling2Mixed_evalFn_of_tables
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root)
    (w : Selection (K := Fp3Model) sys)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)
    (heval : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
        (w q.1 q.2.2 i).eval (GoldilocksExt3.starkModel.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
          GoldilocksExt3.starkModel.base.toModel (t q r i))
    (hfixcol : ∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
        ∀ i < (sys.circuits.getD q.2.2.1 default).preprocessedWidth,
          t q r i = ((fixedRows T q.2.2.1).getD r #[]).getD i 0)
    (hzeros : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
        (sweep Goldilocks.toZMod (sys.circuits.getD q.2.2.1 default).graph.nodes
          (tableRow (sys.circuits.getD q.2.2.1 default) Goldilocks.toZMod
            (q.2.1.logDegrees.getD q.2.2.2 0) (t q) r)).getD z 0 = 0)
    (hbal : CertiFri.Stark.Model.Balanced (batchItemsJ GoldilocksExt3.starkModel sys pre w)) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result := by
  obtain ⟨mainT, hvalid, value, heap, _, _, hobs, hrep, -, -, -, -⟩ :=
    outerTiling2Mixed_obsFn_of_tables L R hpre hmsgs hact hfixedAct hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact ⟨mainT, hvalid, value, heap, hobs.erase, hrep⟩

/-- **Option B (`MixedCompact`) observed/claimed consumer**: from a one-shard base-field statement
whose preprocessed circuits are active (`Admissible.fixedActiveOk`), derives `ObsFn`, `CallsInROM`,
`ClaimTable`, `CallsClaimed`, and `FieldArgsBoundedOn (2 ^ 39)` via
`Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported_claimed`. -/
theorem outerTiling2Mixed_obsFn_of_fieldPlainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨w, t, hW, hT⟩ := h
  obtain ⟨-, heval, hfixcol, hzeros⟩ := hT
  obtain ⟨-, -, -, -, hbal⟩ := hW
  exact outerTiling2Mixed_obsFn_of_tables L R hpre hmsgs hact hfixedAct hheights hdeg hclaims
    w t heval hfixcol hzeros hbal

/-- **Option B (`MixedCompact`) hiding (`--stark-zk`) observed/claimed consumer**: from CertiFRI's
hiding one-shard statement `OneShardStatementHoldsFieldPlainFixedBaseZk` (with
`Admissible.fixedActiveOk`), derives `ObsFn`, `CallsInROM`, `ClaimTable`, `CallsClaimed`, and
`FieldArgsBoundedOn (2 ^ 39)` via
`Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported_claimed`. -/
theorem outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨hdr', hpre', V, t, -, -, hW, hT, hFT⟩ := h
  obtain ⟨-, heval, hzeros⟩ := hT
  refine outerTiling2Mixed_obsFn_of_tables L R hpre hmsgs hact hfixedAct hheights hdeg hclaims
    (fun h p => projTuple1 _ (oneShardTuple sys hdr' V h p)) (oneShardTables t)
    ?_ ?_ ?_ (hW.balanced hpre')
  · intro q hq r hr j
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair, oneShardTuple_pair]
    exact heval i r hr j
  · intro q hq hsome r hr j hj
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hFT i hsome r hr j hj
  · intro q hq r hr z hz
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hzeros i r hr z hz

/-- Option B (`MixedCompact`) observed/claimed consumer from integer-balance
`OneShardStatementHoldsPlainBase`. -/
theorem outerTiling2Mixed_obsFn_of_plainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  outerTiling2Mixed_obsFn_of_fieldPlainBase L R
    (oneShardStatementHoldsFieldPlainBase_of_plainBase h)
    hpre hmsgs hact hfixedAct hheights hdeg hclaims

/-- **Option B (`MixedCompact`) consumer**: from a one-shard base-field statement whose
preprocessed circuits are active (`Admissible.fixedActiveOk`), whose trace heights match the
fixed traces, and whose public claims equal `requestClaimRows`, derives `EvalFn` of the source
program via `Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported`. -/
theorem outerTiling2Mixed_evalFn_of_fieldPlainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result := by
  obtain ⟨w, t, hW, hT⟩ := h
  obtain ⟨-, heval, hfixcol, hzeros⟩ := hT
  obtain ⟨-, -, -, -, hbal⟩ := hW
  exact outerTiling2Mixed_evalFn_of_tables L R hpre hmsgs hact hfixedAct hheights hdeg hclaims
    w t heval hfixcol hzeros hbal

/-- **Option B (`MixedCompact`) hiding (`--stark-zk`) consumer**: from CertiFRI's hiding
one-shard statement `OneShardStatementHoldsFieldPlainFixedBaseZk` (with `Admissible.fixedActiveOk`),
derives `EvalFn` of the source program via `Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported`. -/
theorem outerTiling2Mixed_evalFn_of_fieldPlainFixedBaseZk
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result := by
  obtain ⟨hdr', hpre', V, t, -, -, hW, hT, hFT⟩ := h
  obtain ⟨-, heval, hzeros⟩ := hT
  refine outerTiling2Mixed_evalFn_of_tables L R hpre hmsgs hact hfixedAct hheights hdeg hclaims
    (fun h p => projTuple1 _ (oneShardTuple sys hdr' V h p)) (oneShardTables t)
    ?_ ?_ ?_ (hW.balanced hpre')
  · intro q hq r hr j
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair, oneShardTuple_pair]
    exact heval i r hr j
  · intro q hq hsome r hr j hj
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hFT i hsome r hr j hj
  · intro q hq r hr z hz
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hzeros i r hr z hz

/-- Option B (`MixedCompact`) consumer from integer-balance `OneShardStatementHoldsPlainBase`. -/
theorem outerTiling2Mixed_evalFn_of_plainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hfixedAct : Admissible.fixedActiveOk sys pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (mainT : Nat → Nat → Nat → Fp),
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result :=
  outerTiling2Mixed_evalFn_of_fieldPlainBase L R
    (oneShardStatementHoldsFieldPlainBase_of_plainBase h)
    hpre hmsgs hact hfixedAct hheights hdeg hclaims

/-! ## Option C (`SingleCircuit`): 1 Horizontally Packed Circuit (`num_circuits == 1`) -/

/-- **Option C link (`SingleCircuit`)**: links a 1-circuit CertiFRI outer system `sys` and fixed
traces `T` to `SingleCircuit.pack (SingleCircuit.compactSystemAirs S H tables HT) rows`. -/
structure OuterTiling2SingleLink (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) where
  base : Tiling2ExportBase
  capacity : Aiur.Tiling.Bridge.capacityRowsU base.units base.S.system ≤ 2 ^ 39
  lookups : Aiur.Tiling.Bridge.capacityLookupsU base.units base.S.system < base.bound
  parts : (base.S.system.enumerate base.S.system.lookupCount).length + 1 +
    (base.tables.map (·.parts.length)).sum < base.bound
  H : Nat → Nat
  HT : Nat → Nat
  rows : Nat
  tall : ∀ k < base.S.shards.length, ((base.S.layout k).shadow base.S.width).places.length ≤ H k
  tallT : ∀ t Tb, base.tables[t]? = some Tb → Tb.rows ≤ HT t
  shardsFit : ∀ k < base.S.shards.length, H k ≤ rows
  tablesFit : ∀ t < base.tables.length, HT t ≤ rows
  twoMax : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)
  size_eq : sys.circuits.size = 1
  packedSem : TilingCircuitSem (sys.circuits.getD 0 default)
    (pack (compactSystemAirs base.S H base.tables HT) rows).circuit
  packedFixed : TilingFixedMatch sys T 0 rows
    (pack (compactSystemAirs base.S H base.tables HT) rows).fixed

/-- **Option C (`SingleCircuit`) observed/claimed consumer from extracted base-field tables and
balance**: shared core for both transparent (`OneShardStatementHoldsFieldPlainBase`) and hiding
(`OneShardStatementHoldsFieldPlainFixedBaseZk`) one-shard statements, delivering `ObsFn`,
`Represents`, `CallsInROM`, `ClaimTable`, `CallsClaimed`, and `FieldArgsBoundedOn (2 ^ 39)`. -/
theorem outerTiling2Single_obsFn_of_tables
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root)
    (w : Selection (K := Fp3Model) sys)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)
    (heval : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
        (w q.1 q.2.2 i).eval (GoldilocksExt3.starkModel.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
          GoldilocksExt3.starkModel.base.toModel (t q r i))
    (hfixcol : ∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
        ∀ i < (sys.circuits.getD q.2.2.1 default).preprocessedWidth,
          t q r i = ((fixedRows T q.2.2.1).getD r #[]).getD i 0)
    (hzeros : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
        (sweep Goldilocks.toZMod (sys.circuits.getD q.2.2.1 default).graph.nodes
          (tableRow (sys.circuits.getD q.2.2.1 default) Goldilocks.toZMod
            (q.2.1.logDegrees.getD q.2.2.2 0) (t q) r)).getD z 0 = 0)
    (hbal : CertiFri.Stark.Model.Balanced (batchItemsJ GoldilocksExt3.starkModel sys pre w)) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  set packed := pack (compactSystemAirs L.base.S L.H L.base.tables L.HT) L.rows
  have hact1 : hdr.active.size = 1 := hact.trans L.size_eq
  -- Circuit 0 MUST be active; otherwise `Balanced` forces the trimmed request ledger to be zero.
  have hact0 : hdr.active.getD 0 false = true := by
    cases h0 : hdr.active.getD 0 false with
    | true => rfl
    | false =>
      exfalso
      have hactNil : activeIndices hdr.active = [] := by
        unfold activeIndices
        rw [hact1]
        have h0' : hdr.active[0]?.getD false = false := by
          simpa [Array.getD_eq_getD_getElem?] using h0
        simp [Array.getD_eq_getD_getElem?, h0']
      have hspNil : shardPairs pre = [] := by
        rw [shardPairs_eq_of_one hpre, hactNil]; rfl
      let claimBase : List (Fp × List Fp) :=
        (requestClaimRows L.base.S L.base.idOf R.root).map fun c => ((1 : Fp), c)
      have hbalClaim : CertiFri.Stark.Model.Balanced
          (claimBase.map fun it => (ε it.1, it.2.map ε)) := by
        refine balanced_of_perm ?_ hbal
        refine (batchItemsJ_perm pre w).trans ?_
        rw [claimItems_all, hclaims, msgItems_eq, hspNil]
        have hmsgNil : msgItemsFp pre = [] := by simp [msgItemsFp, hmsgs]
        rw [hmsgNil, List.flatMap_nil, List.append_nil, List.map_nil, List.append_nil]
        simp only [claimBase, List.map_map, Function.comp_def, map_one]
        exact List.Perm.refl _
      have hzero := trimmed_ledger_zero_of_balanced ε claimBase hbalClaim
      rw [itemsLedger_requestClaimRows] at hzero
      exact trimmed_padded2_request_ne_zero L.base.ok L.base.hbound L.base.codesBound
        L.base.labels R.req R.req2 hzero
  have hactIdx : activeIndices hdr.active = [0] := by
    unfold activeIndices
    rw [hact1]
    have hact0' : hdr.active[0]?.getD false = true := by
      simpa [Array.getD_eq_getD_getElem?] using hact0
    simp [Array.getD_eq_getD_getElem?, hact0']
  have hsp : shardPairs pre = [(0, hdr, (0, 0))] := by
    rw [shardPairs_eq_of_one hpre, hactIdx]
    rfl
  have hmem : (0, hdr, (0, 0)) ∈ shardPairs pre := by rw [hsp]; simp
  have htwo : hdr.logDegrees.getD 0 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) :=
    (hdeg _ hmem).trans L.twoMax
  have hpow : 2 ^ hdr.logDegrees.getD 0 0 = L.rows := by
    have hh := hheights _ hmem
    have hne : (sys.circuits.getD 0 default).preprocessedHeight ≠ 0 := by
      rw [L.packedFixed.height_eq]; exact Nat.ne_of_gt L.packedFixed.rows_pos
    exact (hh.resolve_left hne).trans L.packedFixed.height_eq
  let main : Nat → Nat → Fp :=
    tilingMainOfTable (sys.circuits.getD 0 default) (t (0, hdr, (0, 0)))
  have hholds : packed.Holds main :=
    tilingCircuit_holds_of_zeros L.packedSem L.packedFixed hpow (t (0, hdr, (0, 0)))
      (hfixcol _ hmem L.packedFixed.hasFixed) (hzeros _ hmem)
  let stageBase : List (Fp × List Fp) :=
    tilingCircuitItems packed.circuit packed.fixed main L.rows
  let claimBase : List (Fp × List Fp) :=
    (requestClaimRows L.base.S L.base.idOf R.root).map fun c => ((1 : Fp), c)
  let allBase : List (Fp × List Fp) := claimBase ++ stageBase
  have hstagePerm : ((shardPairs pre).flatMap fun q =>
      stage1Items GoldilocksExt3.starkModel sys q.2.1 q.2.2 (w q.1 q.2.2)).Perm
      (stageBase.map fun it => (ε it.1, it.2.map ε)) := by
    rw [hsp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact tilingCircuit_stage1Items_perm L.packedSem L.packedFixed hpow htwo
      (w 0 (0, 0)) (t (0, hdr, (0, 0))) (heval _ hmem) (hfixcol _ hmem L.packedFixed.hasFixed)
  have hbalBase : CertiFri.Stark.Model.Balanced
      (allBase.map fun it => (ε it.1, it.2.map ε)) := by
    refine balanced_of_perm ?_ hbal
    refine (batchItemsJ_perm pre w).trans ?_
    rw [claimItems_all, hclaims, msgItems_eq]
    have hmsgNil : msgItemsFp pre = [] := by simp [msgItemsFp, hmsgs]
    rw [hmsgNil, List.map_nil, List.append_nil]
    simp only [allBase, claimBase, List.map_append, List.map_map, Function.comp_def, map_one]
    exact List.Perm.append_left _ hstagePerm
  have htrim0 := trimmed_ledger_zero_of_balanced ε allBase hbalBase
  have hpackedLedger : itemsLedger stageBase = packed.ledger main := by
    rw [itemsLedger_tilingCircuitItems, Aiur.Tiling.WideStage.Air.ledger,
      Aiur.Tiling.System.finset_sum_range_list]
    rfl
  have hbalanced : Finsupp.mapDomain trimZeros
      (packed.ledger main +
        L.base.S.padded2 (Part.request L.base.S.width (encode L.base.idOf R.root))) = 0 := by
    rw [show allBase = claimBase ++ stageBase from rfl, itemsLedger_append,
      itemsLedger_requestClaimRows, hpackedLedger] at htrim0
    convert htrim0 using 2
    abel
  rcases L.base.certified with hdepth | hdepth
  · exact ⟨main, Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported_claimed
    L.base.compiled L.base.prepared hdepth L.base.plan L.base.activated
    R.entry R.signed R.rooted R.outside R.entryPlain R.arguments R.decoded
    L.base.idOf L.base.ok L.base.chipsIn L.base.unrolled L.base.circuits L.base.wideEq
    L.base.lenG L.base.merged L.base.tablesOk L.base.mapsIn
    L.capacity L.base.hbound L.base.tags L.base.codesBound L.base.labels L.base.shadowBound
    L.lookups L.base.ids L.parts L.base.hbits R.req R.req2 L.base.callables L.base.hid
    R.eids L.base.enablesOk L.tall L.tallT L.shardsFit L.tablesFit hholds hbalanced⟩
  · let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
    let mainS := sliceMain airs main
    let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
    have hw : 4 ≤ L.base.S.width := by
      have valid := L.base.S.system.valid_of_checkKeyed (Periodic.Sharded.check_parts L.base.ok).1
      simpa [Periodic.Sharded.system] using valid.width.1
    have hIn := SingleCircuit.compactSystemAirs_inBounds hw L.H L.base.tables L.HT
    have hRows := SingleCircuit.compactSystemAirs_rows_le L.shardsFit L.tablesFit
    have hStage := SingleCircuit.pack_holds_sound hIn hRows hholds
    have hShardRows := (SingleCircuit.shardAirs_holds_iff L.base.S L.H mainS).mp
      ((SingleCircuit.stageHolds_append _ _ _).mp hStage).1
    have hLedger : packed.ledger main =
        L.base.S.ledger L.H mainS + Periodic.compactLedger L.base.S L.base.tables L.HT mainT := by
      rw [SingleCircuit.pack_ledger_eq main hIn hRows]
      simp only [compactSystemAirs, SingleCircuit.stageLedger_append]
      have hLen : (SingleCircuit.shardAirs L.base.S L.H).length = L.base.S.shards.length := by
        simp [SingleCircuit.shardAirs]
      rw [hLen, SingleCircuit.shardAirs_ledger, SingleCircuit.compactAirs_ledger]
      rfl
    rw [hLedger] at hbalanced
    obtain ⟨shaped, context⟩ := R.structuralShape hdepth
    obtain ⟨valid, _, bound, checked⟩ := Periodic.narrow_checkMemo_compact L.base.plan L.base.activated
      L.base.idOf L.base.ok L.base.chipsIn L.base.unrolled L.base.circuits L.base.wideEq
      L.base.lenG L.base.merged L.base.tablesOk L.base.mapsIn L.capacity
      (Aiur.Tiling.Goldilocks.smallCast L.base.hbound) L.base.tags L.base.codesBound L.base.labels
      L.base.shadowBound L.lookups L.base.ids L.parts shaped context R.req R.req2 L.base.enablesOk
      L.tall L.tallT hShardRows hbalanced
    exact ⟨main, valid, L.base.prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed
      L.base.compiled hdepth L.base.hbits L.base.plan L.base.activated R.entry valid R.signed
      R.rooted R.outside bound checked R.arguments R.decoded⟩

/-- **Option C (`SingleCircuit`) consumer from extracted base-field tables and balance**: shared
core for both transparent (`OneShardStatementHoldsFieldPlainBase`) and hiding
(`OneShardStatementHoldsFieldPlainFixedBaseZk`) one-shard statements. -/
theorem outerTiling2Single_evalFn_of_tables
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root)
    (w : Selection (K := Fp3Model) sys)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks)
    (heval : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ i : Fin (w1 (sys.circuits.getD q.2.2.1 default)),
        (w q.1 q.2.2 i).eval (GoldilocksExt3.starkModel.gen (q.2.1.logDegrees.getD q.2.2.2 0) ^ r) =
          GoldilocksExt3.starkModel.base.toModel (t q r i))
    (hfixcol : ∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
        ∀ i < (sys.circuits.getD q.2.2.1 default).preprocessedWidth,
          t q r i = ((fixedRows T q.2.2.1).getD r #[]).getD i 0)
    (hzeros : ∀ q ∈ shardPairs pre, ∀ r < 2 ^ q.2.1.logDegrees.getD q.2.2.2 0,
      ∀ z ∈ (sys.circuits.getD q.2.2.1 default).graph.zeros,
        (sweep Goldilocks.toZMod (sys.circuits.getD q.2.2.1 default).graph.nodes
          (tableRow (sys.circuits.getD q.2.2.1 default) Goldilocks.toZMod
            (q.2.1.logDegrees.getD q.2.2.2 0) (t q) r)).getD z 0 = 0)
    (hbal : CertiFri.Stark.Model.Balanced (batchItemsJ GoldilocksExt3.starkModel sys pre w)) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result := by
  obtain ⟨main, hvalid, value, heap, _, _, hobs, hrep, -, -, -, -⟩ :=
    outerTiling2Single_obsFn_of_tables L R hpre hmsgs hact hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact ⟨main, hvalid, value, heap, hobs.erase, hrep⟩

/-- **Option C (`SingleCircuit`) observed/claimed consumer**: unconditionally (no
`Admissible.fixedActiveOk` / `rejectInactivePreprocessed` guard needed!), derives `ObsFn`,
`CallsInROM`, `ClaimTable`, `CallsClaimed`, and `FieldArgsBoundedOn (2 ^ 39)` via
`Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported_claimed`. -/
theorem outerTiling2Single_obsFn_of_fieldPlainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨w, t, hW, hT⟩ := h
  obtain ⟨-, heval, hfixcol, hzeros⟩ := hT
  obtain ⟨-, -, -, -, hbal⟩ := hW
  exact outerTiling2Single_obsFn_of_tables L R hpre hmsgs hact hheights hdeg hclaims
    w t heval hfixcol hzeros hbal

/-- **Option C (`SingleCircuit`) hiding (`--stark-zk`) observed/claimed consumer**: unconditionally
(no `Admissible.fixedActiveOk` / `rejectInactivePreprocessed` guard needed!), derives `ObsFn`,
`CallsInROM`, `ClaimTable`, `CallsClaimed`, and `FieldArgsBoundedOn (2 ^ 39)` via
`Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported_claimed`. -/
theorem outerTiling2Single_obsFn_of_fieldPlainFixedBaseZk
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) := by
  obtain ⟨hdr', hpre', V, t, -, -, hW, hT, hFT⟩ := h
  obtain ⟨-, heval, hzeros⟩ := hT
  refine outerTiling2Single_obsFn_of_tables L R hpre hmsgs hact hheights hdeg hclaims
    (fun h p => projTuple1 _ (oneShardTuple sys hdr' V h p)) (oneShardTables t)
    ?_ ?_ ?_ (hW.balanced hpre')
  · intro q hq r hr j
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair, oneShardTuple_pair]
    exact heval i r hr j
  · intro q hq hsome r hr j hj
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hFT i hsome r hr j hj
  · intro q hq r hr z hz
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hzeros i r hr z hz

/-- Option C (`SingleCircuit`) observed/claimed consumer from integer-balance
`OneShardStatementHoldsPlainBase`. -/
theorem outerTiling2Single_obsFn_of_plainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap calls, ∃ claimed : String → List (Value Fp) → Prop,
          ObsFn L.base.source.world R.name R.args [] value heap calls ∧
          Represents (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            heap value R.result ∧
          CallsInROM (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            calls ∧
          ClaimTable L.base.compiled.Retained claimed (2 ^ 39) ∧
          CallsClaimed L.base.compiled.Retained
            (L.base.compiled.traceROM (Periodic.compactRom L.base.S L.base.tables mainT))
            claimed calls ∧
          FieldArgsBoundedOn L.base.compiled.Retained calls (2 ^ 39) :=
  outerTiling2Single_obsFn_of_fieldPlainBase L R
    (oneShardStatementHoldsFieldPlainBase_of_plainBase h)
    hpre hmsgs hact hheights hdeg hclaims

/-- **Option C (`SingleCircuit`) consumer**: from a one-shard base-field statement of a 1-circuit
system whose public claims equal `requestClaimRows`, derives `EvalFn` of the source program via
`Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported`.

Notice NO `Admissible.fixedActiveOk` / `rejectInactivePreprocessed` hypothesis is required:
if circuit `0` were inactive, `Balanced` would force the trimmed request ledger to vanish,
contradicting `trimmed_padded2_request_ne_zero`. -/
theorem outerTiling2Single_evalFn_of_fieldPlainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result := by
  obtain ⟨w, t, hW, hT⟩ := h
  obtain ⟨-, heval, hfixcol, hzeros⟩ := hT
  obtain ⟨-, -, -, -, hbal⟩ := hW
  exact outerTiling2Single_evalFn_of_tables L R hpre hmsgs hact hheights hdeg hclaims
    w t heval hfixcol hzeros hbal

/-- **Option C (`SingleCircuit`) hiding (`--stark-zk`) consumer**: unconditionally (no
`Admissible.fixedActiveOk` / `rejectInactivePreprocessed` guard needed!), from CertiFRI's hiding
one-shard statement `OneShardStatementHoldsFieldPlainFixedBaseZk` of a 1-circuit system whose
public claims equal `requestClaimRows`, derives `EvalFn` of the source program via
`Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported`. -/
theorem outerTiling2Single_evalFn_of_fieldPlainFixedBaseZk
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result := by
  obtain ⟨hdr', hpre', V, t, -, -, hW, hT, hFT⟩ := h
  obtain ⟨-, heval, hzeros⟩ := hT
  refine outerTiling2Single_evalFn_of_tables L R hpre hmsgs hact hheights hdeg hclaims
    (fun h p => projTuple1 _ (oneShardTuple sys hdr' V h p)) (oneShardTables t)
    ?_ ?_ ?_ (hW.balanced hpre')
  · intro q hq r hr j
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair, oneShardTuple_pair]
    exact heval i r hr j
  · intro q hq hsome r hr j hj
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hFT i hsome r hr j hj
  · intro q hq r hr z hz
    obtain ⟨i, rfl⟩ := mem_shardPairs_of_one hpre' hq
    simp only [oneShardTables_pair]
    exact hzeros i r hr z hz

/-- Option C (`SingleCircuit`) consumer from integer-balance `OneShardStatementHoldsPlainBase`. -/
theorem outerTiling2Single_evalFn_of_plainBase
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T) (R : Tiling2RootSpec L.base)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    ∃ (main : Nat → Nat → Fp),
      let airs := compactSystemAirs L.base.S L.H L.base.tables L.HT
      let mainT := fun t => sliceMain airs main (L.base.S.shards.length + t)
      (Periodic.compactRom L.base.S L.base.tables mainT).Valid ∧
        ∃ value heap, EvalFn L.base.source.world R.name R.args [] value heap ∧
          Represents ((Erasure.typedROM L.base.compiled.system
            (Periodic.compactRom L.base.S L.base.tables mainT)).decode
              L.base.specialized.program.enums) heap value R.result :=
  outerTiling2Single_evalFn_of_fieldPlainBase L R
    (oneShardStatementHoldsFieldPlainBase_of_plainBase h)
    hpre hmsgs hact hheights hdeg hclaims

/-- **Every function of `names` is retained** by the `LeanTiling2V1` exported compilation:
not inlined, and a function of the inlined program (`GenericArtifact.Retained`). -/
def tiling2RetainedOkB (names : List String) (base : Tiling2ExportBase) : Bool :=
  names.all fun f =>
    !base.specialized.inlineNames.contains f &&
      (base.compiled.inlined.program.findFunction? f).isSome

theorem tiling2RetainedOkB_spec {names : List String} {base : Tiling2ExportBase}
    (h : tiling2RetainedOkB names base = true) :
    ∀ f ∈ names, base.compiled.Retained f := by
  intro f hf
  simp only [tiling2RetainedOkB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hinl, hfind⟩ := h f hf
  refine ⟨?_, hfind⟩
  intro hmem
  rw [List.contains_eq_any_beq] at hinl
  simp only [List.any_eq_false, beq_iff_eq] at hinl
  exact hinl _ hmem rfl

/-- Specializes `FieldArgsBoundedOn base.compiled.Retained` to `FieldArgsBoundedOn (· ∈ names)`
whenever `tiling2RetainedOkB names base = true`. -/
theorem fieldArgsBoundedOn_of_tiling2RetainedOkB {names : List String} {base : Tiling2ExportBase}
    (h : tiling2RetainedOkB names base = true)
    {calls : List (Aiur.Generic.SourceSemantics.Call Fp)} {N : ℕ}
    (hb : FieldArgsBoundedOn base.compiled.Retained calls N) :
    FieldArgsBoundedOn (· ∈ names) calls N :=
  fun name hn => hb name (tiling2RetainedOkB_spec h name hn)

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.trimmed_padded2_request_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trimmed_padded2_request_ne_zero

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Mixed_evalFn_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Mixed_evalFn_of_fieldPlainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Mixed_evalFn_of_plainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Mixed_evalFn_of_plainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Single_evalFn_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Single_evalFn_of_fieldPlainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Single_evalFn_of_plainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Single_evalFn_of_plainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Mixed_evalFn_of_fieldPlainFixedBaseZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Mixed_evalFn_of_fieldPlainFixedBaseZk

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Single_evalFn_of_fieldPlainFixedBaseZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Single_evalFn_of_fieldPlainFixedBaseZk

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Mixed_obsFn_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Mixed_obsFn_of_fieldPlainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Mixed_obsFn_of_plainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Mixed_obsFn_of_plainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Single_obsFn_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Single_obsFn_of_fieldPlainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Single_obsFn_of_plainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Single_obsFn_of_plainBase

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2Single_obsFn_of_fieldPlainFixedBaseZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2Single_obsFn_of_fieldPlainFixedBaseZk

end Ix.Cert.ProgramBridge
