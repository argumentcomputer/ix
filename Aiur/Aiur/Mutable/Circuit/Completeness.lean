import Aiur.Mutable.Circuit.Soundness
import Mathlib.Data.Fintype.Card

set_option backward.do.legacy false

/-! # End-to-End Circuit Witness Completeness for Mutable Aiur (`Aiur.Mutable.Circuit.Completeness`)

Composes `Aiur.Mutable.Circuit.CompileFacts`, `Aiur.Mutable.Circuit.Telescoping`,
`Aiur.Mutable.Circuit.OfflineRam`, `Aiur.Mutable.Circuit.NoMemoize`, and
`Aiur.Mutable.Circuit.Slice` to prove end-to-end witness completeness for
compiled Mutable Aiur programs (both mutable and pure entries, including global
`noMemoize`, safe width-bucketed `MutSlice<T>`, and precommitted maps).

Main results:
1. `CompleteWitness` & `CompleteWitness.Valid`: full witness bundle containing
   - a valid immutable `rom : MutWireROM F` encoding the final heap,
   - `pureRows` forming a finite closed `PureDerivation` forest discharging all pure calls
     (with exact 1-to-1 unit-multiplicity balance under global `noMemoize`),
   - `mutRows` containing every active mutable call row in chronological order with
     `ValidRow`, `ValidTiming`, 48-bit `TsRangeCheck.Valid`, and 48-bit `Range48Check.Valid`,
   - `sliceInitTables : List (Nat × List (Slice.SliceInitRow F))` with
     `Slice.ValidSliceInitTable` for each used slice width, emitting consecutive `<ALLOC:w>`
     and `<RAM:w>` events matching every non-empty `allocSlice` operation,
   - chronological `events : List (OfflineRam.RamEvent F)` matching all enabled RAM ops
     of `mutRows` plus all bulk slice allocations of `sliceInitTables` up to permutation,
   - `allocs` (`OfflineRam.buildAllocs` or literal `OfflineRam.consecutiveAllocs` per width)
     and `finals` (`OfflineRam.buildFinals`),
   - final clock `tEnd ≤ 2 ^ 48`, and canonical entry `wires` / `output`.
2. `mutable_call_balanced_complete`: exact 1-to-1 `fnMutCallBalanced` and unified
   `Telescoping.MutCallBalanced` (over function rows and `<SLICE_INIT:w>` segments)
   plus vanishing field-valued call balance ledgers.
3. `mutable_ram_balanced_complete`: `OfflineRam.AllocTableValid`, `allocBalance`,
   `ramBalance`, `TsRangeBound F 48`, and zero `allocFieldLedger` / `ramFieldLedger`.
4. `mutable_circuit_complete` & `mutable_circuit_complete_consecutive`: end-to-end
   completeness from `ExactEvalFn` (for arbitrary slice-contiguous per-width injective
   `encRam` and for per-width consecutive `0..N-1` addresses under `SmallCast`).
5. `mutable_run_complete`, `mutable_run_complete_consecutive`, `mutable_run_complete_finite`,
   and `mutable_run_complete_goldilocks`: executable wrappers from `run` via `run_sound`.
-/

namespace Aiur.Mutable.Circuit

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## 1. Canonical Entry Values and Pointer-Free Arguments -/

theorem mapDualAddress_of_pointerFree [NatCast F] [Zero F] {v : MutSourceValue F}
    (hfree : v.pointerFree = true) (h₁ r₁ h₂ r₂ : Nat → F) :
    mapDualAddress h₁ r₁ v = mapDualAddress h₂ r₂ v := by
  cases v with
  | field x => simp [mapDualAddress]
  | ptr _ _ => simp [MutValue.pointerFree] at hfree
  | mutPtr _ _ => simp [MutValue.pointerFree] at hfree
  | mutSlice _ _ _ => simp [MutValue.pointerFree] at hfree
  | tuple xs =>
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hfree
      simp only [mapDualAddress, MutValue.tuple.injEq]
      apply List.map_congr_left
      intro x hx
      have _ : sizeOf x < sizeOf (MutValue.tuple xs) := by
        have := List.sizeOf_lt_of_mem hx; simp; omega
      exact mapDualAddress_of_pointerFree (hfree x hx) h₁ r₁ h₂ r₂
  | construct name ctor xs =>
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hfree
      simp only [mapDualAddress, MutValue.construct.injEq, true_and]
      apply List.map_congr_left
      intro x hx
      have _ : sizeOf x < sizeOf (MutValue.construct name ctor xs) := by
        have := List.sizeOf_lt_of_mem hx; simp; omega
      exact mapDualAddress_of_pointerFree (hfree x hx) h₁ r₁ h₂ r₂
termination_by sizeOf v

theorem mapDualAddress_eq_mapAddress_of_pointerFree [NatCast F] [Zero F] {v : MutSourceValue F}
    (hfree : v.pointerFree = true) (hA rA f : Nat → F) :
    mapDualAddress hA rA v = MutValue.mapAddress f v := by
  cases v with
  | field _ => simp [mapDualAddress, MutValue.mapAddress]
  | ptr _ _ => simp [MutValue.pointerFree] at hfree
  | mutPtr _ _ => simp [MutValue.pointerFree] at hfree
  | mutSlice _ _ _ => simp [MutValue.pointerFree] at hfree
  | tuple xs =>
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hfree
      simp only [mapDualAddress, MutValue.mapAddress, MutValue.tuple.injEq]
      apply List.map_congr_left
      intro x hx
      have _ : sizeOf x < sizeOf (MutValue.tuple xs) := by
        have := List.sizeOf_lt_of_mem hx; simp; omega
      exact mapDualAddress_eq_mapAddress_of_pointerFree (hfree x hx) hA rA f
  | construct name ctor xs =>
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hfree
      simp only [mapDualAddress, MutValue.mapAddress, MutValue.construct.injEq, true_and]
      apply List.map_congr_left
      intro x hx
      have _ : sizeOf x < sizeOf (MutValue.construct name ctor xs) := by
        have := List.sizeOf_lt_of_mem hx; simp; omega
      exact mapDualAddress_eq_mapAddress_of_pointerFree (hfree x hx) hA rA f
termination_by sizeOf v

theorem entryValues_eq [NatCast F] [Zero F] {args : List (MutSourceValue F)}
    (hfree : ∀ v ∈ args, v.pointerFree = true) (hA rA : Nat → F) :
    args.map (mapDualAddress hA rA) = entryValues args :=
  List.map_congr_left fun v hv =>
    mapDualAddress_eq_mapAddress_of_pointerFree (hfree v hv) hA rA (fun _ => 0)

private theorem checkEntryTypes_ok {decls : MutDeclarations} {index : Nat} {tys : List MutTy}
    (hok : checkEntryTypes decls index tys = .ok ()) :
    ∀ t ∈ tys, t.pointerFree decls = true := by
  induction tys generalizing index with
  | nil => intro _ h; cases h
  | cons t ts ih =>
      simp only [checkEntryTypes] at hok
      split at hok
      · rename_i hpf
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hpf
        · exact ih hok u hu
      · cases hok

theorem checkEntry_spec {program : MutProgram F} {name : String}
    (hentry : checkEntry program name = .ok ()) :
    ∃ sig, program.findSignature? name = some sig ∧
      ∀ t ∈ sig.params.map Prod.snd, t.pointerFree program.enums = true := by
  unfold checkEntry at hentry
  cases hsig : program.findSignature? name with
  | none => simp [hsig] at hentry
  | some sig =>
      simp only [hsig] at hentry
      exact ⟨sig, rfl, checkEntryTypes_ok hentry⟩

private theorem toConstant_some_pointerFree {v : MutValue F A} {c : MutConstant F}
    (h : v.toConstant? = some c) : v.pointerFree = true ∧ c.toValue = v := by
  cases v with
  | field x =>
      simp only [MutValue.toConstant?, Option.some.injEq] at h
      subst h
      exact ⟨by simp [MutValue.pointerFree], by simp [MutConstant.toValue, MutValue.mapAddress]⟩
  | ptr _ _ => simp [MutValue.toConstant?] at h
  | mutPtr _ _ => simp [MutValue.toConstant?] at h
  | mutSlice _ _ _ => simp [MutValue.toConstant?] at h
  | tuple xs =>
      cases hmap : xs.mapM MutValue.toConstant? with
      | none => simp [MutValue.toConstant?, hmap] at h
      | some cs =>
          simp [MutValue.toConstant?, hmap] at h
          subst h
          have hrec : ∀ {ys : List (MutValue F A)} {ds : List (MutConstant F)},
              (∀ y ∈ ys, sizeOf y < sizeOf (MutValue.tuple xs)) →
              ys.mapM MutValue.toConstant? = some ds →
              (∀ y ∈ ys, y.pointerFree = true) ∧ ds.map MutConstant.toValue = ys := by
            intro ys
            induction ys with
            | nil =>
                intro ds _ hM
                simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hM
                subst hM; exact ⟨by simp, rfl⟩
            | cons y ys ih =>
                intro ds hsz hM
                rw [List.mapM_cons] at hM
                obtain ⟨d, hd, r1⟩ := Option.bind_eq_some_iff.mp hM
                obtain ⟨ds', hds', r2⟩ := Option.bind_eq_some_iff.mp r1
                simp only [Option.pure_def, Option.some.injEq] at r2
                subst ds
                have _ : sizeOf y < sizeOf (MutValue.tuple xs) := hsz y (by simp)
                have h1 := toConstant_some_pointerFree hd
                have h2 := ih (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hds'
                refine ⟨fun z hz => ?_, by simp [h1.2, h2.2]⟩
                rcases List.mem_cons.mp hz with rfl | hz
                · exact h1.1
                · exact h2.1 z hz
          have hsz : ∀ y ∈ xs, sizeOf y < sizeOf (MutValue.tuple xs) := fun y hy => by
            have := List.sizeOf_lt_of_mem hy; simp; omega
          obtain ⟨hpf, htv⟩ := hrec hsz hmap
          exact ⟨by simpa [MutValue.pointerFree] using hpf,
            by simp only [MutConstant.toValue, MutValue.mapAddress]; congr 1⟩
  | construct name ctor xs =>
      cases hmap : xs.mapM MutValue.toConstant? with
      | none => simp [MutValue.toConstant?, hmap] at h
      | some cs =>
          simp [MutValue.toConstant?, hmap] at h
          subst h
          have hrec : ∀ {ys : List (MutValue F A)} {ds : List (MutConstant F)},
              (∀ y ∈ ys, sizeOf y < sizeOf (MutValue.construct name ctor xs)) →
              ys.mapM MutValue.toConstant? = some ds →
              (∀ y ∈ ys, y.pointerFree = true) ∧ ds.map MutConstant.toValue = ys := by
            intro ys
            induction ys with
            | nil =>
                intro ds _ hM
                simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hM
                subst hM; exact ⟨by simp, rfl⟩
            | cons y ys ih =>
                intro ds hsz hM
                rw [List.mapM_cons] at hM
                obtain ⟨d, hd, r1⟩ := Option.bind_eq_some_iff.mp hM
                obtain ⟨ds', hds', r2⟩ := Option.bind_eq_some_iff.mp r1
                simp only [Option.pure_def, Option.some.injEq] at r2
                subst ds
                have _ : sizeOf y < sizeOf (MutValue.construct name ctor xs) := hsz y (by simp)
                have h1 := toConstant_some_pointerFree hd
                have h2 := ih (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hds'
                refine ⟨fun z hz => ?_, by simp [h1.2, h2.2]⟩
                rcases List.mem_cons.mp hz with rfl | hz
                · exact h1.1
                · exact h2.1 z hz
          have hsz : ∀ y ∈ xs, sizeOf y < sizeOf (MutValue.construct name ctor xs) := fun y hy => by
            have := List.sizeOf_lt_of_mem hy; simp; omega
          obtain ⟨hpf, htv⟩ := hrec hsz hmap
          exact ⟨by simpa [MutValue.pointerFree] using hpf,
            by simp only [MutConstant.toValue, MutValue.mapAddress]; congr 1⟩
termination_by sizeOf v

theorem checkEntry_args_pointerFree [DecidableEq F] {program : MutProgram F} {name : String}
    {args : List (MutSourceValue F)} {locals : MutEnvironment F Nat} {body : MutExpr F}
    (hentry : checkEntry program name = .ok ())
    (hprep : prepareCall program name args = .ok (locals, body)) :
    (∀ v ∈ args, v.pointerFree = true) ∧ (∀ v ∈ args, v.wellFormed program.enums = true) := by
  obtain ⟨sig, hsig, hpfTys⟩ := checkEntry_spec hentry
  rcases prepareCall_spec hprep with fnCase | mapCase
  · obtain ⟨func, hfn, htys, hwf, _, _⟩ := fnCase
    have hsigEq : sig = ⟨func.params, func.result, func.isMutable⟩ := by
      simp [MutProgram.findSignature?, hfn] at hsig
      exact hsig.symm
    subst hsigEq
    refine ⟨fun v hv => ?_, hwf⟩
    have htyMem : v.type ∈ func.params.map Prod.snd := by
      rw [htys]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
    exact Compiler.pointerFree_of_type (hpfTys v.type htyMem) (hwf v hv)
  · obtain ⟨c, hfnNone, hlookup, _, _⟩ := mapCase
    unfold lookupMap at hlookup
    cases hmap : program.findMap? name with
    | none => simp [hmap] at hlookup
    | some map =>
        simp only [hmap] at hlookup
        split at hlookup
        · simp [bind, Except.bind] at hlookup
        · rename_i hlen
          have hlen' : map.params.length = args.length := by simpa using hlen
          obtain ⟨⟨⟩, hchk, _⟩ := Aiur.except_bind_ok.mp hlookup
          have hspec := checked_arguments_types program.enums name map.params args hlen'
            (by simpa [bind, Except.bind, pure, Except.pure] using hchk)
          have hsigEq : sig = ⟨map.params, map.result, false⟩ := by
            simp [MutProgram.findSignature?, hfnNone, hmap] at hsig
            exact hsig.symm
          subst hsigEq
          refine ⟨fun v hv => ?_, hspec.2⟩
          have htyMem : v.type ∈ map.params.map Prod.snd := by
            rw [hspec.1]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
          exact Compiler.pointerFree_of_type (hpfTys v.type htyMem) (hspec.2 v hv)

/-! ## 2. Immutable Wire ROM Construction -/

/-- Build a canonical `MutWireROM` encoding every encodable cell of `heap` under
`(heapAddr, ramAddr)`. -/
def buildWireROM [NatCast F] [Zero F] (decls : MutDeclarations)
    (heapAddr ramAddr : Nat → F) (heap : MutHeap F) : MutWireROM F :=
  ⟨(List.range heap.length).filterMap fun i => do
    let s ← heap[i]?
    let w ← (mapDualAddress heapAddr ramAddr s).encode decls
    return (heapAddr i, w)⟩

theorem buildWireROM_valid [NatCast F] [Zero F] {decls : MutDeclarations}
    {heapAddr ramAddr : Nat → F} {heap : MutHeap F}
    (hHeapInj : ∀ i < heap.length, ∀ j < heap.length, heapAddr i = heapAddr j → i = j) :
    (buildWireROM decls heapAddr ramAddr heap).Valid := by
  intro a ha b hb haddr _
  simp only [buildWireROM, List.mem_filterMap, List.mem_range] at ha hb
  obtain ⟨i, hi, hia⟩ := ha
  obtain ⟨j, hj, hjb⟩ := hb
  obtain ⟨si, hsi, hwi⟩ := Option.bind_eq_some_iff.mp hia
  obtain ⟨wi, hencI, hpairI⟩ := Option.bind_eq_some_iff.mp hwi
  simp only [Option.pure_def, Option.some.injEq] at hpairI
  obtain ⟨sj, hsj, hwj⟩ := Option.bind_eq_some_iff.mp hjb
  obtain ⟨wj, hencJ, hpairJ⟩ := Option.bind_eq_some_iff.mp hwj
  simp only [Option.pure_def, Option.some.injEq] at hpairJ
  subst hpairI; subst hpairJ
  dsimp only at haddr ⊢
  have hij : i = j := hHeapInj i hi j hj haddr
  subst hij
  rw [hsi] at hsj
  cases hsj
  rw [hencI] at hencJ
  exact Option.some.inj hencJ

theorem buildWireROM_mem [NatCast F] [Zero F] {decls : MutDeclarations}
    {heapAddr ramAddr : Nat → F} {heap : MutHeap F}
    {i : Nat} {s : MutSourceValue F} {w : MutWireValue F}
    (hi : i < heap.length) (hget : heap[i]? = some s)
    (henc : (mapDualAddress heapAddr ramAddr s).encode decls = some w) :
    (heapAddr i, w) ∈ (buildWireROM decls heapAddr ramAddr heap).entries := by
  simp only [buildWireROM, List.mem_filterMap, List.mem_range]
  exact ⟨i, hi, by simp [hget, henc]⟩

/-! ## 3. Per-Width Consecutive RAM Addressing (`OfflineRam.consecutiveAllocs`) -/

/-- Flat wire column width of a `MutTy` under `decls` (0 if ill-formed). -/
def cellWireWidth (decls : MutDeclarations) (ty : MutTy) : Nat :=
  match decls.layout ty with
  | .ok layout => layout.width
  | .error _ => 0

/-- Flat wire width of RAM cell `i` in `ram`. -/
def ramCellWidth (decls : MutDeclarations) (ram : MutRam F) (i : Nat) : Nat :=
  match ram[i]? with
  | some v => cellWireWidth decls v.type
  | none => 0

/-- Per-width ordinal rank `0, 1, ..., count_w - 1` of RAM cell `i` among earlier cells
of the same wire width. -/
def perWidthRamRank (decls : MutDeclarations) (ram : MutRam F) (i : Nat) : Nat :=
  ((List.range i).filter fun j =>
    decide (ramCellWidth decls ram j = ramCellWidth decls ram i)).length

/-- Consecutive per-width RAM address encoding: cell `i` of width `w` receives
`(rank_w(i) : F) ∈ {0, 1, ..., count_w - 1}` so `<ALLOC:w>` is literally
`OfflineRam.consecutiveAllocs`. -/
def perWidthRamAddr [NatCast F] (decls : MutDeclarations) (ram : MutRam F) (i : Nat) : F :=
  (perWidthRamRank decls ram i : F)

/-- Distinct `(width, count)` bucket summary for all cells in `ram`. -/
def ramWidthCounts (decls : MutDeclarations) (ram : MutRam F) : List (Nat × Nat) :=
  ((ram.map fun v => cellWireWidth decls v.type).dedup).map fun w =>
    (w, ram.countP fun v => decide (cellWireWidth decls v.type = w))

theorem ramWidthCounts_nodup (decls : MutDeclarations) (ram : MutRam F) :
    ((ramWidthCounts decls ram).map Prod.fst).Nodup := by
  unfold ramWidthCounts
  rw [List.map_map]
  simpa [Function.comp_def] using List.nodup_dedup (ram.map fun v => cellWireWidth decls v.type)

theorem ramCellWidth_of_typePreserving {decls : MutDeclarations} {ram ram' : MutRam F}
    (hpres : MutRam.TypePreserving ram ram') {i : Nat} (hi : i < ram.length) :
    ramCellWidth decls ram' i = ramCellWidth decls ram i := by
  unfold ramCellWidth
  have h := hpres.2 i hi
  cases h1 : ram[i]? with
  | none =>
      have := (List.getElem?_eq_none_iff.mp h1)
      omega
  | some v1 =>
      rw [h1] at h
      cases h2 : ram'[i]? with
      | none => simp [h2] at h
      | some v2 =>
          simp only [h2, Option.map_some, Option.some.injEq] at h
          simp [h]

theorem perWidthRamRank_lt_len (decls : MutDeclarations) (ram : MutRam F) {i : Nat}
    (hi : i < ram.length) :
    perWidthRamRank decls ram i < ram.length := by
  unfold perWidthRamRank
  have hle : ((List.range i).filter fun j =>
      decide (ramCellWidth decls ram j = ramCellWidth decls ram i)).length ≤
      (List.range i).length := List.length_filter_le _ _
  rw [List.length_range] at hle
  omega

private theorem range_split_at {i j : Nat} (hij : i < j) :
    List.range j = List.range i ++ i :: List.range' (i + 1) (j - (i + 1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
      rw [List.range_succ]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · simp
      · rw [ih hlt, List.append_assoc, List.cons_append]
        congr 2
        have hsub : j + 1 - (i + 1) = (j - (i + 1)) + 1 := by omega
        rw [hsub, List.range'_concat]
        simp only [Nat.one_mul]
        have hadd : i + 1 + (j - (i + 1)) = j := by omega
        rw [hadd]

theorem perWidthRamRank_lt_of_lt {decls : MutDeclarations} {ram : MutRam F} {i j : Nat}
    (hij : i < j) (hw : ramCellWidth decls ram i = ramCellWidth decls ram j) :
    perWidthRamRank decls ram i < perWidthRamRank decls ram j := by
  unfold perWidthRamRank
  rw [hw, range_split_at hij, List.filter_append, List.filter_cons, List.length_append]
  simp only [hw, decide_true, ↓reduceIte, List.length_cons]
  omega

theorem perWidthRamAddr_inj [Field F] {decls : MutDeclarations} {ram : MutRam F} {bound : Nat}
    (hSmall : OfflineRam.SmallCast F bound) (hLen : ram.length ≤ bound) :
    ∀ i < ram.length, ∀ j < ram.length,
      ramCellWidth decls ram i = ramCellWidth decls ram j →
      perWidthRamAddr (F := F) decls ram i = perWidthRamAddr (F := F) decls ram j → i = j := by
  intro i hi j hj hw heq
  have hri : perWidthRamRank decls ram i < bound :=
    Nat.lt_of_lt_of_le (perWidthRamRank_lt_len decls ram hi) hLen
  have hrj : perWidthRamRank decls ram j < bound :=
    Nat.lt_of_lt_of_le (perWidthRamRank_lt_len decls ram hj) hLen
  have hrEq : perWidthRamRank decls ram i = perWidthRamRank decls ram j :=
    OfflineRam.smallCast_inj hSmall hri hrj heq
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have := perWidthRamRank_lt_of_lt hlt hw; omega
  · rfl
  · have := perWidthRamRank_lt_of_lt hgt hw.symm; omega

theorem perWidthRamRank_sliceContig (decls : MutDeclarations) (ram : MutRam F)
    {target : MutTy} {base len : Nat}
    (hcells : ∀ k < len, (ram[base + k]?).map MutValue.type = some target) :
    ∀ k < len, perWidthRamRank decls ram (base + k) = perWidthRamRank decls ram base + k := by
  have hwAt : ∀ r < len, ramCellWidth decls ram (base + r) = cellWireWidth decls target := by
    intro r hr
    have h := hcells r hr
    unfold ramCellWidth
    cases hget : ram[base + r]? with
    | none => simp [hget] at h
    | some v =>
        simp only [hget, Option.map_some, Option.some.injEq] at h
        simp [h]
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
      have hm : m < len := by omega
      have hsub := ih hm
      have hw1 : ramCellWidth decls ram (base + (m + 1)) = cellWireWidth decls target := hwAt (m + 1) hk
      have hw2 : ramCellWidth decls ram (base + m) = cellWireWidth decls target := hwAt m hm
      unfold perWidthRamRank at hsub ⊢
      rw [hw1]
      rw [hw2] at hsub
      have hadd : base + (m + 1) = (base + m) + 1 := by omega
      rw [hadd, List.range_succ, List.filter_append, List.length_append, hsub]
      simp [hw2]
      omega

/-- Consecutive per-width RAM addresses automatically map every homogeneous slice
`[base, base + len)` to contiguous addresses `encRam base + k`. -/
theorem perWidthRamAddr_sliceContig [Field F] (decls : MutDeclarations) (ram : MutRam F) :
    ∀ target base len,
      (∀ k < len, (ram[base + k]?).map MutValue.type = some target) →
      ∀ k < len,
        perWidthRamAddr (F := F) decls ram (base + k) =
          perWidthRamAddr (F := F) decls ram base + (k : F) := by
  intro target base len hcells k hk
  unfold perWidthRamAddr
  rw [perWidthRamRank_sliceContig decls ram hcells k hk, Nat.cast_add]

private theorem countP_range_ramCellWidth (decls : MutDeclarations) (ram : MutRam F) (w : Nat) :
    ((List.range ram.length).filter fun j => decide (ramCellWidth decls ram j = w)).length =
      ram.countP fun v => decide (cellWireWidth decls v.type = w) := by
  induction ram using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.length_append, List.countP_append]
      have hpref : (List.range xs.length).filter
          (fun j => decide (ramCellWidth decls (xs ++ [x]) j = w)) =
          (List.range xs.length).filter (fun j => decide (ramCellWidth decls xs j = w)) := by
        apply List.filter_congr
        intro j hj
        have hlt : j < xs.length := List.mem_range.mp hj
        simp only [ramCellWidth, List.getElem?_append_left hlt]
        rfl
      rw [hpref, ih]
      have hlast : ramCellWidth decls (xs ++ [x]) xs.length = cellWireWidth decls x.type := by
        simp [ramCellWidth]
      simp only [List.filter_cons, List.filter_nil, hlast, List.countP_singleton]
      by_cases h : cellWireWidth decls x.type = w <;> simp [h]

private theorem perWidthRamRank_append_eq (decls : MutDeclarations) (xs : MutRam F)
    (x : MutSourceValue F) {i : Nat} (hi : i < xs.length) :
    perWidthRamRank decls (xs ++ [x]) i = perWidthRamRank decls xs i := by
  unfold perWidthRamRank
  have hwi : ramCellWidth decls (xs ++ [x]) i = ramCellWidth decls xs i := by
    simp [ramCellWidth, List.getElem?_append_left hi]
  rw [hwi]
  congr 1
  apply List.filter_congr
  intro j hj
  have hlt : j < xs.length := lt_trans (List.mem_range.mp hj) hi
  simp only [ramCellWidth, List.getElem?_append_left hlt]
  rfl

private theorem perWidthRamRank_append_last (decls : MutDeclarations) (xs : MutRam F)
    (x : MutSourceValue F) :
    perWidthRamRank decls (xs ++ [x]) xs.length =
      xs.countP fun v => decide (cellWireWidth decls v.type = cellWireWidth decls x.type) := by
  unfold perWidthRamRank
  have hwLast : ramCellWidth decls (xs ++ [x]) xs.length = cellWireWidth decls x.type := by
    simp [ramCellWidth]
  rw [hwLast]
  have hfilt : (List.range xs.length).filter
      (fun j => decide (ramCellWidth decls (xs ++ [x]) j = cellWireWidth decls x.type)) =
      (List.range xs.length).filter
        (fun j => decide (ramCellWidth decls xs j = cellWireWidth decls x.type)) := by
    apply List.filter_congr
    intro j hj
    have hlt : j < xs.length := List.mem_range.mp hj
    simp only [ramCellWidth, List.getElem?_append_left hlt]
    rfl
  rw [hfilt]
  exact countP_range_ramCellWidth decls xs (cellWireWidth decls x.type)

private theorem list_perm_of_countP_eq {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h : ∀ x : α, l₁.countP (fun y => decide (y = x)) = l₂.countP (fun y => decide (y = x))) :
    l₁.Perm l₂ := by
  apply Multiset.coe_eq_coe.mp
  apply Multiset.ext.mpr
  intro x
  have hc : ∀ l : List α, Multiset.count x (l : Multiset α) =
      l.countP (fun y => decide (y = x)) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
        simp only [Multiset.coe_count, List.count_cons, List.countP_cons]
        rw [← Multiset.coe_count, ih]
        by_cases heq : hd = x
        · subst heq; simp
        · simp [heq]
  rw [hc l₁, hc l₂, h x]

theorem perWidthRamAllocs_perm_consecutive [NatCast F] [DecidableEq F]
    (decls : MutDeclarations) (ram : MutRam F) :
    ((List.range ram.length).map fun i =>
      ({ width := ramCellWidth decls ram i,
         addr := perWidthRamAddr (F := F) decls ram i } : OfflineRam.AllocEntry F)).Perm
    (OfflineRam.consecutiveAllocs (F := F) (ramWidthCounts decls ram)) := by
  apply list_perm_of_countP_eq
  intro entry
  rcases entry with ⟨w, a⟩
  let p : OfflineRam.AllocEntry F → Bool := fun y => decide (y = ⟨w, a⟩)
  let c := ram.countP fun v => decide (cellWireWidth decls v.type = w)
  have hLHS : (((List.range ram.length).map fun i =>
      ({ width := ramCellWidth decls ram i,
         addr := perWidthRamAddr (F := F) decls ram i } : OfflineRam.AllocEntry F)).countP p) =
      ((List.range c).map fun (k : Nat) =>
        ({ width := w, addr := (k : F) } : OfflineRam.AllocEntry F)).countP p := by
    induction ram using List.reverseRecOn with
    | nil => simp [c]
    | append_singleton xs x ih =>
        let cx := xs.countP fun v => decide (cellWireWidth decls v.type = w)
        have hLHS_step :
            ((List.range (xs ++ [x]).length).map fun i =>
              ({ width := ramCellWidth decls (xs ++ [x]) i,
                 addr := perWidthRamAddr (F := F) decls (xs ++ [x]) i } : OfflineRam.AllocEntry F)) =
            ((List.range xs.length).map fun i =>
              ({ width := ramCellWidth decls xs i,
                 addr := perWidthRamAddr (F := F) decls xs i } : OfflineRam.AllocEntry F)) ++
            [⟨cellWireWidth decls x.type,
              ((xs.countP fun v => decide (cellWireWidth decls v.type = cellWireWidth decls x.type) : Nat) : F)⟩] := by
          rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton]
          congr 1
          · apply List.map_congr_left
            intro i hi
            have hlt : i < xs.length := List.mem_range.mp hi
            simp [ramCellWidth, List.getElem?_append_left hlt, perWidthRamAddr,
              perWidthRamRank_append_eq decls xs x hlt]
          · simp [ramCellWidth, perWidthRamAddr, perWidthRamRank_append_last]
        rw [hLHS_step, List.countP_append, ih]
        by_cases hwx : cellWireWidth decls x.type = w
        · have hc : (xs ++ [x]).countP (fun v => decide (cellWireWidth decls v.type = w)) = cx + 1 := by
            simp [cx, List.countP_append, hwx]
          simp only [c, hc, List.range_succ, List.map_append, List.map_singleton, List.countP_append,
            hwx, cx]
        · have hc : (xs ++ [x]).countP (fun v => decide (cellWireWidth decls v.type = w)) = cx := by
            simp [cx, List.countP_append, hwx]
          have hne : p ⟨cellWireWidth decls x.type,
              ((xs.countP fun v =>
                decide (cellWireWidth decls v.type = cellWireWidth decls x.type) : Nat) : F)⟩ = false := by
            simp only [p, decide_eq_false_iff_not]
            intro h
            exact hwx (congrArg OfflineRam.AllocEntry.width h)
          simp only [c, hc, cx, List.countP_singleton, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hRHS : (OfflineRam.consecutiveAllocs (F := F) (ramWidthCounts decls ram)).countP p =
      ((List.range c).map fun (k : Nat) =>
        ({ width := w, addr := (k : F) } : OfflineRam.AllocEntry F)).countP p := by
    unfold OfflineRam.consecutiveAllocs ramWidthCounts
    let ws := (ram.map fun v => cellWireWidth decls v.type).dedup
    have hnd : ws.Nodup := List.nodup_dedup _
    have hflatCount : ∀ (l : List Nat), l.Nodup →
        ((l.map fun u => (u, ram.countP fun v => decide (cellWireWidth decls v.type = u))).flatMap
          fun q => OfflineRam.consecutiveAllocsForWidth (F := F) q.1 q.2).countP p =
        if w ∈ l then
          (OfflineRam.consecutiveAllocsForWidth (F := F) w
            (ram.countP fun v => decide (cellWireWidth decls v.type = w))).countP p
        else 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons u us ih =>
          intro hnd'
          rw [List.nodup_cons] at hnd'
          simp only [List.map_cons, List.flatMap_cons, List.countP_append, ih hnd'.2]
          by_cases huw : w = u
          · subst huw
            simp [hnd'.1]
          · have hzero : (OfflineRam.consecutiveAllocsForWidth (F := F) u
                (ram.countP fun v => decide (cellWireWidth decls v.type = u))).countP p = 0 := by
              rw [List.countP_eq_zero]
              intro y hy
              simp only [p, decide_eq_true_eq]
              intro heq
              subst heq
              exact huw (OfflineRam.mem_consecutiveAllocsForWidth hy)
            simp [huw, hzero]
    rw [hflatCount ws hnd]
    by_cases hwMem : w ∈ ws
    · simp [hwMem, OfflineRam.consecutiveAllocsForWidth, c]
    · simp only [hwMem, ↓reduceIte]
      have hc0 : c = 0 := by
        rw [List.countP_eq_zero]
        intro v hv
        simp only [decide_eq_true_eq]
        intro heq
        apply hwMem
        rw [List.mem_dedup]
        exact List.mem_map.mpr ⟨v, hv, heq⟩
      simp [hc0]
  rw [hLHS, hRHS]

/-! ## 4. Pure Derivation Trees, Static Map Claims, and Chip Lookup -/

/-- Pure premises (`timing = none`) emitted by an active chip row. -/
def MutChip.purePremises [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    List (MutMessage F) :=
  (chip.premises row).filter fun m => m.timing.isNone

theorem MutChip.mem_purePremises_iff [Field F] [DecidableEq F] {chip : MutChip F} {row : Row F}
    {m : MutMessage F} :
    m ∈ chip.purePremises row ↔
      ∃ s ∈ chip.sends, s.enable.denote row.assignment = 1 ∧ s.timing = none ∧
        s.message row.assignment = m := by
  simp only [MutChip.purePremises, MutChip.premises, List.mem_filter, List.mem_filterMap,
    Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨s, hs, hsel⟩, hnone⟩
    split at hsel
    · rename_i hen
      cases hsel
      have hst : s.timing = none := by
        cases ht : s.timing with
        | none => rfl
        | some p => simp [MutSend.message, ht] at hnone
      exact ⟨s, hs, hen, hst, rfl⟩
    · cases hsel
  · rintro ⟨s, hs, hen, hst, rfl⟩
    exact ⟨⟨s, hs, by simp [hen]⟩, by simp [MutSend.message, hst]⟩

mutual
  /-- Closed, finite derivation tree for a pure call message (`timing = none`),
  using compiled pure chips (`chip.isMutable = false`) and precommitted map claims. -/
  inductive PureDerivation [Field F] [DecidableEq F]
      (system : MutSystem F) (rom : MutWireROM F) : MutMessage F → Type where
    | node (chip : MutChip F) (row : Row F)
        (lookup : system.findChip? row.chip = some chip)
        (hpure : chip.isMutable = false)
        (valid : chip.ValidRow rom row)
        (children : PureDerivations system rom (chip.premises row)) :
        PureDerivation system rom (chip.receive row)
    | table (member : system.MapClaim message) :
        PureDerivation system rom message

  /-- Finite forest of pure derivations discharging a list of pure messages. -/
  inductive PureDerivations [Field F] [DecidableEq F]
      (system : MutSystem F) (rom : MutWireROM F) : List (MutMessage F) → Type where
    | nil : PureDerivations system rom []
    | cons (head : PureDerivation system rom message)
        (tail : PureDerivations system rom messages) :
        PureDerivations system rom (message :: messages)
end

/-- Existence of a closed finite pure derivation tree. -/
def HasPureDerivation [Field F] [DecidableEq F] (system : MutSystem F) (rom : MutWireROM F)
    (message : MutMessage F) : Prop :=
  Nonempty (PureDerivation system rom message)

theorem pureDerivations_nonempty_iff [Field F] [DecidableEq F] {system : MutSystem F}
    {rom : MutWireROM F} {messages : List (MutMessage F)} :
    Nonempty (PureDerivations system rom messages) ↔
      ∀ message ∈ messages, HasPureDerivation system rom message := by
  induction messages with
  | nil =>
      constructor
      · intro _ _ h; cases h
      · intro _; exact ⟨.nil⟩
  | cons m ms ih =>
      constructor
      · rintro ⟨d⟩
        cases d with
        | cons hd tl =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hd⟩
            · exact ih.mp ⟨tl⟩ x hx
      · intro hall
        obtain ⟨hd⟩ := hall m (by simp)
        obtain ⟨tl⟩ := ih.mpr (fun x hx => hall x (by simp [hx]))
        exact ⟨.cons hd tl⟩

mutual
  /-- Flatten a pure derivation tree to its list of `(chip, row)` pairs, preserving
  separate occurrences (so `noMemoize` pure chips receive unit multiplicity per row). -/
  def PureDerivation.rows [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
      {message : MutMessage F} : PureDerivation system rom message → List (MutChip F × Row F)
    | .node chip row _ _ _ children => (chip, row) :: children.rows
    | .table _ => []

  def PureDerivations.rows [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
      {messages : List (MutMessage F)} :
      PureDerivations system rom messages → List (MutChip F × Row F)
    | .nil => []
    | .cons hd tl => hd.rows ++ tl.rows
end

mutual
  /-- Static `MapClaim` leaves discharged by a pure derivation tree. -/
  def PureDerivation.tableClaims [Field F] [DecidableEq F] {system : MutSystem F}
      {rom : MutWireROM F} {message : MutMessage F} :
      PureDerivation system rom message → List (MutMessage F)
    | .node _ _ _ _ _ children => children.tableClaims
    | .table _ => [message]

  def PureDerivations.tableClaims [Field F] [DecidableEq F] {system : MutSystem F}
      {rom : MutWireROM F} {messages : List (MutMessage F)} :
      PureDerivations system rom messages → List (MutMessage F)
    | .nil => []
    | .cons hd tl => hd.tableClaims ++ tl.tableClaims
end

theorem PureDerivations.rows_valid [Field F] [DecidableEq F] {system : MutSystem F}
    {rom : MutWireROM F} {messages : List (MutMessage F)}
    (d : PureDerivations system rom messages) :
    ∀ p ∈ d.rows,
      system.findChip? p.2.chip = some p.1 ∧
      p.1 ∈ system.chips ∧
      p.1.isMutable = false ∧
      p.1.ValidRow rom p.2 := by
  induction d using PureDerivations.rec
    (motive_1 := fun _ d => ∀ p ∈ d.rows,
      system.findChip? p.2.chip = some p.1 ∧ p.1 ∈ system.chips ∧
      p.1.isMutable = false ∧ p.1.ValidRow rom p.2) with
  | node chip row lookup hpure valid _ ih =>
      rename_i p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨lookup, List.mem_of_find?_eq_some lookup, hpure, valid⟩
      · exact ih p hp
  | table _ =>
      rename_i _ h
      cases h
  | nil =>
      intro _ h; cases h
  | cons _ _ ih1 ih2 =>
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ih1 p hp
      · exact ih2 p hp

private theorem perm_interleave {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have h1 : (a ++ b) ++ (c ++ d) = a ++ ((b ++ c) ++ d) := by simp [List.append_assoc]
  have h2 : (a ++ c) ++ (b ++ d) = a ++ ((c ++ b) ++ d) := by simp [List.append_assoc]
  rw [h1, h2]
  exact List.Perm.append_left a (List.Perm.append_right d List.perm_append_comm)

/-- Exact 1-to-1 balance of a pure derivation forest: the messages provided by `d.rows`
plus `d.tableClaims` are a permutation of `messages` plus all premises emitted by `d.rows`.
In particular, both memoized and `noMemoize` pure chips balance with unit multiplicity. -/
theorem PureDerivations.rows_perm_premises [Field F] [DecidableEq F] {system : MutSystem F}
    {rom : MutWireROM F} {messages : List (MutMessage F)}
    (d : PureDerivations system rom messages) :
    ((d.rows.map fun p => p.1.receive p.2) ++ d.tableClaims).Perm
      (messages ++ d.rows.flatMap fun p => p.1.premises p.2) := by
  refine PureDerivations.rec
    (motive_1 := fun msg d =>
      ((d.rows.map fun p => p.1.receive p.2) ++ d.tableClaims).Perm
        (msg :: d.rows.flatMap fun p => p.1.premises p.2))
    (motive_2 := fun msgs d =>
      ((d.rows.map fun p => p.1.receive p.2) ++ d.tableClaims).Perm
        (msgs ++ d.rows.flatMap fun p => p.1.premises p.2))
    ?_ ?_ ?_ ?_ d
  · intro chip row _ _ _ children ih
    simp only [PureDerivation.rows, PureDerivation.tableClaims, List.map_cons,
      List.cons_append, List.flatMap_cons]
    exact ih.cons (chip.receive row)
  · intro msg _
    simp [PureDerivation.rows, PureDerivation.tableClaims]
  · simp [PureDerivations.rows, PureDerivations.tableClaims]
  · intro msg msgs hd tl ih1 ih2
    simp only [PureDerivations.rows, PureDerivations.tableClaims, List.map_append,
      List.flatMap_append, List.cons_append]
    have hL := perm_interleave
      (hd.rows.map fun p => p.1.receive p.2)
      (tl.rows.map fun p => p.1.receive p.2)
      hd.tableClaims tl.tableClaims
    have hM := ih1.append ih2
    have hR : ((msg :: hd.rows.flatMap fun p => p.1.premises p.2) ++
        (msgs ++ tl.rows.flatMap fun p => p.1.premises p.2)).Perm
        (msg :: (msgs ++ (hd.rows.flatMap (fun p => p.1.premises p.2) ++
          tl.rows.flatMap (fun p => p.1.premises p.2)))) := by
      simp only [List.cons_append]
      apply List.Perm.cons msg
      have h1 : hd.rows.flatMap (fun p => p.1.premises p.2) ++
          (msgs ++ tl.rows.flatMap fun p => p.1.premises p.2) =
          (hd.rows.flatMap (fun p => p.1.premises p.2) ++ msgs) ++
          tl.rows.flatMap fun p => p.1.premises p.2 := by simp [List.append_assoc]
      have h2 : msgs ++ (hd.rows.flatMap (fun p => p.1.premises p.2) ++
          tl.rows.flatMap fun p => p.1.premises p.2) =
          (msgs ++ hd.rows.flatMap (fun p => p.1.premises p.2)) ++
          tl.rows.flatMap fun p => p.1.premises p.2 := by simp [List.append_assoc]
      rw [h1, h2]
      exact List.Perm.append_right _ List.perm_append_comm
    exact (hL.trans hM).trans hR

theorem PureDerivations.tableClaims_valid [Field F] [DecidableEq F] {system : MutSystem F}
    {rom : MutWireROM F} {messages : List (MutMessage F)}
    (d : PureDerivations system rom messages) :
    ∀ m ∈ d.tableClaims, system.MapClaim m := by
  induction d using PureDerivations.rec
    (motive_1 := fun _ d => ∀ m ∈ d.tableClaims, system.MapClaim m) with
  | node _ _ _ _ _ _ ih =>
      rename_i m hm
      exact ih m hm
  | table hmem =>
      rename_i m hm
      simp only [PureDerivation.tableClaims, List.mem_singleton] at hm
      exact hm ▸ hmem
  | nil => intro _ h; cases h
  | cons _ _ ih1 ih2 =>
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih1 m hm
      · exact ih2 m hm

private theorem checkMutChips_nodup {seen : List String} {chips : List (MutChip F)}
    (hok : checkMutChips seen chips = .ok ()) :
    (chips.map (·.name)).Nodup ∧ ∀ c ∈ chips, c.name ∉ seen := by
  induction chips generalizing seen with
  | nil => simp
  | cons c cs ih =>
      simp only [checkMutChips] at hok
      split at hok
      · simp [bind, Except.bind] at hok
      · rename_i hnot
        split at hok
        · simp [bind, Except.bind] at hok
        · obtain ⟨hnd, hall⟩ := ih hok
          refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, ?_⟩
          · obtain ⟨c', hc', heq⟩ := List.mem_map.mp hmem
            exact hall c' hc' (by simp [heq])
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hnot
            · exact fun hm => hall x hx (List.mem_cons_of_mem _ hm)

theorem compile_findChip? [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {func : MutFunction F} (hmem : func ∈ program.functions) :
    ∃ chip ∈ system.chips,
      Compiler.lowerFunction program func = .ok chip ∧
      system.findChip? func.name = some chip := by
  have hrel := compile_functions compiled
  have hfindChip : ∀ {fns : List (MutFunction F)} {cs : List (MutChip F)},
      List.Forall₂ (fun f c => Compiler.lowerFunction program f = .ok c) fns cs →
      func ∈ fns → ∃ chip ∈ cs, Compiler.lowerFunction program func = .ok chip := by
    intro fns cs hr hf
    induction hr with
    | nil => cases hf
    | cons hd _ ih =>
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨_, List.mem_cons_self, hd⟩
        · obtain ⟨c, hc, hlow⟩ := ih hf
          exact ⟨c, List.mem_cons_of_mem _ hc, hlow⟩
  obtain ⟨chip, hchipMem, hlow⟩ := hfindChip hrel hmem
  have hname : chip.name = func.name := (Compiler.lowerFunction_interface hlow).1
  have hnd := (checkMutChips_nodup (compile_stages compiled).2.2.2.1).1
  have hfind : system.findChip? chip.name = some chip := by
    unfold MutSystem.findChip?
    generalize system.chips = cs at hnd hchipMem
    induction cs with
    | nil => cases hchipMem
    | cons c cs ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hchipMem with rfl | hchipMem
        · simp
        · have hne : c.name ≠ chip.name := fun heq =>
            hnd.1 (heq ▸ List.mem_map.mpr ⟨chip, hchipMem, rfl⟩)
          simp [beq_false_of_ne hne, ih hnd.2 hchipMem]
  exact ⟨chip, hchipMem, hlow, hname ▸ hfind⟩

theorem mapClaim_of_lookupMap [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {heapAddr ramAddr : Nat → F} {name : String} {args : List (MutSourceValue F)}
    {c : MutConstant F} {wArgs : List (MutWireValue F)} {wRes : MutWireValue F}
    (hlookup : lookupMap program name args = .ok c)
    (hdecArgs : Compiler.DecodesValues program.enums wArgs
      (args.map (mapDualAddress heapAddr ramAddr)))
    (hdecRes : wRes.decode program.enums = some (mapDualAddress heapAddr ramAddr c.toValue)) :
    system.MapClaim ⟨name, wArgs, wRes, none⟩ := by
  obtain ⟨hcheck, _, _, _, henums, htables, hmaps, _⟩ := compile_stages compiled
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  unfold lookupMap at hlookup
  cases hmap : program.findMap? name with
  | none => simp [hmap] at hlookup
  | some map =>
      have hmapMem : map ∈ program.maps := List.mem_of_find?_eq_some hmap
      have hmapName : map.name = name := by simpa using List.find?_some hmap
      simp only [hmap] at hlookup
      split at hlookup
      · simp [bind, Except.bind] at hlookup
      · obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hlookup
        cases hkey : (MutValue.tuple args).toConstant? with
        | none => simp [hkey] at rest
        | some key =>
            simp only [hkey] at rest
            cases hrow : (program.mapRows map).find? (fun row => decide (row.1 = key)) with
            | none => simp [hrow] at rest
            | some pair =>
                rcases pair with ⟨rowKey, rowRes⟩
                have hrowMem : (rowKey, rowRes) ∈ program.mapRows map :=
                  List.mem_of_find?_eq_some hrow
                have hrowKey : rowKey = key := by simpa using List.find?_some hrow
                subst rowKey
                simp only [hrow] at rest
                split at rest
                · simp [bind, Except.bind] at rest
                · simp only [Aiur.except_pure_ok] at rest
                  subst c
                  cases hcArgsM : args.mapM MutValue.toConstant? with
                  | none => simp [MutValue.toConstant?, hcArgsM] at hkey
                  | some cArgs =>
                      simp [MutValue.toConstant?, hcArgsM] at hkey
                      subst hkey
                      have hcArgsToVal : cArgs.map MutConstant.toValue = args := by
                        have h := (toConstant_some_pointerFree (v := MutValue.tuple args)
                          (c := .tuple cArgs) (by simp [MutValue.toConstant?, hcArgsM])).2
                        simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.tuple.injEq] at h
                        exact h
                      have hmapEntry : (⟨cArgs, rowRes⟩ : MutMapEntry F) ∈ program.mapEntries map := by
                        unfold MutProgram.mapEntries
                        exact List.mem_filterMap.mpr ⟨(.tuple cArgs, rowRes), hrowMem, rfl⟩
                      have hargsEnc : cArgs.mapM (fun v => v.toValue.encode program.enums) = some wArgs := by
                        have hdecC : Compiler.DecodesValues program.enums wArgs
                            (cArgs.map MutConstant.toValue) := by
                          have hEq : args.map (mapDualAddress heapAddr ramAddr) =
                              cArgs.map MutConstant.toValue := by
                            rw [← hcArgsToVal, List.map_map]
                            apply List.map_congr_left
                            intro x _
                            exact mapDualAddress_constant heapAddr ramAddr x
                          rwa [hEq] at hdecArgs
                        suffices ∀ (cs : List (MutConstant F)) (ws : List (MutWireValue F)),
                            Compiler.DecodesValues program.enums ws (cs.map MutConstant.toValue) →
                            cs.mapM (fun v => v.toValue.encode program.enums) = some ws from
                          this cArgs wArgs hdecC
                        intro cs
                        induction cs with
                        | nil =>
                            intro ws hdecW
                            cases hdecW; rfl
                        | cons c0 cs0 ih =>
                            intro ws hdecW
                            cases hdecW with
                            | cons hd htl =>
                                have h1 : c0.toValue.encode program.enums = some _ :=
                                  decode_encode_roundtrip hdecls hd
                                rw [List.mapM_cons, h1]
                                simp only [ih _ htl]
                                rfl
                      have hresEnc : rowRes.toValue.encode program.enums = some wRes := by
                        rw [mapDualAddress_constant] at hdecRes
                        exact decode_encode_roundtrip hdecls hdecRes
                      have hencEntry : encodeMutMapEntry program.enums map.name ⟨cArgs, rowRes⟩ =
                          some ⟨name, wArgs, wRes, none⟩ := by
                        simp [encodeMutMapEntry, hargsEnc, hresEnc, hmapName]
                      unfold MutSystem.MapClaim MutSystem.mapClaims
                      rw [henums, htables, hmaps]
                      refine List.mem_flatMap.mpr ⟨map, hmapMem, ?_⟩
                      have hsame : (MutProgram.mk [] program.enums program.tables program.maps false).mapEntries map =
                          program.mapEntries map := rfl
                      rw [hsame]
                      exact List.mem_filterMap.mpr ⟨⟨cArgs, rowRes⟩, hmapEntry, hencEntry⟩

/-! ## 5. Offline RAM Event Bridge, `<SLICE_INIT:w>` Table Construction, `encodeRamState`, `encodeTsMap`, and `EventsTsChain` -/

/-- Wire-level RAM map encoded by a source `ram : MutRam F` under `(heapAddr, ramAddr)`. -/
def encodeRamState [NatCast F] [Zero F] [DecidableEq F] (decls : MutDeclarations)
    (heapAddr ramAddr : Nat → F) (ram : MutRam F) : OfflineRam.RamMap F :=
  fun (w, a) =>
    match (List.range ram.length).find? (fun i =>
      decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) with
    | none => none
    | some i =>
        match ram[i]? with
        | none => none
        | some v => ((mapDualAddress heapAddr ramAddr v).encode decls).map MutWireValue.words

/-- Timestamp map tracking each live `(width, addr)` cell's last access timestamp. -/
def encodeTsMap [DecidableEq F] (decls : MutDeclarations)
    (ramAddr : Nat → F) (ram : MutRam F) (rts : List Nat) : (Nat × F) → Option Nat :=
  fun (w, a) =>
    match (List.range ram.length).find? (fun i =>
      decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) with
    | none => none
    | some i => rts[i]?

@[simp] theorem encodeRamState_nil [NatCast F] [Zero F] [DecidableEq F]
    (decls : MutDeclarations) (heapAddr ramAddr : Nat → F) :
    encodeRamState decls heapAddr ramAddr ([] : MutRam F) = fun _ => none := rfl

@[simp] theorem encodeTsMap_nil [DecidableEq F] (decls : MutDeclarations) (ramAddr : Nat → F) :
    encodeTsMap decls ramAddr ([] : MutRam F) [] = fun _ => none := rfl

theorem wire_width_eq_cellWireWidth [NatCast F] [Zero F] {decls : MutDeclarations}
    {v : MutValue F} {w : MutWireValue F} (henc : v.encode decls = some w) :
    w.words.length = cellWireWidth decls v.type := by
  obtain ⟨_, _, layout, hlay, hencL⟩ := MutValue.encode_spec henc
  simp [cellWireWidth, hlay, MutLayout.encode_length hencL]

/-- Compositional `prevTs` chain witness: every `.alloc` sees `none` at `(w, a)`, every
non-alloc sees `some prev` with `e.prevTs = (prev : F)`, and updates `(w, a) ↦ some curTs`. -/
inductive EventsTsChain [NatCast F] [DecidableEq F] :
    ((Nat × F) → Option Nat) → List (OfflineRam.RamEvent F) → ((Nat × F) → Option Nat) → Prop where
  | nil {m} : EventsTsChain m [] m
  | cons {m m' e rest}
      (hprev : e.kind ≠ .alloc → ∃ prev : Nat, m (e.width, e.addr) = some prev ∧ e.prevTs = (prev : F))
      (halloc : e.kind = .alloc → m (e.width, e.addr) = none)
      (htail : EventsTsChain (Function.update m (e.width, e.addr) (some e.curTs)) rest m') :
      EventsTsChain m (e :: rest) m'

theorem EventsTsChain.append [NatCast F] [DecidableEq F]
    {m₁ m₂ m₃ : (Nat × F) → Option Nat} {xs ys : List (OfflineRam.RamEvent F)}
    (h₁ : EventsTsChain m₁ xs m₂) (h₂ : EventsTsChain m₂ ys m₃) :
    EventsTsChain m₁ (xs ++ ys) m₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons hp ha _ ih => exact .cons hp ha (ih h₂)

theorem EventsTsChain.annotatePrevTsAux_eq [NatCast F] [DecidableEq F]
    {m m' : (Nat × F) → Option Nat} {events : List (OfflineRam.RamEvent F)}
    (h : EventsTsChain m events m') :
    OfflineRam.annotatePrevTsAux m events = events := by
  induction h with
  | nil => rfl
  | @cons m _ e rest hprev halloc _ ih =>
      simp only [OfflineRam.annotatePrevTsAux]
      by_cases hk : e.kind = .alloc
      · have hnone := halloc hk
        rw [hnone]
        exact congrArg (e :: ·) ih
      · obtain ⟨prev, hm, hpeq⟩ := hprev hk
        rw [hm]
        dsimp only
        have heEq : { e with prevTs := (prev : F) } = e := by
          cases e; simp only at hpeq; simp [hpeq]
        rw [heEq]
        exact congrArg (e :: ·) ih

theorem EventsTsChain.prevTsConsistent [NatCast F] [DecidableEq F]
    {m' : (Nat × F) → Option Nat} {events : List (OfflineRam.RamEvent F)}
    (h : EventsTsChain (fun _ => none) events m') :
    OfflineRam.PrevTsConsistent events := by
  have heq : OfflineRam.annotatePrevTs events = events := h.annotatePrevTsAux_eq
  rw [← heq]
  exact OfflineRam.prevTsConsistent_annotatePrevTs events

theorem replay_append [DecidableEq F] {s sMid s' : OfflineRam.RamMap F}
    {xs ys : List (OfflineRam.RamEvent F)}
    (h₁ : OfflineRam.replay s xs = some sMid)
    (h₂ : OfflineRam.replay sMid ys = some s') :
    OfflineRam.replay s (xs ++ ys) = some s' := by
  induction xs generalizing s with
  | nil =>
      simp only [OfflineRam.replay, Option.some.injEq] at h₁
      subst sMid; exact h₂
  | cons e rest ih =>
      simp only [OfflineRam.replay] at h₁
      cases hs : OfflineRam.replayStep s e with
      | none => simp [hs] at h₁
      | some sm =>
          rw [hs] at h₁
          simp only [List.cons_append, OfflineRam.replay, hs]
          exact ih h₁

theorem buildAllocs_append {xs ys : List (OfflineRam.RamEvent F)} :
    OfflineRam.buildAllocs (xs ++ ys) = OfflineRam.buildAllocs xs ++ OfflineRam.buildAllocs ys := by
  simp [OfflineRam.buildAllocs, List.filter_append]

private theorem find_range_unique {n idx : Nat} {p : Nat → Bool}
    (hidx : idx < n) (hp : p idx = true) (huniq : ∀ j < n, p j = true → j = idx) :
    (List.range n).find? p = some idx := by
  cases h : (List.range n).find? p with
  | none =>
      have hf := List.find?_eq_none.mp h idx (List.mem_range.mpr hidx)
      simp [hp] at hf
  | some j =>
      have hjLt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some h)
      have hjp : p j = true := List.find?_some h
      rw [huniq j hjLt hjp]

private theorem find_range_none {n : Nat} {p : Nat → Bool} (hnone : ∀ j < n, p j = false) :
    (List.range n).find? p = none := by
  rw [List.find?_eq_none]
  intro j hj
  simp [hnone j (List.mem_range.mp hj)]

theorem encodeRamState_at [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    (hPres : MutRam.TypePreserving ram finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    {idx : Nat} {v : MutSourceValue F} {wv : MutWireValue F}
    (hget : ram[idx]? = some v)
    (henc : (mapDualAddress heapAddr ramAddr v).encode decls = some wv) :
    encodeRamState decls heapAddr ramAddr ram (wv.words.length, ramAddr idx) = some wv.words := by
  have hlt : idx < ram.length := (List.getElem?_eq_some_iff.mp hget).1
  have hwIdx : ramCellWidth decls ram idx = wv.words.length := by
    have := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, hget, mapDualAddress_type, this]
  have hfind : (List.range ram.length).find? (fun i =>
      decide (ramCellWidth decls ram i = wv.words.length ∧ ramAddr i = ramAddr idx)) = some idx := by
    apply find_range_unique hlt (by simp [hwIdx])
    intro j hj hdec
    rcases of_decide_eq_true hdec with ⟨hwj, haj⟩
    have hwF : ramCellWidth decls finalRam j = ramCellWidth decls finalRam idx := by
      rw [ramCellWidth_of_typePreserving hPres hj, ramCellWidth_of_typePreserving hPres hlt, hwj, hwIdx]
    exact hRamInj j (lt_of_lt_of_le hj hPres.1) idx (lt_of_lt_of_le hlt hPres.1) hwF haj
  unfold encodeRamState
  dsimp only
  rw [hfind]
  dsimp only
  rw [hget]
  dsimp only
  rw [henc]
  rfl

theorem encodeTsMap_at [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {rts : List Nat}
    (hPres : MutRam.TypePreserving ram finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    {idx prevTs : Nat} {v : MutSourceValue F} {wv : MutWireValue F}
    (hget : ram[idx]? = some v) (htsAt : rts[idx]? = some prevTs)
    (henc : (mapDualAddress heapAddr ramAddr v).encode decls = some wv) :
    encodeTsMap decls ramAddr ram rts (wv.words.length, ramAddr idx) = some prevTs := by
  have hlt : idx < ram.length := (List.getElem?_eq_some_iff.mp hget).1
  have hwIdx : ramCellWidth decls ram idx = wv.words.length := by
    have := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, hget, mapDualAddress_type, this]
  have hfind : (List.range ram.length).find? (fun i =>
      decide (ramCellWidth decls ram i = wv.words.length ∧ ramAddr i = ramAddr idx)) = some idx := by
    apply find_range_unique hlt (by simp [hwIdx])
    intro j hj hdec
    rcases of_decide_eq_true hdec with ⟨hwj, haj⟩
    have hwF : ramCellWidth decls finalRam j = ramCellWidth decls finalRam idx := by
      rw [ramCellWidth_of_typePreserving hPres hj, ramCellWidth_of_typePreserving hPres hlt, hwj, hwIdx]
    exact hRamInj j (lt_of_lt_of_le hj hPres.1) idx (lt_of_lt_of_le hlt hPres.1) hwF haj
  unfold encodeTsMap
  dsimp only
  rw [hfind]
  dsimp only
  rw [htsAt]

theorem encodeRamState_fresh [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {input : MutSourceValue F} {wNew : MutWireValue F}
    (hPres' : MutRam.TypePreserving (ram ++ [input]) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (henc : (mapDualAddress heapAddr ramAddr input).encode decls = some wNew) :
    encodeRamState decls heapAddr ramAddr ram (wNew.words.length, ramAddr ram.length) = none := by
  have hPres : MutRam.TypePreserving ram finalRam :=
    (MutRam.TypePreserving.append_singleton ram input).trans hPres'
  have hwNew : ramCellWidth decls (ram ++ [input]) ram.length = wNew.words.length := by
    have := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, mapDualAddress_type, this]
  have hfind : (List.range ram.length).find? (fun i =>
      decide (ramCellWidth decls ram i = wNew.words.length ∧ ramAddr i = ramAddr ram.length)) = none := by
    apply find_range_none
    intro j hj
    simp only [decide_eq_false_iff_not, not_and]
    intro hwj haj
    have hlt' : ram.length < (ram ++ [input]).length := by simp
    have hwF : ramCellWidth decls finalRam j = ramCellWidth decls finalRam ram.length := by
      rw [ramCellWidth_of_typePreserving hPres hj,
        ramCellWidth_of_typePreserving hPres' hlt', hwj, hwNew]
    have hEq := hRamInj j (lt_of_lt_of_le hj hPres.1) ram.length (lt_of_lt_of_le hlt' hPres'.1) hwF haj
    omega
  unfold encodeRamState
  dsimp only
  rw [hfind]

theorem encodeTsMap_fresh [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {rts : List Nat} {input : MutSourceValue F} {wNew : MutWireValue F}
    (hPres' : MutRam.TypePreserving (ram ++ [input]) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (henc : (mapDualAddress heapAddr ramAddr input).encode decls = some wNew) :
    encodeTsMap decls ramAddr ram rts (wNew.words.length, ramAddr ram.length) = none := by
  have hPres : MutRam.TypePreserving ram finalRam :=
    (MutRam.TypePreserving.append_singleton ram input).trans hPres'
  have hwNew : ramCellWidth decls (ram ++ [input]) ram.length = wNew.words.length := by
    have := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, mapDualAddress_type, this]
  have hfind : (List.range ram.length).find? (fun i =>
      decide (ramCellWidth decls ram i = wNew.words.length ∧ ramAddr i = ramAddr ram.length)) = none := by
    apply find_range_none
    intro j hj
    simp only [decide_eq_false_iff_not, not_and]
    intro hwj haj
    have hlt' : ram.length < (ram ++ [input]).length := by simp
    have hwF : ramCellWidth decls finalRam j = ramCellWidth decls finalRam ram.length := by
      rw [ramCellWidth_of_typePreserving hPres hj,
        ramCellWidth_of_typePreserving hPres' hlt', hwj, hwNew]
    have hEq := hRamInj j (lt_of_lt_of_le hj hPres.1) ram.length (lt_of_lt_of_le hlt' hPres'.1) hwF haj
    omega
  unfold encodeTsMap
  dsimp only
  rw [hfind]

private theorem find_range_append_singleton_ne [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram : MutRam F}
    {input : MutSourceValue F} {wNew : MutWireValue F} {w : Nat} {a : F}
    (henc : (mapDualAddress heapAddr ramAddr input).encode decls = some wNew)
    (hk : (w, a) ≠ (wNew.words.length, ramAddr ram.length)) :
    (List.range (ram ++ [input]).length).find?
      (fun i => decide (ramCellWidth decls (ram ++ [input]) i = w ∧ ramAddr i = a)) =
    (List.range ram.length).find?
      (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) := by
  have hwNew : ramCellWidth decls (ram ++ [input]) ram.length = wNew.words.length := by
    have := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, mapDualAddress_type, this]
  rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append]
  have hCongr :
      (List.range ram.length).find?
        (fun i => decide (ramCellWidth decls (ram ++ [input]) i = w ∧ ramAddr i = a)) =
      (List.range ram.length).find?
        (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) := by
    suffices ∀ l : List Nat, (∀ i ∈ l, i < ram.length) →
        l.find? (fun i => decide (ramCellWidth decls (ram ++ [input]) i = w ∧ ramAddr i = a)) =
        l.find? (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) from
      this (List.range ram.length) (fun _ h => List.mem_range.mp h)
    intro l hl
    induction l with
    | nil => rfl
    | cons i is ih =>
        have hi : i < ram.length := hl i (by simp)
        have hwi : ramCellWidth decls (ram ++ [input]) i = ramCellWidth decls ram i := by
          simp [ramCellWidth, List.getElem?_append_left hi]
        simp only [List.find?_cons, hwi]
        cases decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)
        · exact ih (fun j hj => hl j (by simp [hj]))
        · rfl
  rw [hCongr]
  have hLastFalse : decide (ramCellWidth decls (ram ++ [input]) ram.length = w ∧
      ramAddr ram.length = a) = false := by
    simp only [hwNew, decide_eq_false_iff_not, not_and]
    intro hw ha
    exact hk (Prod.ext hw.symm ha.symm)
  cases h : (List.range ram.length).find?
      (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) with
  | some j => rfl
  | none =>
      simp only [Option.none_or, List.find?_cons, hLastFalse, List.find?_nil]

theorem encodeRamState_alloc [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {input : MutSourceValue F} {wNew : MutWireValue F}
    (hPres' : MutRam.TypePreserving (ram ++ [input]) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (henc : (mapDualAddress heapAddr ramAddr input).encode decls = some wNew) :
    encodeRamState decls heapAddr ramAddr (ram ++ [input]) =
      Function.update (encodeRamState decls heapAddr ramAddr ram)
        (wNew.words.length, ramAddr ram.length) (some wNew.words) := by
  funext ⟨w, a⟩
  by_cases hk : (w, a) = (wNew.words.length, ramAddr ram.length)
  · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
    simp only [Function.update_self]
    exact encodeRamState_at hPres' hRamInj (by simp) henc
  · simp only [Function.update_of_ne hk]
    have hFindEq := find_range_append_singleton_ne henc hk
    unfold encodeRamState
    dsimp only
    rw [hFindEq]
    cases h : (List.range ram.length).find?
        (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) with
    | none => rfl
    | some j =>
        have hj : j < ram.length := List.mem_range.mp (List.mem_of_find?_eq_some h)
        simp [List.getElem?_append_left hj]

theorem encodeTsMap_alloc [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {rts : List Nat} {input : MutSourceValue F} {wNew : MutWireValue F} {tCur : Nat}
    (hrtsLen : rts.length = ram.length)
    (hPres' : MutRam.TypePreserving (ram ++ [input]) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (henc : (mapDualAddress heapAddr ramAddr input).encode decls = some wNew) :
    encodeTsMap decls ramAddr (ram ++ [input]) (rts ++ [tCur]) =
      Function.update (encodeTsMap decls ramAddr ram rts)
        (wNew.words.length, ramAddr ram.length) (some tCur) := by
  funext ⟨w, a⟩
  by_cases hk : (w, a) = (wNew.words.length, ramAddr ram.length)
  · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
    simp only [Function.update_self]
    exact encodeTsMap_at hPres' hRamInj (by simp) (by simp [hrtsLen]) henc
  · simp only [Function.update_of_ne hk]
    have hFindEq := find_range_append_singleton_ne henc hk
    unfold encodeTsMap
    dsimp only
    rw [hFindEq]
    cases h : (List.range ram.length).find?
        (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) with
    | none => rfl
    | some j =>
        have hj : j < rts.length := hrtsLen ▸ List.mem_range.mp (List.mem_of_find?_eq_some h)
        simp [List.getElem?_append_left hj]

theorem encodeRamState_write [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {idx : Nat} {oldVal newVal : MutSourceValue F} {wNew : MutWireValue F}
    (hPres : MutRam.TypePreserving ram finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hget : ram[idx]? = some oldVal) (hty : newVal.type = oldVal.type)
    (henc : (mapDualAddress heapAddr ramAddr newVal).encode decls = some wNew) :
    encodeRamState decls heapAddr ramAddr (ram.set idx newVal) =
      Function.update (encodeRamState decls heapAddr ramAddr ram)
        (wNew.words.length, ramAddr idx) (some wNew.words) := by
  have hlt : idx < ram.length := (List.getElem?_eq_some_iff.mp hget).1
  have hPresSet : MutRam.TypePreserving (ram.set idx newVal) finalRam := by
    refine ⟨by simpa using hPres.1, fun i hi => ?_⟩
    simp only [List.length_set] at hi
    rw [hPres.2 i hi]
    by_cases hEq : i = idx
    · subst hEq; rw [List.getElem?_set_self hlt, hget]; simp [hty]
    · rw [List.getElem?_set_ne (Ne.symm hEq)]
  have hwSame : ∀ i, ramCellWidth decls (ram.set idx newVal) i = ramCellWidth decls ram i := by
    intro i
    unfold ramCellWidth
    by_cases hEq : i = idx
    · subst hEq; rw [List.getElem?_set_self hlt, hget]; simp [hty]
    · rw [List.getElem?_set_ne (Ne.symm hEq)]
  funext ⟨w, a⟩
  by_cases hk : (w, a) = (wNew.words.length, ramAddr idx)
  · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
    simp only [Function.update_self]
    exact encodeRamState_at hPresSet hRamInj (List.getElem?_set_self hlt) henc
  · simp only [Function.update_of_ne hk]
    have hwIdx : ramCellWidth decls ram idx = wNew.words.length := by
      have := wire_width_eq_cellWireWidth henc
      simp [ramCellWidth, hget, ← hty, mapDualAddress_type, this]
    unfold encodeRamState
    dsimp only
    simp only [List.length_set, hwSame]
    cases h : (List.range ram.length).find?
        (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) with
    | none => rfl
    | some j =>
        have hjp : ramCellWidth decls ram j = w ∧ ramAddr j = a := by
          simpa using List.find?_some h
        have hne : j ≠ idx := by
          intro heq; subst heq
          exact hk (Prod.ext (hwIdx.symm.trans hjp.1).symm hjp.2.symm)
        simp [List.getElem?_set_ne (Ne.symm hne)]

theorem encodeTsMap_set [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram ram' finalRam : MutRam F}
    {rts : List Nat} {idx tCur : Nat} {v : MutSourceValue F} {wVal : MutWireValue F}
    (hrtsLen : rts.length = ram.length)
    (hLenEq : ram'.length = ram.length)
    (hwSame : ∀ i, ramCellWidth decls ram' i = ramCellWidth decls ram i)
    (hPres : MutRam.TypePreserving ram finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hget : ram[idx]? = some v)
    (henc : (mapDualAddress heapAddr ramAddr v).encode decls = some wVal) :
    encodeTsMap decls ramAddr ram' (rts.set idx tCur) =
      Function.update (encodeTsMap decls ramAddr ram rts)
        (wVal.words.length, ramAddr idx) (some tCur) := by
  have hlt : idx < ram.length := (List.getElem?_eq_some_iff.mp hget).1
  have hltRts : idx < rts.length := hrtsLen ▸ hlt
  have hwIdx : ramCellWidth decls ram idx = wVal.words.length := by
    have := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, hget, mapDualAddress_type, this]
  funext ⟨w, a⟩
  by_cases hk : (w, a) = (wVal.words.length, ramAddr idx)
  · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
    simp only [Function.update_self]
    have hfind : (List.range ram.length).find? (fun i =>
        decide (ramCellWidth decls ram i = wVal.words.length ∧ ramAddr i = ramAddr idx)) = some idx := by
      apply find_range_unique hlt (by simp [hwIdx])
      intro j hj hdec
      rcases of_decide_eq_true hdec with ⟨hwj, haj⟩
      have hwF : ramCellWidth decls finalRam j = ramCellWidth decls finalRam idx := by
        rw [ramCellWidth_of_typePreserving hPres hj, ramCellWidth_of_typePreserving hPres hlt, hwj, hwIdx]
      exact hRamInj j (lt_of_lt_of_le hj hPres.1) idx (lt_of_lt_of_le hlt hPres.1) hwF haj
    unfold encodeTsMap
    dsimp only
    simp only [hLenEq, hwSame, hfind, List.getElem?_set_self hltRts]
  · simp only [Function.update_of_ne hk]
    unfold encodeTsMap
    dsimp only
    simp only [hLenEq, hwSame]
    cases h : (List.range ram.length).find?
        (fun i => decide (ramCellWidth decls ram i = w ∧ ramAddr i = a)) with
    | none => rfl
    | some j =>
        have hjp : ramCellWidth decls ram j = w ∧ ramAddr j = a := by
          simpa using List.find?_some h
        have hne : j ≠ idx := by
          intro heq; subst heq
          exact hk (Prod.ext (hwIdx.symm.trans hjp.1).symm hjp.2.symm)
        simp [List.getElem?_set_ne (Ne.symm hne)]

/-! ### Multi-Cell `allocSlice` Replay, Timestamp Chain, and `<SLICE_INIT:w>` Table Construction -/

/-- Replay of `Slice.segmentToOfflineRamEvents` appends `List.replicate len initVal` to
`encodeRamState` when `ramAddr` is contiguous on the slice interval. -/
theorem replay_allocSlice [Field F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {initVal : MutSourceValue F} {wInit : MutWireValue F} {len tCur : Nat}
    (hPres' : MutRam.TypePreserving (ram ++ List.replicate len initVal) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hRamContig : ∀ k < len, ramAddr (ram.length + k) = ramAddr ram.length + (k : F))
    (henc : (mapDualAddress heapAddr ramAddr initVal).encode decls = some wInit) :
    OfflineRam.replay (encodeRamState decls heapAddr ramAddr ram)
      (Slice.segmentToOfflineRamEvents wInit.words.length len (ramAddr ram.length) tCur wInit.words) =
      some (encodeRamState decls heapAddr ramAddr (ram ++ List.replicate len initVal)) := by
  have go : ∀ n ≤ len,
      OfflineRam.replay (encodeRamState decls heapAddr ramAddr ram)
        (Slice.segmentToOfflineRamEvents wInit.words.length n (ramAddr ram.length) tCur wInit.words) =
        some (encodeRamState decls heapAddr ramAddr (ram ++ List.replicate n initVal)) := by
    intro n
    induction n with
    | zero => intro _; simp [Slice.segmentToOfflineRamEvents, OfflineRam.replay]
    | succ m ih =>
        intro hm
        have hmLt : m < len := by omega
        have hprev := ih (Nat.le_of_succ_le hm)
        have hstepEq :
            Slice.segmentToOfflineRamEvents wInit.words.length (m + 1)
              (ramAddr ram.length) tCur wInit.words =
            Slice.segmentToOfflineRamEvents wInit.words.length m
              (ramAddr ram.length) tCur wInit.words ++
            [{ width := wInit.words.length
               addr := ramAddr ram.length + (m : F)
               kind := .alloc
               prevTs := 0
               curTs := tCur + m
               oldVal := []
               newVal := wInit.words }] := by
          simp [Slice.segmentToOfflineRamEvents, List.range_succ]
        rw [hstepEq]
        refine replay_append hprev ?_
        have hrep : ram ++ List.replicate (m + 1) initVal =
            (ram ++ List.replicate m initVal) ++ [initVal] := by
          rw [List.replicate_succ', List.append_assoc]
        have hPresStep : MutRam.TypePreserving ((ram ++ List.replicate m initVal) ++ [initVal]) finalRam := by
          have hSplit : ram ++ List.replicate len initVal =
              ((ram ++ List.replicate m initVal) ++ [initVal]) ++ List.replicate (len - (m + 1)) initVal := by
            rw [← hrep, List.append_assoc, ← List.replicate_add]
            congr 2; omega
          have hTp1 : MutRam.TypePreserving ((ram ++ List.replicate m initVal) ++ [initVal])
              (ram ++ List.replicate len initVal) := by
            rw [hSplit]; exact MutRam.TypePreserving.append _ _
          exact hTp1.trans hPres'
        have hLenM : (ram ++ List.replicate m initVal).length = ram.length + m := by simp
        have hAddrM : ramAddr (ram ++ List.replicate m initVal).length = ramAddr ram.length + (m : F) := by
          rw [hLenM]; exact hRamContig m hmLt
        have hfresh := encodeRamState_fresh hPresStep hRamInj henc
        have hupd := encodeRamState_alloc hPresStep hRamInj henc
        rw [hAddrM] at hfresh hupd
        rw [hrep]
        simp only [OfflineRam.replay, OfflineRam.replayStep, hfresh, and_self, ↓reduceIte, ← hupd]
  exact go len le_rfl

/-- `EventsTsChain` across `Slice.segmentToOfflineRamEvents` appends
`(List.range len).map (tCur + ·)` to `encodeTsMap`. -/
theorem eventsTsChain_allocSlice [Field F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {rts : List Nat} {initVal : MutSourceValue F} {wInit : MutWireValue F} {len tCur : Nat}
    (hrtsLen : rts.length = ram.length)
    (hPres' : MutRam.TypePreserving (ram ++ List.replicate len initVal) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth decls finalRam i = ramCellWidth decls finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hRamContig : ∀ k < len, ramAddr (ram.length + k) = ramAddr ram.length + (k : F))
    (henc : (mapDualAddress heapAddr ramAddr initVal).encode decls = some wInit) :
    EventsTsChain (encodeTsMap decls ramAddr ram rts)
      (Slice.segmentToOfflineRamEvents wInit.words.length len (ramAddr ram.length) tCur wInit.words)
      (encodeTsMap decls ramAddr (ram ++ List.replicate len initVal)
        (rts ++ (List.range len).map (fun k => tCur + k))) := by
  have go : ∀ n ≤ len,
      EventsTsChain (encodeTsMap decls ramAddr ram rts)
        (Slice.segmentToOfflineRamEvents wInit.words.length n (ramAddr ram.length) tCur wInit.words)
        (encodeTsMap decls ramAddr (ram ++ List.replicate n initVal)
          (rts ++ (List.range n).map (fun k => tCur + k))) := by
    intro n
    induction n with
    | zero => intro _; simpa [Slice.segmentToOfflineRamEvents] using EventsTsChain.nil
    | succ m ih =>
        intro hm
        have hmLt : m < len := by omega
        have hprev := ih (Nat.le_of_succ_le hm)
        have hstepEq :
            Slice.segmentToOfflineRamEvents wInit.words.length (m + 1)
              (ramAddr ram.length) tCur wInit.words =
            Slice.segmentToOfflineRamEvents wInit.words.length m
              (ramAddr ram.length) tCur wInit.words ++
            [{ width := wInit.words.length
               addr := ramAddr ram.length + (m : F)
               kind := .alloc
               prevTs := 0
               curTs := tCur + m
               oldVal := []
               newVal := wInit.words }] := by
          simp [Slice.segmentToOfflineRamEvents, List.range_succ]
        rw [hstepEq]
        refine hprev.append ?_
        have hrep : ram ++ List.replicate (m + 1) initVal =
            (ram ++ List.replicate m initVal) ++ [initVal] := by
          rw [List.replicate_succ', List.append_assoc]
        have hrtsRep : rts ++ (List.range (m + 1)).map (fun k => tCur + k) =
            (rts ++ (List.range m).map (fun k => tCur + k)) ++ [tCur + m] := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
        have hPresStep : MutRam.TypePreserving ((ram ++ List.replicate m initVal) ++ [initVal]) finalRam := by
          have hSplit : ram ++ List.replicate len initVal =
              ((ram ++ List.replicate m initVal) ++ [initVal]) ++ List.replicate (len - (m + 1)) initVal := by
            rw [← hrep, List.append_assoc, ← List.replicate_add]
            congr 2; omega
          have hTp1 : MutRam.TypePreserving ((ram ++ List.replicate m initVal) ++ [initVal])
              (ram ++ List.replicate len initVal) := by
            rw [hSplit]; exact MutRam.TypePreserving.append _ _
          exact hTp1.trans hPres'
        have hLenM : (ram ++ List.replicate m initVal).length = ram.length + m := by simp
        have hRtsLenM : (rts ++ (List.range m).map (fun k => tCur + k)).length =
            (ram ++ List.replicate m initVal).length := by simp [hrtsLen]
        have hAddrM : ramAddr (ram ++ List.replicate m initVal).length = ramAddr ram.length + (m : F) := by
          rw [hLenM]; exact hRamContig m hmLt
        have hfresh := encodeTsMap_fresh (rts := rts ++ (List.range m).map (fun k => tCur + k))
          hPresStep hRamInj henc
        have hupd := encodeTsMap_alloc (tCur := tCur + m) hRtsLenM hPresStep hRamInj henc
        rw [hAddrM] at hfresh hupd
        rw [hrep, hrtsRep]
        refine .cons (fun h => (h rfl).elim) (fun _ => hfresh) ?_
        rw [← hupd]
        exact .nil
  exact go len le_rfl

/-- `OfflineRam.buildAllocs` on `Slice.segmentToOfflineRamEvents` produces the exact
`List.range' ram.length len` allocation entries. -/
theorem buildAllocs_allocSlice [Field F] [DecidableEq F]
    {decls : MutDeclarations} {heapAddr ramAddr : Nat → F} {ram finalRam : MutRam F}
    {initVal : MutSourceValue F} {wInit : MutWireValue F} {len tCur : Nat}
    (hPres' : MutRam.TypePreserving (ram ++ List.replicate len initVal) finalRam)
    (hRamContig : ∀ k < len, ramAddr (ram.length + k) = ramAddr ram.length + (k : F))
    (henc : (mapDualAddress heapAddr ramAddr initVal).encode decls = some wInit) :
    OfflineRam.buildAllocs
      (Slice.segmentToOfflineRamEvents wInit.words.length len (ramAddr ram.length) tCur wInit.words) =
      (List.range' ram.length len).map fun i => ⟨ramCellWidth decls finalRam i, ramAddr i⟩ := by
  have hAllAlloc : ∀ e ∈ Slice.segmentToOfflineRamEvents wInit.words.length len
      (ramAddr ram.length) tCur wInit.words, decide (e.kind = .alloc) = true := by
    intro e he
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
    rfl
  unfold OfflineRam.buildAllocs
  rw [List.filter_eq_self.mpr hAllAlloc]
  simp only [Slice.segmentToOfflineRamEvents, List.map_map, Function.comp_def]
  have hRange' : List.range' ram.length len = (List.range len).map (fun k => ram.length + k) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [hRange', List.map_map]
  apply List.map_congr_left
  intro k hk
  have hkLt : k < len := List.mem_range.mp hk
  have hwFinal : ramCellWidth decls finalRam (ram.length + k) = wInit.words.length := by
    have hlt : ram.length + k < (ram ++ List.replicate len initVal).length := by simp; omega
    rw [ramCellWidth_of_typePreserving hPres' hlt]
    have hget : (ram ++ List.replicate len initVal)[ram.length + k]? = some initVal := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [hkLt]
    have hw := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, hget, mapDualAddress_type, hw]
  simp only [Function.comp_def, hwFinal, hRamContig k hkLt]

/-- Construct the `seg.len` active rows of `<SLICE_INIT:w>` for a single slice segment. -/
def buildSegmentRows [Field F] (seg : SliceSegment F) : List (Slice.SliceInitRow F) :=
  (List.range seg.len).map fun (k : Nat) =>
    let remNat := seg.len - k
    { active := 1
      isStart := if k = 0 then 1 else 0
      isEnd := if k + 1 = seg.len then 1 else 0
      curAddr := seg.base + (k : F)
      rem := (remNat : F)
      curTs := seg.tStart + (k : F)
      invRemM1 := if k + 1 = seg.len then 0 else ((remNat - 1 : Nat) : F)⁻¹
      init := seg.init }

@[simp] theorem buildSegmentRows_length [Field F] (seg : SliceSegment F) :
    (buildSegmentRows seg).length = seg.len := by
  simp [buildSegmentRows]

theorem buildSegmentRows_valid [Field F] {seg : SliceSegment F}
    (hpos : 1 ≤ seg.len) (hbound : seg.len < sliceBound)
    (hinit : seg.init.length = seg.width)
    (hSmall : OfflineRam.SmallCast F sliceBound) :
    Slice.ValidSliceInitTable seg.width (buildSegmentRows seg) := by
  refine {
    row_init_len := by
      intro r hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      exact hinit
    row_active_bool := by
      intro r hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      simp
    row_isStart_bool := by
      intro r hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      dsimp only; split_ifs <;> ring
    row_isEnd_bool := by
      intro r hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      dsimp only; split_ifs <;> ring
    row_inactive_start := by
      intro r hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      simp
    row_inactive_end := by
      intro r hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      simp
    row_end_rem := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      have hkLt : k < seg.len := List.mem_range.mp hk
      dsimp only
      split_ifs with h
      · have h1 : seg.len - k = 1 := by omega
        rw [h1]; simp
      · simp
    row_cont_rem_ne_one := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      have hkLt : k < seg.len := List.mem_range.mp hk
      dsimp only
      split_ifs with h
      · ring
      · have hmPos : 1 ≤ seg.len - k - 1 := by omega
        have hmLt : seg.len - k - 1 < sliceBound := by omega
        have hmNe : ((seg.len - k - 1 : Nat) : F) ≠ 0 := by
          intro h0
          have := hSmall (seg.len - k - 1) hmLt h0
          omega
        have hremEq : ((seg.len - k : Nat) : F) - 1 = ((seg.len - k - 1 : Nat) : F) := by
          have hnat : seg.len - k = (seg.len - k - 1) + 1 := by omega
          conv_lhs => rw [hnat]
          push_cast; ring
        rw [hremEq, mul_inv_cancel₀ hmNe]; ring
    first_row := by
      intro hpos'
      simp [buildSegmentRows]
    last_row := by
      intro hpos'
      have hlt : seg.len - 1 < seg.len := by omega
      have h1 : seg.len - 1 + 1 = seg.len := by omega
      simp [buildSegmentRows, h1]
    adj_cont_start := by
      intro i hi
      simp only [buildSegmentRows_length] at hi
      have hne1 : i + 1 ≠ seg.len := by omega
      have hne0 : i + 1 ≠ 0 := by omega
      simp [buildSegmentRows, hne1, hne0]
    adj_curAddr := by
      intro i hi
      simp only [buildSegmentRows_length] at hi
      simp only [buildSegmentRows, List.getElem_map, List.getElem_range]
      push_cast; ring
    adj_curTs := by
      intro i hi
      simp only [buildSegmentRows_length] at hi
      simp only [buildSegmentRows, List.getElem_map, List.getElem_range]
      push_cast; ring
    adj_rem := by
      intro i hi
      simp only [buildSegmentRows_length] at hi
      simp only [buildSegmentRows, List.getElem_map, List.getElem_range]
      have hnat : seg.len - i = (seg.len - (i + 1)) + 1 := by omega
      conv_lhs => rw [hnat]
      push_cast; ring
    adj_init := by
      intro i hi j _
      simp only [buildSegmentRows_length] at hi
      simp [buildSegmentRows]
  }

theorem buildSegmentRows_calls [Field F] [DecidableEq F] {seg : SliceSegment F}
    (hpos : 1 ≤ seg.len) :
    Slice.sliceInitCalls seg.width (buildSegmentRows seg) = [seg.toSliceInitCall] := by
  rcases seg with ⟨w, len, base, tStart, init⟩
  dsimp only at hpos
  cases len with
  | zero => omega
  | succ m =>
      unfold Slice.sliceInitCalls buildSegmentRows
      rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons]
      have htail : (((List.range m).map (· + 1)).map fun (k : Nat) =>
          ({ active := 1
             isStart := if k = 0 then (1 : F) else 0
             isEnd := if k + 1 = m + 1 then 1 else 0
             curAddr := base + (k : F)
             rem := ((m + 1 - k : Nat) : F)
             curTs := tStart + (k : F)
             invRemM1 := if k + 1 = m + 1 then 0 else ((m + 1 - k - 1 : Nat) : F)⁻¹
             init := init } : Slice.SliceInitRow F)).filterMap
          (fun r => if r.isStart = 1 then
            some ({ width := w, tStart := r.curTs, len := r.rem, init := r.init,
                    base := r.curAddr, tOut := r.curTs + r.rem } : Slice.SliceInitCall F)
          else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
        have hne : (0 : F) ≠ 1 := zero_ne_one
        simp [hne]
      rw [htail]
      simp [SliceSegment.toSliceInitCall]

theorem buildSegmentRows_allocs [Field F] [DecidableEq F] (seg : SliceSegment F) :
    Slice.sliceInitAllocs seg.width (buildSegmentRows seg) = seg.toAllocs := by
  simp [Slice.sliceInitAllocs, buildSegmentRows, SliceSegment.toAllocs, List.filterMap_map]

theorem buildSegmentRows_ramEvents [Field F] [DecidableEq F] (seg : SliceSegment F) :
    Slice.sliceInitRamEvents seg.width (buildSegmentRows seg) = seg.toRamTuples := by
  simp [Slice.sliceInitRamEvents, buildSegmentRows, SliceSegment.toRamTuples, List.filterMap_map]

theorem validSliceInitTable_nil [Field F] (w : Nat) :
    Slice.ValidSliceInitTable (F := F) w [] :=
  { row_init_len := by simp
    row_active_bool := by simp
    row_isStart_bool := by simp
    row_isEnd_bool := by simp
    row_inactive_start := by simp
    row_inactive_end := by simp
    row_end_rem := by simp
    row_cont_rem_ne_one := by simp
    first_row := by simp
    last_row := by simp
    adj_cont_start := by simp
    adj_curAddr := by simp
    adj_curTs := by simp
    adj_rem := by simp
    adj_init := by simp }

theorem validSliceInitTable_append [Field F] {w : Nat}
    {r₁ r₂ : List (Slice.SliceInitRow F)}
    (h₁ : Slice.ValidSliceInitTable w r₁) (h₂ : Slice.ValidSliceInitTable w r₂) :
    Slice.ValidSliceInitTable w (r₁ ++ r₂) := by
  cases hne1 : r₁ with
  | nil => simpa using h₂
  | cons a as =>
      cases hne2 : r₂ with
      | nil => simpa [hne1] using h₁
      | cons b bs =>
          subst hne1; subst hne2
          have hpos1 : 0 < (a :: as).length := by simp
          have hpos2 : 0 < (b :: bs).length := by simp
          refine {
            row_init_len := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_init_len r) (h₂.row_init_len r)
            row_active_bool := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_active_bool r) (h₂.row_active_bool r)
            row_isStart_bool := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_isStart_bool r) (h₂.row_isStart_bool r)
            row_isEnd_bool := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_isEnd_bool r) (h₂.row_isEnd_bool r)
            row_inactive_start := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_inactive_start r) (h₂.row_inactive_start r)
            row_inactive_end := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_inactive_end r) (h₂.row_inactive_end r)
            row_end_rem := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_end_rem r) (h₂.row_end_rem r)
            row_cont_rem_ne_one := fun r hr =>
              (List.mem_append.mp hr).elim (h₁.row_cont_rem_ne_one r) (h₂.row_cont_rem_ne_one r)
            first_row := fun _ => by
              rw [List.getElem_append_left hpos1]
              exact h₁.first_row hpos1
            last_row := fun _ => by
              have hidx : (a :: as).length ≤ ((a :: as) ++ (b :: bs)).length - 1 := by
                rw [List.length_append]; omega
              have hlast : ((a :: as) ++ (b :: bs))[((a :: as) ++ (b :: bs)).length - 1]'(by
                  rw [List.length_append]; omega) =
                  (b :: bs)[(b :: bs).length - 1]'(by omega) := by
                rw [List.getElem_append_right hidx]
                congr 1
                rw [List.length_append]; omega
              rw [hlast]
              exact h₂.last_row hpos2
            adj_cont_start := fun i hi => by
              by_cases hlt : i + 1 < (a :: as).length
              · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
                exact h₁.adj_cont_start i hlt
              · by_cases heq : i + 1 = (a :: as).length
                · have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (a :: as)[(a :: as).length - 1]'(by omega) := by
                    rw [List.getElem_append_left (by omega)]; congr 1; omega
                  have hgi1 : ((a :: as) ++ (b :: bs))[i + 1]'hi = (b :: bs)[0]'hpos2 := by
                    rw [List.getElem_append_right (by omega)]; congr 1; omega
                  rw [hgi, hgi1]
                  have hf := h₂.first_row hpos2
                  simp only [Nat.cast_one] at hf
                  exact hf.trans (h₁.last_row hpos1).symm
                · have hge : (a :: as).length ≤ i := by omega
                  have hlt2 : (i - (a :: as).length) + 1 < (b :: bs).length := by
                    rw [List.length_append] at hi; omega
                  have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (b :: bs)[i - (a :: as).length]'(by omega) :=
                    List.getElem_append_right hge
                  have hgi1 : ((a :: as) ++ (b :: bs))[i + 1]'hi =
                      (b :: bs)[(i - (a :: as).length) + 1]'hlt2 := by
                    rw [List.getElem_append_right (by omega)]; congr 1; omega
                  rw [hgi, hgi1]
                  exact h₂.adj_cont_start (i - (a :: as).length) hlt2
            adj_curAddr := fun i hi => by
              by_cases hlt : i + 1 < (a :: as).length
              · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
                exact h₁.adj_curAddr i hlt
              · by_cases heq : i + 1 = (a :: as).length
                · have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (a :: as)[(a :: as).length - 1]'(by omega) := by
                    rw [List.getElem_append_left (by omega)]; congr 1; omega
                  rw [hgi, h₁.last_row hpos1, zero_mul]
                · have hge : (a :: as).length ≤ i := by omega
                  have hlt2 : (i - (a :: as).length) + 1 < (b :: bs).length := by
                    rw [List.length_append] at hi; omega
                  have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (b :: bs)[i - (a :: as).length]'(by omega) :=
                    List.getElem_append_right hge
                  have hgi1 : ((a :: as) ++ (b :: bs))[i + 1]'hi =
                      (b :: bs)[(i - (a :: as).length) + 1]'hlt2 := by
                    rw [List.getElem_append_right (by omega)]; congr 1; omega
                  rw [hgi, hgi1]
                  exact h₂.adj_curAddr (i - (a :: as).length) hlt2
            adj_curTs := fun i hi => by
              by_cases hlt : i + 1 < (a :: as).length
              · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
                exact h₁.adj_curTs i hlt
              · by_cases heq : i + 1 = (a :: as).length
                · have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (a :: as)[(a :: as).length - 1]'(by omega) := by
                    rw [List.getElem_append_left (by omega)]; congr 1; omega
                  rw [hgi, h₁.last_row hpos1, zero_mul]
                · have hge : (a :: as).length ≤ i := by omega
                  have hlt2 : (i - (a :: as).length) + 1 < (b :: bs).length := by
                    rw [List.length_append] at hi; omega
                  have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (b :: bs)[i - (a :: as).length]'(by omega) :=
                    List.getElem_append_right hge
                  have hgi1 : ((a :: as) ++ (b :: bs))[i + 1]'hi =
                      (b :: bs)[(i - (a :: as).length) + 1]'hlt2 := by
                    rw [List.getElem_append_right (by omega)]; congr 1; omega
                  rw [hgi, hgi1]
                  exact h₂.adj_curTs (i - (a :: as).length) hlt2
            adj_rem := fun i hi => by
              by_cases hlt : i + 1 < (a :: as).length
              · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
                exact h₁.adj_rem i hlt
              · by_cases heq : i + 1 = (a :: as).length
                · have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (a :: as)[(a :: as).length - 1]'(by omega) := by
                    rw [List.getElem_append_left (by omega)]; congr 1; omega
                  rw [hgi, h₁.last_row hpos1, zero_mul]
                · have hge : (a :: as).length ≤ i := by omega
                  have hlt2 : (i - (a :: as).length) + 1 < (b :: bs).length := by
                    rw [List.length_append] at hi; omega
                  have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (b :: bs)[i - (a :: as).length]'(by omega) :=
                    List.getElem_append_right hge
                  have hgi1 : ((a :: as) ++ (b :: bs))[i + 1]'hi =
                      (b :: bs)[(i - (a :: as).length) + 1]'hlt2 := by
                    rw [List.getElem_append_right (by omega)]; congr 1; omega
                  rw [hgi, hgi1]
                  exact h₂.adj_rem (i - (a :: as).length) hlt2
            adj_init := fun i hi j hj => by
              by_cases hlt : i + 1 < (a :: as).length
              · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
                exact h₁.adj_init i hlt j hj
              · by_cases heq : i + 1 = (a :: as).length
                · have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (a :: as)[(a :: as).length - 1]'(by omega) := by
                    rw [List.getElem_append_left (by omega)]; congr 1; omega
                  rw [hgi, h₁.last_row hpos1, zero_mul]
                · have hge : (a :: as).length ≤ i := by omega
                  have hlt2 : (i - (a :: as).length) + 1 < (b :: bs).length := by
                    rw [List.length_append] at hi; omega
                  have hgi : ((a :: as) ++ (b :: bs))[i]'(by omega) =
                      (b :: bs)[i - (a :: as).length]'(by omega) :=
                    List.getElem_append_right hge
                  have hgi1 : ((a :: as) ++ (b :: bs))[i + 1]'hi =
                      (b :: bs)[(i - (a :: as).length) + 1]'hlt2 := by
                    rw [List.getElem_append_right (by omega)]; congr 1; omega
                  rw [hgi, hgi1]
                  exact h₂.adj_init (i - (a :: as).length) hlt2 j hj
          }

/-- Group a list of `SliceSegment`s into per-width `<SLICE_INIT:w>` tables. -/
def buildSliceInitTables [Field F] (segs : List (SliceSegment F)) :
    List (Nat × List (Slice.SliceInitRow F)) :=
  ((segs.map (·.width)).dedup).map fun w =>
    (w, (segs.filter fun s => decide (s.width = w)).flatMap buildSegmentRows)

@[simp] theorem buildSliceInitTables_nil [Field F] :
    buildSliceInitTables (F := F) [] = [] := rfl

theorem buildSliceInitTables_nodup [Field F] (segs : List (SliceSegment F)) :
    ((buildSliceInitTables segs).map Prod.fst).Nodup := by
  unfold buildSliceInitTables
  rw [List.map_map]
  simpa [Function.comp_def] using List.nodup_dedup (segs.map (·.width))

theorem buildSliceInitTables_valid [Field F] {segs : List (SliceSegment F)}
    (hSmall : OfflineRam.SmallCast F sliceBound)
    (hSegs : ∀ s ∈ segs, 1 ≤ s.len ∧ s.len < sliceBound ∧ s.init.length = s.width) :
    ∀ t ∈ buildSliceInitTables segs, Slice.ValidSliceInitTable t.1 t.2 := by
  intro t ht
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
  dsimp only
  suffices ∀ (xs : List (SliceSegment F)),
      (∀ s ∈ xs, s.width = w ∧ 1 ≤ s.len ∧ s.len < sliceBound ∧ s.init.length = s.width) →
      Slice.ValidSliceInitTable w (xs.flatMap buildSegmentRows) by
    refine this _ fun s hs => ?_
    obtain ⟨hmem, hweq⟩ := List.mem_filter.mp hs
    exact ⟨of_decide_eq_true hweq, hSegs s hmem⟩
  intro xs
  induction xs with
  | nil => intro _; exact validSliceInitTable_nil w
  | cons s rest ih =>
      intro hall
      obtain ⟨hsw, h1, h2, h3⟩ := hall s List.mem_cons_self
      have hhd : Slice.ValidSliceInitTable w (buildSegmentRows s) :=
        hsw ▸ buildSegmentRows_valid h1 h2 h3 hSmall
      exact validSliceInitTable_append hhd (ih fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem perm_flatMap_filter_dedup {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (xs : List α) :
    ((xs.map f).dedup.flatMap fun b => xs.filter fun x => decide (f x = b)).Perm xs := by
  apply list_perm_of_countP_eq
  intro x
  let p : α → Bool := fun y => decide (y = x)
  have hgo : ∀ (l : List β), l.Nodup →
      ((l.flatMap fun b => xs.filter fun y => decide (f y = b)).countP p) =
        if f x ∈ l then xs.countP p else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b bs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons, List.countP_append, ih hnd.2]
        by_cases hfx : f x = b
        · subst hfx
          have hfilt : (xs.filter fun y => decide (f y = f x)).countP p = xs.countP p := by
            rw [List.countP_filter]
            apply List.countP_congr
            intro y _
            simp only [p]
            by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx]
          simp [hnd.1, hfilt]
        · have hfilt : (xs.filter fun y => decide (f y = b)).countP p = 0 := by
            rw [List.countP_eq_zero]
            intro y hy
            obtain ⟨_, hfy⟩ := List.mem_filter.mp hy
            simp only [p, decide_eq_true_eq]
            intro hyx; subst hyx
            exact hfx (of_decide_eq_true hfy)
          simp [hfx, hfilt]
  rw [hgo (xs.map f).dedup (List.nodup_dedup _)]
  by_cases hmem : f x ∈ (xs.map f).dedup
  · simp [hmem, p]
  · simp only [hmem, ↓reduceIte]
    symm
    rw [List.countP_eq_zero]
    intro y hy
    simp only [p, decide_eq_true_eq]
    intro hyx; subst hyx
    exact hmem (List.mem_dedup.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩))

private theorem sliceInitCalls_append [Field F] [DecidableEq F] (w : Nat)
    (r₁ r₂ : List (Slice.SliceInitRow F)) :
    Slice.sliceInitCalls w (r₁ ++ r₂) =
      Slice.sliceInitCalls w r₁ ++ Slice.sliceInitCalls w r₂ := by
  simp [Slice.sliceInitCalls, List.filterMap_append]

private theorem sliceInitAllocs_append [Field F] [DecidableEq F] (w : Nat)
    (r₁ r₂ : List (Slice.SliceInitRow F)) :
    Slice.sliceInitAllocs w (r₁ ++ r₂) =
      Slice.sliceInitAllocs w r₁ ++ Slice.sliceInitAllocs w r₂ := by
  simp [Slice.sliceInitAllocs, List.filterMap_append]

private theorem sliceInitRamEvents_append [Field F] [DecidableEq F] (w : Nat)
    (r₁ r₂ : List (Slice.SliceInitRow F)) :
    Slice.sliceInitRamEvents w (r₁ ++ r₂) =
      Slice.sliceInitRamEvents w r₁ ++ Slice.sliceInitRamEvents w r₂ := by
  simp [Slice.sliceInitRamEvents, List.filterMap_append]

theorem buildSliceInitTables_calls_perm [Field F] [DecidableEq F] {segs : List (SliceSegment F)}
    (hpos : ∀ s ∈ segs, 1 ≤ s.len) :
    (allSliceInitProvidedCalls (buildSliceInitTables segs)).Perm
      (segs.map SliceSegment.toSliceInitCall) := by
  have hflat : ∀ (w : Nat) (xs : List (SliceSegment F)),
      (∀ s ∈ xs, s.width = w ∧ 1 ≤ s.len) →
      Slice.sliceInitCalls w (xs.flatMap buildSegmentRows) =
        xs.map SliceSegment.toSliceInitCall := by
    intro w xs
    induction xs with
    | nil => intro _; simp [Slice.sliceInitCalls]
    | cons s rest ih =>
        intro hall
        obtain ⟨hsw, h1⟩ := hall s List.mem_cons_self
        rw [List.flatMap_cons, sliceInitCalls_append, ← hsw, buildSegmentRows_calls h1,
          hsw, ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]
        rfl
  have heq : allSliceInitProvidedCalls (buildSliceInitTables segs) =
      (((segs.map (·.width)).dedup.flatMap fun w =>
        segs.filter fun s => decide (s.width = w))).map SliceSegment.toSliceInitCall := by
    unfold allSliceInitProvidedCalls buildSliceInitTables
    rw [List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro w _
    exact hflat w _ fun s hs => by
      obtain ⟨hmem, hweq⟩ := List.mem_filter.mp hs
      exact ⟨of_decide_eq_true hweq, hpos s hmem⟩
  rw [heq]
  exact (perm_flatMap_filter_dedup (·.width) segs).map SliceSegment.toSliceInitCall

theorem buildSliceInitTables_ramEvents_perm [Field F] [DecidableEq F]
    (segs : List (SliceSegment F)) :
    (allSliceInitRamEvents (buildSliceInitTables segs)).Perm
      (segs.flatMap SliceSegment.toRamTuples) := by
  have hflat : ∀ (w : Nat) (xs : List (SliceSegment F)),
      (∀ s ∈ xs, s.width = w) →
      Slice.sliceInitRamEvents w (xs.flatMap buildSegmentRows) =
        xs.flatMap SliceSegment.toRamTuples := by
    intro w xs
    induction xs with
    | nil => intro _; simp [Slice.sliceInitRamEvents]
    | cons s rest ih =>
        intro hall
        have hsw := hall s List.mem_cons_self
        rw [List.flatMap_cons, sliceInitRamEvents_append, ← hsw, buildSegmentRows_ramEvents s,
          hsw, ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]
        rfl
  have heq : allSliceInitRamEvents (buildSliceInitTables segs) =
      (((segs.map (·.width)).dedup.flatMap fun w =>
        segs.filter fun s => decide (s.width = w))).flatMap SliceSegment.toRamTuples := by
    unfold allSliceInitRamEvents buildSliceInitTables
    rw [List.flatMap_map, List.flatMap_assoc]
    apply List.flatMap_congr
    intro w _
    exact hflat w _ fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  rw [heq]
  have perm_flatMap : ∀ {xs ys : List (SliceSegment F)}, xs.Perm ys →
      (xs.flatMap SliceSegment.toRamTuples).Perm (ys.flatMap SliceSegment.toRamTuples) := by
    intro xs ys h
    induction h with
    | nil => exact .nil
    | cons x _ ih => exact ih.append_left (SliceSegment.toRamTuples x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact perm_flatMap (perm_flatMap_filter_dedup (·.width) segs)

theorem buildSliceInitTables_row_length_le [Field F] (segs : List (SliceSegment F))
    {t : Nat × List (Slice.SliceInitRow F)} (ht : t ∈ buildSliceInitTables segs) :
    t.2.length ≤ (segs.map (·.len)).sum := by
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
  dsimp only
  have hlen : ∀ xs : List (SliceSegment F),
      (xs.flatMap buildSegmentRows).length = (xs.map (·.len)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons s rest ih => simp [ih]
  rw [hlen]
  have hle : ∀ (p : SliceSegment F → Bool) (xs : List (SliceSegment F)),
      ((xs.filter p).map (·.len)).sum ≤ (xs.map (·.len)).sum := by
    intro p xs
    induction xs with
    | nil => simp
    | cons s rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split
        · simp only [List.map_cons, List.sum_cons]; omega
        · omega
  exact hle _ segs

theorem allSliceInitRamEvents_map_allocs' [Field F] [DecidableEq F]
    (tables : List (Nat × List (Slice.SliceInitRow F))) :
    (allSliceInitRamEvents tables).map (fun u => (⟨u.1, u.2.1⟩ : OfflineRam.AllocEntry F)) =
      allSliceInitAllocs tables := by
  induction tables with
  | nil => rfl
  | cons tbl rest ih =>
      rcases tbl with ⟨w, rows⟩
      simp only [allSliceInitRamEvents, allSliceInitAllocs] at ih ⊢
      simp only [List.flatMap_cons, List.map_append, ih]
      congr 1
      induction rows with
      | nil => rfl
      | cons r rs ihr =>
          simp only [Slice.sliceInitRamEvents, Slice.sliceInitAllocs, List.filterMap_cons] at ihr ⊢
          by_cases h : r.active = 1 <;> simp [h, ihr]

/-! ## 6. Mutable Pointer Typing and Store Type Preservation -/

/-- Every `mutPtr target idx` inside a source value points to a cell in `finalRam` of exact
type `target`. -/
def MutPtrsTyped (finalRam : MutRam F) : MutSourceValue F → Prop
  | .field _ => True
  | .ptr _ _ => True
  | .mutPtr target idx => finalRam[idx]?.map MutValue.type = some target
  | .mutSlice _ _ _ => True
  | .tuple xs => ∀ x ∈ xs, MutPtrsTyped finalRam x
  | .construct _ _ xs => ∀ x ∈ xs, MutPtrsTyped finalRam x
termination_by v => sizeOf v

theorem MutPtrsTyped.of_pointerFree {finalRam : MutRam F} {v : MutSourceValue F}
    (hfree : v.pointerFree = true) : MutPtrsTyped finalRam v := by
  cases v with
  | field _ => simp [MutPtrsTyped]
  | ptr _ _ => simp [MutValue.pointerFree] at hfree
  | mutPtr _ _ => simp [MutValue.pointerFree] at hfree
  | mutSlice _ _ _ => simp [MutValue.pointerFree] at hfree
  | tuple xs =>
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hfree
      simp only [MutPtrsTyped]
      intro x hx
      have _ : sizeOf x < sizeOf (MutValue.tuple xs) := by
        have := List.sizeOf_lt_of_mem hx; simp; omega
      exact MutPtrsTyped.of_pointerFree (hfree x hx)
  | construct name ctor xs =>
      simp only [MutValue.pointerFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hfree
      simp only [MutPtrsTyped]
      intro x hx
      have _ : sizeOf x < sizeOf (MutValue.construct name ctor xs) := by
        have := List.sizeOf_lt_of_mem hx; simp; omega
      exact MutPtrsTyped.of_pointerFree (hfree x hx)
termination_by sizeOf v

theorem MutPtrsTyped.of_constant (finalRam : MutRam F) (c : MutConstant F) :
    MutPtrsTyped finalRam c.toValue :=
  MutPtrsTyped.of_pointerFree (MutConstant.toValue_pointerFree c)

mutual
  theorem MutPtrsTyped.pattern_bindings [DecidableEq F] {finalRam : MutRam F}
      {pat : MutPattern F} {v : MutSourceValue F} {binds : MutEnvironment F Nat}
      (hv : MutPtrsTyped finalRam v) (hm : pat.bindings v = some binds) :
      ∀ p ∈ binds, MutPtrsTyped finalRam p.2 := by
    cases pat with
    | wildcard =>
        simp only [MutPattern.bindings, Option.some.injEq] at hm
        subst hm; intro _ h; cases h
    | bind name =>
        simp only [MutPattern.bindings, Option.some.injEq] at hm
        subst hm; intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hv
    | literal lit =>
        cases v with
        | field x =>
            simp only [MutPattern.bindings] at hm
            split at hm
            · simp only [Option.some.injEq] at hm; subst hm; intro _ h; cases h
            · cases hm
        | tuple | ptr | mutPtr | mutSlice | construct => simp [MutPattern.bindings] at hm
    | tuple pats =>
        cases v with
        | tuple xs =>
            simp only [MutPtrsTyped] at hv
            simp only [MutPattern.bindings] at hm
            exact MutPtrsTyped.pattern_bindingsList hv hm
        | field | ptr | mutPtr | mutSlice | construct => simp [MutPattern.bindings] at hm
    | construct name ctor pats =>
        cases v with
        | construct en cn xs =>
            simp only [MutPattern.bindings] at hm
            split at hm
            · simp only [MutPtrsTyped] at hv
              exact MutPtrsTyped.pattern_bindingsList hv hm
            · cases hm
        | field | tuple | ptr | mutPtr | mutSlice => simp [MutPattern.bindings] at hm
  termination_by sizeOf pat

  theorem MutPtrsTyped.pattern_bindingsList [DecidableEq F] {finalRam : MutRam F}
      {pats : List (MutPattern F)} {vs : List (MutSourceValue F)}
      {binds : MutEnvironment F Nat}
      (hvs : ∀ v ∈ vs, MutPtrsTyped finalRam v)
      (hm : MutPattern.bindingsList pats vs = some binds) :
      ∀ p ∈ binds, MutPtrsTyped finalRam p.2 := by
    cases pats with
    | nil =>
        cases vs with
        | nil =>
            simp only [MutPattern.bindingsList, Option.some.injEq] at hm
            subst hm; intro _ h; cases h
        | cons => simp [MutPattern.bindingsList] at hm
    | cons pat pats =>
        cases vs with
        | nil => simp [MutPattern.bindingsList] at hm
        | cons v vs =>
            simp only [MutPattern.bindingsList] at hm
            obtain ⟨b1, hb1, r1⟩ := Option.bind_eq_some_iff.mp hm
            obtain ⟨b2, hb2, fin⟩ := Option.bind_eq_some_iff.mp r1
            simp only [Option.pure_def, Option.some.injEq] at fin
            subst binds
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · exact MutPtrsTyped.pattern_bindings (hvs v (by simp)) hb1 p hp
            · exact MutPtrsTyped.pattern_bindingsList (fun x hx => hvs x (by simp [hx])) hb2 p hp
  termination_by sizeOf pats
end

theorem MutPtrsTyped.of_selectArm [DecidableEq F] {finalRam : MutRam F}
    {v : MutSourceValue F} {arms : List (MutPattern F × MutExpr F)}
    {binds : MutEnvironment F Nat} {body : MutExpr F}
    (hv : MutPtrsTyped finalRam v) (hsel : selectArm v arms = some (binds, body)) :
    ∀ p ∈ binds, MutPtrsTyped finalRam p.2 := by
  induction arms with
  | nil => cases hsel
  | cons arm rest ih =>
      rcases arm with ⟨pat, armBody⟩
      simp only [selectArm] at hsel
      cases hm : pat.bindings v with
      | some bs =>
          rw [hm] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          exact MutPtrsTyped.pattern_bindings hv hm
      | none =>
          rw [hm] at hsel
          exact ih hsel

theorem exactEvalExpr_typePreserving [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals expr before result after) :
    before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun _ _ b _ a _ => b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2)
    (motive_3 := fun _ _ b _ a _ => b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2) with
  | literal | var | nil => exact ⟨List.prefix_refl _, MutRam.TypePreserving.refl _⟩
  | tuple _ ih | construct _ ih | project _ _ ih | load _ _ ih | read _ _ ih
  | sliceLen _ ih | hint _ _ ih | neg _ _ ih | intro _ _ ih => exact ih
  | store _ ih => exact ⟨ih.1.trans (List.prefix_append _ _), ih.2⟩
  | alloc _ ih => exact ⟨ih.1, ih.2.trans (MutRam.TypePreserving.append_singleton _ _)⟩
  | write _ _ hw pIH vIH =>
      obtain ⟨_, _, existing, _, hget, hexTy, hvalTy, rfl⟩ := writeRam_ok hw
      exact ⟨pIH.1.trans vIH.1,
        (pIH.2.trans vIH.2).trans (MutRam.TypePreserving.set_same_type hget (hvalTy.trans hexTy.symm))⟩
  | allocSlice _ _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1,
        (h1.2.trans h2.2).trans (MutRam.TypePreserving.append_replicate _ _ _)⟩
  | sliceRead _ _ _ _ _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  | sliceWrite _ _ _ _ _ hcell hexTy hvalTy h1 h2 h3 =>
      exact ⟨(h1.1.trans h2.1).trans h3.1,
        ((h1.2.trans h2.2).trans h3.2).trans
          (MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm))⟩
  | sliceSub _ _ _ _ _ _ h1 h2 h3 =>
      exact ⟨(h1.1.trans h2.1).trans h3.1, (h1.2.trans h2.2).trans h3.2⟩
  | letValue _ _ _ h1 h2 | binary _ _ _ h1 h2 | assertEq _ _ _ h1 h2
  | ptrEq _ _ _ _ h1 h2 | mutPtrEq _ _ _ _ h1 h2 | call _ _ h1 h2
  | matchValue _ _ _ h1 h2 | cons _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem projectValue_ok {v res : MutValue F A} {idx : Nat}
    (h : projectValue v idx = .ok res) : ∃ xs, v = .tuple xs ∧ xs[idx]? = some res := by
  cases v with
  | field | ptr | mutPtr | mutSlice | construct => simp [projectValue] at h
  | tuple xs =>
      simp only [projectValue] at h
      cases hget : xs[idx]? with
      | none => simp [hget] at h
      | some r =>
          simp only [hget, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨xs, rfl, hget⟩

private theorem evalNeg_isField [Field F] {v res : MutValue F A}
    (h : evalNeg v = .ok res) : ∃ x : F, res = .field x := by
  cases v with
  | field x => cases h; exact ⟨-x, rfl⟩
  | tuple | ptr | mutPtr | mutSlice | construct => cases h

private theorem evalBinOp_isField [Field F] [DecidableEq F] {op : Aiur.BinOp}
    {lv rv res : MutValue F A} (h : evalBinOp op lv rv = .ok res) :
    ∃ x : F, res = .field x := by
  cases lv with
  | tuple | ptr | mutPtr | mutSlice | construct => simp [evalBinOp] at h
  | field _ =>
      cases rv with
      | tuple | ptr | mutPtr | mutSlice | construct => simp [evalBinOp] at h
      | field _ =>
          cases op <;> simp only [evalBinOp] at h
          all_goals first
            | (cases h; exact ⟨_, rfl⟩)
            | (split at h <;> cases h; exact ⟨_, rfl⟩)

theorem exactEvalExpr_mutPtrsTyped [Field F] [DecidableEq F] {program : MutProgram F}
    {finalRam : MutRam F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals expr before result after) :
    (∀ p ∈ locals, MutPtrsTyped finalRam p.2) →
    (∀ v ∈ before.1, MutPtrsTyped finalRam v) →
    (∀ v ∈ before.2, MutPtrsTyped finalRam v) →
    MutRam.TypePreserving after.2 finalRam →
    MutPtrsTyped finalRam result ∧
      (∀ v ∈ after.1, MutPtrsTyped finalRam v) ∧
      (∀ v ∈ after.2, MutPtrsTyped finalRam v) := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ls _ b vs a _ =>
      (∀ p ∈ ls, MutPtrsTyped finalRam p.2) →
      (∀ v ∈ b.1, MutPtrsTyped finalRam v) →
      (∀ v ∈ b.2, MutPtrsTyped finalRam v) →
      MutRam.TypePreserving a.2 finalRam →
      (∀ v ∈ vs, MutPtrsTyped finalRam v) ∧
        (∀ v ∈ a.1, MutPtrsTyped finalRam v) ∧
        (∀ v ∈ a.2, MutPtrsTyped finalRam v))
    (motive_3 := fun _ args b res a _ =>
      (∀ v ∈ args, MutPtrsTyped finalRam v) →
      (∀ v ∈ b.1, MutPtrsTyped finalRam v) →
      (∀ v ∈ b.2, MutPtrsTyped finalRam v) →
      MutRam.TypePreserving a.2 finalRam →
      MutPtrsTyped finalRam res ∧
        (∀ v ∈ a.1, MutPtrsTyped finalRam v) ∧
        (∀ v ∈ a.2, MutPtrsTyped finalRam v)) with
  | literal => intro _ hH hR _; exact ⟨by simp [MutPtrsTyped], hH, hR⟩
  | var hf => intro hL hH hR _; exact ⟨hL _ (List.mem_of_find?_eq_some hf), hH, hR⟩
  | tuple _ ih | construct _ ih =>
      intro hL hH hR hP
      obtain ⟨hvs, hH', hR'⟩ := ih hL hH hR hP
      exact ⟨by simpa [MutPtrsTyped] using hvs, hH', hR'⟩
  | project _ hp ih =>
      intro hL hH hR hP
      obtain ⟨hi, hH', hR'⟩ := ih hL hH hR hP
      obtain ⟨xs, hEq, hget⟩ := projectValue_ok hp
      rw [hEq] at hi
      simp only [MutPtrsTyped] at hi
      exact ⟨hi _ (List.mem_of_getElem? hget), hH', hR'⟩
  | letValue _ hm hb ihV ihB =>
      intro hL hH hR hP
      have hPm := (exactEvalExpr_typePreserving hb).2.trans hP
      obtain ⟨hIn, hHm, hRm⟩ := ihV hL hH hR hPm
      have hBinds := MutPtrsTyped.pattern_bindings hIn hm
      refine ihB (fun p hp => ?_) hHm hRm hP
      rcases List.mem_append.mp hp with hp | hp
      · exact hBinds p hp
      · exact hL p hp
  | store _ ih =>
      intro hL hH hR hP
      obtain ⟨hIn, hH', hR'⟩ := ih hL hH hR hP
      refine ⟨by simp [MutPtrsTyped], fun v hv => ?_, hR'⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact hH' v hv
      · simp only [List.mem_singleton] at hv; subst hv; exact hIn
  | load _ hl ih =>
      intro hL hH hR hP
      obtain ⟨_, hH', hR'⟩ := ih hL hH hR hP
      obtain ⟨_, _, _, hget, _⟩ := loadValue_ok hl
      exact ⟨hH' _ (List.mem_of_getElem? hget), hH', hR'⟩
  | @alloc _ _ _ input midHeap midRam _ ih =>
      intro hL hH hR hP
      have hPm := (MutRam.TypePreserving.append_singleton midRam input).trans hP
      obtain ⟨hIn, hH', hR'⟩ := ih hL hH hR hPm
      have hAt : finalRam[midRam.length]?.map MutValue.type = some input.type := by
        have hlt : midRam.length < (midRam ++ [input]).length := by simp
        rw [hP.2 midRam.length hlt]
        simp
      refine ⟨by simpa [MutPtrsTyped] using hAt, hH', fun v hv => ?_⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact hR' v hv
      · simp only [List.mem_singleton] at hv; subst hv; exact hIn
  | read _ hr ih =>
      intro hL hH hR hP
      obtain ⟨_, hH', hR'⟩ := ih hL hH hR hP
      obtain ⟨_, _, _, hget, _⟩ := readRam_ok hr
      exact ⟨hR' _ (List.mem_of_getElem? hget), hH', hR'⟩
  | write _ hv hw ihP ihV =>
      intro hL hH hR hP
      obtain ⟨_, _, existing, _, hget, hexTy, hvalTy, rfl⟩ := writeRam_ok hw
      have hPa := (MutRam.TypePreserving.set_same_type hget (hvalTy.trans hexTy.symm)).trans hP
      have hPm := (exactEvalExpr_typePreserving hv).2.trans hPa
      obtain ⟨_, hHm, hRm⟩ := ihP hL hH hR hPm
      obtain ⟨hVal, hHa, hRa⟩ := ihV hL hHm hRm hPa
      refine ⟨by simp [MutPtrsTyped], hHa, fun v hv' => ?_⟩
      rcases List.mem_or_eq_of_mem_set hv' with hv' | rfl
      · exact hRa v hv'
      · exact hVal
  | allocSlice _ hl _ ihI ihL =>
      intro hL hH hR hP
      have hPa := (MutRam.TypePreserving.append_replicate _ _ _).trans hP
      have hPm := (exactEvalExpr_typePreserving hl).2.trans hPa
      obtain ⟨hInit, hHm, hRm⟩ := ihI hL hH hR hPm
      obtain ⟨_, hHa, hRa⟩ := ihL hL hHm hRm hPa
      refine ⟨by simp [MutPtrsTyped], hHa, fun v hv' => ?_⟩
      rcases List.mem_append.mp hv' with hv' | hv'
      · exact hRa v hv'
      · rcases List.mem_replicate.mp hv' with ⟨_, rfl⟩
        exact hInit
  | sliceLen _ ih =>
      intro hL hH hR hP
      obtain ⟨_, hH', hR'⟩ := ih hL hH hR hP
      exact ⟨by simp [MutPtrsTyped], hH', hR'⟩
  | sliceRead _ hi _ _ hget _ ihS ihI =>
      intro hL hH hR hP
      have hPm := (exactEvalExpr_typePreserving hi).2.trans hP
      obtain ⟨_, hHm, hRm⟩ := ihS hL hH hR hPm
      obtain ⟨_, hHa, hRa⟩ := ihI hL hHm hRm hP
      exact ⟨hRa _ (List.mem_of_getElem? hget), hHa, hRa⟩
  | sliceWrite _ hi hv _ _ hcell hexTy hvalTy ihS ihI ihV =>
      intro hL hH hR hP
      have hPa := (MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm)).trans hP
      have hPm2 := (exactEvalExpr_typePreserving hv).2.trans hPa
      have hPm1 := (exactEvalExpr_typePreserving hi).2.trans hPm2
      obtain ⟨_, hH1, hR1⟩ := ihS hL hH hR hPm1
      obtain ⟨_, hH2, hR2⟩ := ihI hL hH1 hR1 hPm2
      obtain ⟨hVal, hHa, hRa⟩ := ihV hL hH2 hR2 hPa
      refine ⟨by simp [MutPtrsTyped], hHa, fun v hv' => ?_⟩
      rcases List.mem_or_eq_of_mem_set hv' with hv' | rfl
      · exact hRa v hv'
      · exact hVal
  | sliceSub _ hst hnl _ _ _ ihS ihSt ihNl =>
      intro hL hH hR hP
      have hPm2 := (exactEvalExpr_typePreserving hnl).2.trans hP
      have hPm1 := (exactEvalExpr_typePreserving hst).2.trans hPm2
      obtain ⟨_, hH1, hR1⟩ := ihS hL hH hR hPm1
      obtain ⟨_, hH2, hR2⟩ := ihSt hL hH1 hR1 hPm2
      obtain ⟨_, hHa, hRa⟩ := ihNl hL hH2 hR2 hP
      exact ⟨by simp [MutPtrsTyped], hHa, hRa⟩
  | hint _ _ ih =>
      intro hL hH hR hP
      obtain ⟨_, hH', hR'⟩ := ih hL hH hR hP
      exact ⟨MutPtrsTyped.of_constant finalRam _, hH', hR'⟩
  | neg _ hn ih =>
      intro hL hH hR hP
      obtain ⟨_, hH', hR'⟩ := ih hL hH hR hP
      obtain ⟨_, hEq⟩ := evalNeg_isField hn
      rw [hEq]
      exact ⟨by simp [MutPtrsTyped], hH', hR'⟩
  | binary _ hr hop ihL ihR =>
      intro hL hH hR hP
      have hPm := (exactEvalExpr_typePreserving hr).2.trans hP
      obtain ⟨_, hHm, hRm⟩ := ihL hL hH hR hPm
      obtain ⟨_, hH', hR'⟩ := ihR hL hHm hRm hP
      obtain ⟨_, hEq⟩ := evalBinOp_isField hop
      rw [hEq]
      exact ⟨by simp [MutPtrsTyped], hH', hR'⟩
  | assertEq _ hr haeq ihL ihR =>
      intro hL hH hR hP
      obtain ⟨_, _, rfl⟩ := evalAssertEq_ok.mp haeq
      have hPm := (exactEvalExpr_typePreserving hr).2.trans hP
      obtain ⟨_, hHm, hRm⟩ := ihL hL hH hR hPm
      obtain ⟨_, hH', hR'⟩ := ihR hL hHm hRm hP
      exact ⟨by simp [MutPtrsTyped], hH', hR'⟩
  | ptrEq _ hr _ _ ihL ihR | mutPtrEq _ hr _ _ ihL ihR =>
      intro hL hH hR hP
      have hPm := (exactEvalExpr_typePreserving hr).2.trans hP
      obtain ⟨_, hHm, hRm⟩ := ihL hL hH hR hPm
      obtain ⟨_, hH', hR'⟩ := ihR hL hHm hRm hP
      exact ⟨by simp [MutPtrsTyped], hH', hR'⟩
  | call _ hfn ihA ihC =>
      intro hL hH hR hP
      obtain ⟨hVals, hHm, hRm⟩ := ihA hL hH hR (by
        cases hfn with
        | intro _ hb => exact (exactEvalExpr_typePreserving hb).2.trans hP)
      exact ihC hVals hHm hRm hP
  | matchValue _ hsel hb ihV ihB =>
      intro hL hH hR hP
      have hPm := (exactEvalExpr_typePreserving hb).2.trans hP
      obtain ⟨hIn, hHm, hRm⟩ := ihV hL hH hR hPm
      have hBinds := MutPtrsTyped.of_selectArm hIn hsel
      refine ihB (fun p hp => ?_) hHm hRm hP
      rcases List.mem_append.mp hp with hp | hp
      · exact hBinds p hp
      · exact hL p hp
  | nil =>
      rename_i _ hH hR _
      exact ⟨by simp, hH, hR⟩
  | cons _ htl ihH ihT =>
      rename_i hL hH hR hP
      have hPm := (exactEvalExpr_typePreserving (ExactEvalExpr.tuple htl)).2.trans hP
      obtain ⟨hv, hHm, hRm⟩ := ihH hL hH hR hPm
      obtain ⟨hvs, hH', hR'⟩ := ihT hL hHm hRm hP
      refine ⟨fun x hx => ?_, hH', hR'⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hvs x hx
  | intro hprep _ ihB =>
      rename_i hArgs hH hR hP
      rcases prepareCall_spec hprep with fnCase | mapCase
      · obtain ⟨_, _, _, _, rfl, rfl⟩ := fnCase
        refine ihB (fun p hp => ?_) hH hR hP
        exact hArgs p.2 (List.of_mem_zip hp).2
      · obtain ⟨_, _, _, rfl, rfl⟩ := mapCase
        exact ihB (fun _ h => by cases h) hH hR hP

/-! ## 7. Fully-Instrumented Big-Step Evaluation (`FullTimedExpr`) -/

mutual
  /-- Exact big-step evaluation fully instrumented across BOTH mutable and pure function calls:
  mutable bodies advance logical timestamps `(t + 1 → t')` and `rts`, while pure function
  bodies run with fixed `(ram, 0, []) → (ram, 0, [])`. -/
  inductive FullTimedExpr [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → MutExpr F → MutStore F → Nat → List Nat →
      MutSourceValue F → MutStore F → Nat → List Nat → Prop where
    | literal :
        FullTimedExpr program locals (.literal value) store t rts (.field value) store t rts
    | var (found : locals.find? (·.1 == name) = some (name, value)) :
        FullTimedExpr program locals (.var name) store t rts value store t rts
    | tuple (items : FullTimedArgs program locals exprs before t rts values after t' rts') :
        FullTimedExpr program locals (.tuple exprs) before t rts (.tuple values) after t' rts'
    | construct (items : FullTimedArgs program locals exprs before t rts values after t' rts') :
        FullTimedExpr program locals (.construct name ctor exprs) before t rts
          (.construct name ctor values) after t' rts'
    | project (value : FullTimedExpr program locals expr before t rts input after t' rts')
        (projected : projectValue input index = .ok result) :
        FullTimedExpr program locals (.project expr index) before t rts result after t' rts'
    | letValue (value : FullTimedExpr program locals expr before t rts input mid tm rtsm)
        (matched : pattern.bindings input = some bindings)
        (body : FullTimedExpr program (bindings ++ locals) rest mid tm rtsm result after t' rts') :
        FullTimedExpr program locals (.letValue pattern expr rest) before t rts result after t' rts'
    | store (value : FullTimedExpr program locals expr before t rts input (midHeap, midRam) t' rts') :
        FullTimedExpr program locals (.store expr) before t rts
          (.ptr input.type midHeap.length) (midHeap ++ [input], midRam) t' rts'
    | load (pointer : FullTimedExpr program locals expr before t rts input after t' rts')
        (loaded : loadValue after.1 input = .ok result) :
        FullTimedExpr program locals (.load expr) before t rts result after t' rts'
    | alloc (value : FullTimedExpr program locals expr before t rts input (midHeap, midRam) t' rts') :
        FullTimedExpr program locals (.alloc expr) before t rts
          (.mutPtr input.type midRam.length) (midHeap, midRam ++ [input]) (t' + 1) (rts' ++ [t'])
    | read {target : MutTy} {addr prevTs : Nat}
        (pointer : FullTimedExpr program locals expr before t rts (.mutPtr target addr) after t' rts')
        (loaded : readRam after.2 (.mutPtr target addr) = .ok result)
        (tsAt : rts'[addr]? = some prevTs)
        (tsLt : prevTs < t') :
        FullTimedExpr program locals (.read expr) before t rts result after (t' + 1) (rts'.set addr t')
    | write {target : MutTy} {addr prevTs : Nat} {oldVal : MutSourceValue F}
        (pointer : FullTimedExpr program locals ptrExpr before t rts (.mutPtr target addr) mid tm rtsm)
        (value : FullTimedExpr program locals valExpr mid tm rtsm val after t' rts')
        (oldAt : after.2[addr]? = some oldVal)
        (written : writeRam after.2 (.mutPtr target addr) val = .ok ram')
        (tsAt : rts'[addr]? = some prevTs)
        (tsLt : prevTs < t') :
        FullTimedExpr program locals (.write ptrExpr valExpr) before t rts
          (.tuple []) (after.1, ram') (t' + 1) (rts'.set addr t')
    | allocSlice {len : Nat}
        (init : FullTimedExpr program locals initExpr before t rts initVal mid tm rtsm)
        (lenE : FullTimedExpr program locals lenExpr mid tm rtsm (.field (len : F)) (midHeap, midRam) t' rts')
        (lenBound : len < sliceBound) :
        FullTimedExpr program locals (.allocSlice initExpr lenExpr) before t rts
          (.mutSlice initVal.type (if len = 0 then 0 else midRam.length) len)
          (midHeap, midRam ++ List.replicate len initVal)
          (t' + len) (rts' ++ (List.range len).map (fun k => t' + k))
    | sliceLen {target : MutTy} {base len : Nat}
        (slice : FullTimedExpr program locals sliceExpr before t rts (.mutSlice target base len) after t' rts') :
        FullTimedExpr program locals (.sliceLen sliceExpr) before t rts (.field (len : F)) after t' rts'
    | sliceRead {target : MutTy} {base len idx prevTs : Nat}
        (slice : FullTimedExpr program locals sliceExpr before t rts (.mutSlice target base len) mid tm rtsm)
        (index : FullTimedExpr program locals idxExpr mid tm rtsm (.field (idx : F)) after t' rts')
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (loaded : after.2[base + idx]? = some result)
        (typed : result.type = target)
        (tsAt : rts'[base + idx]? = some prevTs)
        (tsLt : prevTs < t') :
        FullTimedExpr program locals (.sliceRead sliceExpr idxExpr) before t rts
          result after (t' + 1) (rts'.set (base + idx) t')
    | sliceWrite {target : MutTy} {base len idx prevTs : Nat} {existing : MutSourceValue F}
        (slice : FullTimedExpr program locals sliceExpr before t rts (.mutSlice target base len) mid1 t1 rts1)
        (index : FullTimedExpr program locals idxExpr mid1 t1 rts1 (.field (idx : F)) mid2 t2 rts2)
        (value : FullTimedExpr program locals valExpr mid2 t2 rts2 val after t' rts')
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (cell : after.2[base + idx]? = some existing)
        (existingTyped : existing.type = target)
        (valueTyped : val.type = target)
        (tsAt : rts'[base + idx]? = some prevTs)
        (tsLt : prevTs < t') :
        FullTimedExpr program locals (.sliceWrite sliceExpr idxExpr valExpr) before t rts
          (.tuple []) (after.1, after.2.set (base + idx) val) (t' + 1) (rts'.set (base + idx) t')
    | sliceSub {target : MutTy} {base len start newLen : Nat}
        (slice : FullTimedExpr program locals sliceExpr before t rts (.mutSlice target base len) mid1 t1 rts1)
        (startE : FullTimedExpr program locals startExpr mid1 t1 rts1 (.field (start : F)) mid2 t2 rts2)
        (lenE : FullTimedExpr program locals lenExpr mid2 t2 rts2 (.field (newLen : F)) after t' rts')
        (startBound : start < sliceBound)
        (lenBound : newLen < sliceBound)
        (inBounds : start + newLen ≤ len) :
        FullTimedExpr program locals (.sliceSub sliceExpr startExpr lenExpr) before t rts
          (.mutSlice target (if newLen = 0 then 0 else base + start) newLen) after t' rts'
    | hint (key : FullTimedExpr program locals keyExpr before t rts keyValue after t' rts')
        {value : MutConstant F} (typed : value.WellTyped program.enums type) :
        FullTimedExpr program locals (.hint type keyExpr channel) before t rts value.toValue after t' rts'
    | neg (value : FullTimedExpr program locals expr before t rts input after t' rts')
        (negated : evalNeg input = .ok result) :
        FullTimedExpr program locals (.neg expr) before t rts result after t' rts'
    | binary (left : FullTimedExpr program locals lhs before t rts lv mid tm rtsm)
        (right : FullTimedExpr program locals rhs mid tm rtsm rv after t' rts')
        (computed : evalBinOp op lv rv = .ok result) :
        FullTimedExpr program locals (.binary op lhs rhs) before t rts result after t' rts'
    | assertEq (left : FullTimedExpr program locals lhs before t rts lv mid tm rtsm)
        (right : FullTimedExpr program locals rhs mid tm rtsm rv after t' rts')
        (equal : evalAssertEq assertion lv rv = .ok result) :
        FullTimedExpr program locals (.assertEq assertion lhs rhs) before t rts result after t' rts'
    | ptrEq {target : MutTy} {a₁ a₂ : Nat}
        (left : FullTimedExpr program locals lhs before t rts (.ptr target a₁) mid tm rtsm)
        (right : FullTimedExpr program locals rhs mid tm rtsm (.ptr target a₂) after t' rts')
        (inBounds₁ : a₁ < after.1.length) (inBounds₂ : a₂ < after.1.length) :
        FullTimedExpr program locals (.ptrEq lhs rhs) before t rts
          (.field (if a₁ = a₂ then 1 else 0)) after t' rts'
    | mutPtrEq {target : MutTy} {a₁ a₂ : Nat}
        (left : FullTimedExpr program locals lhs before t rts (.mutPtr target a₁) mid tm rtsm)
        (right : FullTimedExpr program locals rhs mid tm rtsm (.mutPtr target a₂) after t' rts')
        (inBounds₁ : a₁ < after.2.length) (inBounds₂ : a₂ < after.2.length) :
        FullTimedExpr program locals (.mutPtrEq lhs rhs) before t rts
          (.field (if a₁ = a₂ then 1 else 0)) after t' rts'
    | call (arguments : FullTimedArgs program locals args before t rts vals mid tm rtsm)
        (callee : FullTimedFn program name vals mid tm rtsm result after t' rts') :
        FullTimedExpr program locals (.call name args) before t rts result after t' rts'
    | matchValue (value : FullTimedExpr program locals expr before t rts input mid tm rtsm)
        (selected : selectArm input arms = some (bindings, body))
        (branch : FullTimedExpr program (bindings ++ locals) body mid tm rtsm result after t' rts') :
        FullTimedExpr program locals (.matchValue expr arms) before t rts result after t' rts'

  inductive FullTimedArgs [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → List (MutExpr F) → MutStore F → Nat → List Nat →
      List (MutSourceValue F) → MutStore F → Nat → List Nat → Prop where
    | nil : FullTimedArgs program locals [] store t rts [] store t rts
    | cons (head : FullTimedExpr program locals expr before t rts v mid tm rtsm)
        (tail : FullTimedArgs program locals exprs mid tm rtsm vs after t' rts') :
        FullTimedArgs program locals (expr :: exprs) before t rts (v :: vs) after t' rts'

  inductive FullTimedFn [Field F] [DecidableEq F] (program : MutProgram F) :
      String → List (MutSourceValue F) → MutStore F → Nat → List Nat →
      MutSourceValue F → MutStore F → Nat → List Nat → Prop where
    | pure {name args locals body heap heap' ram t rts result}
        (hpure : (program.findSignature? name).map (·.isMutable) = some false)
        (prepared : prepareCall program name args = .ok (locals, body))
        (bodyEval : FullTimedExpr program locals body (heap, ram) 0 [] result (heap', ram) 0 []) :
        FullTimedFn program name args (heap, ram) t rts result (heap', ram) t rts
    | mutable {name args locals body before t rts result after t' rts'}
        (hmut : (program.findSignature? name).map (·.isMutable) = some true)
        (prepared : prepareCall program name args = .ok (locals, body))
        (bodyEval : FullTimedExpr program locals body before (t + 1) rts result after t' rts') :
        FullTimedFn program name args before t rts result after t' rts'
end

theorem FullTimedExpr.toExact [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : FullTimedExpr program locals expr before t rts result after t' rts') :
    ExactEvalExpr program locals expr before result after := by
  induction h using FullTimedExpr.rec
    (motive_2 := fun l es b _ _ vs a _ _ _ => ExactEvalArgs program l es b vs a)
    (motive_3 := fun n as b _ _ r a _ _ _ => ExactEvalFn program n as b r a) with
  | literal => exact .literal
  | var hf => exact .var hf
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ hp ih => exact .project ih hp
  | letValue _ hm _ h1 h2 => exact .letValue h1 hm h2
  | store _ ih => exact .store ih
  | load _ hl ih => exact .load ih hl
  | alloc _ ih => exact .alloc ih
  | read _ hr _ _ ih => exact .read ih hr
  | write _ _ _ hw _ _ h1 h2 => exact .write h1 h2 hw
  | allocSlice _ _ hb h1 h2 => exact .allocSlice h1 h2 hb
  | sliceLen _ ih => exact .sliceLen ih
  | sliceRead _ _ hb hin hget hty _ _ h1 h2 => exact .sliceRead h1 h2 hb hin hget hty
  | sliceWrite _ _ _ hb hin hcell hex hval _ _ h1 h2 h3 =>
      exact .sliceWrite h1 h2 h3 hb hin hcell hex hval
  | sliceSub _ _ _ hsb hlb hin h1 h2 h3 => exact .sliceSub h1 h2 h3 hsb hlb hin
  | hint _ ht ih => exact .hint ih ht
  | neg _ hn ih => exact .neg ih hn
  | binary _ _ ho h1 h2 => exact .binary h1 h2 ho
  | assertEq _ _ he h1 h2 => exact .assertEq h1 h2 he
  | ptrEq _ _ b1 b2 h1 h2 => exact .ptrEq h1 h2 b1 b2
  | mutPtrEq _ _ b1 b2 h1 h2 => exact .mutPtrEq h1 h2 b1 b2
  | call _ _ h1 h2 => exact .call h1 h2
  | matchValue _ hs _ h1 h2 => exact .matchValue h1 hs h2
  | nil => exact .nil
  | cons _ _ h1 h2 => exact .cons h1 h2
  | pure _ hp _ ih => exact .intro hp ih
  | mutable _ hp _ ih => exact .intro hp ih

theorem FullTimedFn.toExact [Field F] [DecidableEq F] {program : MutProgram F}
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : FullTimedFn program name args before t rts result after t' rts') :
    ExactEvalFn program name args before result after := by
  cases h with
  | pure _ hp body => exact .intro hp body.toExact
  | mutable _ hp body => exact .intro hp body.toExact

theorem FullTimedExpr.mono [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : FullTimedExpr program locals expr before t rts result after t' rts') :
    t ≤ t' ∧ before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 := by
  induction h using FullTimedExpr.rec
    (motive_2 := fun _ _ b t _ _ a t' _ _ =>
      t ≤ t' ∧ b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2)
    (motive_3 := fun _ _ b t _ _ a t' _ _ =>
      t ≤ t' ∧ b.1 <+: a.1 ∧ MutRam.TypePreserving b.2 a.2) with
  | literal | var | nil => exact ⟨le_rfl, List.prefix_refl _, MutRam.TypePreserving.refl _⟩
  | tuple _ ih | construct _ ih | project _ _ ih | load _ _ ih | sliceLen _ ih
  | hint _ _ ih | neg _ _ ih =>
      exact ih
  | store _ ih => exact ⟨ih.1, ih.2.1.trans (List.prefix_append _ _), ih.2.2⟩
  | alloc _ ih =>
      exact ⟨Nat.le_succ_of_le ih.1, ih.2.1, ih.2.2.trans (MutRam.TypePreserving.append_singleton _ _)⟩
  | read _ _ _ _ ih => exact ⟨Nat.le_succ_of_le ih.1, ih.2.1, ih.2.2⟩
  | write _ _ _ hw _ _ h1 h2 =>
      obtain ⟨_, _, existing, _, hget, hexTy, hvalTy, rfl⟩ := writeRam_ok hw
      exact ⟨Nat.le_succ_of_le (h1.1.trans h2.1), h1.2.1.trans h2.2.1,
        (h1.2.2.trans h2.2.2).trans (MutRam.TypePreserving.set_same_type hget (hvalTy.trans hexTy.symm))⟩
  | allocSlice _ _ _ h1 h2 =>
      exact ⟨(h1.1.trans h2.1).trans (Nat.le_add_right _ _), h1.2.1.trans h2.2.1,
        (h1.2.2.trans h2.2.2).trans (MutRam.TypePreserving.append_replicate _ _ _)⟩
  | sliceRead _ _ _ _ _ _ _ _ h1 h2 =>
      exact ⟨Nat.le_succ_of_le (h1.1.trans h2.1), h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  | sliceWrite _ _ _ _ _ hcell hexTy hvalTy _ _ h1 h2 h3 =>
      exact ⟨Nat.le_succ_of_le ((h1.1.trans h2.1).trans h3.1),
        (h1.2.1.trans h2.2.1).trans h3.2.1,
        ((h1.2.2.trans h2.2.2).trans h3.2.2).trans
          (MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm))⟩
  | sliceSub _ _ _ _ _ _ h1 h2 h3 =>
      exact ⟨(h1.1.trans h2.1).trans h3.1,
        (h1.2.1.trans h2.2.1).trans h3.2.1,
        (h1.2.2.trans h2.2.2).trans h3.2.2⟩
  | letValue _ _ _ h1 h2 | binary _ _ _ h1 h2 | assertEq _ _ _ h1 h2
  | ptrEq _ _ _ _ h1 h2 | mutPtrEq _ _ _ _ h1 h2 | call _ _ h1 h2
  | matchValue _ _ _ h1 h2 | cons _ _ h1 h2 =>
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  | pure _ _ _ ih => exact ⟨le_rfl, ih.2.1, MutRam.TypePreserving.refl _⟩
  | mutable _ _ _ ih => exact ⟨Nat.le_of_succ_le ih.1, ih.2.1, ih.2.2⟩

theorem FullTimedArgs.mono [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {exprs : List (MutExpr F)} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {vals : List (MutSourceValue F)}
    (h : FullTimedArgs program locals exprs before t rts vals after t' rts') :
    t ≤ t' ∧ before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 :=
  (FullTimedExpr.tuple h).mono

theorem FullTimedFn.mono [Field F] [DecidableEq F] {program : MutProgram F}
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : FullTimedFn program name args before t rts result after t' rts') :
    t ≤ t' ∧ before.1 <+: after.1 ∧ MutRam.TypePreserving before.2 after.2 := by
  cases h with
  | pure _ _ body => exact ⟨le_rfl, body.mono.2.1, MutRam.TypePreserving.refl _⟩
  | mutable _ _ body => exact ⟨Nat.le_of_succ_le body.mono.1, body.mono.2.1, body.mono.2.2⟩

theorem FullTimedExpr.rts_inv [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : FullTimedExpr program locals expr before t rts result after t' rts') :
    rts.length = before.2.length → (∀ x ∈ rts, x < t) →
    rts'.length = after.2.length ∧ ∀ x ∈ rts', x < t' := by
  induction h using FullTimedExpr.rec
    (motive_2 := fun _ _ b t rts _ a t' rts' _ =>
      rts.length = b.2.length → (∀ x ∈ rts, x < t) →
      rts'.length = a.2.length ∧ ∀ x ∈ rts', x < t')
    (motive_3 := fun _ _ b t rts _ a t' rts' _ =>
      rts.length = b.2.length → (∀ x ∈ rts, x < t) →
      rts'.length = a.2.length ∧ ∀ x ∈ rts', x < t') with
  | literal | var => intro hl hlt; exact ⟨hl, hlt⟩
  | nil => rename_i hl hlt; exact ⟨hl, hlt⟩
  | tuple _ ih | construct _ ih | project _ _ ih | store _ ih | load _ _ ih
  | sliceLen _ ih | hint _ _ ih | neg _ _ ih => exact ih
  | alloc _ ih =>
      intro hl hlt
      obtain ⟨hl', hlt'⟩ := ih hl hlt
      refine ⟨by simp [hl'], fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.lt_succ_of_lt (hlt' x hx)
      · simp only [List.mem_singleton] at hx; omega
  | read _ _ _ _ ih =>
      intro hl hlt
      obtain ⟨hl', hlt'⟩ := ih hl hlt
      refine ⟨by simp [hl'], fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt' x hx)
      · exact Nat.lt_succ_self _
  | write _ _ _ hw _ _ ih1 ih2 =>
      intro hl hlt
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := writeRam_ok hw
      obtain ⟨hl1, hlt1⟩ := ih1 hl hlt
      obtain ⟨hl2, hlt2⟩ := ih2 hl1 hlt1
      refine ⟨by simp [hl2], fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt2 x hx)
      · exact Nat.lt_succ_self _
  | allocSlice _ _ _ ih1 ih2 =>
      intro hl hlt
      obtain ⟨hl1, hlt1⟩ := ih1 hl hlt
      obtain ⟨hl2, hlt2⟩ := ih2 hl1 hlt1
      refine ⟨by simp [hl2], fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · have := hlt2 x hx; omega
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        have := List.mem_range.mp hk; omega
  | sliceRead _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro hl hlt
      obtain ⟨hl1, hlt1⟩ := ih1 hl hlt
      obtain ⟨hl2, hlt2⟩ := ih2 hl1 hlt1
      refine ⟨by simp [hl2], fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt2 x hx)
      · exact Nat.lt_succ_self _
  | sliceWrite _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro hl hlt
      obtain ⟨hl1, hlt1⟩ := ih1 hl hlt
      obtain ⟨hl2, hlt2⟩ := ih2 hl1 hlt1
      obtain ⟨hl3, hlt3⟩ := ih3 hl2 hlt2
      refine ⟨by simp [hl3], fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact Nat.lt_succ_of_lt (hlt3 x hx)
      · exact Nat.lt_succ_self _
  | sliceSub _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro hl hlt
      obtain ⟨hl1, hlt1⟩ := ih1 hl hlt
      obtain ⟨hl2, hlt2⟩ := ih2 hl1 hlt1
      exact ih3 hl2 hlt2
  | letValue _ _ _ ih1 ih2 | binary _ _ _ ih1 ih2 | assertEq _ _ _ ih1 ih2
  | ptrEq _ _ _ _ ih1 ih2 | mutPtrEq _ _ _ _ ih1 ih2 | call _ _ ih1 ih2
  | matchValue _ _ _ ih1 ih2 =>
      intro hl hlt
      obtain ⟨hl1, hlt1⟩ := ih1 hl hlt
      exact ih2 hl1 hlt1
  | cons _ _ ih1 ih2 =>
      rename_i hl hlt
      obtain ⟨hl1, hlt1⟩ := ih1 hl hlt
      exact ih2 hl1 hlt1
  | pure _ _ _ _ =>
      rename_i hl hlt; exact ⟨hl, hlt⟩
  | mutable _ _ _ ih =>
      rename_i hl hlt
      exact ih hl (fun x hx => Nat.lt_succ_of_lt (hlt x hx))

private theorem exactEvalExpr_pure_toFullTimed [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ())
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals expr before result after) :
    expr.PureSafe program →
    after.2 = before.2 ∧
      FullTimedExpr program locals expr before 0 [] result after 0 [] := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ =>
      (∀ e ∈ es, e.PureSafe program) →
      a.2 = b.2 ∧ FullTimedArgs program ls es b 0 [] vs a 0 [])
    (motive_3 := fun name args b res a _ =>
      (program.findSignature? name).map (·.isMutable) = some false →
      a.2 = b.2 ∧ FullTimedFn program name args b 0 [] res a 0 []) with
  | literal => intro _; exact ⟨rfl, .literal⟩
  | var hf => intro _; exact ⟨rfl, .var hf⟩
  | tuple _ ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .tuple ht⟩
  | construct _ ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .construct ht⟩
  | project _ hp0 ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .project ht hp0⟩
  | letValue _ hm _ ih1 ih2 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.1
      obtain ⟨hr2, ht2⟩ := ih2 hp.2
      exact ⟨hr2.trans hr1, .letValue ht1 hm ht2⟩
  | store _ ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .store ht⟩
  | load _ hl ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .load ht hl⟩
  | alloc _ _ | read _ _ _ | write _ _ _ _ _
  | allocSlice _ _ _ _ _ | sliceRead _ _ _ _ _ _ _ _ | sliceWrite _ _ _ _ _ _ _ _ _ _ _ =>
      intro hp; simp [MutExpr.PureSafe] at hp
  | sliceLen _ ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .sliceLen ht⟩
  | sliceSub _ _ _ hsb hlb hin ih1 ih2 ih3 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.1
      obtain ⟨hr2, ht2⟩ := ih2 hp.2.1
      obtain ⟨hr3, ht3⟩ := ih3 hp.2.2
      exact ⟨hr3.trans (hr2.trans hr1), .sliceSub ht1 ht2 ht3 hsb hlb hin⟩
  | hint _ hty ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .hint ht hty⟩
  | neg _ hn ih =>
      intro hp
      obtain ⟨hr, ht⟩ := ih (by simpa [MutExpr.PureSafe] using hp)
      exact ⟨hr, .neg ht hn⟩
  | binary _ _ ho ih1 ih2 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.1
      obtain ⟨hr2, ht2⟩ := ih2 hp.2
      exact ⟨hr2.trans hr1, .binary ht1 ht2 ho⟩
  | assertEq _ _ he ih1 ih2 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.1
      obtain ⟨hr2, ht2⟩ := ih2 hp.2
      exact ⟨hr2.trans hr1, .assertEq ht1 ht2 he⟩
  | ptrEq _ _ b1 b2 ih1 ih2 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.1
      obtain ⟨hr2, ht2⟩ := ih2 hp.2
      exact ⟨hr2.trans hr1, .ptrEq ht1 ht2 b1 b2⟩
  | mutPtrEq _ _ b1 b2 ih1 ih2 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.1
      obtain ⟨hr2, ht2⟩ := ih2 hp.2
      exact ⟨hr2.trans hr1, .mutPtrEq ht1 ht2 b1 b2⟩
  | call _ hfn ih1 ih2 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.2
      obtain ⟨hr2, ht2⟩ := ih2 (by
        cases hfn with
        | intro hprep _ =>
            rcases prepareCall_spec hprep with fnCase | mapCase
            · obtain ⟨func, hfind, _, _, _, _⟩ := fnCase
              have hf := hp.1 ⟨func.params, func.result, func.isMutable⟩
                (by simp [MutProgram.findSignature?, hfind])
              simp [MutProgram.findSignature?, hfind]
              exact hf
            · obtain ⟨_, hnone, hlookup, _, _⟩ := mapCase
              obtain ⟨map, hmap, _⟩ := lookupMap_spec hlookup
              simp [MutProgram.findSignature?, hnone, hmap])
      exact ⟨hr2.trans hr1, .call ht1 ht2⟩
  | matchValue _ hsel _ ih1 ih2 =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨hr1, ht1⟩ := ih1 hp.1
      obtain ⟨pat, hmem⟩ := selectArm_mem hsel
      obtain ⟨hr2, ht2⟩ := ih2 (hp.2 (pat, _) hmem)
      exact ⟨hr2.trans hr1, .matchValue ht1 hsel ht2⟩
  | nil => exact ⟨rfl, .nil⟩
  | cons _ _ ih1 ih2 =>
      rename_i hp
      obtain ⟨hr1, ht1⟩ := ih1 (hp _ List.mem_cons_self)
      obtain ⟨hr2, ht2⟩ := ih2 (fun e he => hp e (List.mem_cons_of_mem _ he))
      exact ⟨hr2.trans hr1, .cons ht1 ht2⟩
  | @intro name args locals body before' res' after' hprep _ ihB =>
      rename_i hsig
      rcases before' with ⟨hB, rB⟩
      rcases after' with ⟨hA, rA⟩
      rcases prepareCall_spec hprep with fnCase | mapCase
      · obtain ⟨func, hfn, _, _, _, rfl⟩ := fnCase
        have hmut : func.isMutable = false := by
          simp [MutProgram.findSignature?, hfn] at hsig; exact hsig
        have htc := typecheck_function_ok hcheck (List.mem_of_find?_eq_some hfn)
        rw [hmut] at htc
        obtain ⟨hr, ht⟩ := ihB (inferType_pure_safe htc)
        dsimp only at hr
        subst hr
        exact ⟨rfl, .pure hsig hprep ht⟩
      · obtain ⟨c, _, _, _, rfl⟩ := mapCase
        obtain ⟨hr, ht⟩ := ihB (c.toExpr_pureSafe program)
        dsimp only at hr
        subst hr
        exact ⟨rfl, .pure hsig hprep ht⟩

theorem TimedEvalExpr.toFullTimed [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ())
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : TimedEvalExpr program locals expr before t rts result after t' rts') :
    FullTimedExpr program locals expr before t rts result after t' rts' := by
  induction h using TimedEvalExpr.rec
    (motive_2 := fun l es b t rts vs a t' rts' _ =>
      FullTimedArgs program l es b t rts vs a t' rts')
    (motive_3 := fun n as b t rts r a t' rts' _ =>
      FullTimedFn program n as b t rts r a t' rts') with
  | literal => exact .literal
  | var hf => exact .var hf
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ hp ih => exact .project ih hp
  | letValue _ hm _ h1 h2 => exact .letValue h1 hm h2
  | store _ ih => exact .store ih
  | load _ hl ih => exact .load ih hl
  | alloc _ ih => exact .alloc ih
  | read _ hr hts hlt ih => exact .read ih hr hts hlt
  | write _ _ ho hw hts hlt h1 h2 => exact .write h1 h2 ho hw hts hlt
  | allocSlice _ _ hb h1 h2 => exact .allocSlice h1 h2 hb
  | sliceLen _ ih => exact .sliceLen ih
  | sliceRead _ _ hb hin hget hty hts hlt h1 h2 =>
      exact .sliceRead h1 h2 hb hin hget hty hts hlt
  | sliceWrite _ _ _ hb hin hcell hex hval hts hlt h1 h2 h3 =>
      exact .sliceWrite h1 h2 h3 hb hin hcell hex hval hts hlt
  | sliceSub _ _ _ hsb hlb hin h1 h2 h3 =>
      exact .sliceSub h1 h2 h3 hsb hlb hin
  | hint _ ht ih => exact .hint ih ht
  | neg _ hn ih => exact .neg ih hn
  | binary _ _ ho h1 h2 => exact .binary h1 h2 ho
  | assertEq _ _ he h1 h2 => exact .assertEq h1 h2 he
  | ptrEq _ _ b1 b2 h1 h2 => exact .ptrEq h1 h2 b1 b2
  | mutPtrEq _ _ b1 b2 h1 h2 => exact .mutPtrEq h1 h2 b1 b2
  | call _ _ h1 h2 => exact .call h1 h2
  | matchValue _ hs _ h1 h2 => exact .matchValue h1 hs h2
  | nil => exact .nil
  | cons _ _ h1 h2 => exact .cons h1 h2
  | @pure name args hB hA r t rts res hsig hexact =>
      cases hexact with
      | intro hprep hbody =>
          rcases prepareCall_spec hprep with fnCase | mapCase
          · obtain ⟨func, hfn, _, _, _, rfl⟩ := fnCase
            have hmut : func.isMutable = false := by
              simp [MutProgram.findSignature?, hfn] at hsig; exact hsig
            have htc := typecheck_function_ok hcheck (List.mem_of_find?_eq_some hfn)
            rw [hmut] at htc
            exact .pure hsig hprep (exactEvalExpr_pure_toFullTimed hcheck hbody (inferType_pure_safe htc)).2
          · obtain ⟨c, _, _, _, rfl⟩ := mapCase
            exact .pure hsig hprep (exactEvalExpr_pure_toFullTimed hcheck hbody (c.toExpr_pureSafe program)).2
  | mutable hsig hprep _ ih => exact .mutable hsig hprep ih

theorem TimedEvalFn.toFullTimed [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ())
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {t t' : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (h : TimedEvalFn program name args before t rts result after t' rts') :
    FullTimedFn program name args before t rts result after t' rts' := by
  cases h with
  | pure hsig hexact =>
      cases hexact with
      | intro hprep hbody =>
          rcases prepareCall_spec hprep with fnCase | mapCase
          · obtain ⟨func, hfn, _, _, _, rfl⟩ := fnCase
            have hmut : func.isMutable = false := by
              simp [MutProgram.findSignature?, hfn] at hsig; exact hsig
            have htc := typecheck_function_ok hcheck (List.mem_of_find?_eq_some hfn)
            rw [hmut] at htc
            exact .pure hsig hprep (exactEvalExpr_pure_toFullTimed hcheck hbody (inferType_pure_safe htc)).2
          · obtain ⟨c, _, _, _, rfl⟩ := mapCase
            exact .pure hsig hprep (exactEvalExpr_pure_toFullTimed hcheck hbody (c.toExpr_pureSafe program)).2
  | mutable hsig hprep hbody =>
      exact .mutable hsig hprep (hbody.toFullTimed hcheck)

/-! ## 8. Active Event Bounds, Agreement, and Compositional `ExprTrace` -/

/-- Active mutable function calls (excluding `<SLICE_INIT:w>`) extracted from `MutEvent`s. -/
def activeFnCallsOf [Field F] [DecidableEq F] (a : Var → F) (evs : List (MutEvent F)) :
    List (Telescoping.CallClaim (MutCallPayload F) F) :=
  (MutEvent.activeEvents a evs).filterMap fun
    | .call send => send.callClaim? a
    | .ram _ | .sliceInit _ => none

@[simp] theorem activeFnCallsOf_nil [Field F] [DecidableEq F] (a : Var → F) :
    activeFnCallsOf a [] = [] := by
  simp [activeFnCallsOf]

theorem activeFnCallsOf_append [Field F] [DecidableEq F] (a : Var → F)
    (xs ys : List (MutEvent F)) :
    activeFnCallsOf a (xs ++ ys) = activeFnCallsOf a xs ++ activeFnCallsOf a ys := by
  simp [activeFnCallsOf, MutEvent.activeEvents_append, List.filterMap_append]

private theorem perm_interleave3 {α : Type} (a₁ b₁ c₁ a₂ b₂ c₂ : List α) :
    ((a₁ ++ b₁ ++ c₁) ++ (a₂ ++ b₂ ++ c₂)).Perm ((a₁ ++ a₂) ++ (b₁ ++ b₂) ++ (c₁ ++ c₂)) :=
  (perm_interleave (a₁ ++ b₁) c₁ (a₂ ++ b₂) c₂).trans
    ((perm_interleave a₁ b₁ a₂ b₂).append_right (c₁ ++ c₂))

mutual
  /-- Variable-bound invariant for active branches of `MutEvent` trees: all active
  operations and all choice selectors stay `< bound`, so extending an assignment beyond
  `bound` preserves every active call, active RAM op, and active `<SLICE_INIT:w>` op. -/
  def ActiveEventBounded [Field F] (bound : Nat) (a : Var → F) : MutEvent F → Prop
    | .ram op => op.inBounds bound = true
    | .call send => send.inBounds bound = true
    | .sliceInit op => op.inBounds bound = true
    | .choice arms => ActiveArmsBounded bound a arms
  termination_by e => sizeOf e

  def ActiveEventsBounded [Field F] (bound : Nat) (a : Var → F) : List (MutEvent F) → Prop
    | [] => True
    | e :: es => ActiveEventBounded bound a e ∧ ActiveEventsBounded bound a es
  termination_by es => sizeOf es

  def ActiveArmsBounded [Field F] (bound : Nat) (a : Var → F) :
      List (ArithExpr F × List (MutEvent F)) → Prop
    | [] => True
    | (sel, evs) :: rest =>
        sel.inBounds bound = true ∧
        (sel.denote a = 1 → ActiveEventsBounded bound a evs) ∧
        ActiveArmsBounded bound a rest
  termination_by arms => sizeOf arms
end

theorem ActiveEventsBounded.append [Field F] {bound : Nat} {a : Var → F}
    {xs ys : List (MutEvent F)}
    (hx : ActiveEventsBounded bound a xs) (hy : ActiveEventsBounded bound a ys) :
    ActiveEventsBounded bound a (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons e es ih =>
      simp only [ActiveEventsBounded] at hx
      simp only [List.cons_append, ActiveEventsBounded]
      exact ⟨hx.1, ih hx.2⟩

private theorem send_message_of_agree [Field F] {bound : Nat} {a b : Var → F}
    (hagree : ∀ id < bound, b id = a id) {s : MutSend F} (hb : s.inBounds bound = true) :
    s.enable.denote b = s.enable.denote a ∧ s.message b = s.message a := by
  simp only [MutSend.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  refine ⟨Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.1.2, ?_⟩
  unfold MutSend.message
  have hres : s.result.map b = s.result.map a :=
    Compiler.MutWireValue.map_congr _ fun id hi => hagree id (hb.1.1.1 id hi)
  have hargs : s.args.map (MutWireValue.map (ArithExpr.denote b)) =
      s.args.map (MutWireValue.map (ArithExpr.denote a)) := by
    apply List.map_congr_left
    intro w hw
    exact Compiler.MutWireValue.map_congr _ fun p hp =>
      Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree (hb.1.2 p (List.mem_flatMap.mpr ⟨w, hw, hp⟩))
  have htim : s.timing.map (fun p => (p.1.denote b, b p.2)) =
      s.timing.map (fun p => (p.1.denote a, a p.2)) := by
    cases ht : s.timing with
    | none => rfl
    | some pair =>
        rcases pair with ⟨tIn, tOut⟩
        simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hb
        simp [Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.2.1, hagree tOut hb.2.2]
  simp only [hargs, hres, htim]

private theorem ramOp_eval_of_agree [Field F] {bound : Nat} {a b : Var → F}
    (hagree : ∀ id < bound, b id = a id) {op : RamOp F} (hb : op.inBounds bound = true) :
    op.enable.denote b = op.enable.denote a ∧ op.eval b = op.eval a := by
  simp only [RamOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hb
  refine ⟨Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.2, ?_⟩
  unfold RamOp.eval
  have ha := Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.1.1.1.1
  have hp := Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.1.1.1.2
  have hc := Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.1.1.2
  have ho : op.oldValue.map (ArithExpr.denote b) = op.oldValue.map (ArithExpr.denote a) :=
    Compiler.MutWireValue.map_congr _ fun p h =>
      Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree (hb.1.1.2 p h)
  have hn : op.newValue.map (ArithExpr.denote b) = op.newValue.map (ArithExpr.denote a) :=
    Compiler.MutWireValue.map_congr _ fun p h =>
      Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree (hb.1.2 p h)
  simp only [ha, hp, hc, ho, hn]

private theorem sliceInitOp_call_of_agree [Field F] {bound : Nat} {a b : Var → F}
    (hagree : ∀ id < bound, b id = a id) {op : SliceInitOp F} (hb : op.inBounds bound = true) :
    op.enable.denote b = op.enable.denote a ∧ op.toSliceInitCall b = op.toSliceInitCall a := by
  simp only [SliceInitOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hb
  refine ⟨Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.2, ?_⟩
  unfold SliceInitOp.toSliceInitCall
  have htIn := Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.1.1.1.1
  have hlen := Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.1.1.1.2
  have hinit : op.init.words.map (ArithExpr.denote b) = op.init.words.map (ArithExpr.denote a) :=
    List.map_congr_left fun p hp =>
      Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree (hb.1.1.1.2 p hp)
  have hbase := Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.1.2
  have htOut := Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1.2
  simp only [MutWireValue.map, htIn, hlen, hinit, hbase, htOut]

mutual
  theorem ActiveEventBounded.mono_agree [Field F] [DecidableEq F]
      {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {a b : Var → F} (hagree : ∀ id < b₁, b id = a id)
      {e : MutEvent F} (hb : ActiveEventBounded b₁ a e) :
      ActiveEventBounded b₂ b e ∧
      (e.activeEventsOf b).filterMap (fun | .call s => s.callClaim? b | .ram _ | .sliceInit _ => none) =
        (e.activeEventsOf a).filterMap (fun | .call s => s.callClaim? a | .ram _ | .sliceInit _ => none) ∧
      (e.activeRamOpsOf b).map (fun op => (op.eval b).toFieldTuple) =
        (e.activeRamOpsOf a).map (fun op => (op.eval a).toFieldTuple) ∧
      (e.activeSliceInitsOf b).map (fun op => op.toSliceInitCall b) =
        (e.activeSliceInitsOf a).map (fun op => op.toSliceInitCall a) := by
    cases e with
    | ram op =>
        simp only [ActiveEventBounded] at hb ⊢
        have ⟨hen, hev⟩ := ramOp_eval_of_agree hagree hb
        refine ⟨RamOp.inBounds_mono hle hb, ?_, ?_, by simp [MutEvent.activeSliceInitsOf]⟩
        · simp only [MutEvent.activeEventsOf, hen]; split <;> simp
        · simp only [MutEvent.activeRamOpsOf, hen]; split <;> simp [hev]
    | call send =>
        simp only [ActiveEventBounded] at hb ⊢
        have ⟨hen, hmsg⟩ := send_message_of_agree hagree hb
        refine ⟨MutSend.inBounds_mono hle hb, ?_, by simp [MutEvent.activeRamOpsOf],
          by simp [MutEvent.activeSliceInitsOf]⟩
        simp only [MutEvent.activeEventsOf, hen]
        split
        · simp only [List.filterMap_cons, List.filterMap_nil, MutSend.callClaim?, hmsg]
        · rfl
    | sliceInit op =>
        simp only [ActiveEventBounded] at hb ⊢
        have ⟨hen, hcall⟩ := sliceInitOp_call_of_agree hagree hb
        refine ⟨SliceInitOp.inBounds_mono hle hb, ?_, by simp [MutEvent.activeRamOpsOf], ?_⟩
        · simp only [MutEvent.activeEventsOf, hen]; split <;> simp
        · simp only [MutEvent.activeSliceInitsOf, hen]
          split
          · simp [hcall]
          · rfl
    | choice arms =>
        simp only [ActiveEventBounded, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf,
          MutEvent.activeSliceInitsOf] at hb ⊢
        exact ActiveArmsBounded.mono_agree hle hagree hb
  termination_by sizeOf e

  theorem ActiveEventsBounded.mono_agree [Field F] [DecidableEq F]
      {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {a b : Var → F} (hagree : ∀ id < b₁, b id = a id)
      {es : List (MutEvent F)} (hb : ActiveEventsBounded b₁ a es) :
      ActiveEventsBounded b₂ b es ∧
      activeFnCallsOf b es = activeFnCallsOf a es ∧
      (MutEvent.activeRamOps b es).map (fun op => (op.eval b).toFieldTuple) =
        (MutEvent.activeRamOps a es).map (fun op => (op.eval a).toFieldTuple) ∧
      (MutEvent.activeSliceInits b es).map (fun op => op.toSliceInitCall b) =
        (MutEvent.activeSliceInits a es).map (fun op => op.toSliceInitCall a) := by
    cases es with
    | nil => simp [ActiveEventsBounded]
    | cons e es =>
        simp only [ActiveEventsBounded] at hb ⊢
        have h1 := ActiveEventBounded.mono_agree hle hagree hb.1
        have h2 := ActiveEventsBounded.mono_agree hle hagree hb.2
        refine ⟨⟨h1.1, h2.1⟩, ?_, ?_, ?_⟩
        · simp only [activeFnCallsOf, MutEvent.activeEvents_cons, List.filterMap_append]
          rw [h1.2.1]; exact congrArg _ h2.2.1
        · simp [MutEvent.activeRamOps_cons, List.map_append, h1.2.2.1, h2.2.2.1]
        · simp [MutEvent.activeSliceInits_cons, List.map_append, h1.2.2.2, h2.2.2.2]
  termination_by sizeOf es

  theorem ActiveArmsBounded.mono_agree [Field F] [DecidableEq F]
      {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {a b : Var → F} (hagree : ∀ id < b₁, b id = a id)
      {arms : List (ArithExpr F × List (MutEvent F))} (hb : ActiveArmsBounded b₁ a arms) :
      ActiveArmsBounded b₂ b arms ∧
      (MutEvent.activeEventsArms b arms).filterMap
          (fun | .call s => s.callClaim? b | .ram _ | .sliceInit _ => none) =
        (MutEvent.activeEventsArms a arms).filterMap
          (fun | .call s => s.callClaim? a | .ram _ | .sliceInit _ => none) ∧
      (MutEvent.activeRamOpsArms b arms).map (fun op => (op.eval b).toFieldTuple) =
        (MutEvent.activeRamOpsArms a arms).map (fun op => (op.eval a).toFieldTuple) ∧
      (MutEvent.activeSliceInitsArms b arms).map (fun op => op.toSliceInitCall b) =
        (MutEvent.activeSliceInitsArms a arms).map (fun op => op.toSliceInitCall a) := by
    match arms with
    | [] =>
        simp [ActiveArmsBounded, MutEvent.activeEventsArms, MutEvent.activeRamOpsArms,
          MutEvent.activeSliceInitsArms]
    | (sel, evs) :: rest =>
        simp only [ActiveArmsBounded] at hb ⊢
        have hselEq : sel.denote b = sel.denote a :=
          Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree hb.1
        have hrest := ActiveArmsBounded.mono_agree hle hagree hb.2.2
        by_cases h1 : sel.denote a = 1
        · have hevs := ActiveEventsBounded.mono_agree hle hagree (hb.2.1 h1)
          refine ⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono hle hb.1, fun _ => hevs.1, hrest.1⟩,
            ?_, ?_, ?_⟩
          · simp only [MutEvent.activeEventsArms, hselEq, h1, ↓reduceIte, List.filterMap_append]
            rw [← hrest.2.1]; exact congrArg (· ++ _) hevs.2.1
          · simp [MutEvent.activeRamOpsArms, hselEq, h1, List.map_append, hevs.2.2.1, hrest.2.2.1]
          · simp [MutEvent.activeSliceInitsArms, hselEq, h1, List.map_append,
              hevs.2.2.2, hrest.2.2.2]
        · refine ⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono hle hb.1,
              fun h => (h1 (hselEq.symm.trans h)).elim, hrest.1⟩, ?_, ?_, ?_⟩
          · simp [MutEvent.activeEventsArms, hselEq, h1, hrest.2.1]
          · simp [MutEvent.activeRamOpsArms, hselEq, h1, hrest.2.2.1]
          · simp [MutEvent.activeSliceInitsArms, hselEq, h1, hrest.2.2.2]
  termination_by sizeOf arms
end

theorem activeStepsArms_zero [Field F] [DecidableEq F] {a : Var → F}
    {arms : List (ArithExpr F × List (MutEvent F))}
    (hzero : ∀ s ∈ arms.map Prod.fst, s.denote a = 0) :
    MutEvent.activeEventsArms a arms = [] ∧
    MutEvent.activeRamOpsArms a arms = [] ∧
    MutEvent.activeSliceInitsArms a arms = [] := by
  induction arms with
  | nil => simp [MutEvent.activeEventsArms, MutEvent.activeRamOpsArms, MutEvent.activeSliceInitsArms]
  | cons arm rest ih =>
      rcases arm with ⟨sel, evs⟩
      have h0 : sel.denote a = 0 := hzero sel (by simp)
      have htl := ih (fun s hs => hzero s (by simp [hs]))
      simp [MutEvent.activeEventsArms, MutEvent.activeRamOpsArms, MutEvent.activeSliceInitsArms,
        h0, htl.1, htl.2.1, htl.2.2]

theorem activeArmsBounded_zero [Field F] {bound : Nat} {a : Var → F}
    {arms : List (ArithExpr F × List (MutEvent F))}
    (hb : ∀ s ∈ arms.map Prod.fst, s.inBounds bound = true)
    (hzero : ∀ s ∈ arms.map Prod.fst, s.denote a = 0) :
    ActiveArmsBounded bound a arms := by
  induction arms with
  | nil => simp [ActiveArmsBounded]
  | cons arm rest ih =>
      rcases arm with ⟨sel, evs⟩
      simp only [ActiveArmsBounded]
      have h0 : sel.denote a = 0 := hzero sel (by simp)
      exact ⟨hb sel (by simp), fun h1 => (zero_ne_one (h0.symm.trans h1)).elim,
        ih (fun s hs => hb s (by simp [hs])) (fun s hs => hzero s (by simp [hs]))⟩

/-- Compositional circuit trace invariant for lowering an expression or subcall,
tracking mutable function rows, `<SLICE_INIT:w>` segments, and chronological RAM events. -/
structure ExprTrace [Field F] [DecidableEq F] (system : MutSystem F) (rom : MutWireROM F)
    (heapAddr ramAddr : Nat → F) (finalRam : MutRam F)
    (a : Var → F) (evs : List (MutEvent F))
    (ram ram' : MutRam F) (tStart tEnd : Nat) (rts rts' : List Nat) : Type where
  mutRows : List (MutChip F × Row F)
  sliceSegs : List (SliceSegment F)
  ramEvents : List (OfflineRam.RamEvent F)
  mutRowsValid : ∀ p ∈ mutRows,
    system.findChip? p.2.chip = some p.1 ∧
    p.1 ∈ system.chips ∧
    p.1.isMutable = true ∧
    p.1.ValidRow rom p.2 ∧
    (p.1.toActiveMutRow p.2).ValidTiming ∧
    (∀ s ∈ p.1.sends, s.enable.denote p.2.assignment = 1 → s.timing = none →
      HasPureDerivation system rom (s.message p.2.assignment))
  sliceSegsValid : ∀ s ∈ sliceSegs,
    1 ≤ s.len ∧ s.len < sliceBound ∧ s.init.length = s.width
  fnCallBal : (mutRows.map fun p => (p.1.toActiveMutRow p.2).claim).Perm
    (activeFnCallsOf a evs ++ mutRows.flatMap fun p => p.1.activeFnMutCalls p.2)
  sliceInitBal : (sliceSegs.map SliceSegment.toSliceInitCall).Perm
    ((MutEvent.activeSliceInits a evs).map (·.toSliceInitCall a) ++
      mutRows.flatMap fun p => p.1.activeSliceInitCalls p.2)
  ramPerm : (ramEvents.map offlineEventToFieldTuple).Perm
    (((MutEvent.activeRamOps a evs).map fun op => (op.eval a).toFieldTuple) ++
      (mutRows.flatMap fun p => (p.1.activeRamOps p.2).map fun op =>
        (op.eval p.2.assignment).toFieldTuple) ++
      (sliceSegs.flatMap SliceSegment.toRamTuples).map sliceRamTupleToFieldTuple)
  ramSorted : ramEvents.Pairwise (fun x y => x.curTs < y.curTs)
  ramBounds : ∀ e ∈ ramEvents, tStart ≤ e.curTs ∧ e.curTs < tEnd
  ramReplay : OfflineRam.replay (encodeRamState system.enums heapAddr ramAddr ram) ramEvents =
    some (encodeRamState system.enums heapAddr ramAddr ram')
  ramTsChain : EventsTsChain (encodeTsMap system.enums ramAddr ram rts) ramEvents
    (encodeTsMap system.enums ramAddr ram' rts')
  ramAllocs : OfflineRam.buildAllocs ramEvents =
    (List.range' ram.length (ram'.length - ram.length)).map fun i =>
      ⟨ramCellWidth system.enums finalRam i, ramAddr i⟩

def ExprTrace.empty [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a : Var → F} {ram : MutRam F} {t : Nat} {rts : List Nat} :
    ExprTrace system rom heapAddr ramAddr finalRam a [] ram ram t t rts rts :=
  ⟨[], [], [], by simp, by simp, by simp, by simp, by simp, .nil, by simp, rfl, .nil,
    by simp [OfflineRam.buildAllocs]⟩

def ExprTrace.of_events_eq [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a b : Var → F} {evs₁ evs₂ : List (MutEvent F)}
    {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    (tr : ExprTrace system rom heapAddr ramAddr finalRam a evs₁ ram ram' tStart tEnd rts rts')
    (hcalls : activeFnCallsOf b evs₂ = activeFnCallsOf a evs₁)
    (hram : (MutEvent.activeRamOps b evs₂).map (fun op => (op.eval b).toFieldTuple) =
      (MutEvent.activeRamOps a evs₁).map (fun op => (op.eval a).toFieldTuple))
    (hslice : (MutEvent.activeSliceInits b evs₂).map (fun op => op.toSliceInitCall b) =
      (MutEvent.activeSliceInits a evs₁).map (fun op => op.toSliceInitCall a)) :
    ExprTrace system rom heapAddr ramAddr finalRam b evs₂ ram ram' tStart tEnd rts rts' :=
  ⟨tr.mutRows, tr.sliceSegs, tr.ramEvents, tr.mutRowsValid, tr.sliceSegsValid,
   by rw [hcalls]; exact tr.fnCallBal,
   by rw [hslice]; exact tr.sliceInitBal,
   by rw [hram]; exact tr.ramPerm,
   tr.ramSorted, tr.ramBounds, tr.ramReplay, tr.ramTsChain, tr.ramAllocs⟩

def ExprTrace.of_agree [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {bound : Nat} {a b : Var → F} {evs : List (MutEvent F)}
    {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    (hb : ActiveEventsBounded bound a evs) (hagree : ∀ id < bound, b id = a id)
    (tr : ExprTrace system rom heapAddr ramAddr finalRam a evs ram ram' tStart tEnd rts rts') :
    ExprTrace system rom heapAddr ramAddr finalRam b evs ram ram' tStart tEnd rts rts' :=
  have hm := ActiveEventsBounded.mono_agree le_rfl hagree hb
  tr.of_events_eq hm.2.1 hm.2.2.1 hm.2.2.2

def ExprTrace.append [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a : Var → F} {evs₁ evs₂ : List (MutEvent F)}
    {ram ramMid ram' : MutRam F} {t₁ t₂ t₃ : Nat} {rts₁ rts₂ rts₃ : List Nat}
    (h₁ : ExprTrace system rom heapAddr ramAddr finalRam a evs₁ ram ramMid t₁ t₂ rts₁ rts₂)
    (h₂ : ExprTrace system rom heapAddr ramAddr finalRam a evs₂ ramMid ram' t₂ t₃ rts₂ rts₃)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃)
    (hr₁₂ : ram.length ≤ ramMid.length) (hr₂₃ : ramMid.length ≤ ram'.length) :
    ExprTrace system rom heapAddr ramAddr finalRam a (evs₁ ++ evs₂) ram ram' t₁ t₃ rts₁ rts₃ := by
  refine ⟨h₁.mutRows ++ h₂.mutRows, h₁.sliceSegs ++ h₂.sliceSegs, h₁.ramEvents ++ h₂.ramEvents,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h₁.mutRowsValid p hp
    · exact h₂.mutRowsValid p hp
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h₁.sliceSegsValid s hs
    · exact h₂.sliceSegsValid s hs
  · simp only [List.map_append, activeFnCallsOf_append, List.flatMap_append]
    exact (h₁.fnCallBal.append h₂.fnCallBal).trans (perm_interleave _ _ _ _)
  · simp only [List.map_append, MutEvent.activeSliceInits_append, List.flatMap_append]
    exact (h₁.sliceInitBal.append h₂.sliceInitBal).trans (perm_interleave _ _ _ _)
  · simp only [List.map_append, MutEvent.activeRamOps_append, List.flatMap_append]
    exact (h₁.ramPerm.append h₂.ramPerm).trans (perm_interleave3 _ _ _ _ _ _)
  · rw [List.pairwise_append]
    refine ⟨h₁.ramSorted, h₂.ramSorted, fun x hx y hy => ?_⟩
    have hx' := (h₁.ramBounds x hx).2
    have hy' := (h₂.ramBounds y hy).1
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · have hb := h₁.ramBounds e he; omega
    · have hb := h₂.ramBounds e he; omega
  · exact replay_append h₁.ramReplay h₂.ramReplay
  · exact h₁.ramTsChain.append h₂.ramTsChain
  · rw [buildAllocs_append, h₁.ramAllocs, h₂.ramAllocs, ← List.map_append]
    congr 1
    have h1 : ram.length + (ramMid.length - ram.length) = ramMid.length := by omega
    have h2 : (ramMid.length - ram.length) + (ram'.length - ramMid.length) =
        ram'.length - ram.length := by omega
    rw [← h2, ← List.range'_append]
    simp [h1]

def ExprTrace.single_alloc [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a : Var → F} {op : RamOp F} {ram : MutRam F} {input : MutSourceValue F}
    {wNew : MutWireValue F} {tCur : Nat} {rts : List Nat}
    (hrtsLen : rts.length = ram.length)
    (hPres' : MutRam.TypePreserving (ram ++ [input]) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth system.enums finalRam i = ramCellWidth system.enums finalRam j →
      ramAddr i = ramAddr j → i = j)
    (henc : (mapDualAddress heapAddr ramAddr input).encode system.enums = some wNew)
    (hen : op.enable.denote a = 1)
    (heval : op.eval a = ⟨.alloc, wNew.words.length, ramAddr ram.length, 0, (tCur : F),
      ⟨wNew.type, []⟩, wNew⟩) :
    ExprTrace system rom heapAddr ramAddr finalRam a [.ram op]
      ram (ram ++ [input]) tCur (tCur + 1) rts (rts ++ [tCur]) := by
  let e : OfflineRam.RamEvent F :=
    ⟨wNew.words.length, ramAddr ram.length, .alloc, 0, tCur, [], wNew.words⟩
  have hwFinal : ramCellWidth system.enums finalRam ram.length = wNew.words.length := by
    have hlt : ram.length < (ram ++ [input]).length := by simp
    rw [ramCellWidth_of_typePreserving hPres' hlt]
    have := wire_width_eq_cellWireWidth henc
    simp [ramCellWidth, mapDualAddress_type, this]
  refine ⟨[], [], [e], by simp, by simp, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
  · simp [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf, hen]
  · simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf]
  · simp [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf, hen, heval,
      RamOpEval.toFieldTuple, offlineEventToFieldTuple, RamOpKind.toOffline, e]
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  · have hfresh := encodeRamState_fresh hPres' hRamInj henc
    have hupd := encodeRamState_alloc hPres' hRamInj henc
    simp only [OfflineRam.replay, OfflineRam.replayStep, e, hfresh, and_self, ↓reduceIte, ← hupd]
  · refine .cons (fun h => (h rfl).elim) (fun _ => encodeTsMap_fresh hPres' hRamInj henc) ?_
    rw [← encodeTsMap_alloc hrtsLen hPres' hRamInj henc]
    exact .nil
  · simp [OfflineRam.buildAllocs, e, hwFinal]

def ExprTrace.single_read [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a : Var → F} {op : RamOp F} {ram : MutRam F} {v : MutSourceValue F}
    {wVal : MutWireValue F} {idx prevTs tCur : Nat} {rts : List Nat}
    (hrtsLen : rts.length = ram.length)
    (hPres : MutRam.TypePreserving ram finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth system.enums finalRam i = ramCellWidth system.enums finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hget : ram[idx]? = some v) (htsAt : rts[idx]? = some prevTs)
    (henc : (mapDualAddress heapAddr ramAddr v).encode system.enums = some wVal)
    (hen : op.enable.denote a = 1)
    (heval : op.eval a = ⟨.read, wVal.words.length, ramAddr idx, (prevTs : F), (tCur : F),
      wVal, wVal⟩) :
    ExprTrace system rom heapAddr ramAddr finalRam a [.ram op]
      ram ram tCur (tCur + 1) rts (rts.set idx tCur) := by
  let e : OfflineRam.RamEvent F :=
    ⟨wVal.words.length, ramAddr idx, .read, (prevTs : F), tCur, wVal.words, wVal.words⟩
  refine ⟨[], [], [e], by simp, by simp, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
  · simp [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf, hen]
  · simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf]
  · simp [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf, hen, heval,
      RamOpEval.toFieldTuple, offlineEventToFieldTuple, RamOpKind.toOffline, e]
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  · have hat := encodeRamState_at hPres hRamInj hget henc
    simp only [OfflineRam.replay, OfflineRam.replayStep, e, hat, and_self, ↓reduceIte]
  · refine .cons (fun _ => ⟨prevTs, encodeTsMap_at hPres hRamInj hget htsAt henc, rfl⟩)
      (fun h => by cases h) ?_
    rw [← encodeTsMap_set hrtsLen rfl (fun _ => rfl) hPres hRamInj hget henc]
    exact .nil
  · simp [OfflineRam.buildAllocs, e]

def ExprTrace.single_write [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a : Var → F} {op : RamOp F} {ram : MutRam F} {oldVal newVal : MutSourceValue F}
    {wOld wNew : MutWireValue F} {idx prevTs tCur : Nat} {rts : List Nat}
    (hrtsLen : rts.length = ram.length)
    (hPres : MutRam.TypePreserving ram finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth system.enums finalRam i = ramCellWidth system.enums finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hget : ram[idx]? = some oldVal) (hty : newVal.type = oldVal.type)
    (htsAt : rts[idx]? = some prevTs)
    (hencOld : (mapDualAddress heapAddr ramAddr oldVal).encode system.enums = some wOld)
    (hencNew : (mapDualAddress heapAddr ramAddr newVal).encode system.enums = some wNew)
    (hen : op.enable.denote a = 1)
    (heval : op.eval a = ⟨.write, wNew.words.length, ramAddr idx, (prevTs : F), (tCur : F),
      wOld, wNew⟩) :
    ExprTrace system rom heapAddr ramAddr finalRam a [.ram op]
      ram (ram.set idx newVal) tCur (tCur + 1) rts (rts.set idx tCur) := by
  have hwEq : wOld.words.length = wNew.words.length := by
    rw [wire_width_eq_cellWireWidth hencOld, wire_width_eq_cellWireWidth hencNew]
    simp [mapDualAddress_type, hty]
  let e : OfflineRam.RamEvent F :=
    ⟨wNew.words.length, ramAddr idx, .write, (prevTs : F), tCur, wOld.words, wNew.words⟩
  have hlt : idx < ram.length := (List.getElem?_eq_some_iff.mp hget).1
  have hwSame : ∀ i, ramCellWidth system.enums (ram.set idx newVal) i =
      ramCellWidth system.enums ram i := by
    intro i; unfold ramCellWidth
    by_cases hEq : i = idx
    · subst hEq; rw [List.getElem?_set_self hlt, hget]; simp [hty]
    · rw [List.getElem?_set_ne (Ne.symm hEq)]
  refine ⟨[], [], [e], by simp, by simp, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
  · simp [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf, hen]
  · simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf]
  · simp [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf, hen, heval,
      RamOpEval.toFieldTuple, offlineEventToFieldTuple, RamOpKind.toOffline, e]
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  · have hat := hwEq ▸ encodeRamState_at hPres hRamInj hget hencOld
    have hupd := encodeRamState_write hPres hRamInj hget hty hencNew
    simp only [OfflineRam.replay, OfflineRam.replayStep, e, hat, and_self, ↓reduceIte, ← hupd]
  · refine .cons (fun _ => ⟨prevTs, by
      dsimp only [e]; rw [← hwEq]; exact encodeTsMap_at hPres hRamInj hget htsAt hencOld, rfl⟩)
      (fun h => by cases h) ?_
    have htsUpd := encodeTsMap_set (tCur := tCur) hrtsLen (List.length_set) hwSame hPres hRamInj hget hencOld
    rw [hwEq] at htsUpd
    rw [← htsUpd]
    exact .nil
  · simp [OfflineRam.buildAllocs, e]

def ExprTrace.single_allocSlice [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a : Var → F} {op : SliceInitOp F} {ram : MutRam F} {initVal : MutSourceValue F}
    {wInit : MutWireValue F} {len tCur : Nat} {rts : List Nat}
    (hlenPos : 1 ≤ len) (hlenB : len < sliceBound)
    (hrtsLen : rts.length = ram.length)
    (hPres' : MutRam.TypePreserving (ram ++ List.replicate len initVal) finalRam)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth system.enums finalRam i = ramCellWidth system.enums finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hRamContig : ∀ k < len, ramAddr (ram.length + k) = ramAddr ram.length + (k : F))
    (henc : (mapDualAddress heapAddr ramAddr initVal).encode system.enums = some wInit)
    (hen : op.enable.denote a ≠ 0)
    (hcall : op.toSliceInitCall a =
      { width := wInit.words.length
        tStart := (tCur : F)
        len := (len : F)
        init := wInit.words
        base := ramAddr ram.length
        tOut := (tCur : F) + (len : F) }) :
    ExprTrace system rom heapAddr ramAddr finalRam a [.sliceInit op]
      ram (ram ++ List.replicate len initVal) tCur (tCur + len)
      rts (rts ++ (List.range len).map (fun k => tCur + k)) := by
  let seg : SliceSegment F := ⟨wInit.words.length, len, ramAddr ram.length, (tCur : F), wInit.words⟩
  let evs := Slice.segmentToOfflineRamEvents wInit.words.length len (ramAddr ram.length) tCur wInit.words
  refine ⟨[], [seg], evs, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_singleton] at hs; subst hs
    exact ⟨hlenPos, hlenB, rfl⟩
  · simp [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf, hen]
  · simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf, hen, hcall, seg,
      SliceSegment.toSliceInitCall]
  · simp only [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf, MutEvent.activeRamOps_nil,
      List.append_nil, List.map_nil, List.flatMap_nil, List.nil_append, List.flatMap_cons,
      SliceSegment.toRamTuples, evs, seg, Slice.segmentToOfflineRamEvents, List.map_map]
    have hEq : (List.range len).map (offlineEventToFieldTuple ∘ fun k : Nat =>
        ({ width := wInit.words.length, addr := ramAddr ram.length + (k : F), kind := .alloc,
           prevTs := 0, curTs := tCur + k, oldVal := [], newVal := wInit.words } :
          OfflineRam.RamEvent F)) =
      (List.range len).map (sliceRamTupleToFieldTuple ∘ fun k : Nat =>
        (wInit.words.length, ramAddr ram.length + (k : F), (tCur : F) + (k : F), wInit.words)) := by
      apply List.map_congr_left
      intro k _
      simp [Function.comp_def, offlineEventToFieldTuple, sliceRamTupleToFieldTuple, Nat.cast_add]
    rw [hEq]
  · exact Slice.segmentToOfflineRamEvents_pairwise_curTs _ _ _ _ _
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hkLt : k < len := List.mem_range.mp hk
    dsimp only; omega
  · exact replay_allocSlice hPres' hRamInj hRamContig henc
  · exact eventsTsChain_allocSlice hrtsLen hPres' hRamInj hRamContig henc
  · have hlenDiff : (ram ++ List.replicate len initVal).length - ram.length = len := by simp
    rw [hlenDiff]
    exact buildAllocs_allocSlice hPres' hRamContig henc

/-- Mutable call trace bundle returned for a compiled mutable function call. -/
structure MutFnTrace [Field F] [DecidableEq F] (system : MutSystem F) (rom : MutWireROM F)
    (heapAddr ramAddr : Nat → F) (finalRam : MutRam F)
    (claim : Telescoping.CallClaim (MutCallPayload F) F)
    (ram ram' : MutRam F) (tStart tEnd : Nat) (rts rts' : List Nat) : Type where
  mutRows : List (MutChip F × Row F)
  sliceSegs : List (SliceSegment F)
  ramEvents : List (OfflineRam.RamEvent F)
  mutRowsValid : ∀ p ∈ mutRows,
    system.findChip? p.2.chip = some p.1 ∧
    p.1 ∈ system.chips ∧
    p.1.isMutable = true ∧
    p.1.ValidRow rom p.2 ∧
    (p.1.toActiveMutRow p.2).ValidTiming ∧
    (∀ s ∈ p.1.sends, s.enable.denote p.2.assignment = 1 → s.timing = none →
      HasPureDerivation system rom (s.message p.2.assignment))
  sliceSegsValid : ∀ s ∈ sliceSegs,
    1 ≤ s.len ∧ s.len < sliceBound ∧ s.init.length = s.width
  fnCallBal : fnMutCallBalanced mutRows claim
  sliceInitBal : (sliceSegs.map SliceSegment.toSliceInitCall).Perm
    (allSliceInitDemandedCalls mutRows)
  ramPerm : (ramEvents.map offlineEventToFieldTuple).Perm
    ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple ++
      (sliceSegs.flatMap SliceSegment.toRamTuples).map sliceRamTupleToFieldTuple)
  ramSorted : ramEvents.Pairwise (fun x y => x.curTs < y.curTs)
  ramBounds : ∀ e ∈ ramEvents, tStart + 1 ≤ e.curTs ∧ e.curTs < tEnd
  ramReplay : OfflineRam.replay (encodeRamState system.enums heapAddr ramAddr ram) ramEvents =
    some (encodeRamState system.enums heapAddr ramAddr ram')
  ramTsChain : EventsTsChain (encodeTsMap system.enums ramAddr ram rts) ramEvents
    (encodeTsMap system.enums ramAddr ram' rts')
  ramAllocs : OfflineRam.buildAllocs ramEvents =
    (List.range' ram.length (ram'.length - ram.length)).map fun i =>
      ⟨ramCellWidth system.enums finalRam i, ramAddr i⟩

def ExprTrace.of_mutCall [Field F] [DecidableEq F] {system : MutSystem F} {rom : MutWireROM F}
    {heapAddr ramAddr : Nat → F} {finalRam : MutRam F}
    {a : Var → F} {send : MutSend F} {claim : Telescoping.CallClaim (MutCallPayload F) F}
    {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    (hen : send.enable.denote a = 1) (hclaim : send.callClaim? a = some claim)
    (htr : MutFnTrace system rom heapAddr ramAddr finalRam claim ram ram' tStart tEnd rts rts') :
    ExprTrace system rom heapAddr ramAddr finalRam a [.call send] ram ram' tStart tEnd rts rts' := by
  refine ⟨htr.mutRows, htr.sliceSegs, htr.ramEvents, htr.mutRowsValid, htr.sliceSegsValid,
    ?_, ?_, ?_, htr.ramSorted, fun e he => by have := htr.ramBounds e he; omega,
    htr.ramReplay, htr.ramTsChain, htr.ramAllocs⟩
  · simpa [fnMutCallBalanced, activeFnCallsOf, MutEvent.activeEvents_cons,
      MutEvent.activeEventsOf, hen, hclaim] using htr.fnCallBal
  · simpa [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf,
      allSliceInitDemandedCalls] using htr.sliceInitBal
  · simpa [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf, activeRamOpsEval,
      List.map_flatMap, List.map_map, Function.comp_def] using htr.ramPerm

/-! ## 9. Trace-Collecting Compiler Completeness (`fullTimed_trace_complete`) -/

private abbrev pureCallPred [Field F] [DecidableEq F]
    (system : MutSystem F) (rom : MutWireROM F) : MutMessage F → Prop :=
  fun msg => msg.timing = none → HasPureDerivation system rom msg

private theorem getElem?_of_prefix' {xs ys : List α} (h : xs <+: ys) {i : Nat} {x : α}
    (hx : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨rest, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
  exact hx

private theorem decoded_env_types' [Field F] [DecidableEq F] {decls : MutDeclarations}
    {locals : Compiler.Locals F} {a : Var → F} {hA rA : Nat → F} {sLocals : MutEnvironment F Nat}
    (hdec : Compiler.DecodesEnvironment decls (Compiler.localsEnvironment locals a)
      (mapDualEnv hA rA sLocals)) :
    environmentTypes sLocals = locals.map fun p => (p.1, p.2.type) := by
  induction locals generalizing sLocals with
  | nil =>
      cases sLocals with
      | nil => rfl
      | cons => simp [Compiler.localsEnvironment, mapDualEnv] at hdec
  | cons p ps ih =>
      cases sLocals with
      | nil => simp [Compiler.localsEnvironment, mapDualEnv] at hdec
      | cons q qs =>
          simp only [Compiler.localsEnvironment, mapDualEnv, List.map_cons,
            List.forall₂_cons] at hdec
          rcases hdec with ⟨⟨hname, hval⟩, htail⟩
          have hty := (MutWireValue.decode_spec hval).1
          simp only [mapDualAddress_type, Compiler.MutWireValue.type_map] at hty
          simp only [environmentTypes, List.map_cons, hname, hty]
          congr 1
          exact ih htail

private theorem decoded_env_wellFormed' [Field F] [DecidableEq F] {decls : MutDeclarations}
    {ws : List (String × MutWireValue F)} {hA rA : Nat → F} {sLocals : MutEnvironment F Nat}
    (hdec : Compiler.DecodesEnvironment decls ws (mapDualEnv hA rA sLocals)) :
    sLocals.WellFormed decls := by
  induction sLocals generalizing ws with
  | nil => intro _ hm; cases hm
  | cons p ps ih =>
      cases ws with
      | nil => simp [mapDualEnv] at hdec
      | cons w ws =>
          simp only [mapDualEnv, List.map_cons, List.forall₂_cons] at hdec
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · have hwf := (MutWireValue.decode_spec hdec.1.2).2.1
            simpa [mapDualAddress_wellFormed] using hwf
          · exact ih hdec.2 b hb

private theorem symOfVars_denote' [Field F] (w : MutWireValue Var) (a : Var → F) :
    (w.map ArithExpr.var).map (ArithExpr.denote a) = w.map a := by
  simp [Compiler.MutWireValue.map_map, Function.comp_def,
    ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]

private theorem localsEnvironment_zip_vars' [Field F] (names : List String)
    (inputs : List (MutWireValue Var)) (a : Var → F) :
    Compiler.localsEnvironment (names.zip (inputs.map (MutWireValue.map ArithExpr.var))) a =
      names.zip (inputs.map (MutWireValue.map a)) := by
  unfold Compiler.localsEnvironment
  induction names generalizing inputs with
  | nil => simp
  | cons n ns ih =>
      cases inputs with
      | nil => simp
      | cons w ws => simp [symOfVars_denote', ih]

private theorem mapDualEnv_zip' [NatCast F] [Zero F] (heapAddr ramAddr : Nat → F) (names : List String)
    (sArgs : List (MutSourceValue F)) :
    mapDualEnv heapAddr ramAddr (names.zip sArgs) =
      names.zip (sArgs.map (mapDualAddress heapAddr ramAddr)) := by
  unfold mapDualEnv
  induction names generalizing sArgs with
  | nil => simp
  | cons n ns ih =>
      cases sArgs with
      | nil => simp
      | cons s ss => simp [ih]

private theorem localsBounded_zip_vars' [Field F] {bound : Nat} {names : List String}
    {inputs : List (MutWireValue Var)}
    (hb : ∀ v ∈ inputs, Compiler.Bounded (F := F) bound (v.map ArithExpr.var)) :
    Compiler.LocalsBounded (F := F) bound
      (names.zip (inputs.map (MutWireValue.map ArithExpr.var))) := by
  intro p hp
  have hp2 := List.of_mem_zip hp
  obtain ⟨v, hv, hEq⟩ := List.mem_map.mp hp2.2
  rw [← hEq]
  exact hb v hv

private theorem map_vars_congr' [Field F] {bound : Nat} {a b : Var → F}
    (hagree : ∀ id < bound, b id = a id) {v : MutWireValue Var}
    (hb : Compiler.Bounded (F := F) bound (v.map ArithExpr.var)) :
    v.map b = v.map a := by
  apply Compiler.MutWireValue.map_congr
  intro id hid
  have hlt := hb (.var id) (by simp [hid])
  simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hlt
  exact hagree id hlt

private theorem decodesValues_unique_wires [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} (hdecls : checkMutDeclarations decls = .ok ())
    {w₁ w₂ : List (MutWireValue F)} {vs : List (MutValue F)}
    (h₁ : Compiler.DecodesValues decls w₁ vs) (h₂ : Compiler.DecodesValues decls w₂ vs) :
    w₁ = w₂ := by
  induction h₁ generalizing w₂ with
  | nil => cases h₂; rfl
  | cons hd _ ih =>
      cases h₂ with
      | cons hd₂ htl₂ =>
          exact congrArg₂ List.cons (Compiler.decode_injective hdecls hd hd₂) (ih htl₂)

private theorem exactEvalExpr_constant_toExpr [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {c : MutConstant F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals c.toExpr before result after) :
    result = c.toValue ∧ after = before := by
  cases c with
  | field x =>
      simp only [MutConstant.toExpr] at h
      cases h
      exact ⟨by simp [MutConstant.toValue, MutValue.mapAddress], rfl⟩
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple items =>
      simp only [MutConstant.toExpr] at h
      cases h with
      | tuple hargs =>
          have go : ∀ {cs : List (MutConstant F)} {vs : List (MutSourceValue F)} {b a : MutStore F},
              (∀ x ∈ cs, sizeOf x < sizeOf (MutValue.tuple items)) →
              ExactEvalArgs program locals (cs.map MutConstant.toExpr) b vs a →
              vs = cs.map MutConstant.toValue ∧ a = b := by
            intro cs
            induction cs with
            | nil => intro vs b a _ ha; cases ha; exact ⟨rfl, rfl⟩
            | cons x xs ih =>
                intro vs b a hsz ha
                cases ha with
                | cons hhd htl =>
                    have _ : sizeOf x < sizeOf (MutValue.tuple items) := hsz x (by simp)
                    obtain ⟨rfl, rfl⟩ := exactEvalExpr_constant_toExpr hhd
                    obtain ⟨rfl, rfl⟩ := ih (fun y hy => hsz y (by simp [hy])) htl
                    exact ⟨rfl, rfl⟩
          have hsz : ∀ x ∈ items, sizeOf x < sizeOf (MutValue.tuple items) := fun x hx => by
            have := List.sizeOf_lt_of_mem hx; simp; omega
          obtain ⟨rfl, rfl⟩ := go hsz hargs
          exact ⟨by simp [MutConstant.toValue, MutValue.mapAddress], rfl⟩
  | construct name ctor args =>
      simp only [MutConstant.toExpr] at h
      cases h with
      | construct hargs =>
          have go : ∀ {cs : List (MutConstant F)} {vs : List (MutSourceValue F)} {b a : MutStore F},
              (∀ x ∈ cs, sizeOf x < sizeOf (MutValue.construct name ctor args)) →
              ExactEvalArgs program locals (cs.map MutConstant.toExpr) b vs a →
              vs = cs.map MutConstant.toValue ∧ a = b := by
            intro cs
            induction cs with
            | nil => intro vs b a _ ha; cases ha; exact ⟨rfl, rfl⟩
            | cons x xs ih =>
                intro vs b a hsz ha
                cases ha with
                | cons hhd htl =>
                    have _ : sizeOf x < sizeOf (MutValue.construct name ctor args) := hsz x (by simp)
                    obtain ⟨rfl, rfl⟩ := exactEvalExpr_constant_toExpr hhd
                    obtain ⟨rfl, rfl⟩ := ih (fun y hy => hsz y (by simp [hy])) htl
                    exact ⟨rfl, rfl⟩
          have hsz : ∀ x ∈ args, sizeOf x < sizeOf (MutValue.construct name ctor args) := fun x hx => by
            have := List.sizeOf_lt_of_mem hx; simp; omega
          obtain ⟨rfl, rfl⟩ := go hsz hargs
          exact ⟨by simp [MutConstant.toValue, MutValue.mapAddress], rfl⟩
termination_by sizeOf c

private theorem findDuplicate_none_nodup' {names seen : List String}
    (h : findDuplicate names seen = none) :
    names.Nodup ∧ ∀ x ∈ names, x ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons n ns ih =>
      simp only [findDuplicate] at h
      split at h
      · cases h
      · rename_i hnot
        obtain ⟨hnd, hall⟩ := ih h
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => hall n hmem (by simp), hnd⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnot
        · exact fun hmem => hall x hx (List.mem_cons_of_mem _ hmem)

private theorem typecheck_findFunction_of_mem' [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) {func : MutFunction F} (hmem : func ∈ program.functions) :
    program.findFunction? func.name = some func := by
  unfold typecheck at hcheck
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hcheck
  cases hd : findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] with
  | some _ => simp [hd, bind, Except.bind] at rest
  | none =>
      have hnd := (List.nodup_append.mp (findDuplicate_none_nodup' hd).1).1
      unfold MutProgram.findFunction?
      generalize program.functions = fns at hnd hmem
      induction fns with
      | nil => cases hmem
      | cons f fs ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp
          · have hne : f.name ≠ func.name := fun heq =>
              hnd.1 (heq ▸ List.mem_map.mpr ⟨func, hmem, rfl⟩)
            simp [beq_false_of_ne hne, ih hnd.2 hmem]

private theorem lowerArms_pure_steps_ramOps [Field F] [DecidableEq F] {program : MutProgram F}
    {function : String} {locals : Compiler.Locals F} {scrutinee : Compiler.Symbolic F}
    {scrutTs : ArithExpr F} {result : Compiler.Symbolic F} {tJoinOpt : Option (ArithExpr F)}
    {remaining : ArithExpr F} {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))} {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerArms program function false locals scrutinee scrutTs result tJoinOpt
      remaining arms before = .ok (armInfo, after)) (a : Var → F) :
    MutEvent.activeEventsArms a armInfo = [] ∧
    MutEvent.activeRamOpsArms a armInfo = [] ∧
    MutEvent.activeSliceInitsArms a armInfo = [] := by
  match arms with
  | [] =>
      obtain ⟨rfl, _⟩ := Compiler.pure_ok.mp (by simpa only [Compiler.lowerArms] using compiled)
      simp [MutEvent.activeEventsArms, MutEvent.activeRamOpsArms, MutEvent.activeSliceInitsArms]
  | (pat, body) :: rest =>
      simp only [Compiler.lowerArms] at compiled
      obtain ⟨⟨test, bindings⟩, _, _, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨selVar, _, _, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨_, _, _, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨_, _, _, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨bRes, _, h5, r5⟩ := Compiler.bind_ok.mp r4
      obtain ⟨_, _, _, r6⟩ := Compiler.bind_ok.mp r5
      have hbEvs := Compiler.lowerExpr_pure_events h5
      have finish : ∀ {s7 : Compiler.BuildState F},
          (if pat.irrefutable program.enums = true then
              pure [(.var selVar, bRes.events)]
           else do
              let restInfo ← Compiler.lowerArms program function false locals scrutinee scrutTs
                result tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
              pure ((.var selVar, bRes.events) :: restInfo) : Compiler.Build F _) s7 =
            .ok (armInfo, after) →
          MutEvent.activeEventsArms a armInfo = [] ∧
          MutEvent.activeRamOpsArms a armInfo = [] ∧
          MutEvent.activeSliceInitsArms a armInfo = [] := by
        intro s7 hr7
        split at hr7
        · obtain ⟨rfl, _⟩ := Compiler.pure_ok.mp hr7
          simp [MutEvent.activeEventsArms, MutEvent.activeRamOpsArms,
            MutEvent.activeSliceInitsArms, hbEvs]
        · obtain ⟨tailInfo, _, h8, fin⟩ := Compiler.bind_ok.mp hr7
          obtain ⟨rfl, _⟩ := Compiler.pure_ok.mp fin
          have htail := lowerArms_pure_steps_ramOps h8 a
          simp [MutEvent.activeEventsArms, MutEvent.activeRamOpsArms,
            MutEvent.activeSliceInitsArms, hbEvs, htail.1, htail.2.1, htail.2.2]
      cases hopt : tJoinOpt with
      | none =>
          rw [hopt] at r6
          exact finish (by simpa [hopt] using r6)
      | some tJoin =>
          rw [hopt] at r6
          obtain ⟨_, _, _, r7⟩ := Compiler.bind_ok.mp r6
          exact finish (by simpa [hopt] using r7)
termination_by sizeOf arms

/-- Helper for lowering `matchValue` arms with full trace collection on the single selected arm
and silent inactive witnessing on all unselected arms. -/
private theorem lowerArms_trace_complete [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F} {finalRam : MutRam F}
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {scrutinee : Compiler.Symbolic F} {scrutTs : ArithExpr F} {result : Compiler.Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : Compiler.BuildState F}
    (hlower : Compiler.lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after))
    {initial : Var → F}
    (hwf : before.WellFormed)
    (hv : before.Valid (buildWireROM program.enums heapAddr ramAddr finalHeap)
      (pureCallPred system (buildWireROM program.enums heapAddr ramAddr finalHeap))
      (fun _ => True) (fun _ => True) initial)
    (hlb : Compiler.LocalsBounded before.nextVar locals)
    (hsb : Compiler.Bounded before.nextVar scrutinee)
    (ht : scrutTs.inBounds before.nextVar = true)
    (hrb : Compiler.Bounded before.nextVar result)
    (hj : ∀ tJ, tJoinOpt = some tJ → tJ.inBounds before.nextVar = true)
    (hremB : remaining.inBounds before.nextVar = true)
    (hrem1 : remaining.denote initial = 1)
    {sScrut sVal : MutSourceValue F}
    (hdecScrut : (scrutinee.map (ArithExpr.denote initial)).decode program.enums =
      some (mapDualAddress heapAddr ramAddr sScrut))
    (hdecRes : (result.map (ArithExpr.denote initial)).decode program.enums =
      some (mapDualAddress heapAddr ramAddr sVal))
    {sLocals : MutEnvironment F Nat}
    (hdecLoc : Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment locals initial) (mapDualEnv heapAddr ramAddr sLocals))
    {binds : MutEnvironment F Nat} {body : MutExpr F}
    (hsel : selectArm sScrut arms = some (binds, body))
    {heap' : MutHeap F} {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    (htStart : isMutable = true → scrutTs.denote initial = (tStart : F))
    (htJoin : ∀ tJ, tJoinOpt = some tJ → tJ.denote initial = (tEnd : F))
    (htJoinMut : ∀ tJ, tJoinOpt = some tJ → isMutable = true)
    (hbranchIH :
      ∀ {loc : Compiler.Locals F} {en cur : ArithExpr F} {res : Compiler.Lowered F}
        {b0 a0 : Compiler.BuildState F} {init : Var → F},
        Compiler.lowerExpr program function isMutable loc en cur body b0 = .ok (res, a0) →
        b0.WellFormed →
        b0.Valid (buildWireROM program.enums heapAddr ramAddr finalHeap)
          (pureCallPred system (buildWireROM program.enums heapAddr ramAddr finalHeap))
          (fun _ => True) (fun _ => True) init →
        Compiler.LocalsBounded b0.nextVar loc →
        en.inBounds b0.nextVar = true →
        cur.inBounds b0.nextVar = true →
        en.denote init = 1 →
        Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment loc init) (mapDualEnv heapAddr ramAddr (binds ++ sLocals)) →
        (isMutable = true → cur.denote init = (tStart : F)) →
        ∃ a, Compiler.Extension (buildWireROM program.enums heapAddr ramAddr finalHeap)
          (pureCallPred system (buildWireROM program.enums heapAddr ramAddr finalHeap))
          (fun _ => True) (fun _ => True) b0 a0 init a ∧
          Compiler.Bounded a0.nextVar res.value ∧
          res.nextTs.inBounds a0.nextVar = true ∧
          (res.value.map (ArithExpr.denote a)).decode program.enums =
            some (mapDualAddress heapAddr ramAddr sVal) ∧
          (isMutable = true → res.nextTs.denote a = (tEnd : F)) ∧
          ActiveEventsBounded a0.nextVar a res.events ∧
          Nonempty (ExprTrace system (buildWireROM program.enums heapAddr ramAddr finalHeap)
            heapAddr ramAddr finalRam a res.events ram ram' tStart tEnd rts rts') ∧
          heap'.WellFormed program.enums ∧
          ram'.WellFormed program.enums) :
    let rom := buildWireROM program.enums heapAddr ramAddr finalHeap
    ∃ a, Compiler.Extension rom (pureCallPred system rom) (fun _ => True) (fun _ => True)
        before after initial a ∧
      (∀ s ∈ armInfo.map Prod.fst, s.inBounds after.nextVar = true) ∧
      ((armInfo.map Prod.fst).map (ArithExpr.denote a)).Pairwise (fun x y => x * y = 0) ∧
      ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 ∧
      ActiveArmsBounded after.nextVar a armInfo ∧
      Nonempty (ExprTrace system rom heapAddr ramAddr finalRam a [.choice armInfo]
        ram ram' tStart tEnd rts rts') ∧
      heap'.WellFormed program.enums ∧
      ram'.WellFormed program.enums := by
  intro rom
  obtain ⟨hcheck, htags, _, _, _, _, _, _⟩ := compile_stages compiled
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  induction arms generalizing remaining armInfo before initial with
  | nil => simp [selectArm] at hsel
  | cons arm rest ih =>
      rcases arm with ⟨pat, armBody⟩
      simp only [Compiler.lowerArms] at hlower
      obtain ⟨⟨test, patBinds⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp hlower
      obtain ⟨selVar, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨bRes, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
      obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
      obtain ⟨a1, e1, tb1, lb1⟩ := Compiler.lowerPattern_complete h1 hwf hv hsb
      have hpat := (Compiler.lowerPattern_sound hdecls htags h1 e1.valid.constraints).2 _
        (e1.decoded_value hsb hdecScrut)
      cases hm : pat.bindings sScrut with
      | some sBinds =>
          simp only [selectArm, hm, Option.some.injEq, Prod.mk.injEq] at hsel
          rcases hsel with ⟨rfl, rfl⟩
          have hmW := (mapDualAddress_pattern_bindings heapAddr ramAddr pat sScrut).1 sBinds hm
          obtain ⟨hdecBinds, ht1⟩ : Compiler.DecodesEnvironment program.enums
              (Compiler.localsEnvironment patBinds a1) (mapDualEnv heapAddr ramAddr sBinds) ∧
              test.denote a1 = 1 := by
            rcases hpat with ⟨vs, hmw', h1', hd'⟩ | ⟨hnone, _⟩
            · rw [hmW] at hmw'; cases hmw'; exact ⟨hd', h1'⟩
            · rw [hmW] at hnone; cases hnone
          obtain ⟨a2, e2, bsel, hsel1⟩ := Compiler.fresh_complete h2 e1.layout e1.valid 1
          have e12 := e1.trans e2
          have bselE : (ArithExpr.var selVar : ArithExpr F).inBounds s2.nextVar = true := by
            simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bsel
          have e3 := Compiler.boolean_complete h3 e2.layout e2.valid bselE (Or.inr hsel1)
          have e13 := e12.trans e3
          have e4 := Compiler.constrain_complete h4 e3.layout e3.valid (by
            simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
              lt_of_lt_of_le bsel e3.increase, e13.bound hremB, (e2.trans e3).bound tb1])
            (by change a2 selVar - remaining.denote a2 * test.denote a2 = 0
                rw [hsel1, (e13.polynomial hremB).trans hrem1,
                  ((e2.trans e3).polynomial tb1).trans ht1]; simp)
          have e14 := e13.trans e4
          have e24 := (e2.trans e3).trans e4
          have hdecLoc' : Compiler.DecodesEnvironment program.enums
              (Compiler.localsEnvironment (patBinds ++ locals) a2)
              (mapDualEnv heapAddr ramAddr (sBinds ++ sLocals)) := by
            rw [Compiler.localsEnvironment_append, mapDualEnv_append]
            exact Compiler.forall₂_append (e24.environment lb1 hdecBinds) (e14.environment hlb hdecLoc)
          obtain ⟨a5, e5, bv5, bt5, hdec5, hts5, hEvB5, ⟨tr5⟩, hHW2, hRW2⟩ :=
            hbranchIH h5 e4.layout e4.valid
              (Compiler.localsBounded_append.mpr ⟨lb1.mono e24.increase, hlb.mono e14.increase⟩)
              ((e3.trans e4).bound bselE) (e14.bound ht) hsel1 hdecLoc'
              (fun hmut => (e14.polynomial ht).trans (htStart hmut))
          have e15 := e14.trans e5
          have e35 := (e3.trans e4).trans e5
          have hsel1_5 : a5 selVar = 1 :=
            (e5.agree selVar (lt_of_lt_of_le bsel (e3.trans e4).increase)).trans hsel1
          have e6 := Compiler.constrainValue_decoded_complete hdecls h6 e5.layout e5.valid
            (e35.bound bselE) (hrb.mono e15.increase) bv5 (e15.decoded_value hrb hdecRes) hdec5
          have e16 := e15.trans e6
          have e36 := e35.trans e6
          have hstep : ∃ s7, Compiler.Extension rom (pureCallPred system rom) (fun _ => True)
              (fun _ => True) s6 s7 a5 a5 ∧
              (if pat.irrefutable program.enums = true then
                  pure [(.var selVar, bRes.events)]
               else do
                  let restInfo ← Compiler.lowerArms program function isMutable locals scrutinee
                    scrutTs result tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
                  pure ((.var selVar, bRes.events) :: restInfo) : Compiler.Build F _) s7 =
                .ok (armInfo, after) := by
            cases hopt : tJoinOpt with
            | none =>
                rw [hopt] at r6
                exact ⟨s6, .refl e6.layout e6.valid, by simpa [hopt] using r6⟩
            | some tJoin =>
                rw [hopt] at r6
                obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                cases isMutable with
                | true =>
                    have e7 := Compiler.guarded_complete h7 e6.layout e6.valid (e36.bound bselE) (by
                      simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e16.bound (hj tJoin hopt), e6.bound bt5])
                      (Or.inr (by
                        change tJoin.denote a5 - bRes.nextTs.denote a5 = 0
                        rw [(e16.polynomial (hj tJoin hopt)).trans (htJoin tJoin hopt),
                          hts5 rfl, sub_self]))
                    exact ⟨s7, e7, by simpa [hopt] using r7⟩
                | false =>
                    exact (Bool.false_ne_true (htJoinMut tJoin hopt)).elim
          obtain ⟨s7, e7, r7⟩ := hstep
          have e17 := e16.trans e7
          have e37 := e36.trans e7
          have e57 := e6.trans e7
          split at r7
          · obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r7
            have hEvB7 := (ActiveEventsBounded.mono_agree e57.increase e57.agree hEvB5).1
            have hselDen : (ArithExpr.var selVar).denote a5 = 1 := hsel1_5
            have htrChoice : ExprTrace system rom heapAddr ramAddr finalRam a5
                [.choice [(.var selVar, bRes.events)]] ram ram' tStart tEnd rts rts' :=
              tr5.of_events_eq
                (by simp [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf,
                  MutEvent.activeEventsArms, hselDen])
                (by simp [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf,
                  MutEvent.activeRamOpsArms, hselDen])
                (by simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf,
                  MutEvent.activeSliceInitsArms, hselDen])
            refine ⟨a5, e17, by simpa using e37.bound bselE, by simp,
              by simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hsel1_5], ?_,
              ⟨htrChoice⟩, hHW2, hRW2⟩
            simp only [ActiveArmsBounded]
            exact ⟨e37.bound bselE, fun _ => hEvB7, trivial⟩
          · obtain ⟨tailInfo, s8, h8, fin⟩ := Compiler.bind_ok.mp r7
            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
            have hrem'B : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s7.nextVar = true := by
              simp [Scalar.Circuit.ArithExpr.inBounds,
                e17.bound hremB, (e24.trans (e5.trans e57)).bound tb1]
            have hrem'0 : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a5 = 0 := by
              change remaining.denote a5 * (1 - test.denote a5) = 0
              rw [((e24.trans (e5.trans e57)).polynomial tb1).trans ht1, sub_self, mul_zero]
            obtain ⟨a8, e8, bTail, zTail⟩ := Compiler.lowerArms_inactive h8 e7.layout e7.valid
              (hlb.mono e17.increase) (hsb.mono e17.increase) (e17.bound ht)
              (hrb.mono e17.increase) (fun tJ h => e17.bound (hj tJ h)) hrem'B hrem'0
            have hsel1_8 : a8 selVar = 1 :=
              (e8.agree selVar (lt_of_lt_of_le bsel e37.increase)).trans hsel1_5
            have e58 := e57.trans e8
            have hm58 := ActiveEventsBounded.mono_agree e58.increase e58.agree hEvB5
            have hTailZero := activeStepsArms_zero zTail
            have hselDen : (ArithExpr.var selVar).denote a8 = 1 := hsel1_8
            have htrChoice : ExprTrace system rom heapAddr ramAddr finalRam a8
                [.choice ((.var selVar, bRes.events) :: tailInfo)] ram ram' tStart tEnd rts rts' :=
              tr5.of_events_eq
                (by simp only [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf,
                  MutEvent.activeEventsArms, MutEvent.activeEvents_nil, hselDen, ↓reduceIte,
                  hTailZero.1, List.append_nil]; exact hm58.2.1)
                (by simp [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf,
                  MutEvent.activeRamOpsArms, hselDen, hTailZero.2.1, hm58.2.2.1])
                (by simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf,
                  MutEvent.activeSliceInitsArms, hselDen, hTailZero.2.2, hm58.2.2.2])
            refine ⟨a8, e17.trans e8, ?_, ?_, ?_, ?_, ⟨htrChoice⟩, hHW2, hRW2⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact (e37.trans e8).bound bselE
              · exact bTail s hs
            · simp only [List.map_cons, List.pairwise_cons]
              refine ⟨fun y hy => ?_, ?_⟩
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
                change a8 selVar * s.denote a8 = 0
                rw [zTail s hs, mul_zero]
              · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
                  have h0 : ∀ x ∈ (tailInfo.map Prod.fst).map (ArithExpr.denote a8), x = 0 := by
                    intro x hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact zTail s hs
                  rw [h0 _ (List.getElem_mem hi), zero_mul]
            · simp only [List.map_cons, List.sum_cons, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hsel1_8]
              have htail0 : ((tailInfo.map Prod.fst).map (ArithExpr.denote a8)).sum = 0 :=
                List.sum_eq_zero fun x hx => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact zTail s hs
              rw [htail0, add_zero]
            · simp only [ActiveArmsBounded]
              exact ⟨(e37.trans e8).bound bselE, fun _ => hm58.1, activeArmsBounded_zero bTail zTail⟩
      | none =>
          simp only [selectArm, hm] at hsel
          have hmW := (mapDualAddress_pattern_bindings heapAddr ramAddr pat sScrut).2 hm
          have ht0 : test.denote a1 = 0 := by
            rcases hpat with ⟨_, hsome, _, _⟩ | ⟨_, h0⟩
            · rw [hmW] at hsome; cases hsome
            · exact h0
          obtain ⟨a2, e2, bsel, hsel0⟩ := Compiler.fresh_complete h2 e1.layout e1.valid 0
          have e12 := e1.trans e2
          have bselE : (ArithExpr.var selVar : ArithExpr F).inBounds s2.nextVar = true := by
            simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bsel
          have e3 := Compiler.boolean_complete h3 e2.layout e2.valid bselE (Or.inl hsel0)
          have e13 := e12.trans e3
          have e4 := Compiler.constrain_complete h4 e3.layout e3.valid (by
            simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
              lt_of_lt_of_le bsel e3.increase, e13.bound hremB, (e2.trans e3).bound tb1])
            (by change a2 selVar - remaining.denote a2 * test.denote a2 = 0
                rw [hsel0, ((e2.trans e3).polynomial tb1).trans ht0]; simp)
          have e14 := e13.trans e4
          have e24 := (e2.trans e3).trans e4
          obtain ⟨a5, e5, bv5, bt5⟩ := Compiler.lowerExpr_inactive h5 e4.layout e4.valid
            (Compiler.localsBounded_append.mpr ⟨lb1.mono e24.increase, hlb.mono e14.increase⟩)
            ((e3.trans e4).bound bselE) (e14.bound ht) hsel0
          have e15 := e14.trans e5
          have e35 := (e3.trans e4).trans e5
          have hsel0_5 : a5 selVar = 0 :=
            (e5.agree selVar (lt_of_lt_of_le bsel (e3.trans e4).increase)).trans hsel0
          have e6 := Compiler.constrainValue_complete h6 e5.layout e5.valid (e35.bound bselE)
            (hrb.mono e15.increase) bv5 (Or.inl hsel0_5)
          have e16 := e15.trans e6
          have e36 := e35.trans e6
          have hstep : ∃ s7, Compiler.Extension rom (pureCallPred system rom) (fun _ => True)
              (fun _ => True) s6 s7 a5 a5 ∧
              (if pat.irrefutable program.enums = true then
                  pure [(.var selVar, bRes.events)]
               else do
                  let restInfo ← Compiler.lowerArms program function isMutable locals scrutinee
                    scrutTs result tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
                  pure ((.var selVar, bRes.events) :: restInfo) : Compiler.Build F _) s7 =
                .ok (armInfo, after) := by
            cases hopt : tJoinOpt with
            | none =>
                rw [hopt] at r6
                exact ⟨s6, .refl e6.layout e6.valid, by simpa [hopt] using r6⟩
            | some tJoin =>
                rw [hopt] at r6
                obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                have e7 := Compiler.guarded_complete h7 e6.layout e6.valid (e36.bound bselE) (by
                  simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                    e16.bound (hj tJoin hopt), e6.bound bt5]) (Or.inl hsel0_5)
                exact ⟨s7, e7, by simpa [hopt] using r7⟩
          obtain ⟨s7, e7, r7⟩ := hstep
          have e17 := e16.trans e7
          have e37 := e36.trans e7
          split at r7
          · rename_i hirref
            have h1' := Compiler.lowerPattern_irrefutable hdecls htags h1 hirref
              e1.valid.constraints (e1.decoded_value hsb hdecScrut)
            exact (zero_ne_one (ht0.symm.trans h1')).elim
          · obtain ⟨tailInfo, s8, h8, fin⟩ := Compiler.bind_ok.mp r7
            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
            have hrem'B : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s7.nextVar = true := by
              simp [Scalar.Circuit.ArithExpr.inBounds,
                e17.bound hremB, (e24.trans (e5.trans (e6.trans e7))).bound tb1]
            have hrem'1 : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a5 = 1 := by
              change remaining.denote a5 * (1 - test.denote a5) = 1
              rw [(e17.polynomial hremB).trans hrem1,
                ((e24.trans (e5.trans (e6.trans e7))).polynomial tb1).trans ht0]
              simp
            obtain ⟨a8, e8, bTail, exTail, sumTail, hArmsB8, ⟨trTail⟩, hHW2, hRW2⟩ :=
              ih h8 e7.layout e7.valid
                (hlb.mono e17.increase) (hsb.mono e17.increase) (e17.bound ht)
                (hrb.mono e17.increase) (fun tJ h => e17.bound (hj tJ h)) hrem'B hrem'1
                (e17.decoded_value hsb hdecScrut) (e17.decoded_value hrb hdecRes)
                (e17.environment hlb hdecLoc) hsel
                (fun hmut => (e17.polynomial ht).trans (htStart hmut))
                (fun tJ h => (e17.polynomial (hj tJ h)).trans (htJoin tJ h))
            have hsel0_8 : a8 selVar = 0 :=
              (e8.agree selVar (lt_of_lt_of_le bsel e37.increase)).trans hsel0_5
            have hselDen0 : (ArithExpr.var selVar).denote a8 = 0 := hsel0_8
            have htrChoice : ExprTrace system rom heapAddr ramAddr finalRam a8
                [.choice ((.var selVar, bRes.events) :: tailInfo)] ram ram' tStart tEnd rts rts' :=
              trTail.of_events_eq
                (by simp [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf,
                  MutEvent.activeEventsArms, hselDen0])
                (by simp [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf,
                  MutEvent.activeRamOpsArms, hselDen0])
                (by simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf,
                  MutEvent.activeSliceInitsArms, hselDen0])
            refine ⟨a8, e17.trans e8, ?_, ?_, ?_, ?_, ⟨htrChoice⟩, hHW2, hRW2⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact (e37.trans e8).bound bselE
              · exact bTail s hs
            · simp only [List.map_cons, List.pairwise_cons]
              exact ⟨fun y _ => by
                change a8 selVar * y = 0; rw [hsel0_8, zero_mul], exTail⟩
            · simp only [List.map_cons, List.sum_cons, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hsel0_8, sumTail, zero_add]
            · simp only [ActiveArmsBounded]
              exact ⟨(e37.trans e8).bound bselE,
                fun h1 => (zero_ne_one (hselDen0.symm.trans h1)).elim, hArmsB8⟩

/-- Unified trace-collecting witness completeness across all expressions, argument lists,
pure function/map calls, and mutable function calls (including `MutSlice<T>`). -/
private theorem fullTimed_trace_complete [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F} {finalRam : MutRam F}
    (hSmall : OfflineRam.SmallCast F sliceBound)
    (hHeapInj : ∀ i < finalHeap.length, ∀ j < finalHeap.length, heapAddr i = heapAddr j → i = j)
    (hRamInj : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth program.enums finalRam i = ramCellWidth program.enums finalRam j →
      ramAddr i = ramAddr j → i = j)
    (hRamContig : ∀ target base len,
      (∀ k < len, (finalRam[base + k]?).map MutValue.type = some target) →
      ∀ k < len, ramAddr (base + k) = ramAddr base + (k : F))
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {tStart tEnd : Nat} {rts rts' : List Nat} {result : MutSourceValue F}
    (heval : FullTimedFn program name args before tStart rts result after tEnd rts') :
    let rom := buildWireROM program.enums heapAddr ramAddr finalHeap
    before.1.WellFormed program.enums →
    before.2.WellFormed program.enums →
    (∀ v ∈ args, ValueSlicesValid before.2 v) →
    HeapSlicesValid before.2 before.1 →
    RamSlicesValid before.2 before.2 →
    after.1 <+: finalHeap →
    MutRam.TypePreserving after.2 finalRam →
    (∀ v ∈ args, MutPtrsTyped finalRam v) →
    (∀ v ∈ before.1, MutPtrsTyped finalRam v) →
    (∀ v ∈ before.2, MutPtrsTyped finalRam v) →
    tEnd ≤ 2 ^ 48 →
    match (program.findSignature? name).map (·.isMutable) with
    | some false =>
        ∀ wArgs wRes,
          Compiler.DecodesValues program.enums wArgs (args.map (mapDualAddress heapAddr ramAddr)) →
          wRes.decode program.enums = some (mapDualAddress heapAddr ramAddr result) →
          HasPureDerivation system rom ⟨name, wArgs, wRes, none⟩
    | some true =>
        rts.length = before.2.length →
        (∀ x ∈ rts, x < tStart) →
        ∀ wArgs wRes,
          Compiler.DecodesValues program.enums wArgs (args.map (mapDualAddress heapAddr ramAddr)) →
          wRes.decode program.enums = some (mapDualAddress heapAddr ramAddr result) →
          Nonempty (MutFnTrace system rom heapAddr ramAddr finalRam
            ⟨(name, wArgs, wRes), (tStart : F), (tEnd : F)⟩ before.2 after.2 tStart tEnd rts rts')
    | none => True := by
  intro rom
  obtain ⟨hcheck, htags, _, _, henums, _, _, _⟩ := compile_stages compiled
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  have hRamInjSys : ∀ i < finalRam.length, ∀ j < finalRam.length,
      ramCellWidth system.enums finalRam i = ramCellWidth system.enums finalRam j →
      ramAddr i = ramAddr j → i = j := henums ▸ hRamInj
  refine FullTimedFn.rec
    (motive_1 := fun sLocals expr before tStart rts sVal after tEnd rts' _ =>
      ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
        {enable curTs : ArithExpr F} {res : Compiler.Lowered F}
        {b0 a0 : Compiler.BuildState F} {init : Var → F},
        Compiler.lowerExpr program function isMutable locals enable curTs expr b0 = .ok (res, a0) →
        b0.WellFormed →
        b0.Valid rom (pureCallPred system rom) (fun _ => True) (fun _ => True) init →
        Compiler.LocalsBounded b0.nextVar locals →
        enable.inBounds b0.nextVar = true →
        curTs.inBounds b0.nextVar = true →
        enable.denote init = 1 →
        Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment locals init) (mapDualEnv heapAddr ramAddr sLocals) →
        before.1.WellFormed program.enums →
        before.2.WellFormed program.enums →
        EnvSlicesValid before.2 sLocals →
        HeapSlicesValid before.2 before.1 →
        RamSlicesValid before.2 before.2 →
        after.1 <+: finalHeap →
        MutRam.TypePreserving after.2 finalRam →
        (∀ p ∈ sLocals, MutPtrsTyped finalRam p.2) →
        (∀ v ∈ before.1, MutPtrsTyped finalRam v) →
        (∀ v ∈ before.2, MutPtrsTyped finalRam v) →
        (isMutable = true → curTs.denote init = (tStart : F) ∧
          rts.length = before.2.length ∧ ∀ x ∈ rts, x < tStart) →
        tEnd ≤ 2 ^ 48 →
        ∃ a, Compiler.Extension rom (pureCallPred system rom) (fun _ => True) (fun _ => True)
            b0 a0 init a ∧
          Compiler.Bounded a0.nextVar res.value ∧
          res.nextTs.inBounds a0.nextVar = true ∧
          (res.value.map (ArithExpr.denote a)).decode program.enums =
            some (mapDualAddress heapAddr ramAddr sVal) ∧
          (isMutable = true → res.nextTs.denote a = (tEnd : F)) ∧
          ActiveEventsBounded a0.nextVar a res.events ∧
          Nonempty (ExprTrace system rom heapAddr ramAddr finalRam a res.events
            before.2 after.2 tStart tEnd rts rts') ∧
          after.1.WellFormed program.enums ∧
          after.2.WellFormed program.enums)
    (motive_2 := fun sLocals args before tStart rts sVals after tEnd rts' _ =>
      ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
        {enable curTs : ArithExpr F} {vals : List (Compiler.Symbolic F)}
        {nextTs : ArithExpr F} {evs : List (MutEvent F)}
        {b0 a0 : Compiler.BuildState F} {init : Var → F},
        Compiler.lowerArgs program function isMutable locals enable curTs args b0 =
          .ok ((vals, nextTs, evs), a0) →
        b0.WellFormed →
        b0.Valid rom (pureCallPred system rom) (fun _ => True) (fun _ => True) init →
        Compiler.LocalsBounded b0.nextVar locals →
        enable.inBounds b0.nextVar = true →
        curTs.inBounds b0.nextVar = true →
        enable.denote init = 1 →
        Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment locals init) (mapDualEnv heapAddr ramAddr sLocals) →
        before.1.WellFormed program.enums →
        before.2.WellFormed program.enums →
        EnvSlicesValid before.2 sLocals →
        HeapSlicesValid before.2 before.1 →
        RamSlicesValid before.2 before.2 →
        after.1 <+: finalHeap →
        MutRam.TypePreserving after.2 finalRam →
        (∀ p ∈ sLocals, MutPtrsTyped finalRam p.2) →
        (∀ v ∈ before.1, MutPtrsTyped finalRam v) →
        (∀ v ∈ before.2, MutPtrsTyped finalRam v) →
        (isMutable = true → curTs.denote init = (tStart : F) ∧
          rts.length = before.2.length ∧ ∀ x ∈ rts, x < tStart) →
        tEnd ≤ 2 ^ 48 →
        ∃ a, Compiler.Extension rom (pureCallPred system rom) (fun _ => True) (fun _ => True)
            b0 a0 init a ∧
          (∀ v ∈ vals, Compiler.Bounded a0.nextVar v) ∧
          nextTs.inBounds a0.nextVar = true ∧
          Compiler.DecodesValues program.enums
            (vals.map (MutWireValue.map (ArithExpr.denote a)))
            (sVals.map (mapDualAddress heapAddr ramAddr)) ∧
          (isMutable = true → nextTs.denote a = (tEnd : F)) ∧
          ActiveEventsBounded a0.nextVar a evs ∧
          Nonempty (ExprTrace system rom heapAddr ramAddr finalRam a evs
            before.2 after.2 tStart tEnd rts rts') ∧
          after.1.WellFormed program.enums ∧
          after.2.WellFormed program.enums)
    (motive_3 := fun fnName fnArgs b t0 r0 res a t1 r1 _ =>
      b.1.WellFormed program.enums →
      b.2.WellFormed program.enums →
      (∀ v ∈ fnArgs, ValueSlicesValid b.2 v) →
      HeapSlicesValid b.2 b.1 →
      RamSlicesValid b.2 b.2 →
      a.1 <+: finalHeap →
      MutRam.TypePreserving a.2 finalRam →
      (∀ v ∈ fnArgs, MutPtrsTyped finalRam v) →
      (∀ v ∈ b.1, MutPtrsTyped finalRam v) →
      (∀ v ∈ b.2, MutPtrsTyped finalRam v) →
      t1 ≤ 2 ^ 48 →
      match (program.findSignature? fnName).map (·.isMutable) with
      | some false =>
          ∀ wArgs wRes,
            Compiler.DecodesValues program.enums wArgs (fnArgs.map (mapDualAddress heapAddr ramAddr)) →
            wRes.decode program.enums = some (mapDualAddress heapAddr ramAddr res) →
            HasPureDerivation system rom ⟨fnName, wArgs, wRes, none⟩
      | some true =>
          r0.length = b.2.length →
          (∀ x ∈ r0, x < t0) →
          ∀ wArgs wRes,
            Compiler.DecodesValues program.enums wArgs (fnArgs.map (mapDualAddress heapAddr ramAddr)) →
            wRes.decode program.enums = some (mapDualAddress heapAddr ramAddr res) →
            Nonempty (MutFnTrace system rom heapAddr ramAddr finalRam
              ⟨(fnName, wArgs, wRes), (t0 : F), (t1 : F)⟩ b.2 a.2 t0 t1 r0 r1)
      | none => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ heval
  · -- literal
    intro locals value store t rts function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW _ _ _ _ _ _ _ _ htS _
    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [Compiler.lowerExpr] using hlow)
    exact ⟨init, .refl hwf hv, Compiler.bounded_field.mpr rfl, ht,
      by simpa [mapDualAddress, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
        Compiler.decode_field program.enums value,
      fun hm => (htS hm).1, by simp [ActiveEventsBounded], ⟨.empty⟩, hHW, hRW⟩
  · -- var
    intro name value locals store t rts hlookup function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW _ _ _ _ _ _ _ _ htS _
    cases hf : cLoc.find? (·.1 == name) with
    | none => simp [Compiler.lowerExpr, hf] at hlow
    | some pair =>
        rcases pair with ⟨key, val⟩
        have hkey : key = name := by simpa using List.find?_some hf
        subst key
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp
          (by simpa only [Compiler.lowerExpr, hf] using hlow)
        obtain ⟨wFound, hwFind, hwDec⟩ :=
          Compiler.DecodesEnvironment.find hdecLoc name (Compiler.localsEnvironment_find hf)
        have hmapF := mapDualEnv_find heapAddr ramAddr hlookup
        have hwEq : wFound = mapDualAddress heapAddr ramAddr value :=
          (Prod.mk.inj (Option.some.inj (hwFind.symm.trans hmapF))).2
        exact ⟨init, .refl hwf hv, hlb _ (List.mem_of_find?_eq_some hf), ht,
          hwEq ▸ hwDec, fun hm => (htS hm).1, by simp [ActiveEventsBounded], ⟨.empty⟩, hHW, hRW⟩
  · -- tuple
    intro locals exprs before t rts values after t' rts' _ ihArgs
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨⟨vals, ts', evs⟩, _, hargs, fin⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
    obtain ⟨a, ext, bs, bt, hdec, hts', hEvB, htr, hHW', hRW'⟩ :=
      ihArgs hargs hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    exact ⟨a, ext, Compiler.bounded_tuple.mpr bs, bt,
      by simpa only [Compiler.MutWireValue.map_tuple, mapDualAddress] using
        Compiler.decode_tuple hdecls htags hdec, hts', hEvB, htr, hHW', hRW'⟩
  · -- construct
    intro locals exprs before t rts values after t' rts' cname ctor _ ihArgs
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    cases hf : program.enums.findEnum? cname with
    | none => simp [Compiler.lowerExpr, hf] at hlow
    | some defn =>
        cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
        | none => simp [Compiler.lowerExpr, hf, hi] at hlow
        | some constructor =>
            have hctorName : constructor.name = ctor := by
              simpa using List.findIdx_of_getElem?_eq_some hi
            simp only [Compiler.lowerExpr, hf, hi] at hlow
            obtain ⟨⟨vals, ts', evs⟩, _, hargs, r1⟩ := Compiler.bind_ok.mp hlow
            split at r1
            · simp at r1
            · rename_i htys
              have htys' : vals.map MutWireValue.type = constructor.fields := by simpa using htys
              obtain ⟨layout, _, hl, r2⟩ := Compiler.bind_ok.mp r1
              obtain ⟨hlay, rfl⟩ := Compiler.getLayout_eq hl
              split at r2
              · simp at r2
              · obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r2
                obtain ⟨a, ext, bs, bt, hdec, hts', hEvB, htr, hHW', hRW'⟩ :=
                  ihArgs hargs hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                    hHSub hRPres hLP hHP hRP htS htB
                have hdecCon := Compiler.decode_construct hdecls htags hf hi hdec
                  (by simpa [List.map_map, Function.comp_def] using htys') hlay
                have hmapWire :
                    (MutWireValue.mk (.enum cname)
                      (MutLayout.enumWords defn.constructors.length
                        (.const ((defn.constructors.findIdx (·.name == ctor) : Nat) : F))
                        (vals.flatMap MutWireValue.words ++
                          List.replicate (layout.width -
                            MutLayout.tagWidth defn.constructors.length -
                            (vals.flatMap MutWireValue.words).length) (.const 0)))).map
                      (ArithExpr.denote a) =
                    MutWireValue.mk (.enum cname)
                      (MutLayout.enumWords defn.constructors.length
                        ((defn.constructors.findIdx (·.name == ctor) : Nat) : F)
                        ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                          MutWireValue.words ++
                          List.replicate (layout.width -
                            MutLayout.tagWidth defn.constructors.length -
                            ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                              MutWireValue.words).length) 0)) := by
                  have hflat : (vals.flatMap MutWireValue.words).map (ArithExpr.denote a) =
                      (vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                        MutWireValue.words := by
                    simp [List.map_flatMap, List.flatMap_map]
                  have hflatLen :
                      ((vals.map (MutWireValue.map (ArithExpr.denote a))).flatMap
                        MutWireValue.words).length =
                      (vals.flatMap MutWireValue.words).length := by
                    rw [← hflat, List.length_map]
                  simp only [MutWireValue.map, Compiler.enumWords_map, List.map_append,
                    List.map_replicate, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                    hflat, hflatLen]
                rw [hctorName] at hdecCon
                refine ⟨a, ext, ?_, bt,
                  by simp only [mapDualAddress]; rw [hmapWire]; exact hdecCon,
                  hts', hEvB, htr, hHW', hRW'⟩
                unfold Compiler.Bounded
                refine Compiler.enumWords_all _ _ _ rfl ?_
                intro p hp
                rcases List.mem_append.mp hp with hp | hp
                · obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                  exact bs w hw p hpw
                · have h0 := List.eq_of_mem_replicate hp; subst p; rfl
  · -- project
    intro locals expr before t rts input after t' rts' idx sVal _ hproj ihE
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨v, _, he', r1⟩ := Compiler.bind_ok.mp hlow
    rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
    cases ty with
    | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
    | tuple tys =>
        dsimp only at r1
        obtain ⟨items, _, hs, r2⟩ := Compiler.bind_ok.mp r1
        obtain ⟨rfl, _, _, _⟩ := Compiler.splitValues_spec hs
        cases hp : items[idx]? with
        | none => simp [hp] at r2
        | some proj =>
            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [hp] using r2)
            obtain ⟨a, ext, bv, bt, hdec, hts', hEvB, htr, hHW', hRW'⟩ :=
              ihE he' hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                hHSub hRPres hLP hHP hRP htS htB
            obtain ⟨wVals, hwTup, hdecItems⟩ := Compiler.splitValues_decode hdecls hs hdec
            obtain ⟨wItem, hwAt, hwDec⟩ := Compiler.DecodesValues.getElem hdecItems
              (i := idx) (w := proj.map (ArithExpr.denote a)) (by simp [List.getElem?_map, hp])
            obtain ⟨sVals, rfl, hget⟩ := projectValue_ok hproj
            simp only [mapDualAddress, MutValue.tuple.injEq] at hwTup
            have hwSame : wItem = mapDualAddress heapAddr ramAddr sVal := by
              rw [← hwTup, List.getElem?_map, hget] at hwAt
              exact (Option.some.inj hwAt).symm
            exact ⟨a, ext, Compiler.splitValues_bounded hs bv proj (List.mem_of_getElem? hp),
              bt, hwSame ▸ hwDec, hts', hEvB, htr, hHW', hRW'⟩
  · -- letValue
    intro locals expr before t rts input mid tm rtsm sBinds rest sVal after t' rts' pat
      hval hm hbody ihV ihB
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨⟨test, patBinds⟩, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
    obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
    obtain ⟨bRes, s4, h4, fin⟩ := Compiler.bind_ok.mp r3
    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
    have hvm := hval.mono
    have hbm := hbody.mono
    have hMidPres := hbm.2.2.trans hRPres
    obtain ⟨hTP1, hV1S, hHeap1S, hRam1S⟩ :=
      exactEvalExpr_preserves_slicesValid hval.toExact hEnvS hHeapS hRamS
    obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
      ihV h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
        (hbm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hbm.1.trans htB)
    obtain ⟨hInP, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hval.toExact hLP hHP hRP hMidPres
    obtain ⟨a2, e2, tb2, lb2⟩ := Compiler.lowerPattern_complete h2 e1.layout e1.valid bv1
    have e12 := e1.trans e2
    have hdec1_2 := e2.decoded_value bv1 hdec1
    have hpat := (Compiler.lowerPattern_sound hdecls htags h2 e2.valid.constraints).2 _ hdec1_2
    have hmW := (mapDualAddress_pattern_bindings heapAddr ramAddr pat input).1 sBinds hm
    obtain ⟨hdecBinds, ht1⟩ : Compiler.DecodesEnvironment program.enums
        (Compiler.localsEnvironment patBinds a2) (mapDualEnv heapAddr ramAddr sBinds) ∧
        test.denote a2 = 1 := by
      rcases hpat with ⟨vs, hmw', h1', hd'⟩ | ⟨hnone, _⟩
      · rw [hmW] at hmw'; cases hmw'; exact ⟨hd', h1'⟩
      · rw [hmW] at hnone; cases hnone
    have e3 := Compiler.guarded_complete h3 e2.layout e2.valid (e12.bound he)
      (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using tb2)
      (Or.inr (by change test.denote a2 - 1 = 0; simp [ht1]))
    have e13 := e12.trans e3
    have hdecLoc' : Compiler.DecodesEnvironment program.enums
        (Compiler.localsEnvironment (patBinds ++ cLoc) a2)
        (mapDualEnv heapAddr ramAddr (sBinds ++ locals)) := by
      rw [Compiler.localsEnvironment_append, mapDualEnv_append]
      exact Compiler.forall₂_append hdecBinds (e12.environment hlb hdecLoc)
    have hBindsP := MutPtrsTyped.pattern_bindings hInP hm
    have hLocP' : ∀ p ∈ sBinds ++ locals, MutPtrsTyped finalRam p.2 := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact hBindsP p hp
      · exact hLP p hp
    have hEnvS' : EnvSlicesValid mid.2 (sBinds ++ locals) :=
      envSlicesValid_append.mpr ⟨ValueSlicesValid.pattern_bindings hV1S hm, hEnvS.mono hTP1⟩
    have htMid : isMutable = true → vRes.nextTs.denote a2 = (tm : F) ∧
        rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun hmut => by
      have ⟨hrl, hrlLt⟩ := hval.rts_inv (htS hmut).2.1 (htS hmut).2.2
      exact ⟨((e2.trans e3).polynomial bt1).trans (hts1 hmut), hrl, hrlLt⟩
    obtain ⟨a4, e4, bv4, bt4, hdec4, hts4, hEvB4, ⟨tr4⟩, hHW2, hRW2⟩ :=
      ihB h4 e3.layout e3.valid
        (Compiler.localsBounded_append.mpr ⟨lb2.mono e3.increase, hlb.mono e13.increase⟩)
        (e13.bound he) ((e2.trans e3).bound bt1) ((e13.polynomial he).trans hact)
        hdecLoc' hHW1 hRW1 hEnvS' hHeap1S hRam1S hHSub hRPres hLocP' hHmP hRmP htMid htB
    have e24 := (e2.trans e3).trans e4
    have hm1 := ActiveEventsBounded.mono_agree e24.increase e24.agree hEvB1
    have tr1' := tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2
    exact ⟨a4, e13.trans e4, bv4, bt4, hdec4, hts4,
      hm1.1.append hEvB4,
      ⟨tr1'.append tr4 hvm.1 hbm.1 hvm.2.2.1 hbm.2.2.1⟩, hHW2, hRW2⟩
  · -- store
    intro locals expr before t rts input midHeap midRam t' rts' _ ihV
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
    obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
    obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
    obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
    have hmidSub : midHeap <+: finalHeap := (List.prefix_append midHeap [input]).trans hHSub
    obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
      ihV h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
        hmidSub hRPres hLP hHP hRP htS htB
    obtain ⟨a2, e2, baddr, ha2⟩ :=
      Compiler.fresh_complete h2 e1.layout e1.valid (heapAddr midHeap.length)
    have e12 := e1.trans e2
    have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
      (Or.inr ((e12.polynomial he).trans hact))
    have e13 := e12.trans e3
    obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid
      (e13.bound he) (bv1.mono (e2.trans e3).increase)
      (Or.inr ⟨_, (e2.trans e3).decoded_value bv1 hdec1⟩)
    have e14 := e13.trans e4
    have e24 := (e2.trans e3).trans e4
    have ab : (ArithExpr.var addr : ArithExpr F).inBounds s2.nextVar = true := by
      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using baddr
    have haddr4 : a4 addr = heapAddr midHeap.length := ((e3.trans e4).polynomial ab).trans ha2
    have hdec4 := e24.decoded_value bv1 hdec1
    have hfinAt : finalHeap[midHeap.length]? = some input :=
      getElem?_of_prefix' hHSub (by simp)
    have hltFin : midHeap.length < finalHeap.length :=
      (List.getElem?_eq_some_iff.mp hfinAt).1
    have henc4 := decode_encode_roundtrip hdecls hdec4
    have hwMem : (heapAddr midHeap.length, vRes.value.map (ArithExpr.denote a4)) ∈ rom.entries :=
      buildWireROM_mem hltFin hfinAt henc4
    have e5 := Compiler.requireCell_complete h5 e4.layout e4.valid (e14.bound he)
      ((e3.trans e4).bound ab) (bv1.mono e24.increase) (fun _ => by
        change (a4 addr, vRes.value.map (ArithExpr.denote a4)) ∈ rom.entries
        rw [haddr4]; exact hwMem)
    obtain ⟨hwTy, hwWf, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
    have hcn := Compiler.layout_checkNames hlay
    have hinTy : input.type = vRes.value.type := by
      simpa [mapDualAddress_type] using hwTy
    have hinWf : input.wellFormed program.enums = true := by
      simpa [mapDualAddress_wellFormed] using hwWf
    have e25 := e24.trans e5
    have hm1 := ActiveEventsBounded.mono_agree e25.increase e25.agree hEvB1
    refine ⟨a4, e14.trans e5,
      by simpa only [Compiler.bounded_ptr] using ((e3.trans e4).trans e5).bound ab,
      e25.bound bt1, ?_,
      fun hmut => (e25.polynomial bt1).trans (hts1 hmut),
      hm1.1, ⟨tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2⟩,
      MutHeap.wellFormed_append_singleton hHW1 hinWf, hRW1⟩
    simp only [Compiler.MutWireValue.map_ptr, ArithExpr.denote,
      Scalar.Circuit.ArithExpr.denote, haddr4, mapDualAddress, hinTy]
    exact Compiler.decode_ptr hcn (heapAddr midHeap.length)
  · -- load
    intro locals expr before t rts input after t' rts' sVal _ hload ihP
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    obtain ⟨target, idx, rfl, hget, hsrcTy⟩ := loadValue_ok hload
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
    cases ty with
    | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
    | ptr target' =>
        cases ws with
        | nil => simp at r1
        | cons addr ws => cases ws with
          | cons => simp at r1
          | nil =>
              dsimp only at r1
              obtain ⟨resV, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
              obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
              obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
              obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
              obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
              obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                ihP h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                  hHSub hRPres hLP hHP hRP htS htB
              have hptrEq := Compiler.ptr_decoded_eq hdec1
              simp only [mapDualAddress] at hptrEq
              rcases MutValue.ptr.inj hptrEq with ⟨rfl, haddrEq⟩
              obtain ⟨layout, hlay, _, _⟩ := Compiler.freshValue_eq h2
              have hvalWf : sVal.wellFormed program.enums = true :=
                hHW1 sVal (List.mem_of_getElem? hget)
              obtain ⟨words, hencL⟩ := Compiler.mutLayout_encode_total
                (value := mapDualAddress heapAddr ramAddr sVal)
                (MutDeclarations.layout_describes hlay)
                (by simp [mapDualAddress_type, hsrcTy])
                (by simp [mapDualAddress_wellFormed, hvalWf])
              let wRom : MutWireValue F := ⟨target, words⟩
              have hencRom : (mapDualAddress heapAddr ramAddr sVal).encode program.enums = some wRom := by
                unfold MutValue.encode
                simp [mapDualAddress_wellFormed, hvalWf, mapDualAddress_type, hsrcTy,
                  hlay, Except.toOption, hencL, wRom]
              have hwDec : wRom.decode program.enums = some (mapDualAddress heapAddr ramAddr sVal) :=
                encode_decode_roundtrip htags hencRom
              have hfinAt := getElem?_of_prefix' hHSub hget
              have hltFin := (List.getElem?_eq_some_iff.mp hfinAt).1
              have hwMem : (heapAddr idx, wRom) ∈ rom.entries :=
                buildWireROM_mem hltFin hfinAt hencRom
              obtain ⟨a2, e2, bres, hassign⟩ := Compiler.freshValue_complete h2 e1.layout
                e1.valid wRom rfl (Compiler.decode_sized hdecls hwDec)
              have hresDec2 : ((resV.map ArithExpr.var).map (ArithExpr.denote a2)).decode
                  program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
                rw [symOfVars_denote', hassign]; exact hwDec
              have e12 := e1.trans e2
              have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
                (Or.inr ((e12.polynomial he).trans hact))
              have e13 := e12.trans e3
              obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid
                (e13.bound he) (bres.mono e3.increase) (Or.inr ⟨_, hresDec2⟩)
              have e14 := e13.trans e4
              have e24 := (e2.trans e3).trans e4
              have ab := bv1 addr (by simp)
              have houtEq : resV.map a4 = wRom := ((e3.trans e4).variables bres).trans hassign
              have e5 := Compiler.requireCell_complete h5 e4.layout e4.valid (e14.bound he)
                (e24.bound ab) (bres.mono (e3.trans e4).increase) (fun _ => by
                  rw [symOfVars_denote', houtEq, e24.polynomial ab, ← haddrEq]
                  exact hwMem)
              have e25 := e24.trans e5
              have hm1 := ActiveEventsBounded.mono_agree e25.increase e25.agree hEvB1
              exact ⟨a4, e14.trans e5, bres.mono ((e3.trans e4).trans e5).increase,
                e25.bound bt1,
                by rw [symOfVars_denote', houtEq]; exact hwDec,
                fun hmut => (e25.polynomial bt1).trans (hts1 hmut),
                hm1.1, ⟨tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2⟩, hHW1, hRW1⟩
  · -- alloc
    intro locals expr before t rts input midHeap midRam t1 rts1 hval ihV
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    split at hlow
    · simp at hlow
    · rename_i hm
      have hmut : isMutable = true := by simpa using hm
      subst hmut
      obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
      obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      have hvm := hval.mono
      have hmidPres := (MutRam.TypePreserving.append_singleton midRam input).trans hRPres
      obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
        ihV h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
          hHSub hmidPres hLP hHP hRP htS (Nat.le_of_succ_le htB)
      obtain ⟨a2, e2, baddr, ha2⟩ :=
        Compiler.fresh_complete h2 e1.layout e1.valid (ramAddr midRam.length)
      have e12 := e1.trans e2
      have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
        (Or.inr ((e12.polynomial he).trans hact))
      have e13 := e12.trans e3
      obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid
        (e13.bound he) (bv1.mono (e2.trans e3).increase)
        (Or.inr ⟨_, (e2.trans e3).decoded_value bv1 hdec1⟩)
      have e14 := e13.trans e4
      have e24 := (e2.trans e3).trans e4
      have ab : (ArithExpr.var addr : ArithExpr F).inBounds s2.nextVar = true := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using baddr
      have haddr4 : a4 addr = ramAddr midRam.length := ((e3.trans e4).polynomial ab).trans ha2
      have hdec4 := e24.decoded_value bv1 hdec1
      have hts4 : vRes.nextTs.denote a4 = (t1 : F) := (e24.polynomial bt1).trans (hts1 rfl)
      let op : RamOp F := RamOp.mk .alloc vRes.value.words.length (.var addr) (.const 0)
        vRes.nextTs ⟨vRes.value.type, []⟩ vRes.value enable
      have hopB : op.inBounds s4.nextVar = true := by
        simp [op, RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le baddr (e3.trans e4).increase, e24.bound bt1, e14.bound he,
          List.all_eq_true]
        exact bv1.mono e24.increase
      have e5 := Compiler.emitRamOp_complete h5 e4.layout e4.valid hopB (fun _ => trivial)
      obtain ⟨hwTy, hwWf, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
      have hcn := Compiler.layout_checkNames hlay
      have hinTy : input.type = vRes.value.type := by simpa [mapDualAddress_type] using hwTy
      have hinWf : input.wellFormed program.enums = true := by
        simpa [mapDualAddress_wellFormed] using hwWf
      have henc4 : (mapDualAddress heapAddr ramAddr input).encode system.enums =
          some (vRes.value.map (ArithExpr.denote a4)) := by
        rw [henums]; exact decode_encode_roundtrip hdecls hdec4
      have hrts1Len : rts1.length = midRam.length :=
        (hval.rts_inv (htS rfl).2.1 (htS rfl).2.2).1
      have henOp : op.enable.denote a4 = 1 := (e14.polynomial he).trans hact
      have hevalOp : op.eval a4 = ⟨.alloc, (vRes.value.map (ArithExpr.denote a4)).words.length,
          ramAddr midRam.length, 0, (t1 : F),
          ⟨(vRes.value.map (ArithExpr.denote a4)).type, []⟩,
          vRes.value.map (ArithExpr.denote a4)⟩ := by
        simp [op, RamOp.eval, MutWireValue.map, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
          haddr4, hts4]
      have trAlloc := ExprTrace.single_alloc (system := system) (rom := rom)
        hrts1Len hRPres hRamInjSys henc4 henOp hevalOp
      have e25 := e24.trans e5
      have hm1 := ActiveEventsBounded.mono_agree e25.increase e25.agree hEvB1
      have tr1' := tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2
      have trAll := tr1'.append trAlloc hvm.1 (Nat.le_succ t1) hvm.2.2.1 (by simp)
      have hEvAlloc : ActiveEventsBounded s5.nextVar a4 [.ram op] := by
        simpa [ActiveEventsBounded, ActiveEventBounded] using RamOp.inBounds_mono e5.increase hopB
      refine ⟨a4, e14.trans e5,
        by simpa only [Compiler.bounded_mutPtr] using ((e3.trans e4).trans e5).bound ab,
        by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e25.bound bt1],
        ?_, ?_, hm1.1.append hEvAlloc,
        ⟨trAll⟩, hHW1, MutRam.wellFormed_append_singleton hRW1 hinWf⟩
      · simp only [Compiler.MutWireValue.map_mutPtr, ArithExpr.denote,
          Scalar.Circuit.ArithExpr.denote, haddr4, mapDualAddress, hinTy]
        exact Compiler.decode_mutPtr hcn (ramAddr midRam.length)
      · intro _
        change vRes.nextTs.denote a4 + 1 = ((t1 + 1 : Nat) : F)
        rw [hts4]; push_cast; rfl
  · -- read
    intro locals expr before t rts after t1 rts1 sVal target idx prevTs hptr hread htsAt htsLt ihP
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    obtain ⟨_, _, hEqP, hget, hresTy⟩ := readRam_ok hread
    cases hEqP
    simp only [Compiler.lowerExpr] at hlow
    split at hlow
    · simp at hlow
    · rename_i hm
      have hmut : isMutable = true := by simpa using hm
      subst hmut
      obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
      rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
      | mutPtr target' =>
          cases ws with
          | nil => simp at r1
          | cons addr ws => cases ws with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨val, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                obtain ⟨tPrev, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                obtain ⟨l0, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                obtain ⟨l1, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                obtain ⟨l2, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                obtain ⟨⟨⟩, s11, h11, fin⟩ := Compiler.bind_ok.mp r10
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                have hpm := hptr.mono
                obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                  ihP h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres
                    hLP hHP hRP htS (Nat.le_of_succ_le htB)
                have hptrEq := Compiler.mutPtr_decoded_eq hdec1
                simp only [mapDualAddress] at hptrEq
                rcases MutValue.mutPtr.inj hptrEq with ⟨rfl, haddrEq⟩
                have hvalWf : sVal.wellFormed program.enums = true :=
                  hRW1 sVal (List.mem_of_getElem? hget)
                obtain ⟨a2, e2, bval, hvalDec⟩ := Compiler.freshValue_decoded_complete
                  hdecls htags h2 e1.layout e1.valid (mapDualAddress heapAddr ramAddr sVal)
                  (by simp [mapDualAddress_type, hresTy])
                  (by simp [mapDualAddress_wellFormed, hvalWf])
                have hvalDecSym : ((val.map ArithExpr.var).map (ArithExpr.denote a2)).decode
                    program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
                  rw [symOfVars_denote']; exact hvalDec
                have e12 := e1.trans e2
                obtain ⟨a10, e310, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                  h3 h4 h5 h6 h7 h8 h9 h10 e2.layout e2.valid (e12.bound he)
                  (e2.bound bt1) bval ((e12.polynomial he).trans hact) hvalDecSym
                  ((e2.polynomial bt1).trans (hts1 rfl)) htsLt (by omega)
                have e110 := e12.trans e310
                have e210 := e2.trans e310
                have hts10 : ts.denote a10 = (t1 : F) := (e210.polynomial bt1).trans (hts1 rfl)
                have haddr10 : addr.denote a10 = ramAddr idx :=
                  (e210.polynomial (bv1 addr (by simp))).trans haddrEq.symm
                have hvalDec10 := e310.decoded_value bval hvalDecSym
                let op : RamOp F := RamOp.mk .read val.words.length addr (.var tPrev) ts
                  (val.map ArithExpr.var) (val.map ArithExpr.var) enable
                have hopB : op.inBounds s10.nextVar = true := by
                  simp [op, RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                    e210.bound (bv1 addr (by simp)), btP, e210.bound bt1, e110.bound he,
                    List.all_eq_true]
                  intro v hv'
                  have h := (bval.mono e310.increase) (.var v) (by simp [hv'])
                  simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                have e11 := Compiler.emitRamOp_complete h11 e310.layout e310.valid hopB
                  (fun _ => trivial)
                have hencVal : (mapDualAddress heapAddr ramAddr sVal).encode system.enums =
                    some ((val.map ArithExpr.var).map (ArithExpr.denote a10)) := by
                  rw [henums]; exact decode_encode_roundtrip hdecls hvalDec10
                have hrts1Len : rts1.length = after.2.length :=
                  (hptr.rts_inv (htS rfl).2.1 (htS rfl).2.2).1
                have henOp : op.enable.denote a10 = 1 := (e110.polynomial he).trans hact
                have hevalOp : op.eval a10 = ⟨.read,
                    ((val.map ArithExpr.var).map (ArithExpr.denote a10)).words.length,
                    ramAddr idx, (prevTs : F), (t1 : F),
                    (val.map ArithExpr.var).map (ArithExpr.denote a10),
                    (val.map ArithExpr.var).map (ArithExpr.denote a10)⟩ := by
                  simp [op, RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                    haddr10, htPVal, hts10]
                have trRead := ExprTrace.single_read (system := system) (rom := rom)
                  hrts1Len hRPres hRamInjSys hget htsAt hencVal henOp hevalOp
                have e211 := e210.trans e11
                have hm1 := ActiveEventsBounded.mono_agree e211.increase e211.agree hEvB1
                have tr1' := tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2
                have trAll := tr1'.append trRead hpm.1 (Nat.le_succ t1) hpm.2.2.1 le_rfl
                have hEvRead : ActiveEventsBounded s11.nextVar a10 [.ram op] := by
                  simpa [ActiveEventsBounded, ActiveEventBounded] using
                    RamOp.inBounds_mono e11.increase hopB
                refine ⟨a10, e110.trans e11, bval.mono (e310.trans e11).increase,
                  by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e211.bound bt1],
                  hvalDec10, ?_, hm1.1.append hEvRead,
                  ⟨trAll⟩, hHW1, hRW1⟩
                intro _
                change ts.denote a10 + 1 = ((t1 + 1 : Nat) : F)
                rw [hts10]; push_cast; rfl
  · -- write
    intro locals ptrExpr before t rts mid tm rtsm valExpr newVal afterW t1 rts1 ram'
      target idx prevTs oldVal hptr hval holdAt hwr htsAt htsLt ihP ihV
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    obtain ⟨_, _, existing, hEqP, hgetEx, holdTy, hnewTy, rfl⟩ := writeRam_ok hwr
    cases hEqP
    have hExEq : existing = oldVal := Option.some.inj (hgetEx.symm.trans holdAt)
    subst existing
    simp only [Compiler.lowerExpr] at hlow
    split at hlow
    · simp at hlow
    · rename_i hm
      have hmut : isMutable = true := by simpa using hm
      subst hmut
      obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
      rcases pRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
      cases ty with
      | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
      | mutPtr target' =>
          cases ws with
          | nil => simp at r1
          | cons addr ws => cases ws with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨vRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                split at r2
                · simp at r2
                · obtain ⟨oldValV, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨tPrev, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  obtain ⟨l0, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                  obtain ⟨l1, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                  obtain ⟨l2, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                  obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                  obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                  obtain ⟨⟨⟩, s12, h12, fin⟩ := Compiler.bind_ok.mp r11
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  have hpm := hptr.mono
                  have hvm := hval.mono
                  have hSetPres := MutRam.TypePreserving.set_same_type holdAt (hnewTy.trans holdTy.symm)
                  have hAfterPres := hSetPres.trans hRPres
                  have hMidPres := hvm.2.2.trans hAfterPres
                  obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
                    exactEvalExpr_preserves_slicesValid hptr.toExact hEnvS hHeapS hRamS
                  obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                    ihP h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                      (hvm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hvm.1.trans (Nat.le_of_succ_le htB))
                  obtain ⟨_, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hptr.toExact hLP hHP hRP hMidPres
                  have hptrEq := Compiler.mutPtr_decoded_eq hdec1
                  simp only [mapDualAddress] at hptrEq
                  rcases MutValue.mutPtr.inj hptrEq with ⟨rfl, haddrEq⟩
                  have htMid : true = true → ts1.denote a1 = (tm : F) ∧
                      rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun _ => by
                    have ⟨hrl, hrlLt⟩ := hptr.rts_inv (htS rfl).2.1 (htS rfl).2.2
                    exact ⟨hts1 rfl, hrl, hrlLt⟩
                  obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
                    ihV h2 e1.layout e1.valid
                      (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                      (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                      hHSub hAfterPres hLP hHmP hRmP htMid (Nat.le_of_succ_le htB)
                  have holdWf : oldVal.wellFormed program.enums = true :=
                    hRW2 oldVal (List.mem_of_getElem? holdAt)
                  obtain ⟨a3, e3, bold, holdDec⟩ := Compiler.freshValue_decoded_complete
                    hdecls htags h3 e2.layout e2.valid (mapDualAddress heapAddr ramAddr oldVal)
                    (by simp [mapDualAddress_type, holdTy])
                    (by simp [mapDualAddress_wellFormed, holdWf])
                  have holdDecSym : ((oldValV.map ArithExpr.var).map (ArithExpr.denote a3)).decode
                      program.enums = some (mapDualAddress heapAddr ramAddr oldVal) := by
                    rw [symOfVars_denote']; exact holdDec
                  have e13 := (e1.trans e2).trans e3
                  obtain ⟨a11, e411, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                    h4 h5 h6 h7 h8 h9 h10 h11 e3.layout e3.valid (e13.bound he)
                    (e3.bound bt2) (bv2.mono e3.increase) ((e13.polynomial he).trans hact)
                    (e3.decoded_value bv2 hdec2) ((e3.polynomial bt2).trans (hts2 rfl))
                    htsLt (by omega)
                  have e111 := e13.trans e411
                  have e211 := (e2.trans e3).trans e411
                  have e311 := e3.trans e411
                  have hts11 : vRes.nextTs.denote a11 = (t1 : F) :=
                    (e311.polynomial bt2).trans (hts2 rfl)
                  have haddr11 : addr.denote a11 = ramAddr idx :=
                    (e211.polynomial (bv1 addr (by simp))).trans haddrEq.symm
                  have hnewDec11 := e311.decoded_value bv2 hdec2
                  have holdDec11 := e411.decoded_value bold holdDecSym
                  let op : RamOp F := RamOp.mk .write vRes.value.words.length addr (.var tPrev)
                    vRes.nextTs (oldValV.map ArithExpr.var) vRes.value enable
                  have hopB : op.inBounds s11.nextVar = true := by
                    simp [op, RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      e211.bound (bv1 addr (by simp)), btP, e311.bound bt2, e111.bound he,
                      List.all_eq_true]
                    refine ⟨fun v hv' => ?_, bv2.mono e311.increase⟩
                    have h := (bold.mono e411.increase) (.var v) (by simp [hv'])
                    simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                  have e12 := Compiler.emitRamOp_complete h12 e411.layout e411.valid hopB
                    (fun _ => trivial)
                  have hnewWf : newVal.wellFormed program.enums = true := by
                    have := (MutWireValue.decode_spec hdec2).2.1
                    simpa [mapDualAddress_wellFormed] using this
                  have hencOld : (mapDualAddress heapAddr ramAddr oldVal).encode system.enums =
                      some ((oldValV.map ArithExpr.var).map (ArithExpr.denote a11)) := by
                    rw [henums]; exact decode_encode_roundtrip hdecls holdDec11
                  have hencNew : (mapDualAddress heapAddr ramAddr newVal).encode system.enums =
                      some (vRes.value.map (ArithExpr.denote a11)) := by
                    rw [henums]; exact decode_encode_roundtrip hdecls hnewDec11
                  have hrts1Len : rts1.length = afterW.2.length := by
                    have ⟨h1l, h1lt⟩ := hptr.rts_inv (htS rfl).2.1 (htS rfl).2.2
                    exact (hval.rts_inv h1l h1lt).1
                  have henOp : op.enable.denote a11 = 1 := (e111.polynomial he).trans hact
                  have hevalOp : op.eval a11 = ⟨.write,
                      (vRes.value.map (ArithExpr.denote a11)).words.length,
                      ramAddr idx, (prevTs : F), (t1 : F),
                      (oldValV.map ArithExpr.var).map (ArithExpr.denote a11),
                      vRes.value.map (ArithExpr.denote a11)⟩ := by
                    simp [op, RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                      haddr11, htPVal, hts11]
                  have trWrite := ExprTrace.single_write (system := system) (rom := rom)
                    hrts1Len hAfterPres hRamInjSys holdAt (hnewTy.trans holdTy.symm)
                    htsAt hencOld hencNew henOp hevalOp
                  have e212 := e211.trans e12
                  have e312 := e311.trans e12
                  have hm1 := ActiveEventsBounded.mono_agree e212.increase e212.agree hEvB1
                  have hm2 := ActiveEventsBounded.mono_agree e312.increase e312.agree hEvB2
                  have tr12 := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
                    (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2) hpm.1 hvm.1 hpm.2.2.1 hvm.2.2.1
                  have trAll := tr12.append trWrite (hpm.1.trans hvm.1) (Nat.le_succ t1)
                    (hpm.2.2.1.trans hvm.2.2.1) (by simp)
                  have trAll' : ExprTrace system rom heapAddr ramAddr finalRam a11
                      (evs1 ++ vRes.events ++ [.ram op]) before.2 (afterW.2.set idx newVal)
                      t (t1 + 1) rts (rts1.set idx t1) := trAll
                  have hEvWrite : ActiveEventsBounded s12.nextVar a11 [.ram op] := by
                    simpa [ActiveEventsBounded, ActiveEventBounded] using
                      RamOp.inBounds_mono e12.increase hopB
                  refine ⟨a11, e111.trans e12, Compiler.bounded_tuple.mpr (by simp),
                    by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e312.bound bt2],
                    by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil,
                      mapDualAddress] using Compiler.decode_tuple hdecls htags .nil,
                    ?_, (hm1.1.append hm2.1).append hEvWrite,
                    ⟨trAll'⟩, hHW2, MutRam.wellFormed_set hRW2 hnewWf⟩
                  intro _
                  change vRes.nextTs.denote a11 + 1 = ((t1 + 1 : Nat) : F)
                  rw [hts11]; push_cast; rfl
  · -- allocSlice
    intro locals initExpr before t rts initVal mid tm rtsm lenExpr midHeap midRam t1 rts1 len
      hinit hlenE hlenB ihInit ihLen
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    split at hlow
    · simp at hlow
    · rename_i hm
      have hmut : isMutable = true := by simpa using hm
      subst hmut
      obtain ⟨iRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
      obtain ⟨lRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨lenField, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨hlenVal, rfl⟩ := Compiler.asField_ok h3
      obtain ⟨isZeroVar, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨nonEmptyVar, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
      obtain ⟨invLenVar, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
      obtain ⟨baseVar, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
      obtain ⟨tAfterVar, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
      obtain ⟨⟨⟩, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
      obtain ⟨⟨⟩, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
      obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
      obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
      obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
      obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
      obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
      obtain ⟨⟨⟩, s16, h16, r16⟩ := Compiler.bind_ok.mp r15
      obtain ⟨⟨⟩, s17, h17, r17⟩ := Compiler.bind_ok.mp r16
      obtain ⟨⟨⟩, s18, h18, r18⟩ := Compiler.bind_ok.mp r17
      obtain ⟨⟨⟩, s19, h19, fin⟩ := Compiler.bind_ok.mp r18
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      have him := hinit.mono
      have hlm := hlenE.mono
      have hmidRamSub : MutRam.TypePreserving midRam finalRam :=
        (MutRam.TypePreserving.append_replicate midRam len initVal).trans hRPres
      have hMidPres := hlm.2.2.trans hmidRamSub
      obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
        exactEvalExpr_preserves_slicesValid hinit.toExact hEnvS hHeapS hRamS
      obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
        ihInit h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
          (hlm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hlm.1.trans (by omega))
      obtain ⟨_, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hinit.toExact hLP hHP hRP hMidPres
      have htMid : true = true → iRes.nextTs.denote a1 = (tm : F) ∧
          rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun _ => by
        have ⟨hrl, hrlLt⟩ := hinit.rts_inv (htS rfl).2.1 (htS rfl).2.2
        exact ⟨hts1 rfl, hrl, hrlLt⟩
      obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
        ihLen h2 e1.layout e1.valid
          (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
          (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
          hHSub hmidRamSub hLP hHmP hRmP htMid (by omega)
      rw [hlenVal, Compiler.bounded_field] at bv2
      rw [hlenVal] at hdec2
      have hlenEq2 : lenField.denote a2 = (len : F) := by
        have h2f : ((MutWireValue.field lenField).map (ArithExpr.denote a2)).decode program.enums =
            some (.field (lenField.denote a2)) := by
          rw [Compiler.MutWireValue.map_field]
          exact Compiler.decode_field program.enums (lenField.denote a2)
        exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
      let izVal : F := if len = 0 then 1 else 0
      let neVal : F := if len = 0 then 0 else 1
      let invVal : F := if len = 0 then 0 else (len : F)⁻¹
      let baseVal : F := if len = 0 then 0 else ramAddr midRam.length
      let tAVal : F := ((t1 + len : Nat) : F)
      obtain ⟨a4, e4, bIz, haIz⟩ := Compiler.fresh_complete h4 e2.layout e2.valid izVal
      obtain ⟨a5, e5, bNe, haNe⟩ := Compiler.fresh_complete h5 e4.layout e4.valid neVal
      obtain ⟨a6, e6, bInv, haInv⟩ := Compiler.fresh_complete h6 e5.layout e5.valid invVal
      obtain ⟨a7, e7, bBase, haBase⟩ := Compiler.fresh_complete h7 e6.layout e6.valid baseVal
      obtain ⟨a8, e8, bTA, haTA⟩ := Compiler.fresh_complete h8 e7.layout e7.valid tAVal
      have e48 := (((e4.trans e5).trans e6).trans e7).trans e8
      have e58 := ((e5.trans e6).trans e7).trans e8
      have e68 := (e6.trans e7).trans e8
      have e78 := e7.trans e8
      have e18 := (e1.trans e2).trans e48
      have e28 := e2.trans e48
      have e9 := Compiler.boolean_complete h9 e8.layout e8.valid (e18.bound he)
        (Or.inr ((e18.polynomial he).trans hact))
      have e19 := e18.trans e9
      obtain ⟨a10, e10⟩ := Compiler.validateValue_complete htags h10 e9.layout e9.valid
        (e19.bound he) (bv1.mono (e28.trans e9).increase)
        (Or.inr ⟨_, (e28.trans e9).decoded_value bv1 hdec1⟩)
      have e1_10 := e19.trans e10
      have e4_10 := (e48.trans e9).trans e10
      have e5_10 := (e58.trans e9).trans e10
      have e6_10 := (e68.trans e9).trans e10
      have e7_10 := (e78.trans e9).trans e10
      have e8_10 := (e8.trans e9).trans e10
      have e9_10 := e9.trans e10
      have hact10 : enable.denote a10 = 1 := (e1_10.polynomial he).trans hact
      have hlen10 : lenField.denote a10 = (len : F) := (e4_10.polynomial bv2).trans hlenEq2
      have hts10 : lRes.nextTs.denote a10 = (t1 : F) := (e4_10.polynomial bt2).trans (hts2 rfl)
      have hIz10 : a10 isZeroVar = izVal := (e5_10.agree isZeroVar bIz).trans haIz
      have hNe10 : a10 nonEmptyVar = neVal := (e6_10.agree nonEmptyVar bNe).trans haNe
      have hInv10 : a10 invLenVar = invVal := (e7_10.agree invLenVar bInv).trans haInv
      have hBase10 : a10 baseVar = baseVal := (e8_10.agree baseVar bBase).trans haBase
      have hTA10 : a10 tAfterVar = tAVal := (e9_10.agree tAfterVar bTA).trans haTA
      have bIz10 : isZeroVar < s10.nextVar := lt_of_lt_of_le bIz e5_10.increase
      have bNe10 : nonEmptyVar < s10.nextVar := lt_of_lt_of_le bNe e6_10.increase
      have bInv10 : invLenVar < s10.nextVar := lt_of_lt_of_le bInv e7_10.increase
      have bBase10 : baseVar < s10.nextVar := lt_of_lt_of_le bBase e8_10.increase
      have bTA10 : tAfterVar < s10.nextVar := lt_of_lt_of_le bTA e9_10.increase
      have e11 := Compiler.boolean_complete h11 e10.layout e10.valid
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, bIz10])
        (by change a10 isZeroVar = 0 ∨ a10 isZeroVar = 1
            rw [hIz10]; by_cases h0 : len = 0 <;> simp [izVal, h0])
      have e12 := Compiler.guarded_complete h12 e11.layout e11.valid
        ((e1_10.trans e11).bound he)
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bIz10 e11.increase, (e4_10.trans e11).bound bv2])
        (Or.inr (by
          change a10 isZeroVar * lenField.denote a10 = 0
          rw [hIz10, hlen10]; by_cases h0 : len = 0 <;> simp [izVal, h0]))
      have e13 := Compiler.constrain_complete h13 e12.layout e12.valid
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bNe10 (e11.trans e12).increase,
          (e1_10.trans (e11.trans e12)).bound he,
          lt_of_lt_of_le bIz10 (e11.trans e12).increase])
        (by change a10 nonEmptyVar - enable.denote a10 * (1 - a10 isZeroVar) = 0
            rw [hNe10, hact10, hIz10]; by_cases h0 : len = 0 <;> simp [izVal, neVal, h0])
      have e14 := Compiler.boolean_complete h14 e13.layout e13.valid
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bNe10 ((e11.trans e12).trans e13).increase])
        (by change a10 nonEmptyVar = 0 ∨ a10 nonEmptyVar = 1
            rw [hNe10]; by_cases h0 : len = 0 <;> simp [neVal, h0])
      have e11_14 := ((e11.trans e12).trans e13).trans e14
      have e15 := Compiler.constrain_complete h15 e14.layout e14.valid
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bNe10 e11_14.increase, (e4_10.trans e11_14).bound bv2,
          lt_of_lt_of_le bInv10 e11_14.increase])
        (by change a10 nonEmptyVar * (1 - lenField.denote a10 * a10 invLenVar) = 0
            rw [hNe10, hlen10, hInv10]
            by_cases h0 : len = 0
            · simp [neVal, h0]
            · have hneF : (len : F) ≠ 0 := fun hz => h0 (hSmall len hlenB hz)
              simp [neVal, invVal, h0, mul_inv_cancel₀ hneF])
      have e11_15 := e11_14.trans e15
      have e16 := Compiler.constrain_complete h16 e15.layout e15.valid
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          (e1_10.trans e11_15).bound he, lt_of_lt_of_le bNe10 e11_15.increase,
          lt_of_lt_of_le bBase10 e11_15.increase])
        (by change (enable.denote a10 - a10 nonEmptyVar) * a10 baseVar = 0
            rw [hact10, hNe10, hBase10]; by_cases h0 : len = 0 <;> simp [neVal, baseVal, h0])
      have e11_16 := e11_15.trans e16
      have e17 := Compiler.constrain_complete h17 e16.layout e16.valid
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          (e1_10.trans e11_16).bound he, lt_of_lt_of_le bNe10 e11_16.increase,
          lt_of_lt_of_le bTA10 e11_16.increase, (e4_10.trans e11_16).bound bt2])
        (by change (enable.denote a10 - a10 nonEmptyVar) *
              (a10 tAfterVar - lRes.nextTs.denote a10) = 0
            rw [hact10, hNe10, hTA10, hts10]
            by_cases h0 : len = 0 <;> simp [neVal, tAVal, h0])
      have e11_17 := e11_16.trans e17
      have e18' := Compiler.constrain_complete h18 e17.layout e17.valid
        (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bNe10 e11_17.increase, lt_of_lt_of_le bTA10 e11_17.increase,
          (e4_10.trans e11_17).bound bt2, (e4_10.trans e11_17).bound bv2])
        (by change a10 nonEmptyVar * (a10 tAfterVar - lRes.nextTs.denote a10 - lenField.denote a10) = 0
            rw [hTA10, hts10, hlen10]; simp [tAVal])
      have e11_18 := e11_17.trans e18'
      have hdec1_10 := (e2.trans e4_10).decoded_value bv1 hdec1
      let op : SliceInitOp F := SliceInitOp.mk iRes.value.words.length lRes.nextTs lenField
        iRes.value (.var baseVar) (.var tAfterVar) (.var nonEmptyVar)
      have hopB : op.inBounds s18.nextVar = true := by
        simp [op, SliceInitOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          (e4_10.trans e11_18).bound bt2, (e4_10.trans e11_18).bound bv2,
          lt_of_lt_of_le bBase10 e11_18.increase, lt_of_lt_of_le bTA10 e11_18.increase,
          lt_of_lt_of_le bNe10 e11_18.increase, List.all_eq_true]
        exact bv1.mono ((e2.trans e4_10).trans e11_18).increase
      have e19' := Compiler.emitSliceInit_complete h19 e18'.layout e18'.valid hopB (fun _ => trivial)
      have e11_19 := e11_18.trans e19'
      have e4_19 := e4_10.trans e11_19
      have e2_19 := e2.trans e4_19
      obtain ⟨hwInitTy, hwInitWf, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
      have hcn := Compiler.layout_checkNames hlay1
      have hinTy : initVal.type = iRes.value.type := by simpa [mapDualAddress_type] using hwInitTy
      have hinWf : initVal.wellFormed program.enums = true := by
        simpa [mapDualAddress_wellFormed] using hwInitWf
      have hm1 := ActiveEventsBounded.mono_agree e2_19.increase e2_19.agree hEvB1
      have hm2 := ActiveEventsBounded.mono_agree e4_19.increase e4_19.agree hEvB2
      have tr12 := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
        (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2) him.1 hlm.1 him.2.2.1 hlm.2.2.1
      have hEvSlice : ActiveEventsBounded s19.nextVar a10 [.sliceInit op] := by
        simpa [ActiveEventsBounded, ActiveEventBounded] using
          SliceInitOp.inBounds_mono e19'.increase hopB
      have trSlice : ExprTrace system rom heapAddr ramAddr finalRam a10 [.sliceInit op]
          midRam (midRam ++ List.replicate len initVal) t1 (t1 + len)
          rts1 (rts1 ++ (List.range len).map (fun k => t1 + k)) := by
        by_cases h0 : len = 0
        · subst h0
          have hne0 : op.enable.denote a10 = 0 := by
            change a10 nonEmptyVar = 0; simp [hNe10, neVal]
          simpa using (ExprTrace.empty (system := system) (rom := rom) (heapAddr := heapAddr)
            (ramAddr := ramAddr) (finalRam := finalRam) (a := a10) (ram := midRam)
            (t := t1) (rts := rts1)).of_events_eq
            (by simp [activeFnCallsOf, MutEvent.activeEvents_cons, MutEvent.activeEventsOf, hne0])
            (by simp [MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf])
            (by simp [MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf, hne0])
        · have hpos : 1 ≤ len := by omega
          have hencInit : (mapDualAddress heapAddr ramAddr initVal).encode system.enums =
              some (iRes.value.map (ArithExpr.denote a10)) := by
            rw [henums]; exact decode_encode_roundtrip hdecls hdec1_10
          have hrts1Len : rts1.length = midRam.length := by
            have ⟨h1l, h1lt⟩ := hinit.rts_inv (htS rfl).2.1 (htS rfl).2.2
            exact (hlenE.rts_inv h1l h1lt).1
          have hcellsFin : ∀ k < len,
              (finalRam[midRam.length + k]?).map MutValue.type = some initVal.type := by
            intro k hk
            have hlt : midRam.length + k < (midRam ++ List.replicate len initVal).length := by
              simp; omega
            rw [hRPres.2 (midRam.length + k) hlt]
            rw [List.getElem?_append_right (Nat.le_add_right _ _)]
            simp [hk]
          have hContig : ∀ k < len,
              ramAddr (midRam.length + k) = ramAddr midRam.length + (k : F) :=
            hRamContig initVal.type midRam.length len hcellsFin
          have henOp : op.enable.denote a10 ≠ 0 := by
            change a10 nonEmptyVar ≠ 0; simp [hNe10, neVal, h0]
          have hcallOp : op.toSliceInitCall a10 =
              { width := (iRes.value.map (ArithExpr.denote a10)).words.length
                tStart := (t1 : F)
                len := (len : F)
                init := (iRes.value.map (ArithExpr.denote a10)).words
                base := ramAddr midRam.length
                tOut := (t1 : F) + (len : F) } := by
            simp [op, SliceInitOp.toSliceInitCall, MutWireValue.map, ArithExpr.denote,
              Scalar.Circuit.ArithExpr.denote, hts10, hlen10, hBase10, baseVal, hTA10, tAVal, h0,
              Nat.cast_add]
          exact ExprTrace.single_allocSlice (system := system) (rom := rom)
            hpos hlenB hrts1Len hRPres hRamInjSys hContig hencInit henOp hcallOp
      have trAll := tr12.append trSlice (him.1.trans hlm.1) (Nat.le_add_right t1 len)
        (him.2.2.1.trans hlm.2.2.1) (by simp)
      refine ⟨a10, e1_10.trans e11_19,
        Compiler.bounded_mutSlice.mpr ⟨by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bBase10 e11_19.increase], e4_19.bound bv2⟩,
        by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
          lt_of_lt_of_le bTA10 e11_19.increase],
        ?_, fun _ => hTA10, (hm1.1.append hm2.1).append hEvSlice,
        ⟨trAll⟩, hHW2, MutRam.wellFormed_append_replicate hRW2 hinWf⟩
      simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
        Scalar.Circuit.ArithExpr.denote, hBase10, hlen10, mapDualAddress, hinTy]
      have hbaseEq : baseVal = if len = 0 then 0 else ramAddr (if len = 0 then 0 else midRam.length) := by
        by_cases h0 : len = 0 <;> simp [baseVal, h0]
      rw [hbaseEq]
      exact Compiler.decode_mutSlice hcn _ (len : F)
  · -- sliceLen
    intro locals sliceExpr before t rts after t' rts' target base len hslice ihS
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    rcases sRes with ⟨⟨ty, ws⟩, ts, evs⟩
    cases ty with
    | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
    | mutSlice target' =>
        cases ws with
        | nil => simp at r1
        | cons baseE ws => cases ws with
          | nil => simp at r1
          | cons lenE ws => cases ws with
            | cons => simp at r1
            | nil =>
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [] using r1)
                obtain ⟨a, ext, bv, bt, hdec, hts', hEvB, htr, hHW', hRW'⟩ :=
                  ihS h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                    hHSub hRPres hLP hHP hRP htS htB
                have hsliceEq := Compiler.mutSlice_decoded_eq hdec
                simp only [mapDualAddress] at hsliceEq
                have hlenEq := (MutValue.mutSlice.inj hsliceEq).2.2
                refine ⟨a, ext, Compiler.bounded_field.mpr (bv lenE (by simp)), bt,
                  ?_, hts', hEvB, htr, hHW', hRW'⟩
                simp only [Compiler.MutWireValue.map_field, ← hlenEq, mapDualAddress]
                exact Compiler.decode_field program.enums (len : F)
  · -- sliceRead
    intro locals sliceExpr before t rts mid tm rtsm idxExpr after t1 rts1 sVal target base len
      idx prevTs hslice hidx hidxB hIn hget hty htsAt htsLt ihS ihI
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    split at hlow
    · simp at hlow
    · rename_i hm
      have hmut : isMutable = true := by simpa using hm
      subst hmut
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
      rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target' =>
          cases ws with
          | nil => simp at r1
          | cons baseE ws => cases ws with
            | nil => simp at r1
            | cons lenE ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  obtain ⟨idxE, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨hidxVal, rfl⟩ := Compiler.asField_ok h3
                  obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  obtain ⟨⟨⟩, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                  obtain ⟨val, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                  obtain ⟨tPrev, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨l0, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨l1, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                  obtain ⟨l2, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                  obtain ⟨⟨⟩, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                  obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                  obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                  obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                  obtain ⟨⟨⟩, s15, h15, fin⟩ := Compiler.bind_ok.mp r14
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  have hsm := hslice.mono
                  have him := hidx.mono
                  have hMidPres := him.2.2.trans hRPres
                  obtain ⟨hTP1, hVal1S, hHeap1S, hRam1S⟩ :=
                    exactEvalExpr_preserves_slicesValid hslice.toExact hEnvS hHeapS hRamS
                  have hSliceFin : ValueSlicesValid finalRam (.mutSlice target base len) :=
                    (hVal1S.mono him.2.2).mono hRPres
                  simp only [valueSlicesValid_mutSlice] at hSliceFin
                  obtain ⟨hlenLt, hcellsFin⟩ := hSliceFin
                  obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                    ihS h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                      (him.2.1.trans hHSub) hMidPres hLP hHP hRP htS (him.1.trans (Nat.le_of_succ_le htB))
                  obtain ⟨_, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hslice.toExact hLP hHP hRP hMidPres
                  have hsliceEq := Compiler.mutSlice_decoded_eq hdec1
                  simp only [mapDualAddress] at hsliceEq
                  rcases MutValue.mutSlice.inj hsliceEq with ⟨rfl, hbaseEq, hlenEq⟩
                  have hne0 : len ≠ 0 := by omega
                  simp only [hne0, ↓reduceIte] at hbaseEq
                  have htMid : true = true → ts1.denote a1 = (tm : F) ∧
                      rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun _ => by
                    have ⟨hrl, hrlLt⟩ := hslice.rts_inv (htS rfl).2.1 (htS rfl).2.2
                    exact ⟨hts1 rfl, hrl, hrlLt⟩
                  obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
                    ihI h2 e1.layout e1.valid
                      (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                      (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                      hHSub hRPres hLP hHmP hRmP htMid (Nat.le_of_succ_le htB)
                  rw [hidxVal, Compiler.bounded_field] at bv2
                  rw [hidxVal] at hdec2
                  have hidxEq2 : idxE.denote a2 = (idx : F) := by
                    have h2f : ((MutWireValue.field idxE).map (ArithExpr.denote a2)).decode program.enums =
                        some (.field (idxE.denote a2)) := by
                      rw [Compiler.MutWireValue.map_field]
                      exact Compiler.decode_field program.enums (idxE.denote a2)
                    exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
                  have e12 := e1.trans e2
                  obtain ⟨a4, e4⟩ := Compiler.emitRange48_active h4 e2.layout e2.valid
                    (e12.bound he) bv2 ((e12.polynomial he).trans hact) hidxEq2 hidxB
                  have e14 := e12.trans e4
                  have hremB : (ArithExpr.sub (.sub lenE (.const 1)) idxE).inBounds s4.nextVar = true := by
                    simp [Scalar.Circuit.ArithExpr.inBounds,
                      (e2.trans e4).bound (bv1 lenE (by simp)), e4.bound bv2]
                  have hremEq : (ArithExpr.sub (.sub lenE (.const 1)) idxE).denote a4 =
                      ((len - 1 - idx : Nat) : F) := by
                    change lenE.denote a4 - 1 - idxE.denote a4 = _
                    rw [(e2.trans e4).polynomial (bv1 lenE (by simp)), ← hlenEq,
                      (e4.polynomial bv2).trans hidxEq2]
                    have hnat : len = (len - 1 - idx) + 1 + idx := by omega
                    have hcast := congrArg (fun n : Nat => (n : F)) hnat
                    push_cast at hcast
                    linear_combination hcast
                  obtain ⟨a5, e5⟩ := Compiler.emitRange48_active h5 e4.layout e4.valid
                    (e14.bound he) hremB ((e14.polynomial he).trans hact) hremEq
                    (by unfold sliceBound at hlenLt; omega)
                  have e15 := e14.trans e5
                  have hvalWf : sVal.wellFormed program.enums = true :=
                    hRW2 sVal (List.mem_of_getElem? hget)
                  obtain ⟨a6, e6, bval, hvalDec⟩ := Compiler.freshValue_decoded_complete
                    hdecls htags h6 e5.layout e5.valid (mapDualAddress heapAddr ramAddr sVal)
                    (by simp [mapDualAddress_type, hty])
                    (by simp [mapDualAddress_wellFormed, hvalWf])
                  have hvalDecSym : ((val.map ArithExpr.var).map (ArithExpr.denote a6)).decode
                      program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
                    rw [symOfVars_denote']; exact hvalDec
                  have e16 := e15.trans e6
                  have e46 := (e4.trans e5).trans e6
                  obtain ⟨a14, e7_14, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                    h7 h8 h9 h10 h11 h12 h13 h14 e6.layout e6.valid (e16.bound he)
                    (e46.bound bt2) bval ((e16.polynomial he).trans hact) hvalDecSym
                    ((e46.polynomial bt2).trans (hts2 rfl)) htsLt (by omega)
                  have e1_14 := e16.trans e7_14
                  have e4_14 := e46.trans e7_14
                  have e2_14 := e2.trans e4_14
                  have hts14 : iRes.nextTs.denote a14 = (t1 : F) :=
                    (e4_14.polynomial bt2).trans (hts2 rfl)
                  have haddr14 : baseE.denote a14 + idxE.denote a14 = ramAddr (base + idx) := by
                    rw [(e2_14.polynomial (bv1 baseE (by simp))), ← hbaseEq,
                      (e4_14.polynomial bv2).trans hidxEq2]
                    exact (hRamContig target base len hcellsFin idx hIn).symm
                  have hvalDec14 := e7_14.decoded_value bval hvalDecSym
                  let op : RamOp F := RamOp.mk .read val.words.length (.add baseE idxE) (.var tPrev)
                    iRes.nextTs (val.map ArithExpr.var) (val.map ArithExpr.var) enable
                  have hopB : op.inBounds s14.nextVar = true := by
                    simp [op, RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      e2_14.bound (bv1 baseE (by simp)), e4_14.bound bv2, btP, e4_14.bound bt2,
                      e1_14.bound he, List.all_eq_true]
                    intro v hv'
                    have h := (bval.mono e7_14.increase) (.var v) (by simp [hv'])
                    simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                  have e15' := Compiler.emitRamOp_complete h15 e7_14.layout e7_14.valid hopB
                    (fun _ => trivial)
                  have hencVal : (mapDualAddress heapAddr ramAddr sVal).encode system.enums =
                      some ((val.map ArithExpr.var).map (ArithExpr.denote a14)) := by
                    rw [henums]; exact decode_encode_roundtrip hdecls hvalDec14
                  have hrts1Len : rts1.length = after.2.length := by
                    have ⟨h1l, h1lt⟩ := hslice.rts_inv (htS rfl).2.1 (htS rfl).2.2
                    exact (hidx.rts_inv h1l h1lt).1
                  have henOp : op.enable.denote a14 = 1 := (e1_14.polynomial he).trans hact
                  have hevalOp : op.eval a14 = ⟨.read,
                      ((val.map ArithExpr.var).map (ArithExpr.denote a14)).words.length,
                      ramAddr (base + idx), (prevTs : F), (t1 : F),
                      (val.map ArithExpr.var).map (ArithExpr.denote a14),
                      (val.map ArithExpr.var).map (ArithExpr.denote a14)⟩ := by
                    simp [op, RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                      haddr14, htPVal, hts14]
                  have trRead := ExprTrace.single_read (system := system) (rom := rom)
                    hrts1Len hRPres hRamInjSys hget htsAt hencVal henOp hevalOp
                  have e4_15 := e4_14.trans e15'
                  have e2_15 := e2_14.trans e15'
                  have hm1 := ActiveEventsBounded.mono_agree e2_15.increase e2_15.agree hEvB1
                  have hm2 := ActiveEventsBounded.mono_agree e4_15.increase e4_15.agree hEvB2
                  have tr12 := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
                    (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2) hsm.1 him.1 hsm.2.2.1 him.2.2.1
                  have trAll := tr12.append trRead (hsm.1.trans him.1) (Nat.le_succ t1)
                    (hsm.2.2.1.trans him.2.2.1) le_rfl
                  have hEvRead : ActiveEventsBounded s15.nextVar a14 [.ram op] := by
                    simpa [ActiveEventsBounded, ActiveEventBounded] using
                      RamOp.inBounds_mono e15'.increase hopB
                  refine ⟨a14, e1_14.trans e15', bval.mono (e7_14.trans e15').increase,
                    by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e4_15.bound bt2],
                    hvalDec14, ?_, (hm1.1.append hm2.1).append hEvRead,
                    ⟨trAll⟩, hHW2, hRW2⟩
                  intro _
                  change iRes.nextTs.denote a14 + 1 = ((t1 + 1 : Nat) : F)
                  rw [hts14]; push_cast; rfl
  · -- sliceWrite
    intro locals sliceExpr before t rts mid1 t1 rts1 idxExpr mid2 t2 rts2 valExpr newVal
      afterW t3 rts3 target base len idx prevTs existing
      hslice hidx hval hidxB hIn hcell hexTy hvalTy htsAt htsLt ihS ihI ihV
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    split at hlow
    · simp at hlow
    · rename_i hm
      have hmut : isMutable = true := by simpa using hm
      subst hmut
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
      rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target' =>
          cases ws with
          | nil => simp at r1
          | cons baseE ws => cases ws with
            | nil => simp at r1
            | cons lenE ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  obtain ⟨idxE, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨hidxVal, rfl⟩ := Compiler.asField_ok h3
                  obtain ⟨vRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  split at r4
                  · simp at r4
                  · obtain ⟨⟨⟩, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                    obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                    obtain ⟨oldValV, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                    obtain ⟨tPrev, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                    obtain ⟨l0, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                    obtain ⟨l1, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                    obtain ⟨l2, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                    obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                    obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                    obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                    obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
                    obtain ⟨⟨⟩, s16, h16, fin⟩ := Compiler.bind_ok.mp r15
                    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                    have hsm := hslice.mono
                    have him := hidx.mono
                    have hvm := hval.mono
                    have hSetPres := MutRam.TypePreserving.set_same_type hcell (hvalTy.trans hexTy.symm)
                    have hAfterPres := hSetPres.trans hRPres
                    have hMid2Pres := hvm.2.2.trans hAfterPres
                    have hMid1Pres := him.2.2.trans hMid2Pres
                    obtain ⟨hTP1, hVal1S, hHeap1S, hRam1S⟩ :=
                      exactEvalExpr_preserves_slicesValid hslice.toExact hEnvS hHeapS hRamS
                    obtain ⟨hTP2, _, hHeap2S, hRam2S⟩ :=
                      exactEvalExpr_preserves_slicesValid hidx.toExact (hEnvS.mono hTP1) hHeap1S hRam1S
                    have hSliceFin : ValueSlicesValid finalRam (.mutSlice target base len) :=
                      ((hVal1S.mono him.2.2).mono hvm.2.2).mono hAfterPres
                    simp only [valueSlicesValid_mutSlice] at hSliceFin
                    obtain ⟨hlenLt, hcellsFin⟩ := hSliceFin
                    obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                      ihS h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                        ((him.2.1.trans hvm.2.1).trans hHSub) hMid1Pres hLP hHP hRP htS
                        ((him.1.trans hvm.1).trans (Nat.le_of_succ_le htB))
                    obtain ⟨_, hHm1P, hRm1P⟩ :=
                      exactEvalExpr_mutPtrsTyped hslice.toExact hLP hHP hRP hMid1Pres
                    have hsliceEq := Compiler.mutSlice_decoded_eq hdec1
                    simp only [mapDualAddress] at hsliceEq
                    rcases MutValue.mutSlice.inj hsliceEq with ⟨rfl, hbaseEq, hlenEq⟩
                    have hne0 : len ≠ 0 := by omega
                    simp only [hne0, ↓reduceIte] at hbaseEq
                    have htMid1 : true = true → ts1.denote a1 = (t1 : F) ∧
                        rts1.length = mid1.2.length ∧ ∀ x ∈ rts1, x < t1 := fun _ => by
                      have ⟨hrl, hrlLt⟩ := hslice.rts_inv (htS rfl).2.1 (htS rfl).2.2
                      exact ⟨hts1 rfl, hrl, hrlLt⟩
                    obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
                      ihI h2 e1.layout e1.valid
                        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                        (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                        (hvm.2.1.trans hHSub) hMid2Pres hLP hHm1P hRm1P htMid1
                        (hvm.1.trans (Nat.le_of_succ_le htB))
                    obtain ⟨_, hHm2P, hRm2P⟩ :=
                      exactEvalExpr_mutPtrsTyped hidx.toExact hLP hHm1P hRm1P hMid2Pres
                    rw [hidxVal, Compiler.bounded_field] at bv2
                    rw [hidxVal] at hdec2
                    have hidxEq2 : idxE.denote a2 = (idx : F) := by
                      have h2f : ((MutWireValue.field idxE).map (ArithExpr.denote a2)).decode program.enums =
                          some (.field (idxE.denote a2)) := by
                        rw [Compiler.MutWireValue.map_field]
                        exact Compiler.decode_field program.enums (idxE.denote a2)
                      exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
                    have e12 := e1.trans e2
                    have htMid2 : true = true → iRes.nextTs.denote a2 = (t2 : F) ∧
                        rts2.length = mid2.2.length ∧ ∀ x ∈ rts2, x < t2 := fun _ => by
                      have ⟨h1l, h1lt⟩ := hslice.rts_inv (htS rfl).2.1 (htS rfl).2.2
                      have ⟨h2l, h2lt⟩ := hidx.rts_inv h1l h1lt
                      exact ⟨hts2 rfl, h2l, h2lt⟩
                    obtain ⟨a4, e4, bv4, bt4, hdec4, hts4, hEvB4, ⟨tr4⟩, hHW3, hRW3⟩ :=
                      ihV h4 e2.layout e2.valid
                        (hlb.mono e12.increase) (e12.bound he) bt2 ((e12.polynomial he).trans hact)
                        (e12.environment hlb hdecLoc) hHW2 hRW2 (hEnvS.mono (hTP1.trans hTP2))
                        hHeap2S hRam2S hHSub hAfterPres hLP hHm2P hRm2P htMid2
                        (Nat.le_of_succ_le htB)
                    have e14 := e12.trans e4
                    obtain ⟨a5, e5⟩ := Compiler.emitRange48_active h5 e4.layout e4.valid
                      (e14.bound he) (e4.bound bv2) ((e14.polynomial he).trans hact)
                      ((e4.polynomial bv2).trans hidxEq2) hidxB
                    have e15 := e14.trans e5
                    have hremB : (ArithExpr.sub (.sub lenE (.const 1)) idxE).inBounds s5.nextVar = true := by
                      simp [Scalar.Circuit.ArithExpr.inBounds,
                        ((e2.trans e4).trans e5).bound (bv1 lenE (by simp)),
                        (e4.trans e5).bound bv2]
                    have hremEq : (ArithExpr.sub (.sub lenE (.const 1)) idxE).denote a5 =
                        ((len - 1 - idx : Nat) : F) := by
                      change lenE.denote a5 - 1 - idxE.denote a5 = _
                      rw [((e2.trans e4).trans e5).polynomial (bv1 lenE (by simp)), ← hlenEq,
                        ((e4.trans e5).polynomial bv2).trans hidxEq2]
                      have hnat : len = (len - 1 - idx) + 1 + idx := by omega
                      have hcast := congrArg (fun n : Nat => (n : F)) hnat
                      push_cast at hcast
                      linear_combination hcast
                    obtain ⟨a6, e6⟩ := Compiler.emitRange48_active h6 e5.layout e5.valid
                      (e15.bound he) hremB ((e15.polynomial he).trans hact) hremEq
                      (by unfold sliceBound at hlenLt; omega)
                    have e16 := e15.trans e6
                    have holdWf : existing.wellFormed program.enums = true :=
                      hRW3 existing (List.mem_of_getElem? hcell)
                    obtain ⟨a7, e7, bold, holdDec⟩ := Compiler.freshValue_decoded_complete
                      hdecls htags h7 e6.layout e6.valid (mapDualAddress heapAddr ramAddr existing)
                      (by simp [mapDualAddress_type, hexTy])
                      (by simp [mapDualAddress_wellFormed, holdWf])
                    have holdDecSym : ((oldValV.map ArithExpr.var).map (ArithExpr.denote a7)).decode
                        program.enums = some (mapDualAddress heapAddr ramAddr existing) := by
                      rw [symOfVars_denote']; exact holdDec
                    have e17 := e16.trans e7
                    have e57 := (e5.trans e6).trans e7
                    obtain ⟨a15, e8_15, btP, htPVal⟩ := Compiler.tsCheckBlock_active htags
                      h8 h9 h10 h11 h12 h13 h14 h15 e7.layout e7.valid (e17.bound he)
                      (e57.bound bt4) (bv4.mono e57.increase) ((e17.polynomial he).trans hact)
                      (e57.decoded_value bv4 hdec4) ((e57.polynomial bt4).trans (hts4 rfl))
                      htsLt (by omega)
                    have e1_15 := e17.trans e8_15
                    have e5_15 := e57.trans e8_15
                    have e4_15 := e4.trans e5_15
                    have e2_15 := e2.trans e4_15
                    have hts15 : vRes.nextTs.denote a15 = (t3 : F) :=
                      (e5_15.polynomial bt4).trans (hts4 rfl)
                    have haddr15 : baseE.denote a15 + idxE.denote a15 = ramAddr (base + idx) := by
                      rw [e2_15.polynomial (bv1 baseE (by simp)), ← hbaseEq,
                        (e4_15.polynomial bv2).trans hidxEq2]
                      exact (hRamContig target base len hcellsFin idx hIn).symm
                    have hnewDec15 := e5_15.decoded_value bv4 hdec4
                    have holdDec15 := e8_15.decoded_value bold holdDecSym
                    let op : RamOp F := RamOp.mk .write vRes.value.words.length (.add baseE idxE)
                      (.var tPrev) vRes.nextTs (oldValV.map ArithExpr.var) vRes.value enable
                    have hopB : op.inBounds s15.nextVar = true := by
                      simp [op, RamOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                        e2_15.bound (bv1 baseE (by simp)), e4_15.bound bv2, btP, e5_15.bound bt4,
                        e1_15.bound he, List.all_eq_true]
                      refine ⟨fun v hv' => ?_, bv4.mono e5_15.increase⟩
                      have h := (bold.mono e8_15.increase) (.var v) (by simp [hv'])
                      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
                    have e16' := Compiler.emitRamOp_complete h16 e8_15.layout e8_15.valid hopB
                      (fun _ => trivial)
                    have hnewWf : newVal.wellFormed program.enums = true := by
                      have := (MutWireValue.decode_spec hdec4).2.1
                      simpa [mapDualAddress_wellFormed] using this
                    have hencOld : (mapDualAddress heapAddr ramAddr existing).encode system.enums =
                        some ((oldValV.map ArithExpr.var).map (ArithExpr.denote a15)) := by
                      rw [henums]; exact decode_encode_roundtrip hdecls holdDec15
                    have hencNew : (mapDualAddress heapAddr ramAddr newVal).encode system.enums =
                        some (vRes.value.map (ArithExpr.denote a15)) := by
                      rw [henums]; exact decode_encode_roundtrip hdecls hnewDec15
                    have hrts3Len : rts3.length = afterW.2.length := by
                      have ⟨h1l, h1lt⟩ := hslice.rts_inv (htS rfl).2.1 (htS rfl).2.2
                      have ⟨h2l, h2lt⟩ := hidx.rts_inv h1l h1lt
                      exact (hval.rts_inv h2l h2lt).1
                    have henOp : op.enable.denote a15 = 1 := (e1_15.polynomial he).trans hact
                    have hevalOp : op.eval a15 = ⟨.write,
                        (vRes.value.map (ArithExpr.denote a15)).words.length,
                        ramAddr (base + idx), (prevTs : F), (t3 : F),
                        (oldValV.map ArithExpr.var).map (ArithExpr.denote a15),
                        vRes.value.map (ArithExpr.denote a15)⟩ := by
                      simp [op, RamOp.eval, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                        haddr15, htPVal, hts15]
                    have trWrite := ExprTrace.single_write (system := system) (rom := rom)
                      hrts3Len hAfterPres hRamInjSys hcell (hvalTy.trans hexTy.symm)
                      htsAt hencOld hencNew henOp hevalOp
                    have e5_16 := e5_15.trans e16'
                    have e4_16 := e4_15.trans e16'
                    have e2_16 := e2_15.trans e16'
                    have hm1 := ActiveEventsBounded.mono_agree e2_16.increase e2_16.agree hEvB1
                    have hm2 := ActiveEventsBounded.mono_agree e4_16.increase e4_16.agree hEvB2
                    have hm4 := ActiveEventsBounded.mono_agree e5_16.increase e5_16.agree hEvB4
                    have tr12 := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
                      (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2) hsm.1 him.1 hsm.2.2.1 him.2.2.1
                    have tr124 := tr12.append (tr4.of_events_eq hm4.2.1 hm4.2.2.1 hm4.2.2.2)
                      (hsm.1.trans him.1) hvm.1 (hsm.2.2.1.trans him.2.2.1) hvm.2.2.1
                    have trAll := tr124.append trWrite
                      ((hsm.1.trans him.1).trans hvm.1) (Nat.le_succ t3)
                      ((hsm.2.2.1.trans him.2.2.1).trans hvm.2.2.1) (by simp)
                    have hEvWrite : ActiveEventsBounded s16.nextVar a15 [.ram op] := by
                      simpa [ActiveEventsBounded, ActiveEventBounded] using
                        RamOp.inBounds_mono e16'.increase hopB
                    refine ⟨a15, e1_15.trans e16', Compiler.bounded_tuple.mpr (by simp),
                      by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, e5_16.bound bt4],
                      by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil,
                        mapDualAddress] using Compiler.decode_tuple hdecls htags .nil,
                      ?_, ((hm1.1.append hm2.1).append hm4.1).append hEvWrite,
                      ⟨trAll⟩, hHW3, MutRam.wellFormed_set hRW3 hnewWf⟩
                    intro _
                    change vRes.nextTs.denote a15 + 1 = ((t3 + 1 : Nat) : F)
                    rw [hts15]; push_cast; rfl
  · -- sliceSub
    intro locals sliceExpr before t rts mid1 t1 rts1 startExpr mid2 t2 rts2 lenExpr after t3 rts3
      target base len startNat newLenNat hslice hstart hnewLen hstB hnlB hIn ihS ihSt ihNl
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
    cases ty with
    | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
    | mutSlice target' =>
        cases ws with
        | nil => simp at r1
        | cons baseE ws => cases ws with
          | nil => simp at r1
          | cons lenE ws => cases ws with
            | cons => simp at r1
            | nil =>
                dsimp only at r1
                obtain ⟨stRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                obtain ⟨startE, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                obtain ⟨hstVal, rfl⟩ := Compiler.asField_ok h3
                obtain ⟨nlRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                obtain ⟨newLenE, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                obtain ⟨hnlVal, rfl⟩ := Compiler.asField_ok h5
                obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                obtain ⟨⟨⟩, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
                obtain ⟨⟨⟩, s8, h8, r8⟩ := Compiler.bind_ok.mp r7
                obtain ⟨isZeroVar, s9, h9, r9⟩ := Compiler.bind_ok.mp r8
                obtain ⟨invNewVar, s10, h10, r10⟩ := Compiler.bind_ok.mp r9
                obtain ⟨outBaseVar, s11, h11, r11⟩ := Compiler.bind_ok.mp r10
                obtain ⟨⟨⟩, s12, h12, r12⟩ := Compiler.bind_ok.mp r11
                obtain ⟨⟨⟩, s13, h13, r13⟩ := Compiler.bind_ok.mp r12
                obtain ⟨⟨⟩, s14, h14, r14⟩ := Compiler.bind_ok.mp r13
                obtain ⟨⟨⟩, s15, h15, r15⟩ := Compiler.bind_ok.mp r14
                obtain ⟨⟨⟩, s16, h16, fin⟩ := Compiler.bind_ok.mp r15
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                have hsm := hslice.mono
                have hstm := hstart.mono
                have hnlm := hnewLen.mono
                have hMid2Pres := hnlm.2.2.trans hRPres
                have hMid1Pres := hstm.2.2.trans hMid2Pres
                obtain ⟨hTP1, hVal1S, hHeap1S, hRam1S⟩ :=
                  exactEvalExpr_preserves_slicesValid hslice.toExact hEnvS hHeapS hRamS
                obtain ⟨hTP2, _, hHeap2S, hRam2S⟩ :=
                  exactEvalExpr_preserves_slicesValid hstart.toExact (hEnvS.mono hTP1) hHeap1S hRam1S
                have hSliceFin : ValueSlicesValid finalRam (.mutSlice target base len) :=
                  ((hVal1S.mono hstm.2.2).mono hnlm.2.2).mono hRPres
                simp only [valueSlicesValid_mutSlice] at hSliceFin
                obtain ⟨hlenLt, hcellsFin⟩ := hSliceFin
                obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                  ihS h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                    ((hstm.2.1.trans hnlm.2.1).trans hHSub) hMid1Pres hLP hHP hRP htS
                    ((hstm.1.trans hnlm.1).trans htB)
                obtain ⟨_, hHm1P, hRm1P⟩ :=
                  exactEvalExpr_mutPtrsTyped hslice.toExact hLP hHP hRP hMid1Pres
                have hsliceEq := Compiler.mutSlice_decoded_eq hdec1
                simp only [mapDualAddress] at hsliceEq
                rcases MutValue.mutSlice.inj hsliceEq with ⟨rfl, hbaseEq, hlenEq⟩
                have htMid1 : isMutable = true → ts1.denote a1 = (t1 : F) ∧
                    rts1.length = mid1.2.length ∧ ∀ x ∈ rts1, x < t1 := fun hmut => by
                  have ⟨hrl, hrlLt⟩ := hslice.rts_inv (htS hmut).2.1 (htS hmut).2.2
                  exact ⟨hts1 hmut, hrl, hrlLt⟩
                obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
                  ihSt h2 e1.layout e1.valid
                    (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                    (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                    (hnlm.2.1.trans hHSub) hMid2Pres hLP hHm1P hRm1P htMid1 (hnlm.1.trans htB)
                obtain ⟨_, hHm2P, hRm2P⟩ :=
                  exactEvalExpr_mutPtrsTyped hstart.toExact hLP hHm1P hRm1P hMid2Pres
                rw [hstVal, Compiler.bounded_field] at bv2
                rw [hstVal] at hdec2
                have hstEq2 : startE.denote a2 = (startNat : F) := by
                  have h2f : ((MutWireValue.field startE).map (ArithExpr.denote a2)).decode program.enums =
                      some (.field (startE.denote a2)) := by
                    rw [Compiler.MutWireValue.map_field]
                    exact Compiler.decode_field program.enums (startE.denote a2)
                  exact MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
                have e12 := e1.trans e2
                have htMid2 : isMutable = true → stRes.nextTs.denote a2 = (t2 : F) ∧
                    rts2.length = mid2.2.length ∧ ∀ x ∈ rts2, x < t2 := fun hmut => by
                  have ⟨h1l, h1lt⟩ := hslice.rts_inv (htS hmut).2.1 (htS hmut).2.2
                  have ⟨h2l, h2lt⟩ := hstart.rts_inv h1l h1lt
                  exact ⟨hts2 hmut, h2l, h2lt⟩
                obtain ⟨a4, e4, bv4, bt4, hdec4, hts4, hEvB4, ⟨tr4⟩, hHW3, hRW3⟩ :=
                  ihNl h4 e2.layout e2.valid
                    (hlb.mono e12.increase) (e12.bound he) bt2 ((e12.polynomial he).trans hact)
                    (e12.environment hlb hdecLoc) hHW2 hRW2 (hEnvS.mono (hTP1.trans hTP2))
                    hHeap2S hRam2S hHSub hRPres hLP hHm2P hRm2P htMid2 htB
                rw [hnlVal, Compiler.bounded_field] at bv4
                rw [hnlVal] at hdec4
                have hnlEq4 : newLenE.denote a4 = (newLenNat : F) := by
                  have h4f : ((MutWireValue.field newLenE).map (ArithExpr.denote a4)).decode program.enums =
                      some (.field (newLenE.denote a4)) := by
                    rw [Compiler.MutWireValue.map_field]
                    exact Compiler.decode_field program.enums (newLenE.denote a4)
                  exact MutValue.field.inj (Option.some.inj (h4f.symm.trans (by simpa [mapDualAddress] using hdec4)))
                have e14 := e12.trans e4
                obtain ⟨a6, e6⟩ := Compiler.emitRange48_active h6 e4.layout e4.valid
                  (e14.bound he) (e4.bound bv2) ((e14.polynomial he).trans hact)
                  ((e4.polynomial bv2).trans hstEq2) hstB
                have e16 := e14.trans e6
                obtain ⟨a7, e7⟩ := Compiler.emitRange48_active h7 e6.layout e6.valid
                  (e16.bound he) (e6.bound bv4) ((e16.polynomial he).trans hact)
                  ((e6.polynomial bv4).trans hnlEq4) hnlB
                have e17 := e16.trans e7
                have hremB : (ArithExpr.sub (.sub lenE startE) newLenE).inBounds s7.nextVar = true := by
                  simp [Scalar.Circuit.ArithExpr.inBounds,
                    (((e2.trans e4).trans e6).trans e7).bound (bv1 lenE (by simp)),
                    ((e4.trans e6).trans e7).bound bv2, (e6.trans e7).bound bv4]
                have hremEq : (ArithExpr.sub (.sub lenE startE) newLenE).denote a7 =
                    ((len - startNat - newLenNat : Nat) : F) := by
                  change lenE.denote a7 - startE.denote a7 - newLenE.denote a7 = _
                  rw [(((e2.trans e4).trans e6).trans e7).polynomial (bv1 lenE (by simp)), ← hlenEq,
                    (((e4.trans e6).trans e7).polynomial bv2).trans hstEq2,
                    ((e6.trans e7).polynomial bv4).trans hnlEq4]
                  have hnat : len = (len - startNat - newLenNat) + startNat + newLenNat := by omega
                  have hcast := congrArg (fun n : Nat => (n : F)) hnat
                  push_cast at hcast
                  linear_combination hcast
                obtain ⟨a8, e8⟩ := Compiler.emitRange48_active h8 e7.layout e7.valid
                  (e17.bound he) hremB ((e17.polynomial he).trans hact) hremEq
                  (by unfold sliceBound at hlenLt; omega)
                have e18 := e17.trans e8
                let izVal : F := if newLenNat = 0 then 1 else 0
                let invVal : F := if newLenNat = 0 then 0 else (newLenNat : F)⁻¹
                let outBaseVal : F := if newLenNat = 0 then 0 else ramAddr (base + startNat)
                obtain ⟨a9, e9, bIz, haIz⟩ := Compiler.fresh_complete h9 e8.layout e8.valid izVal
                obtain ⟨a10, e10, bInv, haInv⟩ := Compiler.fresh_complete h10 e9.layout e9.valid invVal
                obtain ⟨a11, e11, bOut, haOut⟩ := Compiler.fresh_complete h11 e10.layout e10.valid outBaseVal
                have e9_11 := (e9.trans e10).trans e11
                have e1_11 := e18.trans e9_11
                have e6_11 := ((e6.trans e7).trans e8).trans e9_11
                have e4_11 := e4.trans e6_11
                have e2_11 := e2.trans e4_11
                have hIz11 : a11 isZeroVar = izVal := ((e10.trans e11).agree isZeroVar bIz).trans haIz
                have hInv11 : a11 invNewVar = invVal := (e11.agree invNewVar bInv).trans haInv
                have hOut11 : a11 outBaseVar = outBaseVal := haOut
                have hst11 : startE.denote a11 = (startNat : F) := (e4_11.polynomial bv2).trans hstEq2
                have hnl11 : newLenE.denote a11 = (newLenNat : F) := (e6_11.polynomial bv4).trans hnlEq4
                have hbase11 : baseE.denote a11 = (if len = 0 then 0 else ramAddr base) :=
                  (e2_11.polynomial (bv1 baseE (by simp))).trans hbaseEq.symm
                have bIz11 : isZeroVar < s11.nextVar := lt_of_lt_of_le bIz (e10.trans e11).increase
                have bInv11 : invNewVar < s11.nextVar := lt_of_lt_of_le bInv e11.increase
                have e12' := Compiler.boolean_complete h12 e11.layout e11.valid
                  (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, bIz11])
                  (by change a11 isZeroVar = 0 ∨ a11 isZeroVar = 1
                      rw [hIz11]; by_cases h0 : newLenNat = 0 <;> simp [izVal, h0])
                have e13' := Compiler.guarded_complete h13 e12'.layout e12'.valid
                  ((e1_11.trans e12').bound he)
                  (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                    lt_of_lt_of_le bIz11 e12'.increase, (e6_11.trans e12').bound bv4])
                  (Or.inr (by
                    change a11 isZeroVar * newLenE.denote a11 = 0
                    rw [hIz11, hnl11]; by_cases h0 : newLenNat = 0 <;> simp [izVal, h0]))
                have e12_13 := e12'.trans e13'
                have e14' := Compiler.guarded_complete h14 e13'.layout e13'.valid
                  ((e1_11.trans e12_13).bound he)
                  (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                    lt_of_lt_of_le bIz11 e12_13.increase, (e6_11.trans e12_13).bound bv4,
                    lt_of_lt_of_le bInv11 e12_13.increase])
                  (Or.inr (by
                    change (1 - a11 isZeroVar) * (1 - newLenE.denote a11 * a11 invNewVar) = 0
                    rw [hIz11, hnl11, hInv11]
                    by_cases h0 : newLenNat = 0
                    · simp [izVal, h0]
                    · have hneF : (newLenNat : F) ≠ 0 :=
                        fun hz => h0 (hSmall newLenNat hnlB hz)
                      simp [izVal, invVal, h0, mul_inv_cancel₀ hneF]))
                have e12_14 := e12_13.trans e14'
                have e15' := Compiler.guarded_complete h15 e14'.layout e14'.valid
                  ((e1_11.trans e12_14).bound he)
                  (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                    lt_of_lt_of_le bIz11 e12_14.increase, lt_of_lt_of_le bOut e12_14.increase])
                  (Or.inr (by
                    change a11 isZeroVar * a11 outBaseVar = 0
                    rw [hIz11, hOut11]; by_cases h0 : newLenNat = 0 <;> simp [izVal, outBaseVal, h0]))
                have e12_15 := e12_14.trans e15'
                have e16' := Compiler.guarded_complete h16 e15'.layout e15'.valid
                  ((e1_11.trans e12_15).bound he)
                  (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                    lt_of_lt_of_le bIz11 e12_15.increase, lt_of_lt_of_le bOut e12_15.increase,
                    (e2_11.trans e12_15).bound (bv1 baseE (by simp)),
                    (e4_11.trans e12_15).bound bv2])
                  (Or.inr (by
                    change (1 - a11 isZeroVar) *
                      (a11 outBaseVar - (baseE.denote a11 + startE.denote a11)) = 0
                    rw [hIz11, hOut11, hbase11, hst11]
                    by_cases h0 : newLenNat = 0
                    · simp [izVal, h0]
                    · have hlenNe0 : len ≠ 0 := by omega
                      have hstLt : startNat < len := by omega
                      have hcontig := hRamContig target base len hcellsFin startNat hstLt
                      simp [izVal, outBaseVal, h0, hlenNe0, hcontig]))
                have e12_16 := e12_15.trans e16'
                have e6_16 := e6_11.trans e12_16
                have e4_16 := e4_11.trans e12_16
                have e2_16 := e2_11.trans e12_16
                obtain ⟨_, _, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
                have hcn : target.checkNames program.enums = .ok () := by
                  simpa [MutTy.checkNames] using Compiler.layout_checkNames hlay1
                have hm1 := ActiveEventsBounded.mono_agree e2_16.increase e2_16.agree hEvB1
                have hm2 := ActiveEventsBounded.mono_agree e4_16.increase e4_16.agree hEvB2
                have hm4 := ActiveEventsBounded.mono_agree e6_16.increase e6_16.agree hEvB4
                have tr12 := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
                  (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2) hsm.1 hstm.1 hsm.2.2.1 hstm.2.2.1
                have trAll := tr12.append (tr4.of_events_eq hm4.2.1 hm4.2.2.1 hm4.2.2.2)
                  (hsm.1.trans hstm.1) hnlm.1 (hsm.2.2.1.trans hstm.2.2.1) hnlm.2.2.1
                refine ⟨a11, e1_11.trans e12_16,
                  Compiler.bounded_mutSlice.mpr ⟨by simp [ArithExpr.inBounds,
                    Scalar.Circuit.ArithExpr.inBounds, lt_of_lt_of_le bOut e12_16.increase],
                    e6_16.bound bv4⟩,
                  e6_16.bound bt4, ?_,
                  fun hmut => (e6_16.polynomial bt4).trans (hts4 hmut),
                  (hm1.1.append hm2.1).append hm4.1, ⟨trAll⟩, hHW3, hRW3⟩
                simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                  Scalar.Circuit.ArithExpr.denote, hOut11, hnl11, mapDualAddress]
                have houtEq : outBaseVal =
                    if newLenNat = 0 then 0 else ramAddr (if newLenNat = 0 then 0 else base + startNat) := by
                  by_cases h0 : newLenNat = 0 <;> simp [outBaseVal, h0]
                rw [houtEq]
                exact Compiler.decode_mutSlice hcn _ (newLenNat : F)
  · -- hint
    intro locals keyExpr before t rts keyVal after t' rts' type channel _ c hcTyped ihK
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨kRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    split at r1
    · simp at r1
    · obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r3
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      obtain ⟨a1, e1, _, bt1, _, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
        ihK h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
          hHSub hRPres hLP hHP hRP htS htB
      have hcSpec : c.type = type ∧ c.wellFormed program.enums = true := by
        simpa [MutValue.WellTyped, MutValue.hasType] using hcTyped
      obtain ⟨a2, e2, bres, hdec2⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
        e1.layout e1.valid c.toValue (by simp [hcSpec.1]) (by simp [hcSpec.2])
      have e12 := e1.trans e2
      have hdecSym : ((result.map ArithExpr.var).map (ArithExpr.denote a2)).decode
          program.enums = some c.toValue := by
        rw [symOfVars_denote']; exact hdec2
      obtain ⟨a3, e3⟩ := Compiler.validateValue_complete htags h3 e2.layout e2.valid
        (e12.bound he) bres (Or.inr ⟨c.toValue, hdecSym⟩)
      have e23 := e2.trans e3
      have hm1 := ActiveEventsBounded.mono_agree e23.increase e23.agree hEvB1
      exact ⟨a3, e12.trans e3, bres.mono e3.increase, e23.bound bt1,
        by rw [mapDualAddress_constant]; exact e3.decoded_value bres hdecSym,
        fun hmut => (e23.polynomial bt1).trans (hts1 hmut),
        hm1.1, ⟨tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2⟩, hHW1, hRW1⟩
  · -- neg
    intro locals expr before t rts input after t' rts' sVal _ hneg ihE
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨vRes, _, h1, r1⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨poly, _, h2, fin⟩ := Compiler.bind_ok.mp r1
    obtain ⟨hval, rfl⟩ := Compiler.asField_ok h2
    obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
    obtain ⟨a, ext, bv, bt, hdec, hts', hEvB, htr, hHW', hRW'⟩ :=
      ihE h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    rw [hval] at bv hdec
    have hwf' : mapDualAddress heapAddr ramAddr input = .field (poly.denote a) :=
      Option.some.inj (hdec.symm.trans (by
        rw [Compiler.MutWireValue.map_field]; exact Compiler.decode_field program.enums (poly.denote a)))
    cases input with
    | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ => simp [evalNeg] at hneg
    | field x =>
        simp only [mapDualAddress, MutValue.field.injEq] at hwf'
        simp only [evalNeg, Except.ok.injEq] at hneg
        subst sVal
        refine ⟨a, ext, by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bv,
          bt, ?_, hts', hEvB, htr, hHW', hRW'⟩
        simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
          Scalar.Circuit.ArithExpr.denote, ← hwf', zero_sub, mapDualAddress]
        exact Compiler.decode_field program.enums (-x)
  · -- binary
    intro locals lhs before t rts lv mid tm rtsm rhs rv after t' rts' op sVal hl hr hcomp ihL ihR
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨lPoly, _, h2, r2⟩ := Compiler.bind_ok.mp r1
    obtain ⟨hlVal, rfl⟩ := Compiler.asField_ok h2
    obtain ⟨rRes, s2, h3, r3⟩ := Compiler.bind_ok.mp r2
    obtain ⟨rPoly, _, h4, r4⟩ := Compiler.bind_ok.mp r3
    obtain ⟨hrVal, rfl⟩ := Compiler.asField_ok h4
    have hlm := hl.mono
    have hrm := hr.mono
    have hMidPres := hrm.2.2.trans hRPres
    obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
      exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
    obtain ⟨x1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
      ihL h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
        (hrm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hrm.1.trans htB)
    obtain ⟨_, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hl.toExact hLP hHP hRP hMidPres
    have htMid : isMutable = true → lRes.nextTs.denote x1 = (tm : F) ∧
        rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun hmut => by
      have ⟨hrl, hrlLt⟩ := hl.rts_inv (htS hmut).2.1 (htS hmut).2.2
      exact ⟨hts1 hmut, hrl, hrlLt⟩
    obtain ⟨x2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
      ihR h3 e1.layout e1.valid
        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
        (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
        hHSub hRPres hLP hHmP hRmP htMid htB
    rw [hlVal, Compiler.bounded_field] at bv1
    rw [hrVal, Compiler.bounded_field] at bv2
    rw [hlVal] at hdec1; rw [hrVal] at hdec2
    have hdec1_2 := e2.decoded_value (Compiler.bounded_field.mpr bv1) hdec1
    have hm1 := ActiveEventsBounded.mono_agree e2.increase e2.agree hEvB1
    have tr12 := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append tr2 hlm.1 hrm.1 hlm.2.2.1 hrm.2.2.1
    have hEvB12 := hm1.1.append hEvB2
    cases lv with
    | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ => simp [evalBinOp] at hcomp
    | field lv =>
        cases rv with
        | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ => simp [evalBinOp] at hcomp
        | field rv =>
            have h1f : ((MutWireValue.field lPoly).map (ArithExpr.denote x2)).decode program.enums =
                some (.field (lPoly.denote x2)) := by
              rw [Compiler.MutWireValue.map_field]
              exact Compiler.decode_field program.enums (lPoly.denote x2)
            have h2f : ((MutWireValue.field rPoly).map (ArithExpr.denote x2)).decode program.enums =
                some (.field (rPoly.denote x2)) := by
              rw [Compiler.MutWireValue.map_field]
              exact Compiler.decode_field program.enums (rPoly.denote x2)
            have hlEq : lPoly.denote x2 = lv :=
              MutValue.field.inj (Option.some.inj (h1f.symm.trans (by simpa [mapDualAddress] using hdec1_2)))
            have hrEq : rPoly.denote x2 = rv :=
              MutValue.field.inj (Option.some.inj (h2f.symm.trans (by simpa [mapDualAddress] using hdec2)))
            cases op with
            | add =>
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
                simp only [evalBinOp, Except.ok.injEq] at hcomp; subst sVal
                exact ⟨x2, e1.trans e2,
                  by simp [Compiler.bounded_field, ArithExpr.inBounds,
                    Scalar.Circuit.ArithExpr.inBounds, e2.bound bv1, bv2], bt2,
                  by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                      Scalar.Circuit.ArithExpr.denote, hlEq, hrEq, mapDualAddress]
                     exact Compiler.decode_field program.enums _,
                  hts2, hEvB12, ⟨tr12⟩, hHW2, hRW2⟩
            | sub =>
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
                simp only [evalBinOp, Except.ok.injEq] at hcomp; subst sVal
                exact ⟨x2, e1.trans e2,
                  by simp [Compiler.bounded_field, ArithExpr.inBounds,
                    Scalar.Circuit.ArithExpr.inBounds, e2.bound bv1, bv2], bt2,
                  by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                      Scalar.Circuit.ArithExpr.denote, hlEq, hrEq, mapDualAddress]
                     exact Compiler.decode_field program.enums _,
                  hts2, hEvB12, ⟨tr12⟩, hHW2, hRW2⟩
            | mul =>
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
                simp only [evalBinOp, Except.ok.injEq] at hcomp; subst sVal
                exact ⟨x2, e1.trans e2,
                  by simp [Compiler.bounded_field, ArithExpr.inBounds,
                    Scalar.Circuit.ArithExpr.inBounds, e2.bound bv1, bv2], bt2,
                  by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                      Scalar.Circuit.ArithExpr.denote, hlEq, hrEq, mapDualAddress]
                     exact Compiler.decode_field program.enums _,
                  hts2, hEvB12, ⟨tr12⟩, hHW2, hRW2⟩
            | div =>
                obtain ⟨inv, s3, h5, r5⟩ := Compiler.bind_ok.mp r4
                obtain ⟨⟨⟩, s4, h6, fin⟩ := Compiler.bind_ok.mp r5
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                by_cases hrz : rv = 0
                · simp [evalBinOp, hrz] at hcomp
                · simp only [evalBinOp, hrz, ↓reduceIte, Except.ok.injEq] at hcomp
                  subst sVal
                  obtain ⟨x3, e3, binv, hinvEq⟩ :=
                    Compiler.fresh_complete h5 e2.layout e2.valid rv⁻¹
                  have e13 := (e1.trans e2).trans e3
                  have hr3 : rPoly.denote x3 = rv := (e3.polynomial bv2).trans hrEq
                  have hl3 : lPoly.denote x3 = lv := (e3.polynomial (e2.bound bv1)).trans hlEq
                  have e4 := Compiler.guarded_complete h6 e3.layout e3.valid (e13.bound he)
                    (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      e3.bound bv2, binv])
                    (Or.inr (by
                      change rPoly.denote x3 * x3 inv - 1 = 0
                      rw [hr3, hinvEq, mul_inv_cancel₀ hrz, sub_self]))
                  have e34 := e3.trans e4
                  have hm12 := ActiveEventsBounded.mono_agree e34.increase e34.agree hEvB12
                  exact ⟨x3, e13.trans e4,
                    by simp [Compiler.bounded_field, ArithExpr.inBounds,
                      Scalar.Circuit.ArithExpr.inBounds,
                      (e2.trans e34).bound bv1, lt_of_lt_of_le binv e4.increase],
                    e34.bound bt2,
                    by simp only [Compiler.MutWireValue.map_field, ArithExpr.denote,
                        Scalar.Circuit.ArithExpr.denote, hl3, hinvEq, mapDualAddress,
                        div_eq_mul_inv]
                       exact Compiler.decode_field program.enums _,
                    fun hmut => (e34.polynomial bt2).trans (hts2 hmut),
                    hm12.1, ⟨tr12.of_events_eq hm12.2.1 hm12.2.2.1 hm12.2.2.2⟩, hHW2, hRW2⟩
  · -- assertEq
    intro locals lhs before t rts lv mid tm rtsm rhs rv after t' rts' assertion sVal
      hl hr haeq ihL ihR
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    obtain ⟨_, hsame, rfl⟩ := evalAssertEq_ok.mp haeq
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
    split at r2
    · simp at r2
    · obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      have hlm := hl.mono
      have hrm := hr.mono
      have hMidPres := hrm.2.2.trans hRPres
      obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
        exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
      obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
        ihL h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
          (hrm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hrm.1.trans htB)
      obtain ⟨_, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hl.toExact hLP hHP hRP hMidPres
      have htMid : isMutable = true → lRes.nextTs.denote a1 = (tm : F) ∧
          rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun hmut => by
        have ⟨hrl, hrlLt⟩ := hl.rts_inv (htS hmut).2.1 (htS hmut).2.2
        exact ⟨hts1 hmut, hrl, hrlLt⟩
      obtain ⟨a2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
        ihR h2 e1.layout e1.valid
          (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
          (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
          hHSub hRPres hLP hHmP hRmP htMid htB
      have e12 := e1.trans e2
      have hdec1_2 := e2.decoded_value bv1 hdec1
      rw [hsame] at hdec1_2
      have e3 := Compiler.constrainValue_decoded_complete hdecls h3 e2.layout e2.valid
        (e12.bound he) (bv1.mono e2.increase) bv2 hdec1_2 hdec2
      have hm1 := ActiveEventsBounded.mono_agree (e2.trans e3).increase (e2.trans e3).agree hEvB1
      have hm2 := ActiveEventsBounded.mono_agree e3.increase e3.agree hEvB2
      exact ⟨a2, e12.trans e3, Compiler.bounded_tuple.mpr (by simp), e3.bound bt2,
        by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil, mapDualAddress] using
          Compiler.decode_tuple hdecls htags .nil,
        fun hmut => (e3.polynomial bt2).trans (hts2 hmut),
        hm1.1.append hm2.1,
        ⟨(tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
          (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2)
          hlm.1 hrm.1 hlm.2.2.1 hrm.2.2.1⟩, hHW2, hRW2⟩
  · -- ptrEq
    intro locals lhs before t rts mid tm rtsm rhs after t' rts' target i1 i2
      hl hr hb1 hb2 ihL ihR
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
    cases t1 with
    | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
    | ptr target1 =>
        cases ws1 with
        | nil => simp at r1
        | cons a1 ws1 => cases ws1 with
          | cons => simp at r1
          | nil =>
              dsimp only at r1
              obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
              rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
              cases t2 with
              | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
              | ptr target2 =>
                  cases ws2 with
                  | nil => simp at r2
                  | cons a2 ws2 => cases ws2 with
                    | cons => simp at r2
                    | nil =>
                        dsimp only at r2
                        split at r2
                        · simp at r2
                        · obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                          have hlm := hl.mono
                          have hrm := hr.mono
                          have hMidPres := hrm.2.2.trans hRPres
                          obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
                            exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
                          obtain ⟨x1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                            ihL h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                              (hrm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hrm.1.trans htB)
                          obtain ⟨_, hHmP, hRmP⟩ :=
                            exactEvalExpr_mutPtrsTyped hl.toExact hLP hHP hRP hMidPres
                          have htMid : isMutable = true → ts1.denote x1 = (tm : F) ∧
                              rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun hmut => by
                            have ⟨hrl, hrlLt⟩ := hl.rts_inv (htS hmut).2.1 (htS hmut).2.2
                            exact ⟨hts1 hmut, hrl, hrlLt⟩
                          obtain ⟨x2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
                            ihR h2 e1.layout e1.valid
                              (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                              (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                              hHSub hRPres hLP hHmP hRmP htMid htB
                          have hp1 := Compiler.ptr_decoded_eq hdec1
                          simp only [mapDualAddress] at hp1
                          have ha1Eq := (MutValue.ptr.inj hp1).2
                          have hp2 := Compiler.ptr_decoded_eq hdec2
                          simp only [mapDualAddress] at hp2
                          have ha2Eq := (MutValue.ptr.inj hp2).2
                          have bDiff : (ArithExpr.sub a1 a2).inBounds s2.nextVar = true := by
                            simp [Scalar.Circuit.ArithExpr.inBounds,
                              e2.bound (bv1 a1 (by simp)), bv2 a2 (by simp)]
                          obtain ⟨x3, e3, beq⟩ :=
                            Compiler.equalIndicator_complete h3 e2.layout e2.valid bDiff
                          have hlenLe := hHSub.length_le
                          have hiff : a1.denote x3 = a2.denote x3 ↔ i1 = i2 := by
                            rw [e3.polynomial (e2.bound (bv1 a1 (by simp))),
                              e2.polynomial (bv1 a1 (by simp)), ← ha1Eq,
                              e3.polynomial (bv2 a2 (by simp)), ← ha2Eq]
                            exact ⟨hHeapInj i1 (lt_of_lt_of_le hb1 hlenLe) i2
                              (lt_of_lt_of_le hb2 hlenLe), congrArg heapAddr⟩
                          have hind := Compiler.equalIndicator_sound h3 e3.valid.constraints
                          change eqE.denote x3 =
                            if a1.denote x3 - a2.denote x3 = 0 then 1 else 0 at hind
                          have heqVal : eqE.denote x3 = if i1 = i2 then 1 else 0 := by
                            rw [hind]; simp only [sub_eq_zero, hiff]
                          have hm1 := ActiveEventsBounded.mono_agree (e2.trans e3).increase (e2.trans e3).agree hEvB1
                          have hm2 := ActiveEventsBounded.mono_agree e3.increase e3.agree hEvB2
                          exact ⟨x3, (e1.trans e2).trans e3, Compiler.bounded_field.mpr beq,
                            e3.bound bt2,
                            by simpa [Compiler.MutWireValue.map_field, heqVal, mapDualAddress] using
                              Compiler.decode_field program.enums (if i1 = i2 then (1 : F) else 0),
                            fun hmut => (e3.polynomial bt2).trans (hts2 hmut),
                            hm1.1.append hm2.1,
                            ⟨(tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
                              (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2)
                              hlm.1 hrm.1 hlm.2.2.1 hrm.2.2.1⟩, hHW2, hRW2⟩
  · -- mutPtrEq
    intro locals lhs before t rts mid tm rtsm rhs after t' rts' target i1 i2
      hl hr hb1 hb2 ihL ihR
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
    cases t1 with
    | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
    | mutPtr target1 =>
        cases ws1 with
        | nil => simp at r1
        | cons a1 ws1 => cases ws1 with
          | cons => simp at r1
          | nil =>
              dsimp only at r1
              obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
              rcases rRes with ⟨⟨t2, ws2⟩, ts2, evs2⟩
              cases t2 with
              | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
              | mutPtr target2 =>
                  cases ws2 with
                  | nil => simp at r2
                  | cons a2 ws2 => cases ws2 with
                    | cons => simp at r2
                    | nil =>
                        dsimp only at r2
                        split at r2
                        · simp at r2
                        · obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                          have hlm := hl.mono
                          have hrm := hr.mono
                          have hMidPres := hrm.2.2.trans hRPres
                          obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
                            exactEvalExpr_preserves_slicesValid hl.toExact hEnvS hHeapS hRamS
                          obtain ⟨x1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
                            ihL h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                              (hrm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hrm.1.trans htB)
                          obtain ⟨hP1, hHmP, hRmP⟩ :=
                            exactEvalExpr_mutPtrsTyped hl.toExact hLP hHP hRP hMidPres
                          obtain ⟨hP2, _, _⟩ :=
                            exactEvalExpr_mutPtrsTyped hr.toExact hLP hHmP hRmP hRPres
                          have htMid : isMutable = true → ts1.denote x1 = (tm : F) ∧
                              rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun hmut => by
                            have ⟨hrl, hrlLt⟩ := hl.rts_inv (htS hmut).2.1 (htS hmut).2.2
                            exact ⟨hts1 hmut, hrl, hrlLt⟩
                          obtain ⟨x2, e2, bv2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
                            ihR h2 e1.layout e1.valid
                              (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
                              (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
                              hHSub hRPres hLP hHmP hRmP htMid htB
                          have hp1 := Compiler.mutPtr_decoded_eq hdec1
                          simp only [mapDualAddress] at hp1
                          have ha1Eq := (MutValue.mutPtr.inj hp1).2
                          have hp2 := Compiler.mutPtr_decoded_eq hdec2
                          simp only [mapDualAddress] at hp2
                          have ha2Eq := (MutValue.mutPtr.inj hp2).2
                          have bDiff : (ArithExpr.sub a1 a2).inBounds s2.nextVar = true := by
                            simp [Scalar.Circuit.ArithExpr.inBounds,
                              e2.bound (bv1 a1 (by simp)), bv2 a2 (by simp)]
                          obtain ⟨x3, e3, beq⟩ :=
                            Compiler.equalIndicator_complete h3 e2.layout e2.valid bDiff
                          have hwSame : ramCellWidth program.enums finalRam i1 =
                              ramCellWidth program.enums finalRam i2 := by
                            simp only [MutPtrsTyped] at hP1 hP2
                            unfold ramCellWidth
                            cases hfi1 : finalRam[i1]? with
                            | none => simp [hfi1] at hP1
                            | some v1 =>
                                cases hfi2 : finalRam[i2]? with
                                | none => simp [hfi2] at hP2
                                | some v2 =>
                                    simp only [hfi1, Option.map_some, Option.some.injEq] at hP1
                                    simp only [hfi2, Option.map_some, Option.some.injEq] at hP2
                                    simp [hP1, hP2]
                          have hiff : a1.denote x3 = a2.denote x3 ↔ i1 = i2 := by
                            rw [e3.polynomial (e2.bound (bv1 a1 (by simp))),
                              e2.polynomial (bv1 a1 (by simp)), ← ha1Eq,
                              e3.polynomial (bv2 a2 (by simp)), ← ha2Eq]
                            exact ⟨hRamInj i1 (lt_of_lt_of_le hb1 hRPres.1) i2
                              (lt_of_lt_of_le hb2 hRPres.1) hwSame, congrArg ramAddr⟩
                          have hind := Compiler.equalIndicator_sound h3 e3.valid.constraints
                          change eqE.denote x3 =
                            if a1.denote x3 - a2.denote x3 = 0 then 1 else 0 at hind
                          have heqVal : eqE.denote x3 = if i1 = i2 then 1 else 0 := by
                            rw [hind]; simp only [sub_eq_zero, hiff]
                          have hm1 := ActiveEventsBounded.mono_agree (e2.trans e3).increase (e2.trans e3).agree hEvB1
                          have hm2 := ActiveEventsBounded.mono_agree e3.increase e3.agree hEvB2
                          exact ⟨x3, (e1.trans e2).trans e3, Compiler.bounded_field.mpr beq,
                            e3.bound bt2,
                            by simpa [Compiler.MutWireValue.map_field, heqVal, mapDualAddress] using
                              Compiler.decode_field program.enums (if i1 = i2 then (1 : F) else 0),
                            fun hmut => (e3.polynomial bt2).trans (hts2 hmut),
                            hm1.1.append hm2.1,
                            ⟨(tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append
                              (tr2.of_events_eq hm2.2.1 hm2.2.2.1 hm2.2.2.2)
                              hlm.1 hrm.1 hlm.2.2.1 hrm.2.2.1⟩, hHW2, hRW2⟩
  · -- call
    intro locals cArgs before t rts vals mid tm rtsm cname sVal after t' rts'
      hargs hcallee ihArgs ihCallee
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    cases hf : program.findSignature? cname with
    | none => simp [Compiler.lowerExpr, hf] at hlow
    | some callee =>
        simp only [Compiler.lowerExpr, hf] at hlow
        split at hlow
        · simp at hlow
        · rename_i hallow
          obtain ⟨⟨argVals, tArgs, evsArgs⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
          split at r1
          · simp at r1
          · obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
            obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
            obtain ⟨⟨⟩, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
            obtain ⟨⟨⟩, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
            have ham := hargs.mono
            have hcm := hcallee.mono
            have hMidPres := hcm.2.2.trans hRPres
            obtain ⟨_, hValsSTup, hHeap1S, hRam1S⟩ :=
              exactEvalExpr_preserves_slicesValid (FullTimedExpr.tuple hargs).toExact hEnvS hHeapS hRamS
            have hValsS : ∀ v ∈ vals, ValueSlicesValid mid.2 v := by
              simpa [valueSlicesValid_tuple] using hValsSTup
            obtain ⟨a1, e1, bArgs, bt1, hdecArgs, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
              ihArgs h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
                (hcm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hcm.1.trans htB)
            obtain ⟨hValsP, hHmP, hRmP⟩ :=
              exactEvalExpr_mutPtrsTyped (ExactEvalExpr.tuple (ExactEvalArgs.cons (ExactEvalExpr.tuple (by
                have h' := (FullTimedExpr.tuple hargs).toExact; cases h'; assumption)) .nil))
                hLP hHP hRP hMidPres
            have hValsP' : ∀ v ∈ vals, MutPtrsTyped finalRam v := by
              have h0 : MutPtrsTyped finalRam (MutValue.tuple vals) := by
                simpa [MutPtrsTyped] using hValsP
              simpa [MutPtrsTyped] using h0
            have hfnWT := evalFn_preserves_wellTyped hcheck hf hHW1 hRW1 hcallee.toExact.toEvalFn
            obtain ⟨a2, e2, bres, hresDec⟩ := Compiler.freshValue_decoded_complete
              hdecls htags h2 e1.layout e1.valid (mapDualAddress heapAddr ramAddr sVal)
              (by simp [mapDualAddress_type, hfnWT.1])
              (by simp [mapDualAddress_wellFormed, hfnWT.2.1])
            have e12 := e1.trans e2
            have e3 := Compiler.boolean_complete h3 e2.layout e2.valid (e12.bound he)
              (Or.inr ((e12.polynomial he).trans hact))
            have e13 := e12.trans e3
            have hdecArgs3 := (e2.trans e3).decoded_values bArgs hdecArgs
            obtain ⟨a4, e4⟩ := Compiler.validateValues_complete htags h4 e3.layout e3.valid
              (e13.bound he) (fun w hw => (bArgs w hw).mono (e2.trans e3).increase)
              (Or.inr (fun w hw => by
                have h := Compiler.DecodesValues.each hdecArgs3
                exact h _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
            have e14 := e13.trans e4
            have hresDecSym : ((result.map ArithExpr.var).map (ArithExpr.denote a4)).decode
                program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
              rw [symOfVars_denote', (e3.trans e4).variables bres]; exact hresDec
            obtain ⟨a5, e5⟩ := Compiler.validateValue_complete htags h5 e4.layout e4.valid
              (e14.bound he) (bres.mono (e3.trans e4).increase) (Or.inr ⟨_, hresDecSym⟩)
            have e15 := e14.trans e5
            have e25 := ((e2.trans e3).trans e4).trans e5
            have e35 := (e3.trans e4).trans e5
            have hdecArgs5 := e25.decoded_values bArgs hdecArgs
            have hresDec5 : (result.map a5).decode program.enums =
                some (mapDualAddress heapAddr ramAddr sVal) := by
              rw [e35.variables bres]; exact hresDec
            have hCalleeRes := ihCallee hHW1 hRW1 hValsS hHeap1S hRam1S hHSub hRPres hValsP' hHmP hRmP htB
            cases hmutC : callee.isMutable with
            | true =>
                simp only [hmutC, ↓reduceIte] at r6
                obtain ⟨tAfter, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
                obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                have hmutSelf : isMutable = true := by
                  cases isMutable <;> simp [hmutC] at hallow ⊢
                subst hmutSelf
                obtain ⟨a6, e6, btA, htAVal⟩ :=
                  Compiler.fresh_complete h6 e5.layout e5.valid (t' : F)
                have e16 := e15.trans e6
                have e26 := e25.trans e6
                have e36 := e35.trans e6
                let send : MutSend F := MutSend.mk cname argVals result (some (tArgs, tAfter)) enable
                have hsendB : send.inBounds s6.nextVar = true := by
                  have hresW : result.words.all (· < s6.nextVar) = true := by
                    rw [List.all_eq_true]
                    intro v hv'
                    have hb' := (bres.mono e36.increase) (.var v) (by simp [hv'])
                    simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hb'
                  have hargW : (argVals.flatMap MutWireValue.words).all
                      (ArithExpr.inBounds s6.nextVar) = true := by
                    rw [List.all_eq_true]
                    intro p hp
                    obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                    exact (bArgs w hw).mono e26.increase p hpw
                  simp [send, MutSend.inBounds, hresW, e16.bound he, hargW, e26.bound bt1, btA]
                have hts6 : tArgs.denote a6 = (tm : F) := (e26.polynomial bt1).trans (hts1 rfl)
                have e7 := Compiler.emitSend_complete h7 e6.layout e6.valid hsendB (fun _ hnone => by
                  simp [MutSend.message] at hnone)
                have ⟨hrtsmLen, hrtsmLt⟩ := (FullTimedExpr.tuple hargs).rts_inv
                  (htS rfl).2.1 (htS rfl).2.2
                simp only [hf, hmutC, Option.map_some] at hCalleeRes
                obtain ⟨childTr⟩ := hCalleeRes hrtsmLen hrtsmLt
                  (argVals.map (MutWireValue.map (ArithExpr.denote a6))) (result.map a6)
                  (e26.decoded_values bArgs hdecArgs)
                  (by rw [e36.variables bres]; exact hresDec)
                have hclaimEq : send.callClaim? a6 =
                    some ⟨(cname, argVals.map (MutWireValue.map (ArithExpr.denote a6)),
                      result.map a6), (tm : F), (t' : F)⟩ := by
                  simp [send, MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                    MutMessage.payload, hts6, htAVal]
                have trCall := ExprTrace.of_mutCall ((e16.polynomial he).trans hact) hclaimEq childTr
                have e27 := e26.trans e7
                have hm1 := ActiveEventsBounded.mono_agree e27.increase e27.agree hEvB1
                have trAll := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append trCall
                  ham.1 hcm.1 ham.2.2.1 hcm.2.2.1
                have hEvCall : ActiveEventsBounded s7.nextVar a6 [.call send] := by
                  simpa [ActiveEventsBounded, ActiveEventBounded] using
                    MutSend.inBounds_mono e7.increase hsendB
                exact ⟨a6, e16.trans e7, bres.mono (e36.trans e7).increase,
                  by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
                    lt_of_lt_of_le btA e7.increase,
                  by rw [symOfVars_denote', e36.variables bres]; exact hresDec,
                  fun _ => htAVal,
                  hm1.1.append hEvCall,
                  ⟨trAll⟩, hfnWT.2.2.1, hfnWT.2.2.2.1⟩
            | false =>
                simp only [hmutC, Bool.false_eq_true, ↓reduceIte] at r6
                obtain ⟨⟨⟩, s6, h6, fin⟩ := Compiler.bind_ok.mp r6
                obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                cases hcallee with
                | mutable hsigT _ _ => simp [hf, hmutC] at hsigT
                | pure _ _ _ =>
                    simp only [hf, hmutC, Option.map_some] at hCalleeRes
                    have hPureDer := hCalleeRes
                      (argVals.map (MutWireValue.map (ArithExpr.denote a5)))
                      (result.map a5) hdecArgs5 hresDec5
                    let send : MutSend F := MutSend.mk cname argVals result none enable
                    have hsendB : send.inBounds s5.nextVar = true := by
                      have hresW : result.words.all (· < s5.nextVar) = true := by
                        rw [List.all_eq_true]
                        intro v hv'
                        have hb' := (bres.mono e35.increase) (.var v) (by simp [hv'])
                        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hb'
                      have hargW : (argVals.flatMap MutWireValue.words).all
                          (ArithExpr.inBounds s5.nextVar) = true := by
                        rw [List.all_eq_true]
                        intro p hp
                        obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp
                        exact (bArgs w hw).mono e25.increase p hpw
                      simp [send, MutSend.inBounds, hresW, e15.bound he, hargW]
                    have e6 := Compiler.emitSend_complete h6 e5.layout e5.valid hsendB
                      (fun _ _ => by simpa [send, MutSend.message] using hPureDer)
                    have e26 := e25.trans e6
                    have hm1 := ActiveEventsBounded.mono_agree e26.increase e26.agree hEvB1
                    exact ⟨a5, e15.trans e6, bres.mono (e35.trans e6).increase, e26.bound bt1,
                      by rw [symOfVars_denote']; exact hresDec5,
                      fun hmut => (e26.polynomial bt1).trans (hts1 hmut),
                      hm1.1, ⟨tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2⟩,
                      hfnWT.2.2.1, hfnWT.2.2.2.1⟩
  · -- matchValue
    intro locals expr before t rts input mid tm rtsm arms binds body sVal after t' rts'
      hscrut hsel hbranch ihS ihB
      function isMutable cLoc enable curTs res b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerExpr] at hlow
    obtain ⟨⟨⟩, _, hc, r0⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨_, rfl⟩ := Compiler.lift_eq_ok hc
    obtain ⟨mType, _, ht', r1⟩ := Compiler.bind_ok.mp r0
    obtain ⟨hmType, rfl⟩ := Compiler.lift_eq_ok ht'
    obtain ⟨sRes, s1, h1, r2⟩ := Compiler.bind_ok.mp r1
    obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r2
    obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
    have hsm := hscrut.mono
    have hbm := hbranch.mono
    have hMidPres := hbm.2.2.trans hRPres
    obtain ⟨hTP1, hScrutS, hHeap1S, hRam1S⟩ :=
      exactEvalExpr_preserves_slicesValid hscrut.toExact hEnvS hHeapS hRamS
    obtain ⟨a1, e1, bs1, bt1, hdecS, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
      ihS h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
        (hbm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (hbm.1.trans htB)
    obtain ⟨hInP, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hscrut.toExact hLP hHP hRP hMidPres
    have hlocWf := decoded_env_wellFormed' hdecLoc
    have hlocTys := decoded_env_types' hdecLoc
    have hmType' : inferType program function isMutable (environmentTypes locals)
        (.matchValue expr arms) = .ok mType := by
      cases hinf : inferType program function isMutable
          (cLoc.map fun p => (p.1, p.2.type)) (.matchValue expr arms) with
      | error _ => simp [hinf, Except.mapError] at hmType
      | ok ty =>
          simp only [hinf, Except.mapError, Except.ok.injEq] at hmType
          subst ty; rwa [hlocTys]
    have hmatchWT := evalExpr_preserves_wellTyped hcheck
      (EvalExpr.matchValue hscrut.toExact.toEvalExpr hsel hbranch.toExact.toEvalExpr)
      hlocWf hHW hRW function isMutable mType hmType'
    obtain ⟨a2, e2, bres, hresDec⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
      e1.layout e1.valid (mapDualAddress heapAddr ramAddr sVal)
      (by simp [mapDualAddress_type, hmatchWT.1])
      (by simp [mapDualAddress_wellFormed, hmatchWT.2.1])
    have e12 := e1.trans e2
    have hresDecSym : ((result.map ArithExpr.var).map (ArithExpr.denote a2)).decode
        program.enums = some (mapDualAddress heapAddr ramAddr sVal) := by
      rw [symOfVars_denote']; exact hresDec
    obtain ⟨a3, e3⟩ := Compiler.validateValue_complete htags h3 e2.layout e2.valid
      (e12.bound he) bres (Or.inr ⟨_, hresDecSym⟩)
    have e13 := e12.trans e3
    have e23 := e2.trans e3
    have hBindsP := MutPtrsTyped.of_selectArm hInP hsel
    have hLocP' : ∀ p ∈ binds ++ locals, MutPtrsTyped finalRam p.2 := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact hBindsP p hp
      · exact hLP p hp
    have hEnvS' : EnvSlicesValid mid.2 (binds ++ locals) :=
      envSlicesValid_append.mpr ⟨ValueSlicesValid.of_selectArm hScrutS hsel, hEnvS.mono hTP1⟩
    have hBranchWrapped :
        ∀ {loc : Compiler.Locals F} {en cur : ArithExpr F} {res' : Compiler.Lowered F}
          {b0' a0' : Compiler.BuildState F} {init' : Var → F},
          Compiler.lowerExpr program function isMutable loc en cur body b0' = .ok (res', a0') →
          b0'.WellFormed →
          b0'.Valid rom (pureCallPred system rom) (fun _ => True) (fun _ => True) init' →
          Compiler.LocalsBounded b0'.nextVar loc →
          en.inBounds b0'.nextVar = true →
          cur.inBounds b0'.nextVar = true →
          en.denote init' = 1 →
          Compiler.DecodesEnvironment program.enums
            (Compiler.localsEnvironment loc init') (mapDualEnv heapAddr ramAddr (binds ++ locals)) →
          (isMutable = true → cur.denote init' = (tm : F)) →
          ∃ a, Compiler.Extension rom (pureCallPred system rom) (fun _ => True) (fun _ => True)
              b0' a0' init' a ∧
            Compiler.Bounded a0'.nextVar res'.value ∧
            res'.nextTs.inBounds a0'.nextVar = true ∧
            (res'.value.map (ArithExpr.denote a)).decode program.enums =
              some (mapDualAddress heapAddr ramAddr sVal) ∧
            (isMutable = true → res'.nextTs.denote a = (t' : F)) ∧
            ActiveEventsBounded a0'.nextVar a res'.events ∧
            Nonempty (ExprTrace system rom heapAddr ramAddr finalRam a res'.events
              mid.2 after.2 tm t' rtsm rts') ∧
            after.1.WellFormed program.enums ∧
            after.2.WellFormed program.enums := by
      intro loc en cur res' b0' a0' init' hlo hwf' hv' hlb' he' ht' hact' hdec' hcur'
      exact ihB hlo hwf' hv' hlb' he' ht' hact' hdec' hHW1 hRW1 hEnvS' hHeap1S hRam1S hHSub hRPres
        hLocP' hHmP hRmP (fun hmut => by
          have ⟨hrl, hrlLt⟩ := hscrut.rts_inv (htS hmut).2.1 (htS hmut).2.2
          exact ⟨hcur' hmut, hrl, hrlLt⟩) htB
    cases isMutable with
    | true =>
        simp only [↓reduceIte] at r4
        obtain ⟨tJoin, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
        obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
        obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
        obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        obtain ⟨a4, e4, btJ, htJVal⟩ :=
          Compiler.fresh_complete h4 e3.layout e3.valid (t' : F)
        have e14 := e13.trans e4
        have e24 := e23.trans e4
        have e34 := e3.trans e4
        obtain ⟨a5, e5, bSels, hex, hsum1, hArmsB5, ⟨trArms⟩, hHW2, hRW2⟩ :=
          lowerArms_trace_complete compiled h5 e4.layout e4.valid
            (hlb.mono e14.increase) (bs1.mono e24.increase) (e24.bound bt1)
            (bres.mono e34.increase)
            (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, btJ])
            (e14.bound he) ((e14.polynomial he).trans hact)
            (e24.decoded_value bs1 hdecS) (e34.decoded_value bres hresDecSym)
            (e14.environment hlb hdecLoc) hsel
            (fun _ => (e24.polynomial bt1).trans (hts1 rfl))
            (fun _ hopt => by cases hopt; exact htJVal) (fun _ _ => rfl) hBranchWrapped
        have e15 := e14.trans e5
        have e6 := Compiler.excludePairs_complete h6 e5.layout e5.valid bSels hex
        have e7 := Compiler.sum_complete h7 e6.layout e6.valid
          (fun s hs => e6.bound (bSels s hs)) ((e15.trans e6).bound he)
          (by rw [((e15.trans e6).polynomial he).trans hact]; exact hsum1)
        have e27 := (e24.trans e5).trans (e6.trans e7)
        have e57 := e6.trans e7
        have hm1 := ActiveEventsBounded.mono_agree e27.increase e27.agree hEvB1
        have hmArms := ActiveArmsBounded.mono_agree e57.increase e57.agree hArmsB5
        have trArms' : ExprTrace system rom heapAddr ramAddr finalRam a5
            [.choice armInfo] mid.2 after.2 tm t' rtsm rts' := trArms
        exact ⟨a5, (e15.trans e6).trans e7, bres.mono ((e34.trans e5).trans e57).increase,
          by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
            lt_of_lt_of_le btJ (e5.trans e57).increase,
          ((e34.trans e5).trans e57).decoded_value bres hresDecSym,
          fun _ => (e5.agree tJoin btJ).trans htJVal,
          hm1.1.append (by simpa [ActiveEventsBounded, ActiveEventBounded] using hmArms.1),
          ⟨(tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append trArms'
            hsm.1 hbm.1 hsm.2.2.1 hbm.2.2.1⟩,
          hHW2, hRW2⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at r4
        obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r4
        obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
        obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        obtain ⟨a5, e5, bSels, hex, hsum1, hArmsB5, ⟨trArms⟩, hHW2, hRW2⟩ :=
          lowerArms_trace_complete compiled h5 e3.layout e3.valid
            (hlb.mono e13.increase) (bs1.mono e23.increase) (e23.bound bt1)
            (bres.mono e3.increase) (by simp)
            (e13.bound he) ((e13.polynomial he).trans hact)
            (e23.decoded_value bs1 hdecS) (e3.decoded_value bres hresDecSym)
            (e13.environment hlb hdecLoc) hsel
            (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hBranchWrapped
        have e15 := e13.trans e5
        have e6 := Compiler.excludePairs_complete h6 e5.layout e5.valid bSels hex
        have e7 := Compiler.sum_complete h7 e6.layout e6.valid
          (fun s hs => e6.bound (bSels s hs)) ((e15.trans e6).bound he)
          (by rw [((e15.trans e6).polynomial he).trans hact]; exact hsum1)
        have e27 := (e23.trans e5).trans (e6.trans e7)
        have e57 := e6.trans e7
        have hm1 := ActiveEventsBounded.mono_agree e27.increase e27.agree hEvB1
        have hScrutEvs := Compiler.lowerExpr_pure_events h1
        have hArmsNil := lowerArms_pure_steps_ramOps h5 a5
        have trComb := (tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append trArms
          hsm.1 hbm.1 hsm.2.2.1 hbm.2.2.1
        have trEmpty : ExprTrace system rom heapAddr ramAddr finalRam a5 [] before.2 after.2
            t t' rts rts' :=
          trComb.of_events_eq
            (by simp [activeFnCallsOf, hScrutEvs, MutEvent.activeEvents_cons,
                MutEvent.activeEventsOf, hArmsNil.1])
            (by simp [hScrutEvs, MutEvent.activeRamOps_cons, MutEvent.activeRamOpsOf, hArmsNil.2.1])
            (by simp [hScrutEvs, MutEvent.activeSliceInits_cons, MutEvent.activeSliceInitsOf,
                hArmsNil.2.2])
        exact ⟨a5, (e15.trans e6).trans e7, bres.mono ((e3.trans e5).trans e57).increase,
          e27.bound bt1,
          ((e3.trans e5).trans e57).decoded_value bres hresDecSym,
          (fun h => by cases h),
          by simp [ActiveEventsBounded],
          ⟨trEmpty⟩,
          hHW2, hRW2⟩
  · -- nil
    intro locals store t rts function isMutable cLoc enable curTs vals nextTs evs b0 a0 init
      hlow hwf hv _ _ ht _ _ hHW hRW _ _ _ _ _ _ _ _ htS _
    simp only [Compiler.lowerArgs, Compiler.pure_ok, Prod.mk.injEq] at hlow
    rcases hlow with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨init, .refl hwf hv, by simp, ht, .nil, fun hm => (htS hm).1,
      by simp [ActiveEventsBounded], ⟨.empty⟩, hHW, hRW⟩
  · -- cons
    intro locals expr before t rts v mid tm rtsm exprs vs after t' rts' hhd htl ihH ihT
      function isMutable cLoc enable curTs vals nextTs evs b0 a0 init
      hlow hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS hHSub hRPres hLP hHP hRP htS htB
    simp only [Compiler.lowerArgs] at hlow
    obtain ⟨hRes, s1, h1, r1⟩ := Compiler.bind_ok.mp hlow
    obtain ⟨⟨tVals, tTs, tEvs⟩, s2, h2, fin⟩ := Compiler.bind_ok.mp r1
    obtain ⟨hEq, rfl⟩ := Compiler.pure_ok.mp fin
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    have hhm := hhd.mono
    have htm := htl.mono
    have hMidPres := htm.2.2.trans hRPres
    obtain ⟨hTP1, _, hHeap1S, hRam1S⟩ :=
      exactEvalExpr_preserves_slicesValid hhd.toExact hEnvS hHeapS hRamS
    obtain ⟨a1, e1, bv1, bt1, hdec1, hts1, hEvB1, ⟨tr1⟩, hHW1, hRW1⟩ :=
      ihH h1 hwf hv hlb he ht hact hdecLoc hHW hRW hEnvS hHeapS hRamS
        (htm.2.1.trans hHSub) hMidPres hLP hHP hRP htS (htm.1.trans htB)
    obtain ⟨_, hHmP, hRmP⟩ := exactEvalExpr_mutPtrsTyped hhd.toExact hLP hHP hRP hMidPres
    have htMid : isMutable = true → hRes.nextTs.denote a1 = (tm : F) ∧
        rtsm.length = mid.2.length ∧ ∀ x ∈ rtsm, x < tm := fun hmut => by
      have ⟨hrl, hrlLt⟩ := hhd.rts_inv (htS hmut).2.1 (htS hmut).2.2
      exact ⟨hts1 hmut, hrl, hrlLt⟩
    obtain ⟨a2, e2, bvs2, bt2, hdec2, hts2, hEvB2, ⟨tr2⟩, hHW2, hRW2⟩ :=
      ihT h2 e1.layout e1.valid
        (hlb.mono e1.increase) (e1.bound he) bt1 ((e1.polynomial he).trans hact)
        (e1.environment hlb hdecLoc) hHW1 hRW1 (hEnvS.mono hTP1) hHeap1S hRam1S
        hHSub hRPres hLP hHmP hRmP htMid htB
    have hm1 := ActiveEventsBounded.mono_agree e2.increase e2.agree hEvB1
    refine ⟨a2, e1.trans e2, ?_, bt2, .cons (e2.decoded_value bv1 hdec1) hdec2,
      hts2, hm1.1.append hEvB2,
      ⟨(tr1.of_events_eq hm1.2.1 hm1.2.2.1 hm1.2.2.2).append tr2 hhm.1 htm.1 hhm.2.2.1 htm.2.2.1⟩,
      hHW2, hRW2⟩
    intro w hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact bv1.mono e2.increase
    · exact bvs2 w hw'
  · -- FullTimedFn.pure
    intro fnName fnArgs locals body hB hA ram t rts sRes hsig hprep hbody ihB
      hHW hRW hArgsS hHeapS hRamS hHSub hRPres hArgsP hHP hRP _
    simp only [hsig]
    intro wArgs wRes hdecArgs hdecRes
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func, hfn, hArgsTy, hArgsWf, rfl, rfl⟩ := fnCase
      have hmut : func.isMutable = false := by
        simp [MutProgram.findSignature?, hfn] at hsig; exact hsig
      have hfuncMem : func ∈ program.functions := List.mem_of_find?_eq_some hfn
      obtain ⟨chip, hchipMem, hlow, hfindChip⟩ := compile_findChip? compiled hfuncMem
      have hchipIface := Compiler.lowerFunction_interface hlow
      have hwfChip := (compile_wellFormed compiled hchipMem).1
      have hsigFn : program.findSignature? func.name =
          some ⟨func.params, func.result, func.isMutable⟩ := by
        simp [MutProgram.findSignature?, typecheck_findFunction_of_mem' hcheck hfuncMem]
      have hfnWT := evalFn_preserves_wellTyped hcheck hsigFn hHW hRW
        (.intro (by
          have hnm : func.name = fnName := by simpa using List.find?_some hfn
          rwa [hnm]) hbody.toExact.toEvalExpr)
      have hMapTys : (fnArgs.map (mapDualAddress heapAddr ramAddr)).map MutValue.type =
          func.params.map Prod.snd := by
        simpa [List.map_map, Function.comp_def, mapDualAddress_type] using hArgsTy.symm
      have hMapWf : ∀ v ∈ fnArgs.map (mapDualAddress heapAddr ramAddr),
          v.wellFormed program.enums = true := by
        intro v hv
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
        simpa [mapDualAddress_wellFormed] using hArgsWf s hs
      obtain ⟨inputs, output, s₁, s₂, s₃, s₄, lowered, s₅, s₆,
        h1, h2, h3, h4, h5, h6, hchipEq⟩ := Compiler.lowerFunction_stages_pure hmut hlow
      obtain ⟨a1, e1, bIns, hdecIns⟩ := Compiler.freshValues_decoded_complete hdecls htags h1
        Compiler.BuildState.WellFormed.empty
        (Compiler.BuildState.Valid.empty rom (pureCallPred system rom) (fun _ => True)
          (fun _ => True) (fun _ => 0))
        (fnArgs.map (mapDualAddress heapAddr ramAddr)) hMapTys hMapWf
      obtain ⟨a2, e2, bOut, hdecOut⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
        e1.layout e1.valid (mapDualAddress heapAddr ramAddr sRes)
        (by simp [mapDualAddress_type, hfnWT.1])
        (by simp [mapDualAddress_wellFormed, hfnWT.2.1])
      have hdecIns2 : Compiler.DecodesValues program.enums
          ((inputs.map (MutWireValue.map ArithExpr.var)).map (MutWireValue.map (ArithExpr.denote a2)))
          (fnArgs.map (mapDualAddress heapAddr ramAddr)) := by
        have hmap : (inputs.map (MutWireValue.map ArithExpr.var)).map
            (MutWireValue.map (ArithExpr.denote a2)) = inputs.map (MutWireValue.map a1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v hv
          simp only [Function.comp_def, symOfVars_denote']
          exact e2.variables (bIns v hv)
        rwa [hmap]
      obtain ⟨a3, e3⟩ := Compiler.validateValues_complete htags h3 e2.layout e2.valid rfl
        (fun w hw => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          exact (bIns v hv).mono e2.increase)
        (Or.inr (fun w hw => by
          have h := Compiler.DecodesValues.each hdecIns2
          exact h _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      have hdecOut3 : ((output.map ArithExpr.var).map (ArithExpr.denote a3)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote', e3.variables bOut]; exact hdecOut
      obtain ⟨a4, e4⟩ := Compiler.validateValue_complete htags h4 e3.layout e3.valid rfl
        (bOut.mono e3.increase) (Or.inr ⟨_, hdecOut3⟩)
      have e24 := e2.trans (e3.trans e4)
      have e34 := e3.trans e4
      have hlb4 : Compiler.LocalsBounded s₄.nextVar
          ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) :=
        localsBounded_zip_vars' (fun v hv => (bIns v hv).mono e24.increase)
      have hdecLoc4 : Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment
            ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) a4)
          (mapDualEnv heapAddr ramAddr ((func.params.map Prod.fst).zip fnArgs)) := by
        rw [localsEnvironment_zip_vars', mapDualEnv_zip']
        have hEqIn : inputs.map (MutWireValue.map a4) = inputs.map (MutWireValue.map a1) :=
          List.map_congr_left fun v hv => e24.variables (bIns v hv)
        rw [hEqIn]
        exact Compiler.DecodesEnvironment.zip hdecIns
      have hLocP4 : ∀ p ∈ (func.params.map Prod.fst).zip fnArgs, MutPtrsTyped finalRam p.2 :=
        fun p hp => hArgsP p.2 (List.of_mem_zip hp).2
      have hEnvS4 : EnvSlicesValid ram ((func.params.map Prod.fst).zip fnArgs) :=
        fun p hp => hArgsS p.2 (List.of_mem_zip hp).2
      obtain ⟨a5, e5, bLow, _, hdecLow, _, _, _, _, _⟩ :=
        ihB h5 e4.layout e4.valid hlb4 rfl rfl rfl hdecLoc4 hHW hRW hEnvS4 hHeapS hRamS hHSub hRPres
          hLocP4 hHP hRP (fun h => by cases h) (Nat.zero_le _)
      have e35 := e34.trans e5
      have hdecOut5 : ((output.map ArithExpr.var).map (ArithExpr.denote a5)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote', e35.variables bOut]; exact hdecOut
      have e6 := Compiler.constrainValue_decoded_complete hdecls h6 e5.layout e5.valid rfl
        (bOut.mono e35.increase) bLow hdecOut5 hdecLow
      have e26 := e24.trans (e5.trans e6)
      have e36 := e35.trans e6
      let row : Row F := ⟨func.name, (List.range s₆.nextVar).map a5⟩
      have hagree : ∀ id < s₆.nextVar, row.assignment id = a5 id := fun id hlt => by
        simp [row, Scalar.Circuit.Row.assignment, List.getElem?_map, List.getElem?_range hlt]
      have hvalidRow := e6.valid.of_agree e6.layout hagree
      have hdecInRow : Compiler.DecodesValues program.enums
          (chip.inputs.map (MutWireValue.map row.assignment))
          (fnArgs.map (mapDualAddress heapAddr ramAddr)) := by
        rw [hchipEq]
        have hEq : inputs.map (MutWireValue.map row.assignment) = inputs.map (MutWireValue.map a1) := by
          apply List.map_congr_left
          intro v hv
          exact (map_vars_congr' hagree ((bIns v hv).mono e26.increase)).trans (e26.variables (bIns v hv))
        rwa [hEq]
      have hdecOutRow : (chip.output.map (ArithExpr.denote row.assignment)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [hchipEq]
        rw [symOfVars_denote', map_vars_congr' hagree (bOut.mono e36.increase), e36.variables bOut]
        exact hdecOut
      have hchipValid : chip.ValidRow rom row := by
        refine ⟨hwfChip, ?_, ?_, ?_, ?_, ?_⟩
        · simp [row, hchipEq]
        · simpa [hchipEq] using hvalidRow.constraints
        · simpa [hchipEq] using hvalidRow.memory
        · simpa [hchipEq] using hvalidRow.tsChecks
        · simpa [hchipEq] using hvalidRow.rangeChecks
      have hchipPure : chip.isMutable = false := hchipIface.2.1.trans hmut
      have hnoRam := compile_pure_no_ram compiled hchipMem hchipPure
      have hPremDer : ∀ m ∈ chip.premises row, HasPureDerivation system rom m := by
        intro m hm
        obtain ⟨s, hs, hsel⟩ := List.mem_filterMap.mp hm
        split at hsel
        · rename_i hen
          cases hsel
          have hst : s.timing = none := hnoRam.2.2.2.2.2.2 s hs
          have hsIn : s ∈ s₆.sends.toList := by simpa [hchipEq] using hs
          exact hvalidRow.sends s hsIn hen (by simp [MutSend.message, hst])
        · cases hsel
      obtain ⟨children⟩ := pureDerivations_nonempty_iff.mpr hPremDer
      have hnameEq : func.name = fnName := by simpa using List.find?_some hfn
      have hwArgsEq : chip.inputs.map (MutWireValue.map row.assignment) = wArgs :=
        decodesValues_unique_wires hdecls hdecInRow hdecArgs
      have hwResEq : chip.output.map (ArithExpr.denote row.assignment) = wRes :=
        Compiler.decode_injective hdecls hdecOutRow hdecRes
      have hrecv : chip.receive row = ⟨fnName, wArgs, wRes, none⟩ := by
        simp [MutChip.receive, hchipIface.1, hnameEq, hwArgsEq, hwResEq, hnoRam.1, hnoRam.2.1]
      exact ⟨hrecv ▸ PureDerivation.node chip row hfindChip hchipPure hchipValid children⟩
    · obtain ⟨c, _, hlookup, rfl, rfl⟩ := mapCase
      obtain ⟨rfl, _⟩ := exactEvalExpr_constant_toExpr hbody.toExact
      exact ⟨PureDerivation.table (mapClaim_of_lookupMap compiled hlookup hdecArgs hdecRes)⟩
  · -- FullTimedFn.mutable
    intro fnName fnArgs locals body b0 t0 r0 sRes a0 t1 r1 hsig hprep hbody ihB
      hHW hRW hArgsS hHeapS hRamS hHSub hRPres hArgsP hHP hRP htB
    simp only [hsig]
    intro hrtsLen hrtsLt wArgs wRes hdecArgs hdecRes
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func, hfn, hArgsTy, hArgsWf, rfl, rfl⟩ := fnCase
      have hmut : func.isMutable = true := by
        simp [MutProgram.findSignature?, hfn] at hsig; exact hsig
      have hfuncMem : func ∈ program.functions := List.mem_of_find?_eq_some hfn
      obtain ⟨chip, hchipMem, hlow, hfindChip⟩ := compile_findChip? compiled hfuncMem
      have hchipIface := Compiler.lowerFunction_interface hlow
      have hwfChip := (compile_wellFormed compiled hchipMem).1
      have hnameEq : func.name = fnName := by simpa using List.find?_some hfn
      have hsigFn : program.findSignature? func.name =
          some ⟨func.params, func.result, func.isMutable⟩ := by
        simp [MutProgram.findSignature?, typecheck_findFunction_of_mem' hcheck hfuncMem]
      have hfnWT := evalFn_preserves_wellTyped hcheck hsigFn hHW hRW
        (.intro (by rwa [hnameEq]) hbody.toExact.toEvalExpr)
      have hMapTys : (fnArgs.map (mapDualAddress heapAddr ramAddr)).map MutValue.type =
          func.params.map Prod.snd := by
        simpa [List.map_map, Function.comp_def, mapDualAddress_type] using hArgsTy.symm
      have hMapWf : ∀ v ∈ fnArgs.map (mapDualAddress heapAddr ramAddr),
          v.wellFormed program.enums = true := by
        intro v hv
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
        simpa [mapDualAddress_wellFormed] using hArgsWf s hs
      obtain ⟨inputs, output, tInVar, s₁, s₂, s₃, s₄, s₅, lowered, s₆, s₇,
        h1, h2, h3, h4, h5, h6, h7, hchipEq⟩ := Compiler.lowerFunction_stages_mut hmut hlow
      obtain ⟨a1, e1, bIns, hdecIns⟩ := Compiler.freshValues_decoded_complete hdecls htags h1
        Compiler.BuildState.WellFormed.empty
        (Compiler.BuildState.Valid.empty rom (pureCallPred system rom) (fun _ => True)
          (fun _ => True) (fun _ => 0))
        (fnArgs.map (mapDualAddress heapAddr ramAddr)) hMapTys hMapWf
      obtain ⟨a2, e2, bOut, hdecOut⟩ := Compiler.freshValue_decoded_complete hdecls htags h2
        e1.layout e1.valid (mapDualAddress heapAddr ramAddr sRes)
        (by simp [mapDualAddress_type, hfnWT.1])
        (by simp [mapDualAddress_wellFormed, hfnWT.2.1])
      obtain ⟨a3, e3, btIn, htInVal⟩ := Compiler.fresh_complete h3 e2.layout e2.valid (t0 : F)
      have e23 := e2.trans e3
      have hdecIns3 : Compiler.DecodesValues program.enums
          ((inputs.map (MutWireValue.map ArithExpr.var)).map (MutWireValue.map (ArithExpr.denote a3)))
          (fnArgs.map (mapDualAddress heapAddr ramAddr)) := by
        have hmap : (inputs.map (MutWireValue.map ArithExpr.var)).map
            (MutWireValue.map (ArithExpr.denote a3)) = inputs.map (MutWireValue.map a1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v hv
          simp only [Function.comp_def, symOfVars_denote']
          exact e23.variables (bIns v hv)
        rwa [hmap]
      obtain ⟨a4, e4⟩ := Compiler.validateValues_complete htags h4 e3.layout e3.valid rfl
        (fun w hw => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          exact (bIns v hv).mono e23.increase)
        (Or.inr (fun w hw => by
          have h := Compiler.DecodesValues.each hdecIns3
          exact h _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      have e34 := e3.trans e4
      have hdecOut4 : ((output.map ArithExpr.var).map (ArithExpr.denote a4)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote', e34.variables bOut]; exact hdecOut
      obtain ⟨a5, e5⟩ := Compiler.validateValue_complete htags h5 e4.layout e4.valid rfl
        (bOut.mono e34.increase) (Or.inr ⟨_, hdecOut4⟩)
      have e25 := e23.trans (e4.trans e5)
      have e35 := e34.trans e5
      have e45 := e4.trans e5
      have hlb5 : Compiler.LocalsBounded s₅.nextVar
          ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) :=
        localsBounded_zip_vars' (fun v hv => (bIns v hv).mono e25.increase)
      have hdecLoc5 : Compiler.DecodesEnvironment program.enums
          (Compiler.localsEnvironment
            ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) a5)
          (mapDualEnv heapAddr ramAddr ((func.params.map Prod.fst).zip fnArgs)) := by
        rw [localsEnvironment_zip_vars', mapDualEnv_zip']
        have hEqIn : inputs.map (MutWireValue.map a5) = inputs.map (MutWireValue.map a1) :=
          List.map_congr_left fun v hv => e25.variables (bIns v hv)
        rw [hEqIn]
        exact Compiler.DecodesEnvironment.zip hdecIns
      have btIn5 : tInVar < s₅.nextVar := lt_of_lt_of_le btIn e45.increase
      have htsStart5 : (ArithExpr.add (.var tInVar) (.const 1)).denote a5 = ((t0 + 1 : Nat) : F) := by
        change a5 tInVar + 1 = ((t0 + 1 : Nat) : F)
        rw [(e45.agree tInVar btIn).trans htInVal]; push_cast; rfl
      have hLocP5 : ∀ p ∈ (func.params.map Prod.fst).zip fnArgs, MutPtrsTyped finalRam p.2 :=
        fun p hp => hArgsP p.2 (List.of_mem_zip hp).2
      have hEnvS5 : EnvSlicesValid b0.2 ((func.params.map Prod.fst).zip fnArgs) :=
        fun p hp => hArgsS p.2 (List.of_mem_zip hp).2
      obtain ⟨a6, e6, bLow, btLow, hdecLow, htsLow, hEvB6, ⟨bodyTr⟩, _, _⟩ :=
        ihB h6 e5.layout e5.valid hlb5 rfl
          (by simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, btIn5])
          rfl hdecLoc5 hHW hRW hEnvS5 hHeapS hRamS hHSub hRPres hLocP5 hHP hRP
          (fun _ => ⟨htsStart5, hrtsLen, fun x hx => Nat.lt_succ_of_lt (hrtsLt x hx)⟩) htB
      have e36 := e35.trans e6
      have hdecOut6 : ((output.map ArithExpr.var).map (ArithExpr.denote a6)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [symOfVars_denote', e36.variables bOut]; exact hdecOut
      have e7 := Compiler.constrainValue_decoded_complete hdecls h7 e6.layout e6.valid rfl
        (bOut.mono e36.increase) bLow hdecOut6 hdecLow
      have e27 := e25.trans (e6.trans e7)
      have e37 := e36.trans e7
      have e47 := e45.trans (e6.trans e7)
      let row : Row F := ⟨func.name, (List.range s₇.nextVar).map a6⟩
      have hagree : ∀ id < s₇.nextVar, row.assignment id = a6 id := fun id hlt => by
        simp [row, Scalar.Circuit.Row.assignment, List.getElem?_map, List.getElem?_range hlt]
      have hvalidRow := e7.valid.of_agree e7.layout hagree
      have hchipValid : chip.ValidRow rom row := by
        refine ⟨hwfChip, ?_, ?_, ?_, ?_, ?_⟩
        · simp [row, hchipEq]
        · simpa [hchipEq] using hvalidRow.constraints
        · simpa [hchipEq] using hvalidRow.memory
        · simpa [hchipEq] using hvalidRow.tsChecks
        · simpa [hchipEq] using hvalidRow.rangeChecks
      have hchipMut : chip.isMutable = true := hchipIface.2.1.trans hmut
      have htiming := (compile_mutable_validTiming compiled hchipMem hchipMut hchipValid.2.2.1).1
      have hdecInRow : Compiler.DecodesValues program.enums
          (chip.inputs.map (MutWireValue.map row.assignment))
          (fnArgs.map (mapDualAddress heapAddr ramAddr)) := by
        rw [hchipEq]
        have hEq : inputs.map (MutWireValue.map row.assignment) = inputs.map (MutWireValue.map a1) := by
          apply List.map_congr_left
          intro v hv
          exact (map_vars_congr' hagree ((bIns v hv).mono e27.increase)).trans (e27.variables (bIns v hv))
        rwa [hEq]
      have hdecOutRow : (chip.output.map (ArithExpr.denote row.assignment)).decode program.enums =
          some (mapDualAddress heapAddr ramAddr sRes) := by
        rw [hchipEq]
        rw [symOfVars_denote', map_vars_congr' hagree (bOut.mono e37.increase), e37.variables bOut]
        exact hdecOut
      have htInRow : row.assignment tInVar = (t0 : F) :=
        (hagree tInVar (lt_of_lt_of_le btIn e47.increase)).trans ((e47.agree tInVar btIn).trans htInVal)
      have htOutRow : lowered.nextTs.denote row.assignment = (t1 : F) :=
        (Scalar.Circuit.ArithExpr.denote_eq_of_agree hagree (e7.bound btLow)).trans (htsLow rfl)
      have hwArgsEq : chip.inputs.map (MutWireValue.map row.assignment) = wArgs :=
        decodesValues_unique_wires hdecls hdecInRow hdecArgs
      have hwResEq : chip.output.map (ArithExpr.denote row.assignment) = wRes :=
        Compiler.decode_injective hdecls hdecOutRow hdecRes
      have hclaimEq : (chip.toActiveMutRow row).claim = ⟨(fnName, wArgs, wRes), (t0 : F), (t1 : F)⟩ := by
        have hEqIn : chip.inputs.map (MutWireValue.map row.assignment) = wArgs := hwArgsEq
        have hEqOut : chip.output.map (ArithExpr.denote row.assignment) = wRes := hwResEq
        simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, hchipIface.1, hnameEq,
          hEqIn, hEqOut]
        rw [hchipEq]
        simp [htInRow, htOutRow]
      have hagree6 : ∀ id < s₆.nextVar, row.assignment id = a6 id :=
        fun id hlt => hagree id (lt_of_lt_of_le hlt e7.increase)
      have bodyTrRow := bodyTr.of_agree hEvB6 hagree6
      have hPureSends : ∀ s ∈ chip.sends, s.enable.denote row.assignment = 1 → s.timing = none →
          HasPureDerivation system rom (s.message row.assignment) := by
        intro s hs hen hnone
        have hsIn : s ∈ s₇.sends.toList := by simpa [hchipEq] using hs
        exact hvalidRow.sends s hsIn hen (by simp [MutSend.message, hnone])
      have hEvEq : chip.events = lowered.events := by simp [hchipEq]
      refine ⟨⟨(chip, row) :: bodyTrRow.mutRows, bodyTrRow.sliceSegs, bodyTrRow.ramEvents, ?_,
        bodyTrRow.sliceSegsValid, ?_, ?_, ?_, bodyTrRow.ramSorted, bodyTrRow.ramBounds,
        bodyTrRow.ramReplay, bodyTrRow.ramTsChain, bodyTrRow.ramAllocs⟩⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hfindChip, hchipMem, hchipMut, hchipValid, htiming, hPureSends⟩
        · exact bodyTrRow.mutRowsValid p hp
      · unfold fnMutCallBalanced
        simp only [List.map_cons, List.flatMap_cons, hclaimEq]
        apply List.Perm.cons
        have hfnEq : chip.activeFnMutCalls row = activeFnCallsOf row.assignment lowered.events := by
          unfold MutChip.activeFnMutCalls activeFnCallsOf
          rw [hEvEq]
          congr 1
        rw [hfnEq]
        exact bodyTrRow.fnCallBal
      · unfold allSliceInitDemandedCalls
        simp only [List.flatMap_cons, MutChip.activeSliceInitCalls, MutChip.activeSliceInits, hEvEq]
        exact bodyTrRow.sliceInitBal
      · simp only [activeRamOpsEval, List.flatMap_cons, MutChip.activeRamOps, hEvEq,
          List.map_append, List.map_map, Function.comp_def, List.append_assoc]
        simpa only [activeRamOpsEval, MutChip.activeRamOps, List.map_flatMap, List.map_map,
          Function.comp_def, List.append_assoc] using bodyTrRow.ramPerm
    · obtain ⟨_, hfnNone, hlookup, _, _⟩ := mapCase
      obtain ⟨map, hmap, _⟩ := lookupMap_spec hlookup
      simp [MutProgram.findSignature?, hfnNone, hmap] at hsig

/-! ## 10. End-to-End `CompleteWitness` and Completeness Theorems -/

/-- Any permutation of lists has vanishing difference of field-valued `Telescoping.listLedger`s. -/
private theorem listLedger_sub_eq_zero_of_perm {α F : Type} [DecidableEq α] [Field F]
    {xs ys : List α} (hperm : xs.Perm ys) :
    Telescoping.listLedger (F := F) xs - Telescoping.listLedger (F := F) ys = 0 := by
  rw [sub_eq_zero]
  ext claim
  simp only [Telescoping.listLedger_apply]
  exact congrArg (Nat.cast (R := F)) (hperm.count_eq claim)

/-- Exact `MutCallBalanced` implies the field-valued call balance ledger vanishes identically. -/
theorem mutCallBalanced_field_ledger_zero {Msg F : Type} [DecidableEq Msg] [DecidableEq F]
    [Field F] {rows : List (Telescoping.ActiveMutRow Msg F)}
    {root : Telescoping.CallClaim Msg F}
    (hbal : Telescoping.MutCallBalanced rows root) :
    Telescoping.provideLedger rows - Telescoping.demandLedger rows root = 0 :=
  listLedger_sub_eq_zero_of_perm hbal

theorem fnMutCallBalanced_field_ledger_zero [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {root : Telescoping.CallClaim (MutCallPayload F) F}
    (hbal : fnMutCallBalanced mutRows root) :
    fnMutProvideFieldLedger mutRows - fnMutDemandFieldLedger mutRows root = 0 :=
  listLedger_sub_eq_zero_of_perm hbal

theorem sliceInitCallBalanced_field_ledger_zero [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    (hbal : sliceInitCallBalanced mutRows sliceInitTables) :
    sliceInitCallFieldLedger mutRows sliceInitTables = 0 :=
  listLedger_sub_eq_zero_of_perm hbal

private theorem single_field_sum_eq_int_cast {α β F : Type*} [Ring F]
    (l : List α) (f : α → β) (x : β) :
    (l.map fun a => Finsupp.single (f a) (1 : F)).sum x =
      (((l.map fun a => Finsupp.single (f a) (1 : ℤ)).sum x : ℤ) : F) := by
  classical
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Int.cast_add, ih]
      by_cases h : f hd = x <;> simp [h]

private theorem single_ite_field_sum_eq_int_cast {α β F : Type*} [Ring F]
    (l : List α) (p : α → Prop) [DecidablePred p] (f : α → β) (x : β) :
    (l.map fun a => if p a then Finsupp.single (f a) (1 : F) else 0).sum x =
      (((l.map fun a => if p a then Finsupp.single (f a) (1 : ℤ) else 0).sum x : ℤ) : F) := by
  classical
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Int.cast_add, ih]
      by_cases hp : p hd
      · by_cases hf : f hd = x <;> simp [hp, hf]
      · simp [hp]

theorem rawAllocFieldLedgerWithSlices_eq_zero_of_balance [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {allocs : List (OfflineRam.AllocEntry F)}
    (hbal : rawAllocBalanceWithSlices mutRows sliceInitTables allocs) :
    rawAllocFieldLedgerWithSlices mutRows sliceInitTables allocs = 0 := by
  ext t
  have h1 : rawAllocFieldLedgerWithSlices mutRows sliceInitTables allocs t =
      ((rawAllocLedgerWithSlices mutRows sliceInitTables allocs t : ℤ) : F) := by
    simp only [rawAllocFieldLedgerWithSlices, rawAllocLedgerWithSlices,
      rawAllocFieldLedger, rawAllocLedger, OfflineRam.allocPushLedger,
      Finsupp.sub_apply, Int.cast_sub]
    rw [single_field_sum_eq_int_cast allocs,
      single_ite_field_sum_eq_int_cast (activeRamOpsEval mutRows),
      single_field_sum_eq_int_cast (allSliceInitAllocs sliceInitTables)]
  rw [h1, hbal]
  simp

theorem rawRamFieldLedgerWithSlices_eq_zero_of_balance [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {finals : List (OfflineRam.FinalEntry F)}
    (hbal : rawRamBalanceWithSlices mutRows sliceInitTables finals) :
    rawRamFieldLedgerWithSlices mutRows sliceInitTables finals = 0 := by
  ext t
  have h1 : rawRamFieldLedgerWithSlices mutRows sliceInitTables finals t =
      ((rawRamLedgerWithSlices mutRows sliceInitTables finals t : ℤ) : F) := by
    simp only [rawRamFieldLedgerWithSlices, rawRamLedgerWithSlices,
      rawRamFieldLedger, rawRamLedger, OfflineRam.ramFinalPullLedger,
      Finsupp.add_apply, Finsupp.sub_apply, Int.cast_add, Int.cast_sub]
    rw [single_field_sum_eq_int_cast (activeRamOpsEval mutRows),
      single_ite_field_sum_eq_int_cast (activeRamOpsEval mutRows),
      single_field_sum_eq_int_cast finals,
      single_field_sum_eq_int_cast (allSliceInitRamEvents sliceInitTables)]
  rw [h1, hbal]
  simp

private theorem pairwise_lt_length_le {l : List Nat} {lo hi : Nat}
    (hpw : l.Pairwise (· < ·)) (hb : ∀ x ∈ l, lo ≤ x ∧ x < hi) :
    l.length ≤ hi - lo := by
  induction l generalizing lo with
  | nil => simp
  | cons a rest ih =>
      rw [List.pairwise_cons] at hpw
      have ha := hb a List.mem_cons_self
      have hrest := ih hpw.2 (lo := a + 1) fun x hx =>
        ⟨hpw.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
      simp only [List.length_cons]
      omega

private theorem sliceSegs_flatMap_toRamTuples_length [Field F]
    (segs : List (SliceSegment F)) :
    (segs.flatMap SliceSegment.toRamTuples).length = (segs.map (·.len)).sum := by
  induction segs with
  | nil => simp
  | cons s rest ih => simp [SliceSegment.toRamTuples, ih]

private theorem layout_of_pointerFree {decls : MutDeclarations} {ty : MutTy}
    (hpf : ty.pointerFree decls = true) :
    ∃ layout, decls.layout ty = .ok layout := by
  cases hl : decls.layout ty with
  | error _ => simp [MutTy.pointerFree, hl] at hpf
  | ok l => exact ⟨l, rfl⟩

private theorem typecheck_map_result_pointerFree [DecidableEq α] {program : MutProgram α}
    (hcheck : typecheck program = .ok ()) {m : MutMapDecl} (hmem : m ∈ program.maps) :
    m.result.pointerFree program.enums = true := by
  unfold typecheck at hcheck
  obtain ⟨_, _, r1⟩ := Aiur.except_bind_ok.mp hcheck
  split at r1
  · cases r1
  · obtain ⟨_, htbls, _⟩ := Aiur.except_bind_ok.mp r1
    unfold checkTables at htbls
    split at htbls
    · cases htbls
    · obtain ⟨_, _, hmaps⟩ := Aiur.except_bind_ok.mp htbls
      have hm := Aiur.forIn_ok hmaps m hmem
      unfold checkMap at hm
      obtain ⟨_, _, r2⟩ := Aiur.except_bind_ok.mp hm
      obtain ⟨_, _, r3⟩ := Aiur.except_bind_ok.mp r2
      obtain ⟨_, _, r4⟩ := Aiur.except_bind_ok.mp r3
      obtain ⟨_, hpf, _⟩ := Aiur.except_bind_ok.mp r4
      unfold requirePointerFree at hpf
      split at hpf
      · assumption
      · cases hpf

private theorem encode_value_of_layout [Field F] [DecidableEq F] {decls : MutDeclarations}
    (htags : decls.tagsValid F = true) {v : MutValue F} {layout : MutLayout}
    (hlay : decls.layout v.type = .ok layout) (hwf : v.wellFormed decls = true) :
    ∃ w : MutWireValue F, w.decode decls = some v := by
  obtain ⟨words, henc⟩ := Compiler.mutLayout_encode_total (value := v)
    (MutDeclarations.layout_describes hlay) rfl hwf
  refine ⟨⟨v.type, words⟩, encode_decode_roundtrip htags ?_⟩
  unfold MutValue.encode
  simp [hwf, hlay, Except.toOption, henc]

private theorem encode_values_of_pointerFree [Field F] [DecidableEq F] {decls : MutDeclarations}
    (htags : decls.tagsValid F = true) {vs : List (MutValue F)}
    (hpf : ∀ v ∈ vs, v.type.pointerFree decls = true)
    (hwf : ∀ v ∈ vs, v.wellFormed decls = true) :
    ∃ ws : List (MutWireValue F), Compiler.DecodesValues decls ws vs := by
  induction vs with
  | nil => exact ⟨[], .nil⟩
  | cons v rest ih =>
      obtain ⟨lay, hlay⟩ := layout_of_pointerFree (hpf v List.mem_cons_self)
      obtain ⟨w, hw⟩ := encode_value_of_layout htags hlay (hwf v List.mem_cons_self)
      obtain ⟨ws, hws⟩ := ih (fun x hx => hpf x (List.mem_cons_of_mem _ hx))
        (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
      exact ⟨w :: ws, .cons hw hws⟩

private theorem encode_entry_wires_and_output [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {args : List (MutSourceValue F)} {value : MutSourceValue F} {after : MutStore F}
    (hexact : ExactEvalFn program name args ([], []) value after)
    (encHeap encRam : Nat → F) :
    ∃ (wires : List (MutWireValue F)) (output : MutWireValue F),
      Compiler.DecodesValues program.enums wires (entryValues args) ∧
      Compiler.DecodesValues program.enums wires (args.map (mapDualAddress encHeap encRam)) ∧
      output.decode program.enums = some (mapDualAddress encHeap encRam value) := by
  obtain ⟨hcheck, htags, _, _, _, _, _, _⟩ := compile_stages compiled
  obtain ⟨sig, hsig, hEntryPF⟩ := checkEntry_spec hentry
  cases hexact with
  | intro hprep hbody =>
      have hArgsPF := checkEntry_args_pointerFree hentry hprep
      have hEvalWT := evalFn_preserves_wellTyped hcheck hsig
        (MutHeap.wellFormed_nil program.enums) (MutRam.wellFormed_nil program.enums)
        (.intro hprep hbody.toEvalExpr)
      have hArgTys : sig.params.map Prod.snd = args.map MutValue.type := by
        rcases prepareCall_spec hprep with fnCase | mapCase
        · obtain ⟨func, hfn, htys, _, _, _⟩ := fnCase
          have hsigEq : sig = ⟨func.params, func.result, func.isMutable⟩ := by
            simp [MutProgram.findSignature?, hfn] at hsig; exact hsig.symm
          subst hsigEq; exact htys
        · obtain ⟨_, hfnNone, hlookup, _, _⟩ := mapCase
          unfold lookupMap at hlookup
          cases hmap : program.findMap? name with
          | none => simp [hmap] at hlookup
          | some map =>
              simp only [hmap] at hlookup
              split at hlookup
              · simp [bind, Except.bind] at hlookup
              · rename_i hlen
                have hlen' : map.params.length = args.length := by simpa using hlen
                obtain ⟨⟨⟩, hchk, _⟩ := Aiur.except_bind_ok.mp hlookup
                have hspec := checked_arguments_types program.enums name map.params args hlen'
                  (by simpa [bind, Except.bind, pure, Except.pure] using hchk)
                have hsigEq : sig = ⟨map.params, map.result, false⟩ := by
                  simp [MutProgram.findSignature?, hfnNone, hmap] at hsig
                  exact hsig.symm
                subst hsigEq; exact hspec.1
      obtain ⟨wires, hdecWires⟩ := encode_values_of_pointerFree htags
        (vs := args.map (mapDualAddress encHeap encRam))
        (fun v hv => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
          rw [mapDualAddress_type]
          exact hEntryPF a.type (hArgTys ▸ List.mem_map.mpr ⟨a, ha, rfl⟩))
        (fun v hv => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
          simpa [mapDualAddress_wellFormed] using hArgsPF.2 a ha)
      have hOutLay : ∃ lay, program.enums.layout sig.result = .ok lay := by
        rcases prepareCall_spec hprep with fnCase | mapCase
        · obtain ⟨func, hfn, _, _, _, _⟩ := fnCase
          have hsigEq : sig = ⟨func.params, func.result, func.isMutable⟩ := by
            simp [MutProgram.findSignature?, hfn] at hsig; exact hsig.symm
          subst hsigEq
          obtain ⟨_, _, hlow, _⟩ := compile_findChip? compiled (List.mem_of_find?_eq_some hfn)
          cases hmut : func.isMutable with
          | false =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, h2, _, _, _, _, _⟩ :=
                Compiler.lowerFunction_stages_pure hmut hlow
              obtain ⟨lay, hlay, _, _⟩ := Compiler.freshValue_eq h2
              exact ⟨lay, hlay⟩
          | true =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h2, _, _, _, _, _, _⟩ :=
                Compiler.lowerFunction_stages_mut hmut hlow
              obtain ⟨lay, hlay, _, _⟩ := Compiler.freshValue_eq h2
              exact ⟨lay, hlay⟩
        · obtain ⟨_, hfnNone, hlookup, _, _⟩ := mapCase
          obtain ⟨map, hmap, _⟩ := lookupMap_spec hlookup
          have hsigEq : sig = ⟨map.params, map.result, false⟩ := by
            simp [MutProgram.findSignature?, hfnNone, hmap] at hsig; exact hsig.symm
          subst hsigEq
          exact layout_of_pointerFree
            (typecheck_map_result_pointerFree hcheck (List.mem_of_find?_eq_some hmap))
      obtain ⟨layOut, hlayOut⟩ := hOutLay
      obtain ⟨output, hdecOut⟩ := encode_value_of_layout htags (v := mapDualAddress encHeap encRam value)
        (by rw [mapDualAddress_type, hEvalWT.1]; exact hlayOut)
        (by simpa [mapDualAddress_wellFormed] using hEvalWT.2.1)
      have hEqEntry : args.map (mapDualAddress encHeap encRam) = entryValues args :=
        entryValues_eq hArgsPF.1 encHeap encRam
      exact ⟨wires, output, hEqEntry ▸ hdecWires, hdecWires, hdecOut⟩

/-- Whether entry point `name` in `program` is a mutable function (`isMutable = true`). -/
def entryIsMutable (program : MutProgram F) (name : String) : Bool :=
  match program.findSignature? name with
  | some sig => sig.isMutable
  | none => false

/-- Complete end-to-end circuit witness for a compiled Mutable Aiur program execution
(including global `noMemoize` pure derivation forests and width-bucketed `<SLICE_INIT:w>` tables). -/
structure CompleteWitness (F : Type) where
  /-- Valid immutable wire ROM encoding the final immutable heap. -/
  rom : MutWireROM F
  /-- Active pure chip rows forming a finite closed derivation forest for all pure calls
  (giving exact 1-to-1 balance for global `noMemoize` programs). -/
  pureRows : List (MutChip F × Row F)
  /-- Active mutable call rows in chronological order (empty for pure entries). -/
  mutRows : List (MutChip F × Row F)
  /-- Per-width `<SLICE_INIT:w>` tables discharging every non-empty `allocSlice` operation
  (empty for pure entries or slice-free executions). -/
  sliceInitTables : List (Nat × List (Slice.SliceInitRow F))
  /-- Chronological offline RAM events matching the active RAM operations of `mutRows`
  plus the bulk `<SLICE_INIT:w>` allocations of `sliceInitTables`. -/
  events : List (OfflineRam.RamEvent F)
  /-- Allocation table (`OfflineRam.buildAllocs` or per-width `OfflineRam.consecutiveAllocs`). -/
  allocs : List (OfflineRam.AllocEntry F)
  /-- Final RAM drain table (`OfflineRam.buildFinals`). -/
  finals : List (OfflineRam.FinalEntry F)
  /-- Final global logical clock (`≤ 2 ^ 48`; `0` for pure entries). -/
  tEnd : Nat
  /-- Canonical encoded entry argument wires. -/
  wires : List (MutWireValue F)
  /-- Canonical encoded entry result wire. -/
  output : MutWireValue F

/-- Root mutable call claim for a mutable entry execution from clock `0` to `w.tEnd`. -/
def CompleteWitness.rootClaim [NatCast F] (w : CompleteWitness F) (name : String) :
    Telescoping.CallClaim (MutCallPayload F) F :=
  ⟨(name, w.wires, w.output), ((0 : Nat) : F), (w.tEnd : F)⟩

/-- Root pure call message for a pure entry execution. -/
def CompleteWitness.rootPureMsg (w : CompleteWitness F) (name : String) : MutMessage F :=
  ⟨name, w.wires, w.output, none⟩

/-- Active mutable row summaries extracted from `w.mutRows`. -/
def CompleteWitness.activeMutRows [Field F] [DecidableEq F] (w : CompleteWitness F) :
    List (Telescoping.ActiveMutRow (MutCallPayload F) F) :=
  w.mutRows.map fun p => p.1.toActiveMutRow p.2

/-- Exact list of pure call demands that `w.pureRows` (together with precommitted map claims)
must discharge: every pure subcall emitted by `w.mutRows` for a mutable entry, or
`[w.rootPureMsg name]` for a pure entry. -/
def CompleteWitness.pureDemands [Field F] [DecidableEq F] (w : CompleteWitness F)
    (name : String) (isMutable : Bool) : List (MutMessage F) :=
  if isMutable then w.mutRows.flatMap fun p => p.1.purePremises p.2
  else [w.rootPureMsg name]

/-- End-to-end validity and balance certificate for a `CompleteWitness`. -/
structure CompleteWitness.Valid [Field F] [DecidableEq F]
    (w : CompleteWitness F) (system : MutSystem F) (name : String) (isMutable : Bool)
    (expectedArgs : List (MutValue F)) (expectedOutput : MutValue F) : Prop where
  /-- Immutable wire ROM is functional (unique wire value per address). -/
  romValid : w.rom.Valid
  /-- Entry argument wires decode to `expectedArgs`. -/
  wiresDecode : Compiler.DecodesValues system.enums w.wires expectedArgs
  /-- Entry output wire decodes to `expectedOutput`. -/
  outputDecode : w.output.decode system.enums = some expectedOutput
  /-- Final logical clock satisfies the 48-bit range check bound. -/
  tEndBound : w.tEnd ≤ 2 ^ 48
  /-- Every pure row belongs to a pure chip in `system` and satisfies `ValidRow`. -/
  pureRowsValid : ∀ p ∈ w.pureRows,
    system.findChip? p.2.chip = some p.1 ∧ p.1 ∈ system.chips ∧
      p.1.isMutable = false ∧ p.1.ValidRow w.rom p.2
  /-- `w.pureRows` forms a finite closed `PureDerivations` forest discharging all pure demands
  (giving exact 1-to-1 balance for global `noMemoize` programs). -/
  pureDerivations : Nonempty
    { d : PureDerivations system w.rom (w.pureDemands name isMutable) // d.rows = w.pureRows }
  /-- Every mutable row belongs to a mutable chip in `system` and satisfies `ValidRow`,
  `ValidTiming`, every 48-bit `TsRangeCheck.Valid`, and every 48-bit `Range48Check.Valid`. -/
  mutRowsValid : ∀ p ∈ w.mutRows,
    system.findChip? p.2.chip = some p.1 ∧ p.1 ∈ system.chips ∧ p.1.isMutable = true ∧
      p.1.ValidRow w.rom p.2 ∧ (p.1.toActiveMutRow p.2).ValidTiming ∧
      (∀ chk ∈ p.1.tsChecks, chk.Valid p.2.assignment) ∧
      (∀ rc ∈ p.1.rangeChecks, rc.Valid p.2.assignment)
  /-- Width keys across `w.sliceInitTables` are duplicate-free. -/
  sliceInitWidthsNodup : (w.sliceInitTables.map Prod.fst).Nodup
  /-- Every width-bucketed `<SLICE_INIT:w>` table satisfies `Slice.ValidSliceInitTable`. -/
  sliceInitTablesValid : ∀ t ∈ w.sliceInitTables, Slice.ValidSliceInitTable t.1 t.2
  /-- Every width-bucketed `<SLICE_INIT:w>` table stays strictly below `sliceBound`. -/
  sliceInitTablesBound : ∀ t ∈ w.sliceInitTables, t.2.length < sliceBound
  /-- For mutable entries, `w.mutRows` satisfies exact 1-to-1 function call balance. -/
  mutCallBalanced : isMutable = true →
    fnMutCallBalanced w.mutRows (w.rootClaim name)
  /-- For mutable entries, the field-valued function call balance ledger vanishes identically. -/
  mutCallFieldZero : isMutable = true →
    fnMutProvideFieldLedger w.mutRows -
      fnMutDemandFieldLedger w.mutRows (w.rootClaim name) = 0
  /-- Exact 1-to-1 `<SLICE_INIT:w>` call bus balance between `w.mutRows` and `w.sliceInitTables`. -/
  sliceInitCallBalanced : sliceInitCallBalanced w.mutRows w.sliceInitTables
  /-- Field-valued `<SLICE_INIT:w>` call bus ledger vanishes identically. -/
  sliceInitCallFieldZero : sliceInitCallFieldLedger w.mutRows w.sliceInitTables = 0
  /-- For pure entries, all mutable, slice-init, and RAM witness components are empty and `tEnd = 0`. -/
  pureModeEmpty : isMutable = false →
    w.mutRows = [] ∧ w.sliceInitTables = [] ∧ w.events = [] ∧ w.allocs = [] ∧
      w.finals = [] ∧ w.tEnd = 0
  /-- Active RAM events of `w.mutRows` (via `MutChip.activeRamOps`) plus `w.sliceInitTables`
  match `w.events` up to permutation. -/
  eventsCircuitMatch :
    ((activeRamOpsEval w.mutRows).map RamOpEval.toFieldTuple ++
      (allSliceInitRamEvents w.sliceInitTables).map sliceRamTupleToFieldTuple).Perm
      (w.events.map offlineEventToFieldTuple)
  /-- Enabled `c.ramOps` across `w.mutRows` plus `w.sliceInitTables` match `w.events` up to permutation. -/
  eventsEnabledRamMatch :
    ((w.mutRows.flatMap fun p =>
      (p.1.ramOps.filter (fun op => decide (op.enable.denote p.2.assignment = 1))).map
        fun op => (op.eval p.2.assignment).toFieldTuple) ++
      (allSliceInitRamEvents w.sliceInitTables).map sliceRamTupleToFieldTuple).Perm
      (w.events.map offlineEventToFieldTuple)
  /-- `w.events` is strictly increasing in natural timestamp `curTs`. -/
  eventsSorted : w.events.Pairwise (fun a b => a.curTs < b.curTs)
  /-- Every event timestamp lies strictly below `w.tEnd`. -/
  eventsBounded : ∀ e ∈ w.events, e.curTs < w.tEnd
  /-- Chronological offline RAM replay from the empty store succeeds. -/
  eventsReplay : ∃ finalState, OfflineRam.replay (fun _ => none) w.events = some finalState
  /-- Every non-alloc event's `prevTs` matches the previous access timestamp of its `(width, addr)`. -/
  eventsPrevTs : OfflineRam.PrevTsConsistent w.events
  /-- Allocation table has no duplicate `(width, addr)` entries. -/
  allocTableValid : OfflineRam.AllocTableValid w.allocs
  /-- Exact 1-to-1 chronological allocation bus balance between `w.events` and `w.allocs`. -/
  allocBalanced : OfflineRam.allocBalance w.events w.allocs
  /-- Exact 1-to-1 chronological RAM memory bus balance between `w.events` and `w.finals`. -/
  ramBalanced : OfflineRam.ramBalance w.events w.finals
  /-- Exact 1-to-1 unordered allocation bus balance across `w.mutRows`, `w.sliceInitTables`, `w.allocs`. -/
  rawAllocBalanced : rawAllocBalanceWithSlices w.mutRows w.sliceInitTables w.allocs
  /-- Exact 1-to-1 unordered RAM memory bus balance across `w.mutRows`, `w.sliceInitTables`, `w.finals`. -/
  rawRamBalanced : rawRamBalanceWithSlices w.mutRows w.sliceInitTables w.finals
  /-- Every event satisfies the 48-bit timestamp range bound. -/
  tsRangeBounds : ∀ e ∈ w.events, OfflineRam.TsRangeBound F 48 e
  /-- Field-valued chronological allocation bus ledger vanishes identically. -/
  allocFieldZero : OfflineRam.allocFieldLedger w.events w.allocs = 0
  /-- Field-valued chronological RAM bus ledger vanishes identically. -/
  ramFieldZero : OfflineRam.ramFieldLedger w.events w.finals = 0
  /-- Field-valued unordered allocation bus ledger (with slice-init tables) vanishes identically. -/
  rawAllocFieldZero : rawAllocFieldLedgerWithSlices w.mutRows w.sliceInitTables w.allocs = 0
  /-- Field-valued unordered RAM bus ledger (with slice-init tables) vanishes identically. -/
  rawRamFieldZero : rawRamFieldLedgerWithSlices w.mutRows w.sliceInitTables w.finals = 0

/-- Telescoping call-balance completeness: every constructed `MutFnTrace` satisfies exact
1-to-1 function call balance (`fnMutCallBalanced`), exact 1-to-1 `<SLICE_INIT:w>` call balance
(`sliceInitCallBalanced`), and vanishing field-valued ledgers on both buses. -/
theorem mutable_call_balanced_complete [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    {heapAddr ramAddr : Nat → F} {finalHeap : MutHeap F} {finalRam : MutRam F}
    {root : Telescoping.CallClaim (MutCallPayload F) F}
    {ram ram' : MutRam F} {tStart tEnd : Nat} {rts rts' : List Nat}
    (tr : MutFnTrace system (buildWireROM program.enums heapAddr ramAddr finalHeap)
      heapAddr ramAddr finalRam root ram ram' tStart tEnd rts rts') :
    fnMutCallBalanced tr.mutRows root ∧
    fnMutProvideFieldLedger tr.mutRows - fnMutDemandFieldLedger tr.mutRows root = 0 ∧
    sliceInitCallBalanced tr.mutRows (buildSliceInitTables tr.sliceSegs) ∧
    sliceInitCallFieldLedger tr.mutRows (buildSliceInitTables tr.sliceSegs) = 0 := by
  have hSliceBal : sliceInitCallBalanced tr.mutRows (buildSliceInitTables tr.sliceSegs) :=
    (buildSliceInitTables_calls_perm fun s hs => (tr.sliceSegsValid s hs).1).trans tr.sliceInitBal
  exact ⟨tr.fnCallBal, fnMutCallBalanced_field_ledger_zero tr.fnCallBal,
    hSliceBal, sliceInitCallBalanced_field_ledger_zero hSliceBal⟩

/-- Offline RAM completeness wrapper composing `OfflineRam.ram_replay_complete` with
allocation-table permutation (supporting both `buildAllocs` and per-width `consecutiveAllocs`)
and vanishing field-valued allocation and RAM bus ledgers. -/
theorem mutable_ram_balanced_complete [Field F] [DecidableEq F]
    {tEnd : Nat} {events : List (OfflineRam.RamEvent F)} {finalState : OfflineRam.RamMap F}
    {allocs : List (OfflineRam.AllocEntry F)}
    (hReplay : OfflineRam.replay (fun _ => none) events = some finalState)
    (hPrevTs : OfflineRam.PrevTsConsistent events)
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < tEnd)
    (hClock : tEnd ≤ 2 ^ 48)
    (hAllocsPerm : (OfflineRam.buildAllocs events).Perm allocs) :
    OfflineRam.AllocTableValid allocs ∧
    OfflineRam.allocBalance events allocs ∧
    OfflineRam.ramBalance events (OfflineRam.buildFinals events) ∧
    (∀ e ∈ events, OfflineRam.TsRangeBound F 48 e) ∧
    OfflineRam.allocFieldLedger events allocs = 0 ∧
    OfflineRam.ramFieldLedger events (OfflineRam.buildFinals events) = 0 := by
  obtain ⟨hValid, hAllocBal, hRamBal, hRange⟩ :=
    OfflineRam.ram_replay_complete (T_max := tEnd) (K := 48) hReplay hPrevTs hSorted hBound hClock
  have hValid' : OfflineRam.AllocTableValid allocs := hAllocsPerm.nodup_iff.mp hValid
  have hAllocBal' : OfflineRam.allocBalance events allocs :=
    (OfflineRam.allocBalance_perm_allocs hAllocsPerm).mp hAllocBal
  exact ⟨hValid', hAllocBal', hRamBal, hRange,
    OfflineRam.allocFieldLedger_eq_zero_of_balance hAllocBal',
    OfflineRam.ramFieldLedger_eq_zero_of_balance hRamBal⟩

/-- Timed end-to-end completeness theorem: given a compiled program, valid entry,
`TimedEvalFn` from the empty store with final clock `tEnd ≤ 2 ^ 48`, `SmallCast F sliceBound`,
injective `encHeap`, and per-width injective + slice-contiguous `encRam`, constructs a complete
valid circuit witness `CompleteWitness` for both mutable and pure entries (including global
`noMemoize` programs, safe width-bucketed `MutSlice<T>`, and precommitted maps). -/
theorem timed_circuit_complete [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {args : List (MutSourceValue F)} {value : MutSourceValue F}
    {heap : MutHeap F} {ram : MutRam F} {tEnd : Nat} {rts' : List Nat}
    (htimed : TimedEvalFn program name args ([], []) 0 [] value (heap, ram) tEnd rts')
    (hClock : tEnd ≤ 2 ^ 48)
    (hSmall : OfflineRam.SmallCast F sliceBound)
    (encHeap encRam : Nat → F)
    (hHeapInj : ∀ i < heap.length, ∀ j < heap.length, encHeap i = encHeap j → i = j)
    (hRamInj : ∀ i < ram.length, ∀ j < ram.length,
      ramCellWidth program.enums ram i = ramCellWidth program.enums ram j →
      encRam i = encRam j → i = j)
    (hRamContig : ∀ target base len,
      (∀ k < len, (ram[base + k]?).map MutValue.type = some target) →
      ∀ k < len, encRam (base + k) = encRam base + (k : F)) :
    ∃ w : CompleteWitness F,
      w.rom = buildWireROM program.enums encHeap encRam heap ∧
      w.tEnd = tEnd ∧
      w.allocs = OfflineRam.buildAllocs w.events ∧
      w.allocs = (List.range ram.length).map
        (fun i => ⟨ramCellWidth program.enums ram i, encRam i⟩) ∧
      w.finals = OfflineRam.buildFinals w.events ∧
      w.Valid system name (entryIsMutable program name)
        (entryValues args) (mapDualAddress encHeap encRam value) := by
  obtain ⟨hcheck, _, _, _, henums, _, _, _⟩ := compile_stages compiled
  have hfull := htimed.toFullTimed hcheck
  have hexact := hfull.toExact
  obtain ⟨sig, hsig, _⟩ := checkEntry_spec hentry
  have hArgsPF : ∀ v ∈ args, v.pointerFree = true := by
    cases hexact with
    | intro hprep _ => exact (checkEntry_args_pointerFree hentry hprep).1
  obtain ⟨wires, output, hdecEntry, hdecDual, hdecOut⟩ :=
    encode_entry_wires_and_output compiled hentry hexact encHeap encRam
  let rom := buildWireROM program.enums encHeap encRam heap
  have hromValid : rom.Valid := buildWireROM_valid hHeapInj
  have hArgsP : ∀ v ∈ args, MutPtrsTyped ram v :=
    fun v hv => MutPtrsTyped.of_pointerFree (hArgsPF v hv)
  have hArgsS : ∀ v ∈ args, ValueSlicesValid [] v :=
    fun v hv => ValueSlicesValid.of_pointerFree (hArgsPF v hv)
  have hTrace := fullTimed_trace_complete compiled hSmall hHeapInj hRamInj hRamContig hfull
    (MutHeap.wellFormed_nil program.enums) (MutRam.wellFormed_nil program.enums)
    hArgsS (by simp [HeapSlicesValid]) (by simp [RamSlicesValid])
    (List.prefix_refl heap) (MutRam.TypePreserving.refl ram)
    hArgsP (by simp) (by simp) hClock
  have hEntryIsMut : entryIsMutable program name = sig.isMutable := by
    simp [entryIsMutable, hsig]
  rw [hEntryIsMut]
  cases hmut : sig.isMutable with
  | true =>
      simp only [hsig, hmut, Option.map_some] at hTrace
      obtain ⟨tr⟩ := hTrace rfl (by simp) wires output hdecDual hdecOut
      have hPureDemands : ∀ m ∈ tr.mutRows.flatMap (fun p => p.1.purePremises p.2),
          HasPureDerivation system rom m := by
        intro m hm
        obtain ⟨⟨c, r⟩, hcr, hmPrem⟩ := List.mem_flatMap.mp hm
        obtain ⟨s, hs, hen, hnone, rfl⟩ := MutChip.mem_purePremises_iff.mp hmPrem
        exact (tr.mutRowsValid (c, r) hcr).2.2.2.2.2 s hs hen hnone
      obtain ⟨dPure⟩ := pureDerivations_nonempty_iff.mpr hPureDemands
      let tables := buildSliceInitTables tr.sliceSegs
      let allocs := OfflineRam.buildAllocs tr.ramEvents
      let finals := OfflineRam.buildFinals tr.ramEvents
      let w : CompleteWitness F := {
        rom := rom
        pureRows := dPure.rows
        mutRows := tr.mutRows
        sliceInitTables := tables
        events := tr.ramEvents
        allocs := allocs
        finals := finals
        tEnd := tEnd
        wires := wires
        output := output
      }
      have hReplayEmpty : OfflineRam.replay (fun _ => none) tr.ramEvents =
          some (encodeRamState system.enums encHeap encRam ram) := by
        simpa [encodeRamState_nil] using tr.ramReplay
      have hPrevTs : OfflineRam.PrevTsConsistent tr.ramEvents :=
        tr.ramTsChain.prevTsConsistent
      have hBound : ∀ e ∈ tr.ramEvents, e.curTs < tEnd :=
        fun e he => (tr.ramBounds e he).2
      obtain ⟨hAllocVal, hAllocBal, hRamBal, hTsRange, hAllocField, hRamField⟩ :=
        mutable_ram_balanced_complete hReplayEmpty hPrevTs tr.ramSorted hBound hClock
          (List.Perm.refl allocs)
      obtain ⟨hCallBal, hCallField, hSliceCallBal, hSliceCallField⟩ :=
        mutable_call_balanced_complete tr
      have hAllocsList : allocs = (List.range ram.length).map
          (fun i => ⟨ramCellWidth program.enums ram i, encRam i⟩) := by
        simpa [allocs, henums, List.range_eq_range'] using tr.ramAllocs
      have hSliceRamPerm : (allSliceInitRamEvents tables).Perm
          (tr.sliceSegs.flatMap SliceSegment.toRamTuples) :=
        buildSliceInitTables_ramEvents_perm tr.sliceSegs
      have hEventsPerm : (tr.ramEvents.map offlineEventToFieldTuple).Perm
          ((activeRamOpsEval tr.mutRows).map RamOpEval.toFieldTuple ++
            (allSliceInitRamEvents tables).map sliceRamTupleToFieldTuple) :=
        tr.ramPerm.trans ((hSliceRamPerm.symm.map sliceRamTupleToFieldTuple).append_left _)
      have hEnabledEq :
          (tr.mutRows.flatMap fun p =>
            (p.1.ramOps.filter (fun op => decide (op.enable.denote p.2.assignment = 1))).map
              fun op => (op.eval p.2.assignment).toFieldTuple) =
          (activeRamOpsEval tr.mutRows).map RamOpEval.toFieldTuple := by
        rw [activeRamOpsEval_eq_filter_ramOps compiled (fun p hp => by
          obtain ⟨_, hmem, hcmut, hval, _, _⟩ := tr.mutRowsValid p hp
          exact ⟨hmem, hcmut, hval.2.2.1⟩)]
        simp [List.map_flatMap, List.map_map, Function.comp_def]
      have hRawAllocBal : rawAllocBalanceWithSlices tr.mutRows tables allocs :=
        (allocBalance_execTree_iff_raw (allSliceInitRamEvents_map_allocs' tables) hEventsPerm).mp
          hAllocBal
      have hRawRamBal : rawRamBalanceWithSlices tr.mutRows tables finals :=
        (ramBalance_execTree_iff_raw hEventsPerm).mp hRamBal
      have hEvLenLt : tr.ramEvents.length < sliceBound := by
        have hpw : (tr.ramEvents.map (·.curTs)).Pairwise (· < ·) :=
          List.pairwise_map.mpr tr.ramSorted
        have hle := pairwise_lt_length_le hpw (lo := 1) (hi := tEnd) (fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact tr.ramBounds e he)
        simp only [List.length_map] at hle
        unfold sliceBound
        omega
      have hTablesBound : ∀ t ∈ tables, t.2.length < sliceBound := by
        intro t ht
        have h1 := buildSliceInitTables_row_length_le tr.sliceSegs ht
        have h2 : (tr.sliceSegs.map (·.len)).sum ≤ tr.ramEvents.length := by
          have hlenEq := tr.ramPerm.length_eq
          simp only [List.length_map, List.length_append,
            sliceSegs_flatMap_toRamTuples_length] at hlenEq
          omega
        omega
      refine ⟨w, rfl, rfl, rfl, hAllocsList, rfl, ?_⟩
      refine {
        romValid := hromValid
        wiresDecode := by simpa [w, henums] using hdecEntry
        outputDecode := by simpa [w, henums] using hdecOut
        tEndBound := hClock
        pureRowsValid := dPure.rows_valid
        pureDerivations := ⟨⟨dPure, rfl⟩⟩
        mutRowsValid := fun p hp => by
          obtain ⟨hfind, hmem, hcmut, hval, htim, _⟩ := tr.mutRowsValid p hp
          exact ⟨hfind, hmem, hcmut, hval, htim, hval.2.2.2.2.1, hval.2.2.2.2.2⟩
        sliceInitWidthsNodup := buildSliceInitTables_nodup tr.sliceSegs
        sliceInitTablesValid := buildSliceInitTables_valid hSmall tr.sliceSegsValid
        sliceInitTablesBound := hTablesBound
        mutCallBalanced := fun _ => hCallBal
        mutCallFieldZero := fun _ => hCallField
        sliceInitCallBalanced := hSliceCallBal
        sliceInitCallFieldZero := hSliceCallField
        pureModeEmpty := fun h => by cases h
        eventsCircuitMatch := hEventsPerm.symm
        eventsEnabledRamMatch := by rw [hEnabledEq]; exact hEventsPerm.symm
        eventsSorted := tr.ramSorted
        eventsBounded := hBound
        eventsReplay := ⟨encodeRamState system.enums encHeap encRam ram, hReplayEmpty⟩
        eventsPrevTs := hPrevTs
        allocTableValid := hAllocVal
        allocBalanced := hAllocBal
        ramBalanced := hRamBal
        rawAllocBalanced := hRawAllocBal
        rawRamBalanced := hRawRamBal
        tsRangeBounds := hTsRange
        allocFieldZero := hAllocField
        ramFieldZero := hRamField
        rawAllocFieldZero := rawAllocFieldLedgerWithSlices_eq_zero_of_balance hRawAllocBal
        rawRamFieldZero := rawRamFieldLedgerWithSlices_eq_zero_of_balance hRawRamBal
      }
  | false =>
      have hPureRamClock : ram = [] ∧ tEnd = 0 := by
        cases htimed with
        | pure _ _ => exact ⟨rfl, rfl⟩
        | mutable hsigT _ _ => simp [hsig, hmut] at hsigT
      rcases hPureRamClock with ⟨rfl, rfl⟩
      simp only [hsig, hmut, Option.map_some] at hTrace
      obtain ⟨dRoot⟩ := hTrace wires output hdecDual hdecOut
      let dPure : PureDerivations system rom [⟨name, wires, output, none⟩] :=
        .cons dRoot .nil
      let w : CompleteWitness F := {
        rom := rom
        pureRows := dPure.rows
        mutRows := []
        sliceInitTables := []
        events := []
        allocs := []
        finals := []
        tEnd := 0
        wires := wires
        output := output
      }
      obtain ⟨hAllocVal, hAllocBal, hRamBal, hTsRange, hAllocField, hRamField⟩ :=
        mutable_ram_balanced_complete (F := F) (tEnd := 0) (events := [])
          (finalState := fun _ => none) (allocs := [])
          rfl (by simp [OfflineRam.PrevTsConsistent])
          .nil (by simp) (by omega) (List.Perm.refl [])
      refine ⟨w, rfl, rfl, rfl, by simp [w], rfl, ?_⟩
      refine {
        romValid := hromValid
        wiresDecode := by simpa [w, henums] using hdecEntry
        outputDecode := by simpa [w, henums] using hdecOut
        tEndBound := by omega
        pureRowsValid := dPure.rows_valid
        pureDerivations := ⟨⟨dPure, rfl⟩⟩
        mutRowsValid := by simp [w]
        sliceInitWidthsNodup := by simp [w]
        sliceInitTablesValid := by simp [w]
        sliceInitTablesBound := by simp [w]
        mutCallBalanced := fun h => by cases h
        mutCallFieldZero := fun h => by cases h
        sliceInitCallBalanced := by simp [w, sliceInitCallBalanced, allSliceInitProvidedCalls, allSliceInitDemandedCalls]
        sliceInitCallFieldZero := by simp [w, sliceInitCallFieldLedger, allSliceInitProvidedCalls, allSliceInitDemandedCalls, Telescoping.listLedger]
        pureModeEmpty := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        eventsCircuitMatch := by simp [w, activeRamOpsEval, allSliceInitRamEvents]
        eventsEnabledRamMatch := by simp [w, allSliceInitRamEvents]
        eventsSorted := .nil
        eventsBounded := by simp [w]
        eventsReplay := ⟨fun _ => none, rfl⟩
        eventsPrevTs := by simp [w, OfflineRam.PrevTsConsistent]
        allocTableValid := hAllocVal
        allocBalanced := hAllocBal
        ramBalanced := hRamBal
        rawAllocBalanced := by simp [w, rawAllocBalanceWithSlices, rawAllocLedger, activeRamOpsEval, OfflineRam.allocPushLedger]
        rawRamBalanced := by simp [w, rawRamBalanceWithSlices, rawRamLedger, activeRamOpsEval, OfflineRam.ramFinalPullLedger]
        tsRangeBounds := hTsRange
        allocFieldZero := hAllocField
        ramFieldZero := hRamField
        rawAllocFieldZero := by simp [w, rawAllocFieldLedger, activeRamOpsEval]
        rawRamFieldZero := by simp [w, rawRamFieldLedger, activeRamOpsEval]
      }

/-- For pure entry points (`entryIsMutable program name = false`), every `TimedEvalFn` from
clock `0` finishes at clock `0 ≤ 2 ^ 48`. -/
theorem timedEvalFn_pure_clock_zero [Field F] [DecidableEq F] {program : MutProgram F}
    {name : String} (hpure : entryIsMutable program name = false)
    {args : List (MutSourceValue F)} {value : MutSourceValue F}
    {after : MutStore F} {tEnd : Nat} {rts' : List Nat}
    (htimed : TimedEvalFn program name args ([], []) 0 [] value after tEnd rts') :
    tEnd = 0 := by
  cases htimed with
  | pure _ _ => rfl
  | mutable hsig _ _ =>
      unfold entryIsMutable at hpure
      cases hs : program.findSignature? name with
      | none => simp [hs] at hsig
      | some sig => simp [hs] at hsig hpure; rw [hsig] at hpure; cases hpure

/-- End-to-end circuit completeness from `ExactEvalFn` (for both mutable and pure entries,
including global `noMemoize` programs, safe width-bucketed `MutSlice<T>`, and precommitted maps)
under `SmallCast F sliceBound`, any injective `encHeap`, and any per-width injective +
slice-contiguous `encRam`. -/
theorem mutable_circuit_complete [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {args : List (MutSourceValue F)} {value : MutSourceValue F}
    {heap : MutHeap F} {ram : MutRam F}
    (hexact : ExactEvalFn program name args ([], []) value (heap, ram))
    (hClock : ∀ tEnd rts',
      TimedEvalFn program name args ([], []) 0 [] value (heap, ram) tEnd rts' → tEnd ≤ 2 ^ 48)
    (hSmall : OfflineRam.SmallCast F sliceBound)
    (encHeap encRam : Nat → F)
    (hHeapInj : ∀ i < heap.length, ∀ j < heap.length, encHeap i = encHeap j → i = j)
    (hRamInj : ∀ i < ram.length, ∀ j < ram.length,
      ramCellWidth program.enums ram i = ramCellWidth program.enums ram j →
      encRam i = encRam j → i = j)
    (hRamContig : ∀ target base len,
      (∀ k < len, (ram[base + k]?).map MutValue.type = some target) →
      ∀ k < len, encRam (base + k) = encRam base + (k : F)) :
    ∃ w : CompleteWitness F,
      w.rom = buildWireROM program.enums encHeap encRam heap ∧
      w.allocs = OfflineRam.buildAllocs w.events ∧
      w.allocs = (List.range ram.length).map
        (fun i => ⟨ramCellWidth program.enums ram i, encRam i⟩) ∧
      w.finals = OfflineRam.buildFinals w.events ∧
      w.Valid system name (entryIsMutable program name)
        (entryValues args) (mapDualAddress encHeap encRam value) := by
  have hcheck := (compile_stages compiled).1
  obtain ⟨tEnd, rts', htimed, _, _, _⟩ :=
    ExactEvalFn.toTimed hcheck hexact (t := 0) (rts := []) rfl (by simp)
  obtain ⟨w, hrom, _, hallB, hallL, hfin, hval⟩ :=
    timed_circuit_complete compiled hentry htimed (hClock tEnd rts' htimed) hSmall encHeap encRam
      hHeapInj hRamInj hRamContig
  exact ⟨w, hrom, hallB, hallL, hfin, hval⟩

/-- End-to-end circuit completeness with per-width consecutive RAM addressing `0, 1, ..., count_w - 1`:
the constructed witness has literal `w.allocs = OfflineRam.consecutiveAllocs (ramWidthCounts program.enums ram)`,
automatically satisfying per-width injectivity and slice contiguity (`perWidthRamAddr_sliceContig`). -/
theorem mutable_circuit_complete_consecutive [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {args : List (MutSourceValue F)} {value : MutSourceValue F}
    {heap : MutHeap F} {ram : MutRam F}
    (hexact : ExactEvalFn program name args ([], []) value (heap, ram))
    (hClock : ∀ tEnd rts',
      TimedEvalFn program name args ([], []) 0 [] value (heap, ram) tEnd rts' → tEnd ≤ 2 ^ 48)
    (encHeap : Nat → F)
    (hHeapInj : ∀ i < heap.length, ∀ j < heap.length, encHeap i = encHeap j → i = j)
    (hSmall : OfflineRam.SmallCast F (max sliceBound (ram.length + 1))) :
    let encRam := perWidthRamAddr (F := F) program.enums ram
    ∃ w : CompleteWitness F,
      w.rom = buildWireROM program.enums encHeap encRam heap ∧
      w.allocs = OfflineRam.consecutiveAllocs (F := F) (ramWidthCounts program.enums ram) ∧
      w.finals = OfflineRam.buildFinals w.events ∧
      w.Valid system name (entryIsMutable program name)
        (entryValues args) (mapDualAddress encHeap encRam value) := by
  intro encRam
  have hSmallSlice : OfflineRam.SmallCast F sliceBound :=
    OfflineRam.smallCast_mono hSmall (le_max_left _ _)
  have hSmallRam : OfflineRam.SmallCast F (ram.length + 1) :=
    OfflineRam.smallCast_mono hSmall (le_max_right _ _)
  have hRamInj := perWidthRamAddr_inj (F := F) (decls := program.enums) (ram := ram)
    hSmallRam (Nat.le_succ ram.length)
  have hRamContig := perWidthRamAddr_sliceContig (F := F) program.enums ram
  obtain ⟨w0, hrom, hallB, hallL, hfin, hval⟩ :=
    mutable_circuit_complete compiled hentry hexact hClock hSmallSlice encHeap encRam
      hHeapInj hRamInj hRamContig
  let consec := OfflineRam.consecutiveAllocs (F := F) (ramWidthCounts program.enums ram)
  have hPerm : (OfflineRam.buildAllocs w0.events).Perm consec := by
    rw [← hallB, hallL]
    exact perWidthRamAllocs_perm_consecutive program.enums ram
  let w : CompleteWitness F := { w0 with allocs := consec }
  have hAllocVal : OfflineRam.AllocTableValid consec := hPerm.nodup_iff.mp (hallB ▸ hval.allocTableValid)
  have hAllocBal : OfflineRam.allocBalance w0.events consec :=
    (OfflineRam.allocBalance_perm_allocs hPerm).mp (hallB ▸ hval.allocBalanced)
  have hAllocField : OfflineRam.allocFieldLedger w0.events consec = 0 :=
    OfflineRam.allocFieldLedger_eq_zero_of_balance hAllocBal
  have hRawAllocBal : rawAllocBalanceWithSlices w0.mutRows w0.sliceInitTables consec :=
    (allocBalance_execTree_iff_raw (allSliceInitRamEvents_map_allocs' w0.sliceInitTables)
      hval.eventsCircuitMatch.symm).mp hAllocBal
  have hRawAllocField : rawAllocFieldLedgerWithSlices w0.mutRows w0.sliceInitTables consec = 0 :=
    rawAllocFieldLedgerWithSlices_eq_zero_of_balance hRawAllocBal
  have hPureEmpty : entryIsMutable program name = false →
      w.mutRows = [] ∧ w.sliceInitTables = [] ∧ w.events = [] ∧ w.allocs = [] ∧
        w.finals = [] ∧ w.tEnd = 0 := by
    intro hpure
    obtain ⟨hm, hs, he, ha, hf, ht⟩ := hval.pureModeEmpty hpure
    have hconsecNil : consec = [] := by
      have hp0 : ([] : List (OfflineRam.AllocEntry F)).Perm consec := by
        simpa [← hallB, ha] using hPerm
      exact hp0.nil_eq.symm
    exact ⟨hm, hs, he, hconsecNil, hf, ht⟩
  refine ⟨w, hrom, rfl, hfin, ?_⟩
  exact {
    romValid := hval.romValid
    wiresDecode := hval.wiresDecode
    outputDecode := hval.outputDecode
    tEndBound := hval.tEndBound
    pureRowsValid := hval.pureRowsValid
    pureDerivations := hval.pureDerivations
    mutRowsValid := hval.mutRowsValid
    sliceInitWidthsNodup := hval.sliceInitWidthsNodup
    sliceInitTablesValid := hval.sliceInitTablesValid
    sliceInitTablesBound := hval.sliceInitTablesBound
    mutCallBalanced := hval.mutCallBalanced
    mutCallFieldZero := hval.mutCallFieldZero
    sliceInitCallBalanced := hval.sliceInitCallBalanced
    sliceInitCallFieldZero := hval.sliceInitCallFieldZero
    pureModeEmpty := hPureEmpty
    eventsCircuitMatch := hval.eventsCircuitMatch
    eventsEnabledRamMatch := hval.eventsEnabledRamMatch
    eventsSorted := hval.eventsSorted
    eventsBounded := hval.eventsBounded
    eventsReplay := hval.eventsReplay
    eventsPrevTs := hval.eventsPrevTs
    allocTableValid := hAllocVal
    allocBalanced := hAllocBal
    ramBalanced := hval.ramBalanced
    rawAllocBalanced := hRawAllocBal
    rawRamBalanced := hval.rawRamBalanced
    tsRangeBounds := hval.tsRangeBounds
    allocFieldZero := hAllocField
    ramFieldZero := hval.ramFieldZero
    rawAllocFieldZero := hRawAllocField
    rawRamFieldZero := hval.rawRamFieldZero
  }

/-- Executable end-to-end completeness theorem from `run` (via `run_sound`, polymorphic over
any certified `natDec : MutNatDecoder F`). -/
theorem mutable_run_complete [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat}
    {hints : MutHintProvider F program.enums} {natDec : MutNatDecoder F}
    {value : MutSourceValue F} {heap : MutHeap F} {ram : MutRam F}
    (executed : run program name args fuel hints natDec = .ok (value, (heap, ram)))
    (hClock : ∀ tEnd rts',
      TimedEvalFn program name args ([], []) 0 [] value (heap, ram) tEnd rts' → tEnd ≤ 2 ^ 48)
    (hSmall : OfflineRam.SmallCast F sliceBound)
    (encHeap encRam : Nat → F)
    (hHeapInj : ∀ i < heap.length, ∀ j < heap.length, encHeap i = encHeap j → i = j)
    (hRamInj : ∀ i < ram.length, ∀ j < ram.length,
      ramCellWidth program.enums ram i = ramCellWidth program.enums ram j →
      encRam i = encRam j → i = j)
    (hRamContig : ∀ target base len,
      (∀ k < len, (ram[base + k]?).map MutValue.type = some target) →
      ∀ k < len, encRam (base + k) = encRam base + (k : F)) :
    ∃ w : CompleteWitness F,
      w.rom = buildWireROM program.enums encHeap encRam heap ∧
      w.allocs = OfflineRam.buildAllocs w.events ∧
      w.allocs = (List.range ram.length).map
        (fun i => ⟨ramCellWidth program.enums ram i, encRam i⟩) ∧
      w.finals = OfflineRam.buildFinals w.events ∧
      w.Valid system name (entryIsMutable program name)
        (entryValues args) (mapDualAddress encHeap encRam value) := by
  obtain ⟨_, hentry, hexact⟩ := run_sound executed
  exact mutable_circuit_complete compiled hentry hexact hClock hSmall encHeap encRam
    hHeapInj hRamInj hRamContig

/-- Executable end-to-end completeness with literal per-width consecutive allocation table
`OfflineRam.consecutiveAllocs`. -/
theorem mutable_run_complete_consecutive [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat}
    {hints : MutHintProvider F program.enums} {natDec : MutNatDecoder F}
    {value : MutSourceValue F} {heap : MutHeap F} {ram : MutRam F}
    (executed : run program name args fuel hints natDec = .ok (value, (heap, ram)))
    (hClock : ∀ tEnd rts',
      TimedEvalFn program name args ([], []) 0 [] value (heap, ram) tEnd rts' → tEnd ≤ 2 ^ 48)
    (encHeap : Nat → F)
    (hHeapInj : ∀ i < heap.length, ∀ j < heap.length, encHeap i = encHeap j → i = j)
    (hSmall : OfflineRam.SmallCast F (max sliceBound (ram.length + 1))) :
    let encRam := perWidthRamAddr (F := F) program.enums ram
    ∃ w : CompleteWitness F,
      w.rom = buildWireROM program.enums encHeap encRam heap ∧
      w.allocs = OfflineRam.consecutiveAllocs (F := F) (ramWidthCounts program.enums ram) ∧
      w.finals = OfflineRam.buildFinals w.events ∧
      w.Valid system name (entryIsMutable program name)
        (entryValues args) (mapDualAddress encHeap encRam value) := by
  obtain ⟨_, hentry, hexact⟩ := run_sound executed
  exact mutable_circuit_complete_consecutive compiled hentry hexact hClock encHeap hHeapInj hSmall

/-- Canonical injective address encoding into any finite type `F` of cardinality `≥ n`. -/
noncomputable def finiteAddressEncoding (F : Type) [Fintype F] [Zero F] (i : Nat) : F :=
  if h : i < Fintype.card F then (Fintype.equivFin F).symm ⟨i, h⟩ else 0

theorem finiteAddressEncoding_inj (F : Type) [Fintype F] [Zero F] {n : Nat}
    (hn : n ≤ Fintype.card F) :
    ∀ i < n, ∀ j < n, finiteAddressEncoding F i = finiteAddressEncoding F j → i = j := by
  intro i hi j hj heq
  have hi' : i < Fintype.card F := lt_of_lt_of_le hi hn
  have hj' : j < Fintype.card F := lt_of_lt_of_le hj hn
  simp only [finiteAddressEncoding, hi', hj', ↓reduceDIte] at heq
  have hfin := (Fintype.equivFin F).symm.injective heq
  exact congrArg Fin.val hfin

/-- Finite-field end-to-end completeness wrapper: chooses injective `encHeap` via
`finiteAddressEncoding F` and natural contiguous `encRam := fun i => (i : F)` whenever
`heap.length ≤ Fintype.card F` and `OfflineRam.SmallCast F (max sliceBound (ram.length + 1))`. -/
theorem mutable_run_complete_finite [Field F] [DecidableEq F] [Fintype F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat}
    {hints : MutHintProvider F program.enums} {natDec : MutNatDecoder F}
    {value : MutSourceValue F} {heap : MutHeap F} {ram : MutRam F}
    (executed : run program name args fuel hints natDec = .ok (value, (heap, ram)))
    (hClock : ∀ tEnd rts',
      TimedEvalFn program name args ([], []) 0 [] value (heap, ram) tEnd rts' → tEnd ≤ 2 ^ 48)
    (hHeapBound : heap.length ≤ Fintype.card F)
    (hSmall : OfflineRam.SmallCast F (max sliceBound (ram.length + 1))) :
    ∃ (encHeap encRam : Nat → F) (w : CompleteWitness F),
      (∀ i < heap.length, ∀ j < heap.length, encHeap i = encHeap j → i = j) ∧
      (∀ i < ram.length, ∀ j < ram.length, encRam i = encRam j → i = j) ∧
      w.rom = buildWireROM program.enums encHeap encRam heap ∧
      w.allocs = OfflineRam.buildAllocs w.events ∧
      w.finals = OfflineRam.buildFinals w.events ∧
      w.Valid system name (entryIsMutable program name)
        (entryValues args) (mapDualAddress encHeap encRam value) := by
  let encHeap := finiteAddressEncoding F
  let encRam : Nat → F := fun i => (i : F)
  have hHeapInj := finiteAddressEncoding_inj F hHeapBound
  have hSmallSlice : OfflineRam.SmallCast F sliceBound :=
    OfflineRam.smallCast_mono hSmall (le_max_left _ _)
  have hSmallRam : OfflineRam.SmallCast F (ram.length + 1) :=
    OfflineRam.smallCast_mono hSmall (le_max_right _ _)
  have hRamInj : ∀ i < ram.length, ∀ j < ram.length, encRam i = encRam j → i = j :=
    fun i hi j hj heq => OfflineRam.smallCast_inj hSmallRam
      (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) heq
  have hRamContig : ∀ target base len,
      (∀ k < len, (ram[base + k]?).map MutValue.type = some target) →
      ∀ k < len, encRam (base + k) = encRam base + (k : F) :=
    fun _ base _ _ k _ => by simp [encRam, Nat.cast_add]
  obtain ⟨w, hrom, hallB, _, hfin, hval⟩ :=
    mutable_run_complete compiled executed hClock hSmallSlice encHeap encRam hHeapInj
      (fun i hi j hj _ heq => hRamInj i hi j hj heq) hRamContig
  exact ⟨encHeap, encRam, w, hHeapInj, hRamInj, hrom, hallB, hfin, hval⟩

/-- Concrete Goldilocks end-to-end completeness wrapper: uses natural `Nat → Goldilocks.F`
heap addresses and per-width consecutive `0..N-1` RAM addresses with literal
`w.allocs = OfflineRam.consecutiveAllocs (ramWidthCounts program.enums ram)`, discharging
all slice and RAM characteristic bounds automatically from `hRamBound`. -/
theorem mutable_run_complete_goldilocks
    {program : MutProgram Aiur.Library.U32.Goldilocks.F}
    {system : MutSystem Aiur.Library.U32.Goldilocks.F}
    (compiled : compile program = .ok system)
    {name : String} {args : List (MutSourceValue Aiur.Library.U32.Goldilocks.F)} {fuel : Nat}
    {hints : MutHintProvider Aiur.Library.U32.Goldilocks.F program.enums}
    {natDec : MutNatDecoder Aiur.Library.U32.Goldilocks.F}
    {value : MutSourceValue Aiur.Library.U32.Goldilocks.F}
    {heap : MutHeap Aiur.Library.U32.Goldilocks.F}
    {ram : MutRam Aiur.Library.U32.Goldilocks.F}
    (executed : run program name args fuel hints natDec = .ok (value, (heap, ram)))
    (hClock : ∀ tEnd rts',
      TimedEvalFn program name args ([], []) 0 [] value (heap, ram) tEnd rts' → tEnd ≤ 2 ^ 48)
    (hHeapBound : heap.length ≤ Aiur.Library.U32.Goldilocks.modulus)
    (hRamBound : ram.length < Aiur.Library.U32.Goldilocks.modulus) :
    let encHeap : Nat → Aiur.Library.U32.Goldilocks.F := fun i => (i : Aiur.Library.U32.Goldilocks.F)
    let encRam := perWidthRamAddr (F := Aiur.Library.U32.Goldilocks.F) program.enums ram
    ∃ w : CompleteWitness Aiur.Library.U32.Goldilocks.F,
      w.rom = buildWireROM program.enums encHeap encRam heap ∧
      w.allocs = OfflineRam.consecutiveAllocs (F := Aiur.Library.U32.Goldilocks.F)
        (ramWidthCounts program.enums ram) ∧
      w.finals = OfflineRam.buildFinals w.events ∧
      w.Valid system name (entryIsMutable program name)
        (entryValues args) (mapDualAddress encHeap encRam value) := by
  have hHeapInj : ∀ i < heap.length, ∀ j < heap.length,
      (i : Aiur.Library.U32.Goldilocks.F) = (j : Aiur.Library.U32.Goldilocks.F) → i = j := by
    intro i hi j hj heq
    have hmod := (ZMod.natCast_eq_natCast_iff' i j Aiur.Library.U32.Goldilocks.modulus).mp heq
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hHeapBound),
        Nat.mod_eq_of_lt (lt_of_lt_of_le hj hHeapBound)] at hmod
    exact hmod
  have hSmall : OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F (max sliceBound (ram.length + 1)) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      unfold sliceBound
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      omega)
  exact mutable_run_complete_consecutive compiled executed hClock
    (fun i => (i : Aiur.Library.U32.Goldilocks.F)) hHeapInj hSmall

end Aiur.Mutable.Circuit
