import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.ProgramBridge.Tiling2Run.Layout

set_option autoImplicit false

namespace Ix.Cert.ProgramBridge.Tiling2Layout

open Aiur Aiur.Circuit Aiur.Optimized
open Aiur.Tiling.Periodic
open Aiur.Tiling.TilingExport2 (RomSlice ofRomSlices checkRomGroups)
open Aiur.Tiling.Bridge (unitCircuit unitOk checkEnables encode unitBodies capacityRowsU
  capacityLookupsU)

variable {F : Type} [Field F] [DecidableEq F]


/-! ## Soundness of the checks -/

theorem mem_flatten_replicate {α : Type} {x : α} {l : List α} {n : Nat}
    (h : x ∈ (List.replicate n l).flatten) : x ∈ l := by
  simp only [List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l', ⟨-, rfl⟩, hx⟩ := h
  exact hx

theorem length_flatten_replicate {α : Type} (l : List α) (n : Nat) :
    (List.replicate n l).flatten.length = n * l.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    rw [Nat.succ_mul]; omega

theorem zipWith_flatten_replicate {α β γ : Type} (f : α → β → γ) (a : List α) (b : List β)
    (h : a.length = b.length) (n : Nat) :
    List.zipWith f (List.replicate n a).flatten (List.replicate n b).flatten =
      (List.replicate n (List.zipWith f a b)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rw [List.zipWith_append h, ih]

theorem zip_flatten_replicate {α β : Type} (a : List α) (b : List β)
    (h : a.length = b.length) (n : Nat) :
    (List.replicate n a).flatten.zip (List.replicate n b).flatten =
      (List.replicate n (a.zip b)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rw [List.zip_append h, ih]

theorem flatMap_replicate {α β : Type} (f : α → List β) (x : α) (n : Nat) :
    (List.replicate n x).flatMap f = (List.replicate n (f x)).flatten := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.flatMap_cons, List.flatten_cons, ih]

theorem length_enumerate {G : Type} (sys : Aiur.Tiling.System G) (count : Nat → Nat) :
    (sys.enumerate count).length = enumLen sys count := by
  simp only [Aiur.Tiling.System.enumerate, enumLen, List.length_flatMap, List.length_map]
  congr 1
  apply List.map_congr_left
  intro f _
  simp only [List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]

theorem ofRom_rom (W w a : Nat) : (CPart.ofRom W w a : CPart F).rom = true := by
  unfold CPart.ofRom
  split <;> simp [CPart.rom]

namespace Built

variable (B : Built F) (singles : List (Chip F)) (mapClaims : List (Aiur.Circuit.Message F))
  (idOf : String → Nat) (ν : F → Nat)

theorem romTables_rom : ∀ T ∈ B.romTables, ∀ q ∈ T.parts, q.rom = true := by
  intro T hT q hq
  unfold romTables at hT
  split at hT
  · simp only [List.mem_singleton] at hT
    subst hT
    simp only [Compact.ofRoms, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨_, _, a, _, rfl⟩ := hq
    exact ofRom_rom _ _ _
  · simp only [List.mem_map] at hT
    obtain ⟨g, _, rfl⟩ := hT
    simp only [ofRomSlices, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨_, _, a, _, rfl⟩ := hq
    exact ofRom_rom _ _ _

theorem mapsIn : ∀ T ∈ B.tables singles mapClaims idOf, T.checkMap (B.S singles idOf ν) = true →
    ∀ q ∈ T.parts, q.tag :: q.sub :: q.payload ∈ mapClaims.map (encode idOf) := by
  intro T hT hmap q hq
  simp only [tables, List.mem_cons] at hT
  rcases hT with rfl | hT
  · have long : ∀ t ∈ B.tuples singles mapClaims idOf, 2 ≤ t.length := by
      intro t ht
      simp only [tuples, List.mem_map] at ht
      obtain ⟨m, -, rfl⟩ := ht
      simp [encode]
    have hm := Compact.ofMaps_mem long q hq
    simp only [tuples, List.mem_map, List.mem_filter] at hm ⊢
    obtain ⟨m, ⟨hm, -⟩, he⟩ := hm
    exact ⟨m, hm, he⟩
  · exfalso
    have hrom := B.romTables_rom T hT q hq
    simp only [Compact.checkMap, Bool.and_eq_true, List.all_eq_true] at hmap
    have := hmap.2 q hq
    simp [hrom] at this

omit [Field F] [DecidableEq F] in
theorem unitsOne_mem {u : Chip F × Option (Aiur.Tiling.Unroll F)} (hu : u ∈ B.unitsOne singles) :
    u.1 ∈ singles := by
  simp only [unitsOne, List.mem_filterMap, Option.map_eq_some_iff] at hu
  obtain ⟨x, -, c, hc, rfl⟩ := hu
  exact List.mem_of_getElem? hc

omit [Field F] [DecidableEq F] in
theorem wideUnits_mem {u : WideUnit F} (hu : u ∈ B.wideUnits singles) : u.chip ∈ singles := by
  simp only [wideUnits, List.mem_filterMap, Option.map_eq_some_iff] at hu
  obtain ⟨x, -, c, hc, rfl⟩ := hu
  exact List.mem_of_getElem? hc

theorem shards_length : (B.S singles idOf ν).shards.length = B.shards := by
  simp [S]

theorem shards_get {k : Nat} (hk : k < B.shards) :
    (B.S singles idOf ν).shards[k]? = some (B.layoutOne singles idOf) := by
  simp [S, hk]

theorem layout_eq {k : Nat} (hk : k < B.shards) :
    (B.S singles idOf ν).layout k = B.layoutOne singles idOf := by
  simp [Sharded.layout, B.shards_get singles idOf ν hk]

theorem labelTotal_eq :
    (B.S singles idOf ν).labelTotal =
      B.shards * (enumLen ((B.layoutOne singles idOf).shadow B.width)
        ((B.layoutOne singles idOf).shadow B.width).slotCount + 1) := by
  unfold Sharded.labelTotal Sharded.labelOffset
  rw [B.shards_length singles idOf ν]
  rw [List.map_congr_left (g := fun _ => enumLen ((B.layoutOne singles idOf).shadow B.width)
        ((B.layoutOne singles idOf).shadow B.width).slotCount + 1)]
  · simp [List.map_const', List.sum_replicate]
  · intro k hk
    have hk' := List.mem_range.mp hk
    simp only [Sharded.shadow, B.shards_get singles idOf ν hk', Option.getD_some,
      Aiur.Tiling.System.keys, length_enumerate]
    rfl

end Built

/-- The static fields of `Tiling2ExportBase` and `OuterTiling2MixedLink` that do not mention the
key or the fixed traces, for the layout `B` over `singles`. -/
structure LayoutOk (B : Built F) (singles : List (Chip F))
    (mapClaims : List (Aiur.Circuit.Message F)) (idOf : String → Nat) (ν : F → Nat) : Prop where
  ok : (B.S singles idOf ν).check = true
  chipsIn : ∀ u ∈ B.units singles, u.1 ∈ singles
  unrolled : ∀ u ∈ B.units singles, unitOk idOf u = true
  circuits : (B.S singles idOf ν).system.circuits =
    List.zipWith Aiur.Tiling.Circuit.mergeBy (B.wide singles idOf) B.groups
  wideEq : B.wide singles idOf = (B.units singles).map (unitCircuit idOf)
  lenG : B.groups.length = (B.wide singles idOf).length
  merged : ∀ j (hw : j < (B.wide singles idOf).length) (hg : j < B.groups.length),
    (B.wide singles idOf)[j].checkMerge B.groups[j] = true
  tablesOk : checkTables (B.S singles idOf ν) ν (B.tables singles mapClaims idOf) = true
  mapsIn : ∀ T ∈ B.tables singles mapClaims idOf, T.checkMap (B.S singles idOf ν) = true →
    ∀ q ∈ T.parts, q.tag :: q.sub :: q.payload ∈ mapClaims.map (encode idOf)
  hbound : B.bound ≤ 2 ^ 63
  tags : 3 < B.bound
  codesBound : ∀ e ∈ (B.S singles idOf ν).buses, e.2.1 < B.bound
  labels : copyKey (B.S singles idOf ν).labelTotal < B.bound
  shadowBound : ∀ k < (B.S singles idOf ν).shards.length,
    (((B.S singles idOf ν).layout k).shadow (B.S singles idOf ν).width).bound ≤ B.bound
  ids : (B.S singles idOf ν).system.instances ≤ B.bound
  enablesOk : ∀ c ∈ singles, checkEnables B.bound c = true
  wideIn : ∀ u ∈ B.wideUnits singles, u.chip ∈ singles
  wideOk : checkMixed (B.S singles idOf ν) idOf ν (B.tables singles mapClaims idOf)
    (B.wideUnits singles) = true
  capacity : capacityRowsU (B.units singles) (B.S singles idOf ν).system +
    mixedRows (B.wideUnits singles) ≤ 2 ^ 39
  lookups : capacityLookupsU (B.units singles) (B.S singles idOf ν).system +
    mixedLookups (B.wideUnits singles) < B.bound
  parts : ((B.S singles idOf ν).system.enumerate (B.S singles idOf ν).system.lookupCount).length +
    1 + ((B.tables singles mapClaims idOf).map (·.parts.length)).sum +
    mixedPartCount (B.wideUnits singles) < B.bound
  tall : ∀ k < (B.S singles idOf ν).shards.length,
    (((B.S singles idOf ν).layout k).shadow (B.S singles idOf ν).width).places.length ≤
      B.H singles idOf k
  tallT : ∀ t Tb, (B.tables singles mapClaims idOf)[t]? = some Tb →
    Tb.rows ≤ B.tableHeights (B.tables singles mapClaims idOf) t

/-- **`layoutChecksB` decides `LayoutOk`.** -/
theorem layoutOk_of_checks {B : Built F} {singles : List (Chip F)}
    {mapClaims : List (Aiur.Circuit.Message F)} {idOf : String → Nat} {ν : F → Nat}
    (h : layoutChecksB B singles mapClaims idOf ν = true) :
    LayoutOk B singles mapClaims idOf ν := by
  unfold layoutChecksB checksWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc, allPar_eq,
    List.all_eq_true] at h
  obtain ⟨hok, hunr, hlen, hmerge, htab, hmix, hb, htags, hcodes, hlab, hshadow, hids, hcap,
    hlook, hparts, hen⟩ := h
  have hlen' : ((B.unitsOne singles).map (unitCircuit idOf)).length = B.groupsOne.length := by
    simp [hlen]
  have hzip : (B.wide singles idOf).zip B.groups =
      (List.replicate B.shards (((B.unitsOne singles).map (unitCircuit idOf)).zip
        B.groupsOne)).flatten := by
    simp only [Built.wide, Built.units, Built.groups, List.map_flatten, List.map_replicate]
    exact zip_flatten_replicate _ _ hlen' _
  refine {
    ok := hok
    chipsIn := fun u hu => B.unitsOne_mem singles (mem_flatten_replicate hu)
    unrolled := fun u hu => hunr u (mem_flatten_replicate hu)
    circuits := ?_
    wideEq := rfl
    lenG := ?_
    merged := ?_
    tablesOk := htab
    mapsIn := B.mapsIn singles mapClaims idOf ν
    hbound := hb
    tags := htags
    codesBound := hcodes
    labels := by rw [B.labelTotal_eq singles idOf ν]; exact hlab
    shadowBound := ?_
    ids := hids
    enablesOk := hen
    wideIn := fun u hu => B.wideUnits_mem singles hu
    wideOk := by rw [← checkMixedI_ofUnit]; exact hmix
    capacity := hcap
    lookups := hlook
    parts := by rw [length_enumerate]; exact hparts
    tall := ?_
    tallT := ?_ }
  · simp only [Built.S, Sharded.system, flatMap_replicate, Built.wide, Built.units, Built.groups,
      List.map_flatten, List.map_replicate]
    rw [zipWith_flatten_replicate _ _ _ hlen']
    rfl
  · simp only [Built.groups, Built.wide, Built.units, List.length_map, length_flatten_replicate,
      hlen]
  · intro j hw hg
    have hj : j < ((B.wide singles idOf).zip B.groups).length := by
      simp only [List.length_zip]; omega
    have hz := List.getElem_mem hj
    rw [List.getElem_zip] at hz
    rw [hzip] at hz
    exact hmerge _ (mem_flatten_replicate hz)
  · intro k hk
    rw [B.shards_length] at hk
    simp only [B.layout_eq singles idOf ν hk, Aiur.Tiling.System.bound, Aiur.Tiling.System.keys,
      Aiur.Tiling.System.places, length_enumerate]
    exact hshadow
  · intro k hk
    rw [B.shards_length] at hk
    simp only [B.layout_eq singles idOf ν hk, Aiur.Tiling.System.places, length_enumerate]
    exact Nat.le_max_left _ _
  · intro t Tb ht
    simp [Built.tableHeights, ht]

end Ix.Cert.ProgramBridge.Tiling2Layout

/-! ## The export base and the mixed link from a checked layout -/

namespace Ix.Cert.ProgramBridge

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Exec.Stark
open Ix.Cert.MultiStark (Fp)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Tiling2Layout

section OfLayout

variable {source : Generic.Source Fp} {entries : List String}
  {specialized : Generic.Specialized source entries} {compiled : GenericArtifact specialized}
  {prepared : Physical.Prepared compiled.artifact} {cfg : Depth.Config}
  (certified : Depth.Certified cfg prepared.system ∨ Physical.Prepared.DepthCertified compiled prepared cfg) {id : String → Except String Nat}
  (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
  (activated : plan.WellFormedActivation) (hbits : cfg.bits ≤ 24) (callables : List String)
  (idOf : String → Nat) (hid : idOf = callables.idxOf) (B : Built Fp)
  (h : layoutChecksB B plan.singles (Depth.system cfg prepared.system).mapClaims idOf
    ZMod.val = true)

/-- **The export base of a checked layout**: the compilation, its depth certificate and plan,
and the layout `B` over the plan's single chips with the depth system's map claims, numbered
by `idOf` and `ν = ZMod.val`. Every layout field comes from `layoutOk_of_checks h`. -/
def Tiling2ExportBase.ofLayout : Tiling2ExportBase :=
  have L := layoutOk_of_checks h
  { source, entries, specialized, compiled, prepared, cfg, certified, id, plan, activated,
    callables, idOf, hid, hbits
    S := B.S plan.singles idOf ZMod.val
    ok := L.ok
    units := B.units plan.singles
    chipsIn := L.chipsIn
    unrolled := L.unrolled
    wide := B.wide plan.singles idOf
    groups := B.groups
    circuits := L.circuits
    wideEq := L.wideEq
    lenG := L.lenG
    merged := L.merged
    ν := ZMod.val
    tables := B.tables plan.singles (Depth.system cfg prepared.system).mapClaims idOf
    tablesOk := L.tablesOk
    mapsIn := L.mapsIn
    bound := B.bound
    hbound := L.hbound
    tags := L.tags
    codesBound := L.codesBound
    labels := L.labels
    shadowBound := L.shadowBound
    ids := L.ids
    enablesOk := L.enablesOk }

set_option hygiene false in
local notation "β₀" => Tiling2ExportBase.ofLayout certified plan activated hbits callables idOf hid B h

/-- **The mixed link of a checked layout**: the base `Tiling2ExportBase.ofLayout`, the layout's
wide units and heights (`Built.H`, the shadow places; `tableHeights`, the table rows), and the
statements about the key `sys` and its fixed traces `T`, which are the caller's. -/
def OuterTiling2MixedLink.ofLayout {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (twoMax : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (size_eq : sys.circuits.size = (β₀).S.shards.length + (B.wideUnits plan.singles).length +
      (β₀).tables.length)
    (shardSem : ∀ k < (β₀).S.shards.length,
      TilingCircuitSem (sys.circuits.getD k default) ((β₀).S.circuit k))
    (shardFixed : ∀ k < (β₀).S.shards.length,
      TilingFixedMatch sys T k (B.H plan.singles idOf k) ((β₀).S.fixedAt ((β₀).S.layout k)))
    (wideSem : ∀ t (ht : t < (B.wideUnits plan.singles).length),
      TilingCircuitSem (sys.circuits.getD ((β₀).S.shards.length + t) default)
        (((B.wideUnits plan.singles)[t]'ht).circuit (β₀).idOf (β₀).S.buses (β₀).S.width))
    (wideFixed : ∀ t (ht : t < (B.wideUnits plan.singles).length),
      TilingFixedMatch sys T ((β₀).S.shards.length + t) ((B.wideUnits plan.singles)[t]'ht).rows
        (fun r j => if j = 0 then ((((B.wideUnits plan.singles)[t]'ht).keyBase + r : Nat) : Fp)
          else 0))
    (tableSem : ∀ t (ht : t < (β₀).tables.length),
      TilingCircuitSem
        (sys.circuits.getD ((β₀).S.shards.length + (B.wideUnits plan.singles).length + t) default)
        (((β₀).tables[t]'ht).circuit (β₀).S.width))
    (tableFixed : ∀ t (ht : t < (β₀).tables.length),
      TilingFixedMatch sys T ((β₀).S.shards.length + (B.wideUnits plan.singles).length + t)
        (B.tableHeights (β₀).tables t) (((β₀).tables[t]'ht).fixedAt (β₀).S.buses)) :
    OuterTiling2MixedLink sys T :=
  have L := layoutOk_of_checks h
  { base := β₀
    wideUnits := B.wideUnits plan.singles
    wideIn := L.wideIn
    wideOk := L.wideOk
    capacity := L.capacity
    lookups := L.lookups
    parts := L.parts
    H := B.H plan.singles idOf
    HT := B.tableHeights (β₀).tables
    tall := L.tall
    tallT := L.tallT
    twoMax, size_eq, shardSem, shardFixed, wideSem, wideFixed, tableSem, tableFixed }

end OfLayout

end Ix.Cert.ProgramBridge
