import IxCC.Recheck.Rc.CellsStreamReplay
import IxCC.Recheck.Rc.Proof.CellsReplayParts
import IxCC.Rt.Rc.Proof.LayListCells
import IxCC.Rt.Rc.Array.Proof.OpsStatic

/-! # Counted-Cells Soundness Bridge for DR3 `StreamShell` (`IxCC.Rt.Rc.Proof.StreamCells`)

Bridges `X86.Exe.StreamShell`'s immortal `.packed .w8` `StaticArrCell` input buffer into the
certified counted-cells runtime semantics (`Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim_typed`)
through `Recheck.RcReplay.wrapCellsStreamProgram` (`streamByteArrEntry`):

1. **Program extension (`wrapCellsStreamProgram_spec`, `wrapCellsStreamProgram_progSim`,
   `wrapCellsStreamProgram_eval_transfer`)**: appending `streamByteArrEntry` at `funcs.size`
   preserves every pre-existing function identically and discharges `CellsTypedEntry`.
2. **Packed `.w8` representation & single-cell heap (`arrElemRel_packedU8_bytes`,
   `valOk_firByteArr_of_le`, `valRepOk_of_elemKind_w8`, `singlePackedU8Cell_ready_cells`,
   `singlePackedU8Cell_packedLits`)**: establishes `UnifiedAllocatorReady`, `PackedLitsAt`,
   `ValOk`, `ValRepOk`, `UniqVal`, and `DunVal` for both the empty immediate `1`
   (`.ctor0 (Fir.arrInfo 0)`) and a freshly extracted unique (`refs = 1`) dynamic `.packed .w8`
   `ArrCell`.
3. **Entry simulation (`streamByteArrEntry_sim_fir_cells`)**: given a valid `StaticArrCell`
   holding `bs` apart from the allocator (`StaticApart`), executing `streamByteArrEntry` in
   `wrapCellsStreamProgram f rootFn` simulates `Fir.run f.fir` on `[firByteArr bs]` via
   `OpsStatic.extract_static_packed_step` / `OpsStatic.extract_static_packed_refuses` and
   `CellsSound.cells_public_entry_eval_sim_typed`, yielding `CellsReturnedOutput` (preserving the
   certified return shape `retShape`) and `CellsObservedOutput`.
4. **DR3 `StreamShell` output readback (`cellsReturned_streamByteArray`,
   `cellsReturned_streamByteArray_wire`)**: proves that when `rootFn` returns a `.packed .w8`
   `ByteArray` denoting `firByteArr outBs`, the returned word is either `1` (when `outBs = []`)
   or a valid `.packed .w8` `ArrCell` pointer (`word ≠ 0`, even, `scan = 0`, `tag = 0x7F02`,
   `len = outBs.length ≤ cap`, payload bytes at `word + 24` equal `outBs`), matching
   `X86.Exe.StreamShell`'s `.byteArray` emission epilogue verbatim. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Proof

open IxCC.Lir
open IxCC.X86 (Memory Driver)
open IxCC.Rt.Proof (WordAt ListRel ownTables)
open IxCC.Rt.Rc (maxClass classBytes)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Recheck.RcReplay
open IxCC.Sem (Result Sim ClockMono)

/-- Raw 64-bit word encoding of an unpacked byte `b : UInt8` stored in a `.packed .w8` array. -/
def byteU64 (b : UInt8) : Word := UInt64.ofNat b.toNat

/-! ## Section 1: `ProgSim` & `Lir.eval` transfer for `wrapCellsStreamProgram` -/

/-- Decomposition of an accepted `wrapCellsStreamProgram f rootFn = some (prog', entryFn, entrySym)`. -/
theorem wrapCellsStreamProgram_spec {f : CellsFront} {rootFn : Fir.FunId} {prog' : Program}
    {entryFn : FunId} {entrySym : String}
    (hw : wrapCellsStreamProgram f rootFn = some (prog', entryFn, entrySym)) :
    ∃ r0Fn sym rfFir p0 p0Ty rf,
      f.lowered.runtime.roots[0]? = some (r0Fn, sym) ∧
      f.fir.fun? rootFn = some rfFir ∧
      rfFir.params = [(p0, p0Ty)] ∧
      f.lowered.runtime.program.funcs[rootFn]? = some rf ∧
      rootFn < f.cfg.base.size ∧
      rootFn ≠ f.lowered.runtime.init ∧
      rootFn ≠ f.lowered.drop ∧
      (∀ op ∈ Rt.NatCells.natPrims, f.slow.entry op ≠ some rootFn) ∧
      rf.params.length = 1 ∧ rf.results = 1 ∧
      (cellsL f.fir f.cfg).retWidth rootFn = none ∧
      (cellsL f.fir f.cfg).varWidth rootFn p0 = none ∧
      (cellsW f.fir f.cfg).mem rootFn p0 = false ∧
      streamInputShapeOk (cellsArrL f.fir) rootFn p0 = true ∧
      (Cfg.Rc.NatCells.userSet f.fir f.slow).contains rootFn = true ∧
      entryFn = f.lowered.runtime.program.funcs.size ∧
      entrySym = streamSymbol sym ∧
      prog'.funcs.size = f.lowered.runtime.program.funcs.size + 1 ∧
      prog'.funcs[entryFn]? = some
        (streamByteArrEntry entrySym (Cfg.Rc.ArrayNative.u8KindFns f.layout).extract rootFn) ∧
      (∀ g, g < f.lowered.runtime.program.funcs.size →
        prog'.funcs[g]? = f.lowered.runtime.program.funcs[g]?) ∧
      prog'.funcs[rootFn]? = some rf ∧
      prog'.check = .ok () := by
  unfold wrapCellsStreamProgram at hw
  cases hrr : f.lowered.runtime.roots[0]? with
  | none => simp [hrr] at hw
  | some pr =>
    rcases pr with ⟨r0Fn, sym⟩
    cases hfir : f.fir.fun? rootFn with
    | none => simp [hrr, hfir] at hw
    | some rfFir =>
      cases hrf : f.lowered.runtime.program.funcs[rootFn]? with
      | none => simp [hrr, hfir, hrf] at hw
      | some rf =>
        simp only [hrr, hfir, hrf] at hw
        cases hps : rfFir.params with
        | nil => simp [hps] at hw
        | cons p0pair rest =>
          cases rest with
          | cons _ _ => simp [hps] at hw
          | nil =>
            rcases p0pair with ⟨p0, p0Ty⟩
            simp only [hps] at hw
            split at hw
            · cases hw
            · rename_i hok
              simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
                Bool.not_eq_true', List.any_eq_true, not_or, not_exists, not_and] at hok
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hge, hneInit⟩, hneDrop⟩, hnotLib⟩, hp1⟩, hr1⟩, hretW⟩, hvarW⟩,
                hWmem⟩, hshape⟩, huser⟩ := hok
              have hltCfg : rootFn < f.cfg.base.size := Nat.lt_of_not_ge hge
              have hp1' : rf.params.length = 1 := Classical.byContradiction hp1
              have hr1' : rf.results = 1 := Classical.byContradiction hr1
              have hretNone : (cellsL f.fir f.cfg).retWidth rootFn = none := by
                cases h : (cellsL f.fir f.cfg).retWidth rootFn with
                | none => rfl
                | some w =>
                  have : ((cellsL f.fir f.cfg).retWidth rootFn).isSome = true := by simp [h]
                  exact absurd this hretW
              have hvarNone : (cellsL f.fir f.cfg).varWidth rootFn p0 = none := by
                cases h : (cellsL f.fir f.cfg).varWidth rootFn p0 with
                | none => rfl
                | some w =>
                  have : ((cellsL f.fir f.cfg).varWidth rootFn p0).isSome = true := by simp [h]
                  exact absurd this hvarW
              have hWfalse : (cellsW f.fir f.cfg).mem rootFn p0 = false := by
                cases h : (cellsW f.fir f.cfg).mem rootFn p0 with
                | false => rfl
                | true => exact absurd h hWmem
              have hshapeT : streamInputShapeOk (cellsArrL f.fir) rootFn p0 = true := by
                cases h : streamInputShapeOk (cellsArrL f.fir) rootFn p0 with
                | true => rfl
                | false => exact absurd h hshape
              have huserT : (Cfg.Rc.NatCells.userSet f.fir f.slow).contains rootFn = true := by
                cases h : (Cfg.Rc.NatCells.userSet f.fir f.slow).contains rootFn with
                | true => rfl
                | false => exact absurd h huser
              split at hw
              · rename_i hchk
                simp only [Option.some.injEq, Prod.mk.injEq] at hw
                obtain ⟨rfl, rfl, rfl⟩ := hw
                have hltRoot : rootFn < f.lowered.runtime.program.funcs.size :=
                  (Array.getElem?_eq_some_iff.mp hrf).1
                refine ⟨r0Fn, sym, rfFir, p0, p0Ty, rf, rfl, rfl, hps, rfl, hltCfg, hneInit,
                  hneDrop, hnotLib, hp1', hr1', hretNone, hvarNone, hWfalse, hshapeT, huserT,
                  rfl, rfl, by simp, Array.getElem?_push_size, ?_, ?_, hchk⟩
                · intro g hglt
                  rw [Array.getElem?_push_lt hglt, Array.getElem?_eq_getElem hglt]
                · rw [Array.getElem?_push_lt hltRoot, ← Array.getElem?_eq_getElem hltRoot]
                  exact hrf
              · cases hw

/-- `wrapCellsStreamProgram` establishes `CellsTypedEntry` for `rootFn`. -/
theorem wrapCellsStreamProgram_typedEntry {f : CellsFront} {rootFn : Fir.FunId} {prog' : Program}
    {entryFn : FunId} {entrySym : String} {rfFir : Fir.Fun}
    (hw : wrapCellsStreamProgram f rootFn = some (prog', entryFn, entrySym))
    (hLookup : f.fir.fun? rootFn = some rfFir) :
    CellsTypedEntry f.fir f.cfg f.slow rootFn rfFir := by
  obtain ⟨_, _, rfFir', p0, p0Ty, _, -, hfir', hps', -, -, -, -, -, -, -, hretNone, hvarNone,
    hWfalse, -, huserT, -, -, -, -, -, -, -⟩ := wrapCellsStreamProgram_spec hw
  rw [hLookup] at hfir'; cases hfir'
  refine ⟨hretNone, ?_, huserT⟩
  intro p hp
  rw [hps', List.mem_singleton] at hp
  subst hp
  exact ⟨hvarNone, hWfalse⟩

/-- `wrapCellsStreamProgram` simulates the original lowered cells program identically at every
pre-existing function `g`. -/
theorem wrapCellsStreamProgram_progSim {f : CellsFront} {rootFn : Fir.FunId} {prog' : Program}
    {entryFn : FunId} {entrySym : String}
    (hw : wrapCellsStreamProgram f rootFn = some (prog', entryFn, entrySym)) (g : FunId) :
    ProgSim { f.lowered.runtime.program with main := g } { prog' with main := g } (fun _ => Eq) := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hother, -, -⟩ :=
    wrapCellsStreamProgram_spec hw
  refine ⟨rfl, ?_⟩
  intro h F hF
  have hlt : h < f.lowered.runtime.program.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  exact ⟨F, (hother h hlt).trans hF, Lir.funcSim_refl F⟩

/-- Exact `Lir.eval` equality between `f.lowered.runtime.program` and `prog'` at any pre-existing
function `g` whenever the original does not go stuck. -/
theorem wrapCellsStreamProgram_eval_transfer {f : CellsFront} {rootFn : Fir.FunId} {prog' : Program}
    {entryFn : FunId} {entrySym : String}
    (hw : wrapCellsStreamProgram f rootFn = some (prog', entryFn, entrySym))
    (g : FunId) (clock : Nat) (words : List Word) (mem : Memory) (ctx : Word)
    (hreg : Lir.eval { f.lowered.runtime.program with main := g } clock words mem ctx ≠ .stuck) :
    Lir.eval { prog' with main := g } clock words mem ctx =
      Lir.eval { f.lowered.runtime.program with main := g } clock words mem ctx :=
  program_eval_transfer (wrapCellsStreamProgram_progSim hw g) clock words mem ctx hreg

/-! ## Section 2: Packed `.w8` representation, `ValOk`, `ValRepOk`, and single-cell heap -/

/-- Element relation between byte `Own.RVal` literals and raw `byteU64` words under `.packed .w8`. -/
theorem arrElemRel_packedU8_bytes (addresses : AddressMap) :
    ∀ bs : List UInt8,
      ListRel (arrElemRel addresses (.packed .w8))
        (bs.map fun b => Own.RVal.lit (.nat b.toNat)) (bs.map byteU64)
  | [] => .nil
  | b :: bs => .cons ⟨b.toNat, rfl, b.toNat_lt, rfl⟩ (arrElemRel_packedU8_bytes addresses bs)

private theorem den_byteLits_stream {H : Own.Heap true} :
    ∀ bs : List UInt8,
      Sem.Forall2 (Own.Proof.Den H) (bs.map fun b => Own.RVal.lit (.nat b.toNat))
        (bs.map fun b => Fir.Val.lit (.nat b.toNat))
  | [] => .nil
  | b :: bs => .cons (Own.Proof.den_lit H (.nat b.toNat)) (den_byteLits_stream bs)

private theorem allBoxed_byteLits_stream {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} :
    ∀ bs : List UInt8,
      ∀ v ∈ bs.map fun b => Own.RVal.lit (.nat b.toNat),
        RawW.AllBoxed (arrRepModel H addresses mem) v := by
  intro bs v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  exact .atom rfl rfl

/-- Any `bs : List UInt8` satisfies `Fir.Shape.ValOk` at `.arr e none` whenever `natLt 256 ≤ e`. -/
theorem valOk_firByteArr_of_le (cert : Fir.Shape.ShapeCert) {e : Shape.Shape}
    (hle : (Shape.Shape.natLt 256).le e = true) (bs : List UInt8) :
    Fir.Shape.ValOk cert Fir.Shape.arrEnc (.arr e none) (firByteArr bs) := by
  refine .arr (xs := bs.map fun b => Fir.Val.lit (.nat b.toNat)) ?_ ?_ (fun _ h => by cases h)
  · simp [Fir.Shape.arrEnc, Fir.Val.asArr, firByteArr, Fir.arrInfo]
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert (.natLt 256) e (.lit (.nat b.toNat))
      hle (.natLt b.toNat_lt)

/-- Every `AllBoxed` value (in particular any `Own.RVal.lit`) satisfies `RawW.ValRepOk` at any
shape `e` with `e.elemKind = .packed .w8`. -/
theorem valRepOk_of_elemKind_w8 {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel α}
    {e : Shape.Shape} {v : α} (hk : e.elemKind = .packed .w8) (hb : RawW.AllBoxed rep v) :
    RawW.ValRepOk cert rep e v := by
  cases e with
  | word _ => exact .word hb
  | natLt _ => exact .natLt hb
  | any => cases hk
  | irr => cases hk
  | nat => cases hk
  | enum _ => cases hk
  | data _ => cases hk
  | fn _ _ => cases hk
  | inter _ _ => cases hk
  | arr _ _ => cases hk

/-- Empty `ByteArray` immediate `.ctor0 (Fir.arrInfo 0)` satisfies `ValRepOk` at `.arr e none`. -/
theorem valRepOk_streamArr_empty {cert : Fir.Shape.ShapeCert} {H : Own.Heap true}
    {addresses : AddressMap} {mem : Memory} {e : Shape.Shape} :
    RawW.ValRepOk cert (arrRepModel H addresses mem) (.arr e none) (.ctor0 (Fir.arrInfo 0)) :=
  .arr (k := none) (xs := []) (by simp [arrRepModel]) (fun _ h => by cases h)
    (fun _ h => by cases h)

/-- Single-cell unified heap invariant at `Own.Heap true` for a freshly extracted non-empty
`.packed .w8` byte array at location `0`, address `b`, class `cls`, capacity `cap`, with `refs = 1`
and empty free lists. -/
private theorem singlePackedU8Cell_ready_cells {mem : Memory} {ctx base bump limit b : Word}
    {cls cap : Nat} {bs : List UInt8}
    (hne : 0 < bs.length)
    (hcell : ArrCell mem b 1 cls cap (.packed .w8) (bs.map byteU64))
    (halloc : ArrayAllocator mem ctx base bump limit (fun _ => []))
    (hloc : Allocated base bump (fun _ => []) b (classBytes cls))
    (hstep : ∀ x, base.toNat ≤ x → x < bump.toNat → b.toNat ≤ x ∧ x < b.toNat + classBytes cls) :
    let H : Own.Heap true :=
      (({} : Own.Heap true).alloc .rc ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩).2
    let addresses : AddressMap := fun l => if l = 0 then some b else none
    UnifiedAllocatorReady H addresses mem (fun l => if l = 0 then 1 else 0)
      ctx base bump limit [⟨b, cls, .live 0⟩] (fun _ => []) := by
  intro H addresses
  have hHcell : ∀ l, H.cell? l =
      if l = 0 then some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩)
      else none := by
    intro l
    cases l with
    | zero => exact Own.Proof.alloc_cell .rc ({} : Own.Heap true) _
    | succ k =>
      unfold H Own.Heap.alloc Own.Heap.cell?
      apply Array.getElem?_eq_none
      simp
  have hcls1 : 1 ≤ cls := by have := hcell.shell.cls_lo; unfold minArrayClass at this; omega
  have hclsMax : cls ≤ maxClass := hcell.shell.cls_hi
  have hedge : ∀ l, Own.Rc.edgeCount H l = 0 := by
    intro l
    have h0 : Own.Rc.refsIn l (bs.map fun b => Own.RVal.lit (.nat b.toNat)) = 0 :=
      Own.Plain.refsIn_zero_of_avoid fun v hv => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv; intro h; cases h
    show Own.Rc.total (Own.Rc.fieldRefs l) ((({} : Own.Heap true).alloc .rc _).2.cells).toList = 0
    simp [Own.Heap.alloc, Own.Rc.total, Own.Rc.fieldRefs, h0]
  refine
    { idle :=
        { balance := fun k => by
            cases k with
            | zero => simp [Own.Rc.dynCount, hHcell 0, hedge 0, unifiedCursorTokens, Own.Rc.refsIn]
            | succ k => simp [Own.Rc.dynCount, hHcell (k + 1), hedge (k + 1), unifiedCursorTokens, Own.Rc.refsIn]
          fields_live := fun l refs body child hc hmem => by
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨_, _, rfl⟩ := hc
              obtain ⟨b', _, hb'⟩ := List.mem_map.mp hmem
              cases hb'
            · cases hc
          bounds := ⟨halloc.base_le_bump, halloc.bump_le_limit, halloc.limit_fit⟩
          slot_valid := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs
            exact ⟨hcls1, hclsMax, hcell.shell.aligned, hcell.shell.nonzero, hloc.1, hloc.2.1⟩
          slot_disjoint := fun i j si sj hi hj hij => by
            cases i <;> cases j
            · exact absurd rfl hij
            · simp at hj
            · simp at hi
            · simp at hi
          slot_accounted := fun n h1 h2 =>
            ⟨⟨b, cls, .live 0⟩, List.mem_singleton.mpr rfl, hstep n h1 h2⟩
          slot_live := fun s hs l hk => by
            simp only [List.mem_singleton] at hs; subst hs; cases hk
            exact ⟨1, _, by rw [hHcell 0]; rfl, rfl,
              .arr (by simp) (by simpa using hne) (.packed .w8) trivial cap
                (bs.map byteU64) hcell (arrElemRel_packedU8_bytes addresses bs)⟩
          placed := fun l refs mode body hc => by
            rw [hHcell l] at hc
            split at hc
            · rename_i hl; subst hl
              simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              exact ⟨rfl, ⟨b, cls, .live 0⟩, List.mem_singleton.mpr rfl, rfl⟩
            · cases hc
          slot_pending := fun s hs _ _ _ hk => by
            simp only [List.mem_singleton] at hs; subst hs; cases hk
          cursors := trivial
          cursor_distinct := List.nodup_nil
          cursors_placed := by intro earlier _ _ h; cases earlier <;> simp at h
          pending_exact := fun s hs _ _ _ => by
            simp only [List.mem_singleton] at hs; subst hs
            constructor
            · intro h; cases h
            · rintro ⟨earlier, _, _, h, _⟩; cases earlier <;> simp at h
          free_exact := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs
            exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          free_distinct := fun _ => List.nodup_nil
          free_placed := by intro _ _ h; cases h
          free_chains := fun _ => trivial
          free_heads := halloc.free_heads
          head_writable := halloc.head_writable
          context_lower := halloc.context_lower
          context_fit := halloc.context_fit
          context_before := halloc.context_before }
      bump_aligned := halloc.bump_aligned
      bump_word := halloc.bump_word
      limit_word := halloc.limit_word
      bump_writable := halloc.bump_writable
      arena_access := halloc.arena_access }

/-- The single-cell `.packed .w8` byte array satisfies `PackedLitsAt` (all elements are `< 256`). -/
private theorem singlePackedU8Cell_packedLits {mem : Memory} {b : Word} {cls cap : Nat}
    {bs : List UInt8}
    (hcell : ArrCell mem b 1 cls cap (.packed .w8) (bs.map byteU64)) :
    let H : Own.Heap true :=
      (({} : Own.Heap true).alloc .rc ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩).2
    let addresses : AddressMap := fun l => if l = 0 then some b else none
    PackedLitsAt H addresses mem := by
  intro H addresses ℓ w rc m body hc _ hkind
  cases ℓ with
  | zero =>
    have hc0 : H.cell? 0 = some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩) :=
      Own.Proof.alloc_cell .rc ({} : Own.Heap true) _
    rw [hc0] at hc
    obtain ⟨-, -, rfl⟩ := Own.Cell.live.inj (Option.some.inj hc)
    have hk0 : LiveArrKind addresses mem 0 (.packed .w8) :=
      LiveArrKind.of_arrCell (by simp [addresses]) hcell
    have hweq : ElemKind.packed w = ElemKind.packed .w8 := LiveArrKind.unique hkind hk0
    have hw : w = .w8 := by cases hweq; rfl
    subst hw
    intro v hv
    obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨byte.toNat, byte.toNat_lt, rfl⟩
  | succ k =>
    have hnone : H.cell? (k + 1) = none := by
      unfold H Own.Heap.alloc Own.Heap.cell?
      apply Array.getElem?_eq_none; simp
    rw [hnone] at hc; cases hc

/-- `ValRepOk` for the freshly extracted `.packed .w8` byte array cell `.loc 0`. -/
private theorem valRepOk_streamArr_nonempty {cert : Fir.Shape.ShapeCert} {mem : Memory}
    {b : Word} {cls cap : Nat} {bs : List UInt8} {e : Shape.Shape}
    (hcell : ArrCell mem b 1 cls cap (.packed .w8) (bs.map byteU64))
    (hek : e.elemKind = .packed .w8) :
    let H : Own.Heap true :=
      (({} : Own.Heap true).alloc .rc ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩).2
    let addresses : AddressMap := fun l => if l = 0 then some b else none
    RawW.ValRepOk cert (arrRepModel H addresses mem) (.arr e none) (.loc 0) := by
  intro H addresses
  have hc0 : H.cell? 0 = some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩) :=
    Own.Proof.alloc_cell .rc ({} : Own.Heap true) _
  have hk0 : LiveArrKind addresses mem 0 (.packed .w8) :=
    LiveArrKind.of_arrCell (by simp [addresses]) hcell
  have hcs : cellShapeElemKind addresses mem 0 = Shape.ElemKind.packed .w8 := by
    have := cellShapeElemKind_of_liveArrKind hk0
    simpa [rtElemKindToShape] using this
  refine .arr (k := some (cellShapeElemKind addresses mem 0))
    (xs := bs.map fun b => Own.RVal.lit (.nat b.toNat)) ?_ ?_ ?_
  · simp [arrRepModel, hc0]
  · intro k' hk'
    have := Option.some.inj hk'
    rw [← this, hcs, hek]
  · intro x hx
    exact valRepOk_of_elemKind_w8 hek (allBoxed_byteLits_stream bs x hx)

/-! ## Section 3: Stepping `streamByteArrEntry` & runtime `.packed .w8` `extract` lookup -/

private theorem cellsStage_extractU8_fns {F : Fir.Program} {P : Cfg.Rc.Program}
    {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {ll : ListLayout} (entryFn : Nat) :
    let raw := cellsPtrEqStage F P pairs borrows slow rs entryFn ll
    let l := layoutOf P
    let u8 := Cfg.Rc.ArrayNative.u8KindFns l
    raw.funcs[u8.extract]? = some (Ops.extract u8.ops (.packed .w8)) ∧
    Rt.Rc.Array.FnsOk raw u8.ops (.packed .w8) := by
  intro raw l u8
  let srcFuncs := (List.range P.base.size).map (cellsPtrEqSource F P pairs borrows slow)
  have hlen : srcFuncs.length = l.sourceCount := by simp [srcFuncs, l, layoutOf]
  have hWrapOk := arrRaw_wrapperOk (l := l) (funcs := srcFuncs) hlen entryFn ll
  have hRawEq : raw = cellsRawProgram l (consumed P pairs) rs srcFuncs entryFn ll := rfl
  have hpf := hWrapOk.packedFns .w8
  rw [hRawEq]
  refine ⟨cellsRawProgram_of_public (hWrapOk.packedExtract .w8) rfl,
    { inc := cellsRawProgram_of_public hpf.inc rfl
      dec := cellsRawProgram_of_public hpf.dec rfl
      classFor := cellsRawProgram_of_public hpf.classFor rfl
      classWords := cellsRawProgram_of_public hpf.classWords rfl
      alloc := cellsRawProgram_of_public hpf.alloc rfl
      copy := cellsRawProgram_of_public hpf.copy rfl
      incs := cellsRawProgram_of_public hpf.incs rfl }⟩

private theorem streamEntry_step_empty {prog' : Program} {entryFn extractFn rootFn : FunId}
    {sym : String} {rf : Func} {ioPtr : Word} {mem : Memory} {ctx : Word}
    (hEntry : prog'.funcs[entryFn]? = some (streamByteArrEntry sym extractFn rootFn))
    (hRoot : prog'.funcs[rootFn]? = some rf) (hRootParams : rf.params.length = 1)
    (hLenLoad : loadWord mem .w64 .zero (ioPtr + 8) = some 0) :
    Sem.Sim Eq id
      (fun k => Lir.eval { prog' with main := rootFn } k [1] mem ctx)
      (fun k => Lir.eval { prog' with main := entryFn } k [ioPtr] mem ctx) := by
  have hInitEntry : State.initial { prog' with main := entryFn } [ioPtr] mem ctx =
      some { mem, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 ioPtr }] } := by
    simp [State.initial, enter, hEntry, streamByteArrEntry, bindParams]
  obtain ⟨p0, hp0⟩ : ∃ p0, rf.params = [p0] := by
    cases hps : rf.params with
    | nil => simp [hps] at hRootParams
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [hps] at hRootParams
  have hBindRoot : bindParams {} rf.params [1] = some (({} : Env).insert p0 1) := by
    simp [hp0, bindParams]
  have hInitRoot : State.initial { prog' with main := rootFn } [1] mem ctx =
      some { mem, ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 1 }] } := by
    simp [State.initial, enter, hRoot, hBindRoot]
  let env0 : Env := ({} : Env).insert 0 ioPtr
  let env1 : Env := env0.insert 1 0
  have hStep01 : Sem.Star (semStep { prog' with main := entryFn })
      (State.mk mem ctx [{ fn := entryFn, label := 0, pos := 0, env := env0 }]) 0
      (State.mk mem ctx [{ fn := entryFn, label := 1, pos := 0, env := env1 }]) := by
    refine star_assign hEntry rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hLenLoad) ?_
    refine star_br_true_fwd hEntry rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      (by decide) (Rt.Rc.Array.evalArgs_nil _) rfl rfl ?_
    exact .refl _
  have hStep2 : semStep { prog' with main := entryFn }
      (State.mk mem ctx [{ fn := entryFn, label := 1, pos := 0, env := env1 }]) =
      .next (State.mk mem ctx [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 1 }]) true := by
    have hBlk1 : (streamByteArrEntry sym extractFn rootFn).blocks[1]? =
        some { term := .tail rootFn [.imm 1] } := rfl
    unfold semStep Lir.step
    simp only [hEntry, hBlk1]
    simp [evalArgs, Arg.eval, enter, hRoot, hBindRoot, Step.toSem]
  have hStar : Sem.Star (semStep { prog' with main := entryFn })
      (State.mk mem ctx [{ fn := entryFn, label := 0, pos := 0, env := env0 }])
      1
      (State.mk mem ctx [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 1 }]) := by
    simpa using hStep01.trans (.charge hStep2 (.refl _))
  exact sim_of_star_to_initial hInitEntry hInitRoot hStar

private theorem streamEntry_step_nonempty {prog' : Program} {entryFn extractFn rootFn : FunId}
    {sym : String} {rf : Func} {ioPtr lenW : Word} {mem : Memory} {ctx : Word}
    (hEntry : prog'.funcs[entryFn]? = some (streamByteArrEntry sym extractFn rootFn))
    (hRoot : prog'.funcs[rootFn]? = some rf) (hRootParams : rf.params.length = 1)
    (hLenLoad : loadWord mem .w64 .zero (ioPtr + 8) = some lenW)
    (hLenNz : Cond.holds .eq .w64 lenW 0 = false)
    {k' : Nat} {resE : Lir.Outcome}
    (hEvalExt : Lir.eval { prog' with main := extractFn } k' [ioPtr, 0, lenW] mem ctx = resE)
    (hExtRes : (∃ res, resE = .resource res) ∨ (∃ b mem2, resE = .ok ([b], mem2))) :
    (∀ {α : Type} {R : α → (List Word × Memory) → Prop} (src : Nat → Sem.Result α),
      Sem.Sim R id src (fun k => Lir.eval { prog' with main := entryFn } k [ioPtr] mem ctx)) ∨
    (∃ b mem2, resE = .ok ([b], mem2) ∧
      Sem.Sim Eq id
        (fun k => Lir.eval { prog' with main := rootFn } k [b] mem2 ctx)
        (fun k => Lir.eval { prog' with main := entryFn } k [ioPtr] mem ctx)) := by
  let env0 : Env := ({} : Env).insert 0 ioPtr
  let env1 : Env := env0.insert 1 lenW
  have hInitEntry : State.initial { prog' with main := entryFn } [ioPtr] mem ctx =
      some (State.mk mem ctx [{ fn := entryFn, label := 0, pos := 0, env := env0 }]) := by
    simp [State.initial, enter, hEntry, streamByteArrEntry, bindParams, env0]
  have hStep01 : Sem.Star (semStep { prog' with main := entryFn })
      (State.mk mem ctx [{ fn := entryFn, label := 0, pos := 0, env := env0 }]) 0
      (State.mk mem ctx [{ fn := entryFn, label := 2, pos := 0, env := env1 }]) := by
    refine star_assign hEntry rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hLenLoad) ?_
    refine star_br_false_fwd hEntry rfl rfl rfl rfl (by arg_eval) (by arg_eval)
      hLenNz (Rt.Rc.Array.evalArgs_nil _) rfl rfl ?_
    exact .refl _
  cases hExtInit : State.initial { prog' with main := extractFn } [ioPtr, 0, lenW] mem ctx with
  | none =>
    simp only [Lir.eval, hExtInit] at hEvalExt
    rcases hExtRes with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [← hEvalExt] at h <;> cases h
  | some sExt =>
    have hEnterExt : ∃ frExt, enter prog' extractFn [ioPtr, 0, lenW] = some frExt ∧
        sExt = State.mk mem ctx [frExt] := by
      unfold State.initial at hExtInit
      change ((enter prog' extractFn [ioPtr, 0, lenW]).bind fun fr => some (State.mk mem ctx [fr])) = some sExt at hExtInit
      cases he : enter prog' extractFn [ioPtr, 0, lenW] with
      | none => rw [he] at hExtInit; cases hExtInit
      | some frE =>
        rw [he] at hExtInit
        simp only [Option.bind_some, Option.some.injEq] at hExtInit
        exact ⟨frE, rfl, hExtInit.symm⟩
    obtain ⟨frExt, hEnterE, hsExt⟩ := hEnterExt
    have hCallStep : semStep { prog' with main := entryFn }
        (State.mk mem ctx [{ fn := entryFn, label := 2, pos := 0, env := env1 }]) =
        .next (State.mk mem ctx (frExt :: [{ fn := entryFn, label := 2, pos := 1, env := env1, dsts := [2] }])) true := by
      have hBlk2 : (streamByteArrEntry sym extractFn rootFn).blocks[2]? =
          some { body := #[.call [2] extractFn [.v 0, .imm 0, .v 1]], term := .tail rootFn [.v 2] } := rfl
      have hEnv0 : env1[0]? = some ioPtr := by
        change (env0.insert 1 lenW)[0]? = some ioPtr
        rw [Std.HashMap.getElem?_insert]; simp [env0]
      have hEnv1 : env1[1]? = some lenW := by simp [env1]
      have hArgs : evalArgs env1 [.v 0, .imm 0, .v 1] = some [ioPtr, 0, lenW] := by
        simp [evalArgs, Arg.eval, hEnv0, hEnv1]
      have hEnt : enter { prog' with main := entryFn } extractFn [ioPtr, 0, lenW] = some frExt := hEnterE
      unfold semStep Lir.step
      simp only [hEntry, hBlk2]
      simp [hArgs, hEnt, Step.toSem]
    have hReachExt : Sem.Reaches (semStep prog') sExt k' resE := by
      have hr : Sem.Reaches (semStep { prog' with main := extractFn }) sExt k'
          (Lir.eval { prog' with main := extractFn } k' [ioPtr, 0, lenW] mem ctx) :=
        (Lir.runs_eval hExtInit) k'
      rw [hEvalExt] at hr; exact hr
    rcases hExtRes with ⟨res, hres⟩ | ⟨b, mem2, hok⟩
    · left
      subst hres
      have hLift : Sem.Reaches (semStep { prog' with main := entryFn })
          { mem, ctx, stack := frExt :: [{ fn := entryFn, label := 2, pos := 1, env := env1, dsts := [2] }] }
          k' (.resource res) := by
        rw [hsExt] at hReachExt
        exact reaches_frame_fail hReachExt (by simp) _
      intro α R src
      refine sim_of_reaches_resource hInitEntry (c := k' + 1) (r := res) (fun k => ?_) src
      have hLift' : Sem.Reaches (semStep { prog' with main := entryFn })
          (State.mk mem ctx [{ fn := entryFn, label := 2, pos := 0, env := env1 }])
          (k + (k' + 1)) (.resource res) := by
        rw [show k + (k' + 1) = (k + k') + 1 by omega]
        exact .charge hCallStep (hLift.mono (by intro h; cases h) (by omega))
      simpa using Sem.Reaches.star hStep01 hLift'
    · right
      subst hok
      have hBindRet : bindParams env1 [2] [b] = some (env1.insert 2 b) := by
        simp [bindParams]
      rw [hsExt] at hReachExt
      obtain ⟨cCall, _, hStarCall⟩ := reaches_frame_ok hReachExt (by simp)
        { fn := entryFn, label := 2, pos := 1, env := env1, dsts := [2] } [] hBindRet
      obtain ⟨p0, hp0⟩ : ∃ p0, rf.params = [p0] := by
        cases hps : rf.params with
        | nil => simp [hps] at hRootParams
        | cons x xs =>
          cases xs with
          | nil => exact ⟨x, rfl⟩
          | cons _ _ => simp [hps] at hRootParams
      have hBindRoot : bindParams {} rf.params [b] = some (({} : Env).insert p0 b) := by
        simp [hp0, bindParams]
      have hTail := star_tail1 (p := { prog' with main := entryFn })
        (fn := entryFn) (lbl := 2) (f := streamByteArrEntry sym extractFn rootFn)
        (gFunc := rf)
        (blk := { body := #[.call [2] extractFn [.v 0, .imm 0, .v 1]], term := .tail rootFn [.v 2] })
        (g := rootFn) (arg := .v 2) (val := b)
        (env := env1.insert 2 b) (calleeEnv := ({} : Env).insert p0 b) (mem := mem2) (ctx := ctx)
        hEntry rfl rfl (by simp [Arg.eval]) hRoot hBindRoot
      have hInitRoot : State.initial { prog' with main := rootFn } [b] mem2 ctx =
          some { mem := mem2, ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 b }] } := by
        simp [State.initial, enter, hRoot, hBindRoot]
      have hStarFull : Sem.Star (semStep { prog' with main := entryFn })
          { mem, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 ioPtr }] }
          (1 + cCall + 1)
          { mem := mem2, ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 b }] } := by
        have h1 : Sem.Star (semStep { prog' with main := entryFn })
            (State.mk mem ctx [{ fn := entryFn, label := 0, pos := 0, env := env0 }])
            (cCall + 1)
            (State.mk mem2 ctx [{ fn := entryFn, label := 2, pos := 1, env := env1.insert 2 b }]) := by
          simpa using hStep01.trans (.charge hCallStep hStarCall)
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hTail
      exact ⟨b, mem2, rfl, sim_of_star_to_initial hInitEntry hInitRoot hStarFull⟩

private theorem takeEdge_append {f : Func} {mem : Memory} {ctx : Word}
    {fr caller : Frame} {rest : List Frame} {ρ : Env} {e : Edge} {s' : State} {ch : Bool}
    (h : takeEdge f (State.mk mem ctx ((fr :: rest) ++ [caller])) fr (rest ++ [caller]) ρ e =
      .next s' ch) :
    ∃ stk1, stk1 ≠ [] ∧ s' = State.mk mem ctx (stk1 ++ [caller]) ∧
      takeEdge f (State.mk mem ctx (fr :: rest)) fr rest ρ e =
        .next (State.mk mem ctx stk1) ch := by
  unfold takeEdge at h ⊢
  cases h1 : evalArgs ρ e.args with
  | none => simp [h1] at h
  | some vals =>
    simp only [h1] at h ⊢
    cases h2 : f.blocks[e.target]? with
    | none => simp [h2] at h
    | some target =>
      simp only [h2] at h ⊢
      cases h3 : bindParams ρ target.params vals with
      | none => simp [h3] at h
      | some ρ' =>
        simp only [h3, Step.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨{ fr with label := e.target, pos := 0, env := ρ' } :: rest, by simp, by simp, rfl⟩

private theorem step_append_stuck_caller {P : Program} {caller : Frame} {dst : VReg}
    (hdst : caller.dsts = [dst]) {mem : Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {s' : State} {ch : Bool}
    (hstep : Lir.step P (State.mk mem ctx ((fr :: rest) ++ [caller])) = .next s' ch) :
    (rest = [] ∧ ch = false ∧
      ∃ v, s' = State.mk mem ctx [{ caller with env := caller.env.insert dst v, dsts := [] }] ∧
        Lir.step P (State.mk mem ctx [fr]) = .done [v] mem) ∨
    (∃ mem' stk1, stk1 ≠ [] ∧ s' = State.mk mem' ctx (stk1 ++ [caller]) ∧
      Lir.step P (State.mk mem ctx (fr :: rest)) = .next (State.mk mem' ctx stk1) ch) := by
  unfold Lir.step at hstep
  simp only [List.cons_append] at hstep
  cases hf : P.funcs[fr.fn]? with
  | none => simp [hf] at hstep
  | some F =>
    simp only [hf] at hstep
    cases hb : F.blocks[fr.label]? with
    | none => simp [hb] at hstep
    | some blk =>
      simp only [hb] at hstep
      by_cases hpos : fr.pos < blk.body.size
      · simp only [hpos, ↓reduceDIte] at hstep
        cases hs : blk.body[fr.pos]'hpos with
        | call dsts g args =>
          simp only [hs] at hstep
          cases h1 : (evalArgs fr.env args >>= enter P g) with
          | none => simp [h1] at hstep
          | some callee =>
            simp only [h1, Step.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            right
            refine ⟨mem, callee :: { fr with pos := fr.pos + 1, dsts := dsts } :: rest,
              by simp, rfl, ?_⟩
            simp [Lir.step, hf, hb, hpos, hs, h1]
        | assign _ _ | limb _ _ _ | store _ _ _ =>
          simp only [hs] at hstep
          cases h1 : (blk.body[fr.pos]'hpos).exec fr.env mem ctx with
          | none => simp [hs] at h1; simp [h1] at hstep
          | some p =>
            simp only [hs] at h1
            simp only [h1, Step.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            right
            refine ⟨p.2, { fr with pos := fr.pos + 1, env := p.1 } :: rest, by simp, rfl, ?_⟩
            simp [Lir.step, hf, hb, hpos, hs, h1]
      · simp only [hpos, ↓reduceDIte] at hstep
        cases ht : blk.term with
        | jump e =>
          simp only [ht] at hstep
          obtain ⟨stk1, hne1, rfl, hte⟩ := takeEdge_append hstep
          right
          exact ⟨mem, stk1, hne1, rfl, by simp [Lir.step, hf, hb, hpos, ht, hte]⟩
        | br cond w a b t e =>
          simp only [ht] at hstep
          cases h1 : a.eval fr.env with
          | none => simp [h1] at hstep
          | some va =>
            cases h2 : b.eval fr.env with
            | none => simp [h1, h2] at hstep
            | some vb =>
              simp only [h1, h2] at hstep
              obtain ⟨stk1, hne1, rfl, hte⟩ := takeEdge_append hstep
              right
              exact ⟨mem, stk1, hne1, rfl, by simp [Lir.step, hf, hb, hpos, ht, h1, h2, hte]⟩
        | brOvf o x a b ok ovf =>
          simp only [ht] at hstep
          cases h1 : a.eval fr.env with
          | none => simp [h1] at hstep
          | some va =>
            cases h2 : b.eval fr.env with
            | none => simp [h1, h2] at hstep
            | some vb =>
              simp only [h1, h2] at hstep
              obtain ⟨stk1, hne1, rfl, hte⟩ := takeEdge_append hstep
              right
              exact ⟨mem, stk1, hne1, rfl, by simp [Lir.step, hf, hb, hpos, ht, h1, h2, hte]⟩
        | tail g args =>
          simp only [ht] at hstep
          cases h1 : (evalArgs fr.env args >>= enter P g) with
          | none => simp [h1] at hstep
          | some callee =>
            simp only [h1, Step.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            right
            refine ⟨mem, callee :: rest, by simp, rfl, ?_⟩
            simp [Lir.step, hf, hb, hpos, ht, h1]
        | fail _ => simp [ht] at hstep
        | trap => simp [ht] at hstep
        | ret args =>
          simp only [ht] at hstep
          cases h1 : evalArgs fr.env args with
          | none => simp [h1] at hstep
          | some vals =>
            simp only [h1] at hstep
            cases rest with
            | nil =>
              simp only [List.nil_append, hdst] at hstep
              cases vals with
              | nil => simp [bindParams] at hstep
              | cons v vs =>
                cases vs with
                | cons _ _ => simp [bindParams] at hstep
                | nil =>
                  simp only [bindParams, Step.next.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  left
                  exact ⟨rfl, rfl, v, rfl, by simp [Lir.step, hf, hb, hpos, ht, h1]⟩
            | cons fr2 rest2 =>
              simp only [List.cons_append] at hstep
              cases h2 : bindParams fr2.env fr2.dsts vals with
              | none => simp [h2] at hstep
              | some env2 =>
                simp only [h2, Step.next.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                right
                refine ⟨mem, { fr2 with env := env2, dsts := [] } :: rest2, by simp, rfl, ?_⟩
                simp [Lir.step, hf, hb, hpos, ht, h1, h2]

private theorem star_pop_stuck_caller {P : Program} {caller : Frame} {dst : VReg} {res : Word}
    {mem' : Memory} {ctx : Word}
    (hbad : P.funcs[caller.fn]? = none) (hdst : caller.dsts = [dst]) :
    ∀ {c : Nat} {mem : Memory} {stk : List Frame},
      stk ≠ [] →
      Sem.Star (semStep P) (State.mk mem ctx (stk ++ [caller])) c
        (State.mk mem' ctx [{ caller with env := caller.env.insert dst res, dsts := [] }]) →
      Sem.Reaches (semStep P) (State.mk mem ctx stk) c (.ok ([res], mem')) := by
  intro c mem stk hne hstar
  generalize hs1 : State.mk mem ctx (stk ++ [caller]) = s1 at hstar
  generalize hs2 : State.mk mem' ctx [{ caller with env := caller.env.insert dst res, dsts := [] }] = s2 at hstar
  induction hstar generalizing mem stk with
  | refl =>
    rw [← hs1] at hs2
    simp only [State.mk.injEq] at hs2
    cases stk with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hs2
  | @free _ sMid _ _ hst hrest ih =>
    subst hs1
    cases stk with
    | nil => exact absurd rfl hne
    | cons fr rest =>
      have hLir : Lir.step P (State.mk mem ctx ((fr :: rest) ++ [caller])) = .next sMid false := by
        unfold semStep at hst
        cases h : Lir.step P (State.mk mem ctx ((fr :: rest) ++ [caller])) with
        | next st ch => rw [h] at hst; simp [Step.toSem] at hst; obtain ⟨rfl, rfl⟩ := hst; rfl
        | done _ _ => rw [h] at hst; simp [Step.toSem] at hst
        | trap => rw [h] at hst; simp [Step.toSem] at hst
        | fail _ => rw [h] at hst; simp [Step.toSem] at hst
        | stuck => rw [h] at hst; simp [Step.toSem] at hst
      rcases step_append_stuck_caller hdst hLir with ⟨rfl, -, v, rfl, hdone⟩ | ⟨mem1, stk1, hne1, rfl, hstep1⟩
      · cases hrest with
        | refl =>
          have hmem : mem = mem' := (congrArg State.mem hs2).symm
          have hstk := (congrArg State.stack hs2).symm
          have henv : caller.env.insert dst v = caller.env.insert dst res := by
            simpa using congrArg (fun l => (l.headD caller).env) hstk
          have hv : v = res := by
            have := congrArg (fun e : Env => e[dst]?) henv
            simpa using this
          subst hmem; subst hv
          exact .final (by unfold semStep; rw [hdone]; exact .done)
        | free hst2 _ =>
          exfalso; unfold semStep Lir.step at hst2; simp [hbad, Step.toSem] at hst2
        | charge hst2 _ =>
          exfalso; unfold semStep Lir.step at hst2; simp [hbad, Step.toSem] at hst2
      · exact .free (by unfold semStep; rw [hstep1]; rfl) (ih hne1 rfl hs2)
  | @charge _ sMid _ _ hst hrest ih =>
    subst hs1
    cases stk with
    | nil => exact absurd rfl hne
    | cons fr rest =>
      have hLir : Lir.step P (State.mk mem ctx ((fr :: rest) ++ [caller])) = .next sMid true := by
        unfold semStep at hst
        cases h : Lir.step P (State.mk mem ctx ((fr :: rest) ++ [caller])) with
        | next st ch => rw [h] at hst; simp [Step.toSem] at hst; obtain ⟨rfl, rfl⟩ := hst; rfl
        | done _ _ => rw [h] at hst; simp [Step.toSem] at hst
        | trap => rw [h] at hst; simp [Step.toSem] at hst
        | fail _ => rw [h] at hst; simp [Step.toSem] at hst
        | stuck => rw [h] at hst; simp [Step.toSem] at hst
      rcases step_append_stuck_caller hdst hLir with ⟨-, hcF, -⟩ | ⟨mem1, stk1, hne1, rfl, hstep1⟩
      · cases hcF
      · exact .charge (by unfold semStep; rw [hstep1]; rfl) (ih hne1 rfl hs2)

private theorem returns1_reaches_done {P : Program} {fn : FunId} {env : Env}
    {mem mem' : Memory} {ctx res : Word} {c : Nat}
    (hret : Returns1 P fn env mem ctx c res mem') :
    Sem.Reaches (semStep P) (State.mk mem ctx [{ fn, label := 0, pos := 0, env }]) c
      (.ok ([res], mem')) := by
  let caller : Frame := { fn := P.funcs.size, label := 0, pos := 0, env := {}, dsts := [0] }
  have hbad : P.funcs[caller.fn]? = none := Array.getElem?_eq_none (Nat.le_refl _)
  exact star_pop_stuck_caller hbad rfl (stk := [{ fn, label := 0, pos := 0, env }]) (by simp)
    (hret caller [] 0 rfl)

/-! ## Section 4: DR3 `StreamShell` `.byteArray` readback & `CellsStreamOutput` -/

private theorem packedU8_words_of_toFirList {H : Own.Heap true} {addresses : AddressMap} :
    ∀ {k : Nat} {rvs : List Own.RVal} {xs : List Word} {outBs : List UInt8},
      Own.toFirList H k rvs = some (outBs.map fun b => Fir.Val.lit (.nat b.toNat)) →
      ListRel (arrElemRel addresses (.packed .w8)) rvs xs →
      xs = outBs.map byteU64
  | _, [], [], [], _, _ => rfl
  | _, [], [], _ :: _, htf, _ => by simp [Own.toFirList] at htf
  | _, _ :: _, [], _, _, hel => by cases hel
  | _, [], _ :: _, _, _, hel => by cases hel
  | k, rv :: rvs, x :: xs, [], htf, _ => by
    simp only [Own.toFirList] at htf
    cases h1 : Own.toFir H k rv with
    | none => simp [h1] at htf
    | some v1 =>
      cases h2 : Own.toFirList H k rvs with
      | none => simp [h1, h2] at htf
      | some vs => simp [h1, h2] at htf
  | k, rv :: rvs, x :: xs, b :: outBs, htf, hel => by
    cases hel with
    | cons hel1 helRest =>
      obtain ⟨n, rfl, _, rfl⟩ := hel1
      simp only [Own.toFirList, Own.toFir, List.map_cons] at htf
      cases h2 : Own.toFirList H k rvs with
      | none => simp [h2] at htf
      | some vs =>
        simp only [h2, Option.some.injEq, List.cons.injEq, Fir.Val.lit.injEq,
          Lam.Lit.nat.injEq] at htf
        obtain ⟨hnEq, hvsEq⟩ := htf
        subst hnEq
        rw [hvsEq] at h2
        exact congrArg (List.cons (byteU64 b)) (packedU8_words_of_toFirList h2 helRest)

/-- **DR3 `.byteArray` output readback:** if a counted-cells return produces `firByteArr outBs`
at a `.packed .w8` certified return shape (`(cert.fn rootFn).ret = .arr e len` with
`e.elemKind = .packed .w8`), then:
* when `outBs = []`, `returned.word = 1` (the empty-array immediate accepted by `StreamShell`);
* when `outBs ≠ []`, `returned.word` points to a valid live `.packed .w8` `ArrCell` holding
  `outBs.map byteU64` (`word ≠ 0`, even, `scan = 0`, `tag = 0x7F02`, `len = outBs.length ≤ cap`,
  and payload bytes at `word + 24 + i` equal `outBs[i]`). -/
theorem cellsReturned_streamByteArray {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {addresses : AddressMap} {originMem : Memory}
    {external : Nat → Nat} {context base limit : Word} {regionBytes : Nat}
    {ctors : List Lam.CtorInfo} {retUniq retWord strictCtor0 retDun : Bool}
    {cert : Fir.Shape.ShapeCert} {e : Shape.Shape} {len : Option Nat} {outBs : List UInt8}
    (hek : e.elemKind = .packed .w8)
    (ret : CellsReturned P pairs lp origin addresses originMem external context base limit
      regionBytes (firByteArr outBs) ctors retUniq (fun _ => False) none retWord
      (cert, .arr e len) strictCtor0 retDun) :
    (outBs = [] ∧ ret.word = 1) ∨
    (outBs ≠ [] ∧ ∃ rc cls cap, 1 ≤ rc ∧
      ArrCell ret.memory ret.word rc cls cap (.packed .w8) (outBs.map byteU64)) := by
  have hden := ret.den
  have hrep : valueWord ret.addresses ret.value = some ret.word := ret.represented
  cases hv : ret.value with
  | lit _ | erased =>
    rw [hv] at hden
    simp [Own.Proof.Den, Own.Heap.value?, Own.toFir, firByteArr] at hden
  | ctor0 c =>
    rw [hv] at hden hrep
    simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, firByteArr, Option.some.injEq,
      Fir.Val.ctor.injEq] at hden
    obtain ⟨hcEq, hnilMap⟩ := hden
    have hnil : outBs = [] := by
      cases outBs with
      | nil => rfl
      | cons _ _ => simp at hnilMap
    subst hnil
    left
    refine ⟨rfl, ?_⟩
    subst hcEq
    simp [valueWord, Rt.ctor0Word, Fir.arrInfo, Fir.CtorInfo.arity, Rt.maxTag] at hrep
    exact hrep.symm
  | loc l =>
    rw [hv] at hden hrep
    obtain ⟨rc, m, body, hc, hnat | ⟨_, ws, hwsEq, hlist⟩⟩ := Own.Proof.den_locN hden
    · obtain ⟨n, _, hlit⟩ := hnat
      simp [firByteArr] at hlit
    · simp only [firByteArr, Fir.Val.ctor.injEq] at hwsEq
      obtain ⟨hctorBody, hwsMap⟩ := hwsEq
      subst hwsMap
      obtain ⟨hrcPos, slot, _, _, hsa, hlc⟩ := ret.state.arr.ready.idle.live_slot hc
      have haddrEq : ret.word = slot.address := by
        simp only [valueWord, hsa, Option.some.injEq] at hrep
        exact hrep.symm
      cases hlc with
      | ctor hkey _ _ =>
        exact absurd (by rw [← hctorBody]; rfl) hkey
      | nat n hbody _ _ _ =>
        subst hbody
        simp [Own.natBody, Own.natInfo, Fir.arrInfo] at hctorBody
      | arr hctorEq hneBody k _ cap xs hcell hel =>
        have hlenEq : body.fields.length = outBs.length := by
          have h1 : body.ctor.arity = (Fir.arrInfo outBs.length).arity :=
            congrArg Fir.CtorInfo.arity hctorBody.symm
          have h2 : body.ctor.arity = (Fir.arrInfo body.fields.length).arity :=
            congrArg Fir.CtorInfo.arity hctorEq
          simp [Fir.arrInfo, Fir.CtorInfo.arity] at h1 h2
          omega
        have hne : outBs ≠ [] := List.length_pos_iff.mp (by omega)
        right
        refine ⟨hne, ?_⟩
        have hliveKind := ValRepOk_liveArrKind ret.state.arr.ready ret.state.arr.ordered
          ret.retRepOk l hv
        rw [hek] at hliveKind
        have hkLive : LiveArrKind ret.addresses ret.memory l k := LiveArrKind.of_arrCell hsa hcell
        have hkEq : k = .packed .w8 := LiveArrKind.unique hkLive hliveKind
        subst hkEq
        have hxsEq : xs = outBs.map byteU64 := packedU8_words_of_toFirList hlist hel
        rw [hxsEq, ← haddrEq] at hcell
        exact ⟨rc, slot.cls, cap, hcell.shell.refs_pos, hcell⟩

/-- Combined DR3 `--stream` LIR output witness: carries BOTH `CellsObservedOutput` (for
enum/general readback) AND the DR3 `.byteArray` wire invariant whenever `retShape` is
`.arr e len` with `e.elemKind = .packed .w8` and `logical = firByteArr outBs`. -/
structure CellsStreamOutput (P : Cfg.Rc.Program) (pairs : List (Nat × Cfg.Fun))
    (retShape : Shape.Shape) (context base limit : Word) (regionBytes : Nat)
    (logical : Fir.Val) (out : List Word × Memory) : Prop where
  observed : CellsObservedOutput P pairs context base limit regionBytes logical out
  byteArray : ∀ {e : Shape.Shape} {len : Option Nat} {outBs : List UInt8},
    retShape = .arr e len → e.elemKind = .packed .w8 → logical = firByteArr outBs →
    ∃ w, out.1 = [w] ∧
      ((outBs = [] ∧ w = 1) ∨
       (outBs ≠ [] ∧ ∃ rc cls cap, 1 ≤ rc ∧
         ArrCell out.2 w rc cls cap (.packed .w8) (outBs.map byteU64)))

private theorem cellsReturned_toStreamOutput {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {addresses : AddressMap} {originMem : Memory}
    {external : Nat → Nat} {context base limit : Word} {regionBytes : Nat} {logical : Fir.Val}
    {cert : Fir.Shape.ShapeCert} {retShape : Shape.Shape} {out : List Word × Memory}
    (h : CellsReturnedOutputAt P pairs lp origin addresses originMem external context base limit
      regionBytes (cert, retShape) logical out) :
    CellsStreamOutput P pairs retShape context base limit regionBytes logical out where
  observed := h.toOutput.toObserved
  byteArray := by
    intro e len outBs hsh hek hlog
    obtain ⟨_, _, _, _, _, ret, hEq⟩ := h
    subst hsh hlog
    refine ⟨ret.word, by rw [hEq], ?_⟩
    rw [hEq]
    exact cellsReturned_streamByteArray hek ret

/-! ## Section 5: Master DR3 `--stream` LIR entry simulation (`streamByteArrEntry_sim_fir_cells`) -/

/-- **Counted-cells DR3 `--stream` entry bridge (full `CellsStreamOutput`).**
Starting from an empty heap (`AllocatorReady`) and an immortal `.packed .w8` `StaticArrCell`
holding `bs` apart from the allocator (`StaticApart`), executing `streamByteArrEntry` in
`wrapCellsStreamProgram f rootFn` simulates `Fir.run f.fir` on `[firByteArr bs]` with post-state
`CellsStreamOutput` (combining `CellsObservedOutput` and the `.byteArray` wire invariant). -/
theorem streamByteArrEntry_sim_fir_cells_out {cfg : Recheck.Config} {ll : ListLayout}
    {f : CellsFront} {rootFn : Fir.FunId} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
      ll f.slow main pairs functions)
    (hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
      f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered)
    (hgen : Cfg.Rc.generate f.fir f.admittedOwn.bodies = some f.cfg)
    {prog' : Program} {entryFn : FunId} {entrySym : String}
    (hwrap : wrapCellsStreamProgram f rootFn = some (prog', entryFn, entrySym))
    (entries : EntriesCover (cellsTablesOf f.fir f.cfg pairs f.slow).slow
      (cellsPtrEqStage f.fir f.cfg pairs f.admittedOwn.borrows f.slow
        (Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf f.fir f.cfg pairs f.slow).base)
      (ArrBodyCtorOk (arrTablesOf f.cfg pairs)))
    {mem : Memory} {ctx base limit ioPtr : Word} {cap regionBytes : Nat} {bs : List UInt8}
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem (fun _ => 0)
      ctx base base limit [] (fun _ => []))
    (hextent : limit.toNat - base.toNat ≤ regionBytes)
    (hstatic : StaticArrCell mem ioPtr cap (.packed .w8) (bs.map byteU64))
    (hapart : StaticApart ctx limit ioPtr (.packed .w8) cap) :
    ∃ clockMap : Nat → Nat,
      Sem.Sim (CellsStreamOutput f.cfg pairs (((cellsL f.fir f.cfg).cert.fn rootFn).ret)
          ctx base limit regionBytes)
        clockMap
        (fun clock => Fir.run f.fir clock rootFn [firByteArr bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [ioPtr] mem ctx) := by
  obtain ⟨_, sym, rfFir, p0, p0Ty, rf, -, hfirLookup, hpsFir, hrf, -, -, -, -, hrfParams, -,
    -, -, -, hShapeOk, -, -, -, -, hEntryFunc, -, hRoot', -⟩ :=
    wrapCellsStreamProgram_spec hwrap
  have hTyped : CellsTypedEntry f.fir f.cfg f.slow rootFn rfFir :=
    wrapCellsStreamProgram_typedEntry hwrap hfirLookup
  have hparam1 : rfFir.params.length = 1 := by simp [hpsFir]
  -- Extract certified `.arr e none` parameter shape for `p0` with `e.elemKind = .packed .w8`
  -- and `(natLt 256).le e = true`, plus `((cellsL f.fir f.cfg).cert.fn rootFn).params = [.arr e none]`.
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  obtain ⟨hpsOk, _⟩ := hparts.checked.funs rootFn rfFir hfirLookup
  have hparamsEq : ((cellsL f.fir f.cfg).cert.fn rootFn).params =
      [((cellsArrL f.fir).cert.fn rootFn).var p0] := by
    rw [cellsL_cert]
    have hpsOk' : Fir.Shape.ParamsOk ((cellsArrL f.fir).cert.fn rootFn) [p0]
        ((cellsArrL f.fir).cert.fn rootFn).params := by
      simpa only [hpsFir, List.map_cons, List.map_nil] using hpsOk
    generalize ((cellsArrL f.fir).cert.fn rootFn).params = ps at hpsOk' ⊢
    generalize ((cellsArrL f.fir).cert.fn rootFn) = fs at hpsOk' ⊢
    cases hpsOk' with
    | cons htail =>
      cases htail
      rfl
  obtain ⟨e, hvarArr, hek, hle256⟩ : ∃ e,
      ((cellsArrL f.fir).cert.fn rootFn).var p0 = .arr e none ∧
      e.elemKind = .packed .w8 ∧ (Shape.Shape.natLt 256).le e = true := by
    unfold streamInputShapeOk at hShapeOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hShapeOk
    have h2 := hShapeOk.2
    split at h2
    · rename_i e' hEq
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨e', hEq, h2.1, h2.2⟩
    · cases h2
  have hvalsOk : Fir.Shape.ValsOk (cellsL f.fir f.cfg).cert Fir.Shape.arrEnc
      ((cellsL f.fir f.cfg).cert.fn rootFn).params [firByteArr bs] := by
    rw [hparamsEq, hvarArr]
    exact .cons (valOk_firByteArr_of_le _ hle256 bs) .nil
  have hRootXfer : ∀ r m k,
      Lir.eval { f.lowered.runtime.program with main := rootFn } k [r] m ctx ≠ .stuck →
      Lir.eval { prog' with main := rootFn } k [r] m ctx =
        Lir.eval { f.lowered.runtime.program with main := rootFn } k [r] m ctx :=
    fun r m k hreg => wrapCellsStreamProgram_eval_transfer hwrap rootFn k [r] m ctx hreg
  have halloc0 : ArrayAllocator mem ctx base base limit (fun _ => []) :=
    IxCC.Rt.Rc.Array.allocatorReady_toArrayAllocator hready0
  cases bs with
  | nil =>
    have hLenLoad : loadWord mem .w64 .zero (ioPtr + 8) = some 0 := by
      simpa using hstatic.size_load
    have hCallSim := streamEntry_step_empty (ctx := ctx) hEntryFunc hRoot' hrfParams hLenLoad
    have hHold0 : Own.Rc.holdRoots (fun _ => 0)
        (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)]) =
        fun _ => 0 := by
      obtain ⟨hEq, _, _⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
      have h0 : (fun l => Own.Rc.refsIn l [Own.RVal.ctor0 (Fir.arrInfo 0)]) = fun _ => 0 := by
        funext l; simp [Own.Rc.refsIn]
      have hExt0 : (if (f.admittedOwn.borrows.getD rootFn []).headD false then
          fun l => Own.Rc.refsIn l [Own.RVal.ctor0 (Fir.arrInfo 0)] else fun _ => 0) = fun _ => 0 := by
        split
        · exact h0
        · rfl
      rw [hExt0, h0] at hEq; exact hEq
    have hReadyUni : UnifiedAllocatorReady ({} : Own.Heap true) (fun _ => none) mem
        (Own.Rc.holdRoots (fun _ => 0)
          (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)]))
        ctx base base limit [] (fun _ => []) := by
      rw [hHold0]
      exact hready0.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
    have hCellsHeap : CellsHeapState f.cfg pairs ({} : Own.Heap true) (fun _ => none) mem (fun _ => 0)
        (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)])
        ctx base base limit regionBytes [] (fun _ => []) :=
      CellsHeapState.of_arr
        ⟨hReadyUni, Own.Rc.heapOk_empty, arrHeapCtorOk_empty _, hextent⟩
        (PackedLitsAt.of_noArr fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
    have hBal : Own.Rc.Balance ({} : Own.Heap true) (fun _ => 0)
        (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)]) := by
      intro l
      have h0 := congrFun hHold0 l
      simp only [Own.Rc.holdRoots, Nat.zero_add] at h0
      simp [Own.Rc.dynCount, Own.Heap.cell?, Own.Rc.edgeCount, Own.Rc.total, h0]
    have hBrw : ∀ v ∈ Own.Plain.selectBorrowedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)],
        Own.Plain.ReachableFrom ({} : Own.Heap true) (fun _ => 0) v := by
      intro v hv
      obtain ⟨_, hbrwT, hbrwF⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
      cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
      | true =>
        rw [(hbrwT hhd).2.1] at hv
        simp only [List.mem_singleton] at hv; subst hv
        exact .imm (by simp [Own.Plain.ImmVal])
      | false => rw [(hbrwF hhd).2.1] at hv; cases hv
    have hUniqArr0 : ∀ (strict : Bool),
        Own.Plain.UniqVal f.fir.ctors ({} : Own.Heap true) (fun _ => 0)
          (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)])
          (.ctor0 (Fir.arrInfo 0)) strict := by
      intro _ _ info hofKey
      have hmem : ∃ c ∈ f.fir.ctors, c.key = .arr := by
        unfold Fir.CtorInfo.ofKey at hofKey
        cases hf : f.fir.ctors.find? (·.key == (Fir.arrInfo 0).key) with
        | none => rw [hf] at hofKey; cases hofKey
        | some c =>
          have hck := List.find?_some hf
          simp only [Fir.arrInfo, beq_iff_eq] at hck
          exact ⟨c, List.mem_of_find?_eq_some hf, hck⟩
      have hno := adm.noArrCtor
      rw [Cfg.Rc.generate_ctors hgen] at hno
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hno
      obtain ⟨c, hc, hck⟩ := hmem
      exact absurd hck (hno c hc)
    have hUniq : ∀ v ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
        (f.admittedOwn.uniqs.getD rootFn ([], false)).1 [.ctor0 (Fir.arrInfo 0)],
        Own.Plain.UniqVal f.fir.ctors ({} : Own.Heap true) (fun _ => 0)
          (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)])
          v (!Own.Plain.mapHasEnsureUnique f.admittedOwn.bodies) := by
      intro v hv
      obtain ⟨_, hbrwT, hbrwF⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
      cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
      | true => rw [(hbrwT hhd).2.2] at hv; cases hv
      | false =>
        have hveq : v = .ctor0 (Fir.arrInfo 0) := (hbrwF hhd).2.2 _ v hv
        subst hveq; exact hUniqArr0 _
    have hDun : ∀ v ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
        (Own.Plain.zipAnd (f.admittedOwn.uniqs.getD rootFn ([], false)).1
          ((Own.Plain.ownSigs f.fir f.admittedOwn.bodies f.admittedOwn.borrows f.admittedOwn.uniqs true).duns.getD rootFn ([], false)).1)
        [.ctor0 (Fir.arrInfo 0)],
        Own.Plain.DunVal f.fir.ctors ({} : Own.Heap true) (fun _ => 0)
          (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)])
          v (!Own.Plain.mapHasEnsureUnique f.admittedOwn.bodies) := by
      intro v hv
      obtain ⟨_, hbrwT, hbrwF⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
      cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
      | true => rw [(hbrwT hhd).2.2] at hv; cases hv
      | false =>
        have hveq : v = .ctor0 (Fir.arrInfo 0) := (hbrwF hhd).2.2 _ v hv
        subst hveq
        exact Own.Plain.DunVal.of_balance hBal ⟨hUniqArr0 _, fun k hr =>
          False.elim (Own.Plain.ReachFromVal.imm_false (by intro _ h; cases h) hr)⟩
    have hRepEmpty : ListRel (fun v w => valueWord (fun _ => none) v = some w)
        [Own.RVal.ctor0 (Fir.arrInfo 0)] [1] :=
      .cons (by simp [valueWord, Rt.ctor0Word, Fir.arrInfo, Fir.CtorInfo.arity]) .nil
    have hRepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL f.fir f.cfg).cert
        (arrRepModel ({} : Own.Heap true) (fun _ => none) mem))
        ((cellsL f.fir f.cfg).cert.fn rootFn).params [Own.RVal.ctor0 (Fir.arrInfo 0)] := by
      rw [hparamsEq, hvarArr]
      exact .cons valRepOk_streamArr_empty .nil
    have hEntrySim := cells_public_entry_eval_sim_typed_at adm hlow entries hTyped hfirLookup
      (.cons (Own.Proof.den_ctor0 ({} : Own.Heap true) (Fir.arrInfo 0)) .nil) hBal hBrw hUniq hDun
      hRepEmpty
      (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact .inr rfl)
      hvalsOk hRepsOk (by simp [hparam1]) hCellsHeap
    have hProgSim := eval_transfer_sim (hRootXfer 1 mem) hEntrySim
    have hComp := Sem.Sim.comp (Lir.eval_mono _ [ioPtr] mem ctx) hProgSim hCallSim
    exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => cellsReturned_toStreamOutput hret⟩
  | cons b0 bs' =>
    let bs := b0 :: bs'
    have hne : 0 < bs.length := by simp [bs]
    have hlen64 : bs.length < 2 ^ 64 := by
      have h63 := hstatic.arrRead.len_lt
      simp only [List.length_map] at h63
      change (b0 :: bs').length < 2 ^ 64
      omega
    have hLenLoad : loadWord mem .w64 .zero (ioPtr + 8) = some (UInt64.ofNat bs.length) := by
      simpa only [bs, List.length_map] using hstatic.size_load
    have hLenNz : Cond.holds .eq .w64 (UInt64.ofNat bs.length) 0 = false := by
      rw [cond_eq_w64]
      exact beq_false_of_ne fun hq => by
        have h := congrArg UInt64.toNat hq
        rw [u64_toNat_ofNat_lt hlen64] at h
        change bs.length = 0 at h
        omega
    let l := layoutOf f.cfg
    let u8 := Cfg.Rc.ArrayNative.u8KindFns l
    let rs := Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg)
    let raw := cellsPtrEqStage f.fir f.cfg pairs f.admittedOwn.borrows f.slow rs u8.extract ll
    obtain ⟨hRawExt, hRawFns⟩ :=
      cellsStage_extractU8_fns (F := f.fir) (P := f.cfg) (pairs := pairs)
        (borrows := f.admittedOwn.borrows) (slow := f.slow) (rs := rs) (ll := ll) u8.extract
    have hLayoutEq : f.layout = l := rfl
    rw [hLayoutEq] at hEntryFunc
    have hprogExact := (cells_lowerPublic_exact adm hlow).1
    have hRawSim : Sem.Sim Eq (Cfg.Rc.ArrayInline.arrLoweredClock f.lowered.runtime.program)
        (fun clock => Lir.eval raw clock [ioPtr, 0, UInt64.ofNat bs.length] mem ctx)
        (fun clock => Lir.eval { f.lowered.runtime.program with main := u8.extract } clock
          [ioPtr, 0, UInt64.ofNat bs.length] mem ctx) :=
      cells_ptrEq_inlined_eval_sim adm hprogExact u8.extract [ioPtr, 0, UInt64.ofNat bs.length] mem ctx
    have hExtXfer : ∀ k,
        Lir.eval { f.lowered.runtime.program with main := u8.extract } k
          [ioPtr, 0, UInt64.ofNat bs.length] mem ctx ≠ .stuck →
        Lir.eval { prog' with main := u8.extract } k [ioPtr, 0, UInt64.ofNat bs.length] mem ctx =
          Lir.eval { f.lowered.runtime.program with main := u8.extract } k
            [ioPtr, 0, UInt64.ofNat bs.length] mem ctx :=
      fun k hreg => wrapCellsStreamProgram_eval_transfer hwrap u8.extract k
        [ioPtr, 0, UInt64.ofNat bs.length] mem ctx hreg
    have hExtLen : extractLen ((b0 :: bs').map byteU64).length 0 bs.length = bs.length := by
      simp [bs, extractLen]
    have hExtList : IxCC.Src.ArraySpec.extractList ((b0 :: bs').map byteU64) 0 bs.length =
        bs.map byteU64 := by
      unfold IxCC.Src.ArraySpec.extractList
      have hlenMap : ((b0 :: bs').map byteU64).length = bs.length := by simp [bs]
      rw [hlenMap, Nat.min_self, Nat.sub_zero, List.drop_zero, ← hlenMap, List.take_length]
    let initExtFrame : Frame :=
      { fn := u8.extract, label := 0, pos := 0, env := extractEnv ioPtr 0 bs.length }
    have hInitRaw : State.initial raw [ioPtr, 0, UInt64.ofNat bs.length] mem ctx =
        some (State.mk mem ctx [initExtFrame]) := by
      have hMain : raw.main = u8.extract := rfl
      have hRawExt' : raw.funcs[u8.extract]? = some (Ops.extract u8.ops (.packed .w8)) := hRawExt
      simp only [State.initial, enter, hMain, hRawExt', Ops.extract]
      rfl
    by_cases hFits : bs.length ≤ (ElemKind.packed .w8).maxCap ∧
        AllocRoom base limit (fun _ => []) (.packed .w8) bs.length
    · obtain ⟨hCap, hRoom⟩ := hFits
      obtain ⟨b, mem2, bump2, lists2, hRetExt, hCell, _, hAlloc2, hLoc, _, _, hStep⟩ :=
        extract_static_packed_step hRawExt hRawFns halloc0 hstatic hapart (start := 0)
          (stop := bs.length) (by decide) hlen64
          (by rw [hExtLen]; exact hCap) (by rw [hExtLen]; exact hRoom)
      rw [hExtLen] at hRetExt hCell hLoc hStep
      rw [hExtList] at hCell
      have hStepInfo : lists2 = (fun _ => []) ∧ b = base ∧
          bump2 = base + UInt64.ofNat (classBytes (allocClass (.packed .w8) bs.length)) := by
        rcases hStep with ⟨hCons, _, _⟩ | hBump
        · cases hCons
        · exact ⟨hBump.2.1, hBump.2.2.1, hBump.2.2.2⟩
      obtain ⟨rfl, hbEq, hbump2Eq⟩ := hStepInfo
      have hRawOk : Lir.eval raw (copyCharges (.packed .w8) bs.length + 4)
          [ioPtr, 0, UInt64.ofNat bs.length] mem ctx = .ok ([b], mem2) :=
        ((Lir.runs_eval hInitRaw) (copyCharges (.packed .w8) bs.length + 4)).det
          (returns1_reaches_done hRetExt)
      obtain ⟨k', hRef⟩ := hRawSim.forward (copyCharges (.packed .w8) bs.length + 4)
        (by rw [hRawOk]; simp)
      rw [hRawOk] at hRef
      have hExtCase : (∃ res, Lir.eval { prog' with main := u8.extract } k'
            [ioPtr, 0, UInt64.ofNat bs.length] mem ctx = .resource res) ∨
          Lir.eval { prog' with main := u8.extract } k'
            [ioPtr, 0, UInt64.ofNat bs.length] mem ctx = .ok ([b], mem2) := by
        generalize hev : Lir.eval { f.lowered.runtime.program with main := u8.extract } k'
          [ioPtr, 0, UInt64.ofNat bs.length] mem ctx = ev at hRef
        cases hRef with
        | ok heq =>
          have hne' : Lir.eval { f.lowered.runtime.program with main := u8.extract } k'
              [ioPtr, 0, UInt64.ofNat bs.length] mem ctx ≠ .stuck := by rw [hev]; intro h; cases h
          right; exact (hExtXfer k' hne').trans (hev.trans (congrArg Sem.Result.ok heq.symm))
        | resource res =>
          have hne' : Lir.eval { f.lowered.runtime.program with main := u8.extract } k'
              [ioPtr, 0, UInt64.ofNat bs.length] mem ctx ≠ .stuck := by rw [hev]; intro h; cases h
          left; exact ⟨res, (hExtXfer k' hne').trans hev⟩
      rcases hExtCase with ⟨res, hres⟩ | hok
      · rcases streamEntry_step_nonempty hEntryFunc hRoot' hrfParams hLenLoad hLenNz hres
            (.inl ⟨res, rfl⟩) with hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h
      · rcases streamEntry_step_nonempty hEntryFunc hRoot' hrfParams hLenLoad hLenNz hok
            (.inr ⟨b, mem2, rfl⟩) with hSimFail | ⟨b', m2', heqOk, hCallSim⟩
        · exact ⟨id, hSimFail _⟩
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at heqOk
          obtain ⟨rfl, rfl⟩ := heqOk
          let body : Own.Body := ⟨Fir.arrInfo bs.length, bs.map fun byte => .lit (.nat byte.toNat)⟩
          let H : Own.Heap true := (({} : Own.Heap true).alloc .rc body).2
          let addresses : AddressMap := fun l => if l = 0 then some b else none
          have hStepRange : ∀ x, base.toNat ≤ x → x < bump2.toNat →
              b.toNat ≤ x ∧ x < b.toNat + classBytes (allocClass (.packed .w8) bs.length) := by
            intro x hx1 hx2
            have hfit := hAlloc2.bump_le_limit
            have hlim := hAlloc2.limit_fit
            have hadd : bump2.toNat = base.toNat + classBytes (allocClass (.packed .w8) bs.length) := by
              rw [hbump2Eq]
              have hcl := hLoc.2.1
              rw [hbEq] at hcl
              have hlt64 : base.toNat + classBytes (allocClass (.packed .w8) bs.length) < 2 ^ 64 := by
                have := hAlloc2.base_le_bump; omega
              rw [UInt64.toNat_add, u64_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hlt64]
            rw [hbEq]; omega
          have hReady1 : UnifiedAllocatorReady H addresses mem2 (fun l => if l = 0 then 1 else 0)
              ctx base bump2 limit [⟨b, allocClass (.packed .w8) bs.length, .live 0⟩] (fun _ => []) :=
            singlePackedU8Cell_ready_cells hne hCell hAlloc2 hLoc hStepRange
          have hPacked1 : PackedLitsAt H addresses mem2 := singlePackedU8Cell_packedLits hCell
          have hHcell : ∀ l, H.cell? l = if l = 0 then some (.live 1 .dyn body) else none := by
            intro l
            cases l with
            | zero => exact Own.Proof.alloc_cell .rc ({} : Own.Heap true) body
            | succ k =>
              unfold H Own.Heap.alloc Own.Heap.cell?; apply Array.getElem?_eq_none; simp
          have hHok : Own.Rc.HeapOk H := by
            intro l rc m bd hc
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              refine ⟨rfl, Nat.zero_lt_one, by simp [body, Fir.arrInfo, Fir.CtorInfo.arity],
                by simp [body, Fir.arrInfo, Fir.CtorInfo.arity, hne], fun child hmem => ?_⟩
              obtain ⟨byte, _, hbyte⟩ := List.mem_map.mp hmem; cases hbyte
            · cases hc
          have hCompatHeap : ArrHeapCtorOk (arrTablesOf f.cfg pairs) H := by
            intro l rc m bd hc
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              exact ⟨.inr (.inl ⟨by simp [body], by simp [body, hne]⟩), fun v hv => by
                obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hv; trivial⟩
            · cases hc
          have hDen : Own.Proof.Den H (.loc 0) (firByteArr bs) := by
            have hds : Sem.Forall2 (Own.Proof.Den ({} : Own.Heap true))
                (bs.map fun b => Own.RVal.lit (.nat b.toNat))
                (bs.map fun b => Fir.Val.lit (.nat b.toNat)) := den_byteLits_stream bs
            have htl := Own.Proof.toFirList_of_dens hds
            have hext := Own.Proof.Ext.alloc .rc ({} : Own.Heap true) body
            have htl' := Own.Proof.toFirList_ext hext (fuel' := ({} : Own.Heap true).size + 1)
              (Nat.le_refl _) htl
            have hc0 : H.cell? 0 = some (.live 1 .dyn body) :=
              Own.Proof.alloc_cell .rc ({} : Own.Heap true) body
            have hsz : H.size = 1 := by
              have := Own.Proof.alloc_size .rc ({} : Own.Heap true) body
              simpa [Own.Heap.size] using this
            have hnat : Own.natCellAt true .dyn body = none :=
              Own.natCellAt_of_ctor_ne (by simp [body, Fir.arrInfo, Own.natInfo])
            unfold Own.Proof.Den Own.Heap.value? firByteArr
            rw [hsz, Own.toFir_succ_loc, hc0]
            simp only [hnat]
            have htl1 : Own.toFirList H 1 body.fields =
                some (bs.map fun b => Fir.Val.lit (.nat b.toNat)) := by
              simpa [Own.Heap.size] using htl'
            rw [htl1]; rfl
          have hRepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL f.fir f.cfg).cert
              (arrRepModel H addresses mem2))
              ((cellsL f.fir f.cfg).cert.fn rootFn).params [.loc 0] := by
            rw [hparamsEq, hvarArr]
            exact .cons (valRepOk_streamArr_nonempty hCell hek) .nil
          have hRepWord : ListRel (fun v w => valueWord addresses v = some w) [.loc 0] [b] :=
            .cons (by simp [valueWord, addresses]) .nil
          obtain ⟨hHoldSplit, hBrwT, hBrwF⟩ :=
            single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.loc 0)
          let ext : Nat → Nat :=
            if (f.admittedOwn.borrows.getD rootFn []).headD false then
              fun l => Own.Rc.refsIn l [.loc 0]
            else fun _ => 0
          have hRefs0 : (fun l => Own.Rc.refsIn l [.loc 0]) = fun l => if l = 0 then 1 else 0 := by
            funext l; by_cases hl : l = 0 <;> simp [Own.Rc.refsIn, hl, eq_comm]
          have hReadySplit : UnifiedAllocatorReady H addresses mem2
              (Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]))
              ctx base bump2 limit [⟨b, allocClass (.packed .w8) bs.length, .live 0⟩] (fun _ => []) := by
            have hHold1 : Own.Rc.holdRoots ext
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]) =
                fun l => if l = 0 then 1 else 0 := by
              change Own.Rc.holdRoots (if (f.admittedOwn.borrows.getD rootFn []).headD false then
                fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) _ = _
              rw [hHoldSplit, hRefs0]
            rw [hHold1]; exact hReady1
          have hCellsHeap : CellsHeapState f.cfg pairs H addresses mem2 ext
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0])
              ctx base bump2 limit regionBytes [⟨b, allocClass (.packed .w8) bs.length, .live 0⟩] (fun _ => []) :=
            CellsHeapState.of_arr ⟨hReadySplit, hHok, hCompatHeap, hextent⟩ hPacked1
          have hBal : Own.Rc.Balance H ext
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]) := by
            intro l
            have hb := hReadySplit.idle.balance l
            simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
              Option.toList_none, Own.Rc.refsIn, Nat.add_zero, Own.Rc.holdRoots] at hb ⊢
            omega
          have hBrw : ∀ v ∈ Own.Plain.selectBorrowedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0],
              Own.Plain.ReachableFrom H ext v := by
            intro v hv
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true =>
              rw [(hBrwT hhd).2.1] at hv
              simp only [List.mem_singleton] at hv; subst hv
              exact .root (by
                show 0 < (if (f.admittedOwn.borrows.getD rootFn []).headD false = true
                  then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) 0
                rw [hhd]; simp [Own.Rc.refsIn])
            | false => rw [(hBrwF hhd).2.1] at hv; cases hv
          have hEdge0 : Own.Rc.edgeCount H 0 = 0 := by
            have h0 : Own.Rc.refsIn 0 (bs.map fun byte => Own.RVal.lit (.nat byte.toNat)) = 0 :=
              Own.Plain.refsIn_zero_of_avoid fun v hv => by
                obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hv; intro h; cases h
            show Own.Rc.total (Own.Rc.fieldRefs 0) H.cells.toList = 0
            simp [H, body, Own.Heap.alloc, Own.Rc.total, Own.Rc.fieldRefs, h0]
          have hUniqLoc0 : ∀ (hhd : (f.admittedOwn.borrows.getD rootFn []).headD false = false)
              (strict : Bool),
              Own.Plain.UniqVal f.fir.ctors H ext
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0])
                (.loc 0) strict := by
            intro hhd _
            refine ⟨body, Own.Proof.alloc_cell .rc ({} : Own.Heap true) body, ?_, hEdge0, ?_⟩
            · show (if (f.admittedOwn.borrows.getD rootFn []).headD false = true
                then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) 0 = 0
              rw [hhd]; rfl
            · rw [(hBrwF hhd).1]; simp [Own.Rc.refsIn]
          have hUniq : ∀ v ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
              (f.admittedOwn.uniqs.getD rootFn ([], false)).1 [.loc 0],
              Own.Plain.UniqVal f.fir.ctors H ext
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0])
                v (!Own.Plain.mapHasEnsureUnique f.admittedOwn.bodies) := by
            intro v hv
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true => rw [(hBrwT hhd).2.2] at hv; cases hv
            | false =>
              have hveq : v = .loc 0 := (hBrwF hhd).2.2 _ v hv
              subst hveq; exact hUniqLoc0 hhd _
          have hDun : ∀ v ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
              (Own.Plain.zipAnd (f.admittedOwn.uniqs.getD rootFn ([], false)).1
                ((Own.Plain.ownSigs f.fir f.admittedOwn.bodies f.admittedOwn.borrows f.admittedOwn.uniqs true).duns.getD rootFn ([], false)).1)
              [.loc 0],
              Own.Plain.DunVal f.fir.ctors H ext
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0])
                v (!Own.Plain.mapHasEnsureUnique f.admittedOwn.bodies) := by
            intro v hv
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true => rw [(hBrwT hhd).2.2] at hv; cases hv
            | false =>
              have hveq : v = .loc 0 := (hBrwF hhd).2.2 _ v hv
              subst hveq
              have hDeep : Own.Plain.DeepUniqVal f.fir.ctors H ext
                  (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0])
                  (.loc 0) (!Own.Plain.mapHasEnsureUnique f.admittedOwn.bodies) := by
                have hu := hUniqLoc0 hhd (!Own.Plain.mapHasEnsureUnique f.admittedOwn.bodies)
                refine ⟨hu, fun k hr => ?_⟩
                rcases Own.Plain.ReachFromVal.of_loc_inv hr with rfl | ⟨_, _, bd', k', hc', hmem', _⟩
                · refine ⟨body, Own.Proof.alloc_cell .rc ({} : Own.Heap true) body, ?_, fun c hc0 => ?_⟩
                  · show (if (f.admittedOwn.borrows.getD rootFn []).headD false = true
                      then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) 0 = 0
                    rw [hhd]; rfl
                  · obtain ⟨byte, _, hbyte⟩ := List.mem_map.mp hc0; cases hbyte
                · rw [hHcell 0] at hc'
                  obtain ⟨-, -, rfl⟩ := Own.Cell.live.inj (Option.some.inj hc')
                  obtain ⟨byte, _, hbyte⟩ := List.mem_map.mp hmem'; cases hbyte
              exact Own.Plain.DunVal.of_balance hBal hDeep
          have hEntrySim := cells_public_entry_eval_sim_typed_at adm hlow entries hTyped hfirLookup
            (.cons hDen .nil) hBal hBrw hUniq hDun hRepWord
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; trivial)
            hvalsOk hRepsOk (by simp [hparam1]) hCellsHeap
          have hProgSim := eval_transfer_sim (hRootXfer b mem2) hEntrySim
          have hComp := Sem.Sim.comp (Lir.eval_mono _ [ioPtr] mem ctx) hProgSim hCallSim
          exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => cellsReturned_toStreamOutput hret⟩
    · -- Arena cannot hold the extracted copy: `extract_static_packed_refuses` yields `.resource .heap`
      have hRefused : Refused base limit (fun _ => []) (.packed .w8) bs.length := by
        unfold Refused
        by_cases hcap : bs.length ≤ (ElemKind.packed .w8).maxCap
        · right
          refine ⟨hcap, rfl, ?_⟩
          exact Classical.byContradiction fun hle =>
            hFits ⟨hcap, .inr (Nat.not_lt.mp hle)⟩
        · exact .inl (Nat.lt_of_not_ge hcap)
      have hRawFail : Lir.eval raw (0 + 2 + 1) [ioPtr, 0, UInt64.ofNat bs.length] mem ctx =
          .resource .heap := by
        have hReach := extract_static_packed_refuses hRawExt hRawFns halloc0 hstatic
          (start := 0) (stop := bs.length) (by decide) hlen64
          (by rw [hExtLen]; exact hRefused) [] 0
        exact ((Lir.runs_eval hInitRaw) (0 + 2 + 1)).det hReach
      obtain ⟨k', hRef⟩ := hRawSim.forward (0 + 2 + 1) (by rw [hRawFail]; simp)
      rw [hRawFail] at hRef
      generalize hev : Lir.eval { f.lowered.runtime.program with main := u8.extract } k'
        [ioPtr, 0, UInt64.ofNat bs.length] mem ctx = ev at hRef
      cases hRef with
      | resource res =>
        have hne' : Lir.eval { f.lowered.runtime.program with main := u8.extract } k'
            [ioPtr, 0, UInt64.ofNat bs.length] mem ctx ≠ .stuck := by
          rw [hev]; intro h; cases h
        have hres' : Lir.eval { prog' with main := u8.extract } k'
            [ioPtr, 0, UInt64.ofNat bs.length] mem ctx = .resource res :=
          (hExtXfer k' hne').trans hev
        rcases streamEntry_step_nonempty hEntryFunc hRoot' hrfParams hLenLoad hLenNz hres'
            (.inl ⟨res, rfl⟩) with hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h

/-- **Counted-cells DR3 `--stream` entry bridge (`CellsObservedOutput` projection).** -/
theorem streamByteArrEntry_sim_fir_cells {cfg : Recheck.Config} {ll : ListLayout}
    {f : CellsFront} {rootFn : Fir.FunId} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
      ll f.slow main pairs functions)
    (hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
      f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered)
    (hgen : Cfg.Rc.generate f.fir f.admittedOwn.bodies = some f.cfg)
    {prog' : Program} {entryFn : FunId} {entrySym : String}
    (hwrap : wrapCellsStreamProgram f rootFn = some (prog', entryFn, entrySym))
    (entries : EntriesCover (cellsTablesOf f.fir f.cfg pairs f.slow).slow
      (cellsPtrEqStage f.fir f.cfg pairs f.admittedOwn.borrows f.slow
        (Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf f.fir f.cfg pairs f.slow).base)
      (ArrBodyCtorOk (arrTablesOf f.cfg pairs)))
    {mem : Memory} {ctx base limit ioPtr : Word} {cap regionBytes : Nat} {bs : List UInt8}
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem (fun _ => 0)
      ctx base base limit [] (fun _ => []))
    (hextent : limit.toNat - base.toNat ≤ regionBytes)
    (hstatic : StaticArrCell mem ioPtr cap (.packed .w8) (bs.map byteU64))
    (hapart : StaticApart ctx limit ioPtr (.packed .w8) cap) :
    ∃ clockMap : Nat → Nat,
      Sem.Sim (CellsObservedOutput f.cfg pairs ctx base limit regionBytes)
        clockMap
        (fun clock => Fir.run f.fir clock rootFn [firByteArr bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [ioPtr] mem ctx) := by
  obtain ⟨cm, hsim⟩ :=
    streamByteArrEntry_sim_fir_cells_out adm hlow hgen hwrap entries hready0 hextent hstatic hapart
  exact ⟨cm, hsim.mono fun _ _ h => h.observed⟩

/-- Transfer a live `ArrCell` across `X86.ObjectEval.Lifted Backend.StackFinal` from LIR memory
to the machine's final memory. -/
theorem arrCell_of_lifted {vals : List Word} {xm m : Memory} {w : Word}
    (hlift : X86.ObjectEval.Lifted Backend.StackFinal (vals, xm) (w, m))
    {addr : Word} {refs cls cap : Nat} {k : ElemKind} {xs : List Word}
    (hcell : ArrCell xm addr refs cls cap k xs) :
    ArrCell m addr refs cls cap k xs := by
  obtain ⟨mm, holes, ⟨m₀, ⟨_, hin, hholes⟩, hrel₀⟩, hrel⟩ := hlift
  have hrm : ∀ a, xm.readable a = true → m.readable a = true ∧ m.bytes a = xm.bytes a := by
    intro a ha
    have hnh : ¬holes a := fun hh => by have := (hholes a hh).1; simp_all
    refine ⟨?_, ?_⟩
    · rw [← hrel.readable, ← hrel₀.readable]; exact hin.readable a ha
    · rw [← hrel.bytes a hnh, ← hrel₀.bytes a hnh]; exact hin.bytes a (.inl ha)
  have hwm : ∀ a, xm.writable a = true → m.writable a = true := by
    intro a ha
    rw [← hrel.writable, ← hrel₀.writable]; exact hin.writable a ha
  have hwordAt : ∀ {a v}, WordAt xm a v → WordAt m a v := fun hw =>
    { bytes := fun i hi => (hrm _ (hw.readable i hi)).2.trans (hw.bytes i hi)
      readable := fun i hi => (hrm _ (hw.readable i hi)).1 }
  have hvalAt : ∀ {a ww v}, ValAt xm a ww v → ValAt m a ww v := fun hv =>
    { bytes := fun i hi => (hrm _ (hv.readable i hi)).2.trans (hv.bytes i hi)
      readable := fun i hi => (hrm _ (hv.readable i hi)).1 }
  exact
    { shell :=
        { aligned := hcell.shell.aligned
          nonzero := hcell.shell.nonzero
          cls_lo := hcell.shell.cls_lo
          cls_hi := hcell.shell.cls_hi
          refs_pos := hcell.shell.refs_pos
          refs_le := hcell.shell.refs_le
          fit := hcell.shell.fit
          size_le := hcell.shell.size_le
          cap_fit := hcell.shell.cap_fit
          access := fun j hj =>
            ⟨(hrm _ (hcell.shell.access j hj).1).1, hwm _ (hcell.shell.access j hj).2⟩
          header_word := hwordAt hcell.shell.header_word
          size_word := hwordAt hcell.shell.size_word
          cap_word := hwordAt hcell.shell.cap_word }
      elems := fun j hj => hvalAt (hcell.elems j hj)
      fits := hcell.fits }

end IxCC.Rt.Rc.Proof
