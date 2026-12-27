import Aiur.Mutable.Circuit.CompileFacts
import Aiur.Mutable.Circuit.NoMemoize
import Aiur.Mutable.Circuit.OfflineRam
import Aiur.Mutable.Circuit.Slice

set_option backward.do.legacy false

/-! # End-to-End Mutable Aiur Circuit Soundness (`Aiur.Mutable.Circuit.Soundness`)

Composes:
- Single-row compiler correctness and timing invariants (`Aiur.Mutable.Circuit.CompileFacts`),
- Cycle-free pure derivation under global `no_memoize` (`Aiur.Mutable.Circuit.NoMemoize`),
- Safe width-bucketed `MutSlice<T>` bounds checks and `<SLICE_INIT:w>` tables (`Aiur.Mutable.Circuit.Slice`),
- Telescoping timestamp acyclicity and unique execution tree (`Aiur.Mutable.Circuit.Telescoping`),
- Width-partitioned offline RAM checking (`Aiur.Mutable.Circuit.OfflineRam`),

into end-to-end soundness theorems for compiled Mutable Aiur systems (`MutSystem F`):
1. `PureDerives`, `pureDerives_sound`, and `noMemoize_pureDerives_of_fieldLedger`: finite pure
   derivation over pure chips and precommitted `MapClaim`s implies big-step `EvalFn` leaving
   `ram` unchanged; under global `no_memoize` (unit provide multiplicity, no `mult_col`),
   field-balanced pure chip rows discharge `PureDerives` for arbitrarily recursive pure
   functions with zero `Depth` pass and zero timestamps.
2. `AcceptedMutTrace` (supporting `<SLICE_INIT:w>` tables, tree-free unordered RAM bus ledgers,
   and field-ledger constructors `AcceptedMutTrace.ofFieldLedgers` and
   `AcceptedMutTrace.ofNoMemoizeFieldLedgers`) and `acceptedMutTrace_tree_and_ram`: proves
   existence and uniqueness of the complete finite execution tree visiting every active mutable
   function row and `<SLICE_INIT:w>` segment leaf exactly once, and proves that pre-order
   `OfflineRam.replay` succeeds cleanly.
3. `mutTree_evalFn_sound`: structural induction on `MutTree` interleaving expression
   soundness with width-partitioned `OfflineRam.replay`, threading `(heap, ram, wr, rmap)`
   through `alloc`/`read`/`write`, `allocSlice`/`sliceLen`/`sliceRead`/`sliceWrite`/`sliceSub`,
   and mutable/pure subcalls.
4. Headline capstones:
   - `mutable_circuit_sound` (arbitrary field under `SmallCast F (trace.totalOwnTicks + 2 ^ 50)`),
   - `mutable_circuit_sound_pointerFree` (pointer-free constant output corollary),
   - `mutable_circuit_sound_goldilocks` (Goldilocks field with zero characteristic hypothesis),
   - `mutable_circuit_sound_pure_entry` (pure entry points under `SmallCast F (2 ^ 50)`),
   - `noMemoize_pure_circuit_sound_goldilocks` (Goldilocks capstone for recursive pure
     global-`no_memoize` programs with zero `PureDerives` premise and zero `Depth` pass),
   - `mutable_circuit_sound_goldilocks_nonvacuity`,
     `noMemoize_pure_circuit_sound_goldilocks_nonvacuity`, and
     `mutable_slice_circuit_sound_goldilocks_nonvacuity`.
-/

namespace Aiur.Mutable.Circuit

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## 1. Entry Values, Width-Partitioned RAM Sync, and `OfflineRam` Step Lemmas -/

/-- Lift source-level entry arguments (pointer-free at public entry points) to wire values. -/
def entryValues [Zero F] (args : List (MutSourceValue F)) : List (MutValue F) :=
  args.map (MutValue.mapAddress (fun _ => 0))

/-- Static flat-word width of a `MutTy` under `decls`, or `0` if invalid. -/
def tyWidth (decls : MutDeclarations) (ty : MutTy) : Nat :=
  ((decls.layout ty).toOption.map MutLayout.width).getD 0

theorem tyWidth_of_layout {decls : MutDeclarations} {ty : MutTy} {layout : MutLayout}
    (h : decls.layout ty = .ok layout) : tyWidth decls ty = layout.width := by
  simp [tyWidth, h, Except.toOption]

theorem tyWidth_of_decode [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {w : MutWireValue F} {v : MutValue F}
    (hcheck : checkMutDeclarations decls = .ok ())
    (hdec : w.decode decls = some v) :
    tyWidth decls v.type = w.words.length := by
  obtain ⟨hty, _, layout, hlay, _⟩ := MutWireValue.decode_spec hdec
  obtain ⟨layout', hlay', hlen⟩ := Compiler.decode_sized hcheck hdec
  have hEq : layout = layout' := Except.ok.inj (hlay.symm.trans hlay')
  subst hEq
  rw [hty, tyWidth_of_layout hlay, hlen]

/-- Convert `Circuit.RamOpKind` into `OfflineRam.RamOpKind`. -/
def RamOpKind.toOffline : RamOpKind → OfflineRam.RamOpKind
  | .alloc => .alloc
  | .read => .read
  | .write => .write

@[simp] theorem RamOpKind.toOffline_eq_alloc (k : RamOpKind) :
    k.toOffline = .alloc ↔ k = .alloc := by
  cases k <;> simp [RamOpKind.toOffline]

@[simp] theorem RamOpKind.toOffline_eq_read (k : RamOpKind) :
    k.toOffline = .read ↔ k = .read := by
  cases k <;> simp [RamOpKind.toOffline]

@[simp] theorem RamOpKind.toOffline_eq_write (k : RamOpKind) :
    k.toOffline = .write ↔ k = .write := by
  cases k <;> simp [RamOpKind.toOffline]

/-- Evaluate a symbolic `RamOp` at a natural timestamp `curTsNat` into an `OfflineRam.RamEvent`. -/
def RamOp.toOfflineEvent [Field F] (op : RamOp F) (a : Var → F) (curTsNat : Nat) :
    OfflineRam.RamEvent F :=
  { width := op.width
    addr := op.address.denote a
    kind := op.kind.toOffline
    prevTs := op.prevTs.denote a
    curTs := curTsNat
    oldVal := (op.oldValue.map (ArithExpr.denote a)).words
    newVal := (op.newValue.map (ArithExpr.denote a)).words }

/-- Sequential replay splits cleanly across appended event lists. -/
theorem offlineReplay_append [DecidableEq F] {state state' : OfflineRam.RamMap F}
    {e₁ e₂ : List (OfflineRam.RamEvent F)}
    (h : OfflineRam.replay state (e₁ ++ e₂) = some state') :
    ∃ mid, OfflineRam.replay state e₁ = some mid ∧ OfflineRam.replay mid e₂ = some state' := by
  induction e₁ generalizing state with
  | nil => exact ⟨state, rfl, h⟩
  | cons e rest ih =>
      simp only [List.cons_append, OfflineRam.replay] at h ⊢
      cases hstep : OfflineRam.replayStep state e with
      | none => simp [hstep] at h
      | some s1 =>
          simp only [hstep] at h ⊢
          exact ih h

/-- Width-partitioned synchronization between source `ram : MutRam F` and typed wire RAM
`wr : List (F × MutValue F)`: distinct allocated cells have distinct `(tyWidth decls cell.type, addr)`
keys (matching width-partitioned `OfflineRam`), and every cell in `ram` represents its wire entry. -/
structure WidthRamSync [NatCast F] [Add F] [Zero F] (decls : MutDeclarations) (rom : MutROM F)
    (heap : MutHeap F) (ram : MutRam F) (wr : List (F × MutValue F)) : Prop where
  widthNodup : (wr.map fun p => (tyWidth decls p.2.type, p.1)).Nodup
  rel : List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2) ram wr

theorem WidthRamSync.nil [NatCast F] [Add F] [Zero F] (decls : MutDeclarations) (rom : MutROM F)
    (heap : MutHeap F) :
    WidthRamSync decls rom heap [] [] :=
  ⟨List.nodup_nil, .nil⟩

theorem WidthRamSync.mono_heap [NatCast F] [Add F] [Zero F] {decls : MutDeclarations}
    {rom : MutROM F} {heap heap' : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    (hHeap : heap <+: heap') (h : WidthRamSync decls rom heap ram wr) :
    WidthRamSync decls rom heap' ram wr :=
  ⟨h.widthNodup, h.rel.imp fun _ _ hr => hr.mono hHeap (List.prefix_refl _)⟩

theorem RamSync.toWidthRamSync [NatCast F] [Add F] [Zero F] {decls : MutDeclarations}
    {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    (h : RamSync rom heap ram wr) : WidthRamSync decls rom heap ram wr := by
  refine ⟨?_, h.rel⟩
  have hnd : (wr.map Prod.fst).Nodup := h.nodup
  clear h
  induction wr with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
      have hfst : q.1 = p.1 := (Prod.mk.inj heq).2
      exact hnd.1 (List.mem_map.mpr ⟨q, hq, hfst⟩)

theorem WidthRamSync.schema_index_unique [NatCast F] [Add F] [Zero F] {decls : MutDeclarations}
    {rom : MutROM F} {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
    (hsync : WidthRamSync decls rom heap ram wr)
    {i j : Nat} {addr : F} {target : MutTy}
    (hi : (ramSchema wr)[i]? = some (addr, target))
    (hj : (ramSchema wr)[j]? = some (addr, target)) : i = j := by
  have hki : (wr.map fun p => (tyWidth decls p.2.type, p.1))[i]? =
      some (tyWidth decls target, addr) := by
    simp only [ramSchema, List.getElem?_map] at hi
    cases hwi : wr[i]? with
    | none => simp [hwi] at hi
    | some p =>
        simp only [hwi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
        rcases hi with ⟨h1, h2⟩
        simp [List.getElem?_map, hwi, h1, h2]
  have hkj : (wr.map fun p => (tyWidth decls p.2.type, p.1))[j]? =
      some (tyWidth decls target, addr) := by
    simp only [ramSchema, List.getElem?_map] at hj
    cases hwj : wr[j]? with
    | none => simp [hwj] at hj
    | some p =>
        simp only [hwj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨h1, h2⟩
        simp [List.getElem?_map, hwj, h1, h2]
  exact Compiler.nodup_index hsync.widthNodup hki hkj

theorem Represents.heapValueEq_of_widthNodup [Field F] {decls : MutDeclarations}
    {rom : MutROM F} {heap : MutHeap F} {wr : List (F × MutValue F)}
    (hrom : rom.Valid)
    (hnodup : (wr.map fun p => (tyWidth decls p.2.type, p.1)).Nodup)
    (hSmall : OfflineRam.SmallCast F sliceBound)
    {s₁ s₂ : MutSourceValue F} {w : MutValue F}
    (h₁ : Represents rom heap (ramSchema wr) s₁ w)
    (h₂ : Represents rom heap (ramSchema wr) s₂ w) :
    HeapValueEq heap s₁ s₂ := by
  have main : ∀ s₂, Represents rom heap (ramSchema wr) s₂ w → HeapValueEq heap s₁ s₂ := by
    refine Represents.rec
      (motive_1 := fun s₁ w _ => ∀ s₂, Represents rom heap (ramSchema wr) s₂ w → HeapValueEq heap s₁ s₂)
      (motive_2 := fun xs₁ ys _ => ∀ xs₂, List.Forall₂ (Represents rom heap (ramSchema wr)) xs₂ ys →
        List.Forall₂ (HeapValueEq heap) xs₁ xs₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁
    · intro _ s₂ h₂; cases h₂; exact .refl _
    · intro _ _ _ ih s₂ h₂
      cases h₂ with | tuple h2 => exact .tuple (ih _ h2)
    · intro _ _ _ _ _ ih s₂ h₂
      cases h₂ with | construct h2 => exact .construct (ih _ h2)
    · intro target i₁ addr src₁ w₁ hH₁ hR₁ ht₁ hwt₁ _ ih s₂ h₂
      cases h₂ with
      | ptr hH₂ hR₂ ht₂ hwt₂ rep₂ =>
          have hwEq : w₁ = _ := hrom (addr, w₁) hR₁ (addr, _) hR₂ rfl (hwt₁.trans hwt₂.symm)
          subst hwEq
          exact .ptr hH₁ hH₂ ht₁ ht₂ (ih _ rep₂)
    · intro target i₁ addr hS₁ s₂ h₂
      cases h₂ with
      | @mutPtr _ i₂ _ hS₂ =>
          have hki : (wr.map fun p => (tyWidth decls p.2.type, p.1))[i₁]? =
              some (tyWidth decls target, addr) := by
            simp only [ramSchema, List.getElem?_map] at hS₁
            cases hw : wr[i₁]? with
            | none => simp [hw] at hS₁
            | some p =>
                simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hS₁
                simp [List.getElem?_map, hw, hS₁.1, hS₁.2]
          have hkj : (wr.map fun p => (tyWidth decls p.2.type, p.1))[i₂]? =
              some (tyWidth decls target, addr) := by
            simp only [ramSchema, List.getElem?_map] at hS₂
            cases hw : wr[i₂]? with
            | none => simp [hw] at hS₂
            | some p =>
                simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hS₂
                simp [List.getElem?_map, hw, hS₂.1, hS₂.2]
          have hi : i₁ = i₂ := Compiler.nodup_index hnodup hki hkj
          subst hi
          exact .refl _
    · intro target b₁ l₁ baseF hlen₁ hzero₁ hcells₁ s₂ h₂
      obtain ⟨b₂, l₂, rfl, hLenEq, hlen₂, hzero₂, hcells₂⟩ := h₂.inv_mutSlice
      have hl : l₁ = l₂ := OfflineRam.smallCast_inj hSmall hlen₁ hlen₂ hLenEq
      subst hl
      by_cases h0 : l₁ = 0
      · have hb1 : b₁ = 0 := (hzero₁ h0).1
        have hb2 : b₂ = 0 := (hzero₂ h0).1
        subst hb1; subst hb2
        exact .refl _
      · have hpos : 0 < l₁ := Nat.pos_of_ne_zero h0
        have hS₁ := hcells₁ 0 hpos
        have hS₂ := hcells₂ 0 hpos
        simp only [Nat.add_zero] at hS₁ hS₂
        have hki : (wr.map fun p => (tyWidth decls p.2.type, p.1))[b₁]? =
            some (tyWidth decls target, baseF + ((0 : Nat) : F)) := by
          simp only [ramSchema, List.getElem?_map] at hS₁
          cases hw : wr[b₁]? with
          | none => simp [hw] at hS₁
          | some p =>
              simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hS₁
              simp [List.getElem?_map, hw, hS₁.1, hS₁.2]
        have hkj : (wr.map fun p => (tyWidth decls p.2.type, p.1))[b₂]? =
            some (tyWidth decls target, baseF + ((0 : Nat) : F)) := by
          simp only [ramSchema, List.getElem?_map] at hS₂
          cases hw : wr[b₂]? with
          | none => simp [hw] at hS₂
          | some p =>
              simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hS₂
              simp [List.getElem?_map, hw, hS₂.1, hS₂.2]
        have hb : b₁ = b₂ := Compiler.nodup_index hnodup hki hkj
        subst hb
        exact .refl _
    · intro xs₂ h₂; cases h₂; exact .nil
    · intro _ _ _ _ _ _ ih1 ih2 xs₂ h₂
      cases h₂ with | cons h1 h2 => exact .cons (ih1 _ h1) (ih2 _ h2)
  exact main s₂ h₂

/-- Exact correspondence between an `OfflineRam.RamMap F` and typed wire RAM `wr`. -/
def RamMapSync [NatCast F] [Zero F] (decls : MutDeclarations)
    (rmap : OfflineRam.RamMap F) (wr : List (F × MutValue F)) : Prop :=
  (∀ p ∈ wr, ∃ words, p.2.encode decls = some ⟨p.2.type, words⟩ ∧
    rmap (tyWidth decls p.2.type, p.1) = some words) ∧
  (∀ w a words, rmap (w, a) = some words →
    ∃ p ∈ wr, tyWidth decls p.2.type = w ∧ p.1 = a)

theorem RamMapSync.nil [NatCast F] [Zero F] (decls : MutDeclarations) :
    RamMapSync (F := F) decls (fun _ => none) [] :=
  ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem forall₂_getElem?_right {R : α → β → Prop} {xs : List α} {ys : List β}
    {k : Nat} {y : β} (hr : List.Forall₂ R xs ys) (hk : ys[k]? = some y) :
    ∃ x, xs[k]? = some x ∧ R x y := by
  induction hr generalizing k with
  | nil => simp at hk
  | cons hd _ ih =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst y; exact ⟨_, rfl, hd⟩
      | succ k => exact ih (by simpa using hk)

theorem WidthRamSync.alloc_step [Field F] [DecidableEq F]
    {decls : MutDeclarations} {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {rmap rmap' : OfflineRam.RamMap F}
    {sNew : MutSourceValue F} {wNew : MutValue F} {wireNew : MutWireValue F}
    {addr : F} {curTsNat : Nat} {prevTs : F} {oldVal : List F}
    (hdecls : checkMutDeclarations decls = .ok ())
    (hsync : WidthRamSync decls rom heap ram wr)
    (hmap : RamMapSync decls rmap wr)
    (hdec : wireNew.decode decls = some wNew)
    (hrep : Represents rom heap (ramSchema wr) sNew wNew)
    (hstep : OfflineRam.replayStep rmap
      ⟨wireNew.words.length, addr, .alloc, prevTs, curTsNat, oldVal, wireNew.words⟩ = some rmap') :
    let wr' := wr ++ [(addr, wNew)]
    ramSchema wr <+: ramSchema wr' ∧
    WidthRamSync decls rom heap (ram ++ [sNew]) wr' ∧
    RamMapSync decls rmap' wr' ∧
    Represents rom heap (ramSchema wr') (.mutPtr sNew.type ram.length) (.mutPtr wNew.type addr) := by
  simp only [OfflineRam.replayStep] at hstep
  split at hstep
  · rename_i hcond
    rcases hcond with ⟨hnone, _⟩
    simp only [Option.some.injEq] at hstep
    subst rmap'
    have hwTy : wNew.type = wireNew.type := (MutWireValue.decode_spec hdec).1
    have hwWid : tyWidth decls wNew.type = wireNew.words.length :=
      tyWidth_of_decode hdecls hdec
    have henc : wNew.encode decls = some ⟨wNew.type, wireNew.words⟩ := by
      have := decode_encode_roundtrip hdecls hdec
      cases wireNew
      simpa [hwTy] using this
    have hfreshKey : (tyWidth decls wNew.type, addr) ∉
        wr.map fun p => (tyWidth decls p.2.type, p.1) := by
      intro hmem
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
      obtain ⟨words, _, hrm⟩ := hmap.1 p hp
      rw [heq, hwWid] at hrm
      rw [hnone] at hrm
      cases hrm
    have hpref : ramSchema wr <+: ramSchema (wr ++ [(addr, wNew)]) :=
      ⟨[(addr, wNew.type)], by simp [ramSchema]⟩
    have hnodup' : ((wr ++ [(addr, wNew)]).map fun p => (tyWidth decls p.2.type, p.1)).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hsync.widthNodup, by simp, fun x hx y hy heq => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst heq
      exact hfreshKey hx
    have hrel' : List.Forall₂
        (fun s' p => Represents rom heap (ramSchema (wr ++ [(addr, wNew)])) s' p.2)
        (ram ++ [sNew]) (wr ++ [(addr, wNew)]) :=
      Compiler.forall₂_append
        (hsync.rel.imp fun _ _ hr => hr.mono (List.prefix_refl _) hpref)
        (.cons (hrep.mono (List.prefix_refl _) hpref) .nil)
    have hlen : ram.length = wr.length := hsync.rel.length_eq
    have hptr : Represents rom heap (ramSchema (wr ++ [(addr, wNew)]))
        (.mutPtr sNew.type ram.length) (.mutPtr wNew.type addr) := by
      rw [hrep.type_eq]
      exact .mutPtr (by simp [ramSchema, hlen])
    have hmap' : RamMapSync decls
        (Function.update rmap (wireNew.words.length, addr) (some wireNew.words))
        (wr ++ [(addr, wNew)]) := by
      constructor
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨words, hencP, hrmP⟩ := hmap.1 p hp
          have hne : (tyWidth decls p.2.type, p.1) ≠ (wireNew.words.length, addr) := by
            intro heq
            rw [← hwWid] at heq
            exact hfreshKey (List.mem_map.mpr ⟨p, hp, heq⟩)
          exact ⟨words, hencP, by simp [Function.update, hne, hrmP]⟩
        · simp only [List.mem_singleton] at hp
          subst hp
          exact ⟨wireNew.words, henc, by simp [Function.update, hwWid]⟩
      · intro w a words hrm
        by_cases heq : (w, a) = (wireNew.words.length, addr)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨(a, wNew), by simp, hwWid, rfl⟩
        · simp only [Function.update, heq, ↓reduceDIte] at hrm
          obtain ⟨p, hp, hpw, hpa⟩ := hmap.2 w a words hrm
          exact ⟨p, List.mem_append_left _ hp, hpw, hpa⟩
    exact ⟨hpref, ⟨hnodup', hrel'⟩, hmap', hptr⟩
  · cases hstep

/-- Bulk slice allocation step: replaying the `len` consecutive `.alloc` events of a
`<SLICE_INIT:w>` segment advances `(ram, wr, rmap)` by `len` contiguous fresh entries
`(baseF + k, wInit)` and yields `Represents.mutSlice`. -/
theorem WidthRamSync.allocSlice_step [Field F] [DecidableEq F]
    {decls : MutDeclarations} {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {rmap rmap' : OfflineRam.RamMap F}
    {sInit : MutSourceValue F} {wInit : MutValue F} {wireInit : MutWireValue F}
    {baseF : F} {len tStartNat : Nat}
    (hdecls : checkMutDeclarations decls = .ok ())
    (hsync : WidthRamSync decls rom heap ram wr)
    (hmap : RamMapSync decls rmap wr)
    (hdec : wireInit.decode decls = some wInit)
    (hrep : Represents rom heap (ramSchema wr) sInit wInit)
    (hlenPos : 1 ≤ len) (hlenLt : len < sliceBound)
    (hreplay : OfflineRam.replay rmap
      (Slice.segmentToOfflineRamEvents wireInit.words.length len baseF tStartNat wireInit.words) =
      some rmap') :
    let ext := (List.range len).map fun (k : Nat) => (baseF + (k : F), wInit)
    ramSchema wr <+: ramSchema (wr ++ ext) ∧
    WidthRamSync decls rom heap (ram ++ List.replicate len sInit) (wr ++ ext) ∧
    RamMapSync decls rmap' (wr ++ ext) ∧
    Represents rom heap (ramSchema (wr ++ ext))
      (.mutSlice sInit.type (if len = 0 then 0 else ram.length) len)
      (.mutSlice wInit.type baseF (len : F)) := by
  have go : ∀ (n : Nat) (rmapOut : OfflineRam.RamMap F),
      OfflineRam.replay rmap
        (Slice.segmentToOfflineRamEvents wireInit.words.length n baseF tStartNat wireInit.words) =
        some rmapOut →
      let ext := (List.range n).map fun (k : Nat) => (baseF + (k : F), wInit)
      ramSchema wr <+: ramSchema (wr ++ ext) ∧
      WidthRamSync decls rom heap (ram ++ List.replicate n sInit) (wr ++ ext) ∧
      RamMapSync decls rmapOut (wr ++ ext) := by
    intro n
    induction n with
    | zero =>
        intro rmapOut hr
        simp only [Slice.segmentToOfflineRamEvents, List.range_zero, List.map_nil,
          OfflineRam.replay, Option.some.injEq] at hr
        subst rmapOut
        exact ⟨by simp, by simpa using hsync, by simpa using hmap⟩
    | succ m ih =>
        intro rmapOut hr
        have hsplit :
            Slice.segmentToOfflineRamEvents wireInit.words.length (m + 1) baseF tStartNat wireInit.words =
            Slice.segmentToOfflineRamEvents wireInit.words.length m baseF tStartNat wireInit.words ++
              [{ width := wireInit.words.length
                 addr := baseF + (m : F)
                 kind := .alloc
                 prevTs := 0
                 curTs := tStartNat + m
                 oldVal := []
                 newVal := wireInit.words }] := by
          simp [Slice.segmentToOfflineRamEvents, List.range_succ, List.map_append]
        rw [hsplit] at hr
        obtain ⟨rmapMid, hrPref, hrLast⟩ := offlineReplay_append hr
        obtain ⟨hPrefM, hSyncM, hMapM⟩ := ih rmapMid hrPref
        simp only [OfflineRam.replay] at hrLast
        cases hstep : OfflineRam.replayStep rmapMid
            ⟨wireInit.words.length, baseF + (m : F), .alloc, 0, tStartNat + m, [], wireInit.words⟩ with
        | none => simp [hstep] at hrLast
        | some rm1 =>
            simp only [hstep, Option.some.injEq] at hrLast
            subst rmapOut
            have hrepM := hrep.mono (List.prefix_refl _) hPrefM
            obtain ⟨hPref1, hSync1, hMap1, _⟩ :=
              hSyncM.alloc_step hdecls hMapM hdec hrepM hstep
            have hramEq : (ram ++ List.replicate m sInit) ++ [sInit] =
                ram ++ List.replicate (m + 1) sInit := by
              rw [List.append_assoc, List.replicate_succ']
            have hwrEq :
                (wr ++ (List.range m).map fun (k : Nat) => (baseF + (k : F), wInit)) ++
                  [(baseF + (m : F), wInit)] =
                wr ++ (List.range (m + 1)).map fun (k : Nat) => (baseF + (k : F), wInit) := by
              rw [List.append_assoc, List.range_succ, List.map_append, List.map_singleton]
            rw [hramEq, hwrEq] at hSync1
            rw [hwrEq] at hPref1 hMap1
            exact ⟨hPrefM.trans hPref1, hSync1, hMap1⟩
  obtain ⟨hPref, hSync', hMap'⟩ := go len rmap' hreplay
  have hlen : ram.length = wr.length := hsync.rel.length_eq
  have hne0 : len ≠ 0 := by omega
  have hslice : Represents rom heap
      (ramSchema (wr ++ (List.range len).map fun (k : Nat) => (baseF + (k : F), wInit)))
      (.mutSlice sInit.type (if len = 0 then 0 else ram.length) len)
      (.mutSlice wInit.type baseF (len : F)) := by
    simp only [hne0, ↓reduceIte, hrep.type_eq]
    refine .mutSlice hlenLt (fun h0 => (hne0 h0).elim) ?_
    intro k hk
    rw [ramSchema, List.map_append, List.getElem?_append_right (by simp [hlen])]
    simp only [List.length_map, ← hlen, Nat.add_sub_cancel_left]
    simp [List.getElem?_map, List.getElem?_range hk]
  exact ⟨hPref, hSync', hMap', hslice⟩

theorem WidthRamSync.read_step [Field F] [DecidableEq F]
    {decls : MutDeclarations} {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {rmap rmap' : OfflineRam.RamMap F}
    {target : MutTy} {idx : Nat} {addr : F}
    {wireVal : MutWireValue F} {wVal : MutValue F}
    {prevTs : F} {curTsNat : Nat}
    (hdecls : checkMutDeclarations decls = .ok ())
    (htags : decls.tagsValid F = true)
    (hsync : WidthRamSync decls rom heap ram wr)
    (hmap : RamMapSync decls rmap wr)
    (hschema : (ramSchema wr)[idx]? = some (addr, target))
    (hdec : wireVal.decode decls = some wVal)
    (hwTy : wireVal.type = target)
    (hstep : OfflineRam.replayStep rmap
      ⟨wireVal.words.length, addr, .read, prevTs, curTsNat, wireVal.words, wireVal.words⟩ =
        some rmap') :
    rmap' = rmap ∧
    ∃ sCell, readRam ram (.mutPtr target idx) = .ok sCell ∧
      Represents rom heap (ramSchema wr) sCell wVal := by
  simp only [OfflineRam.replayStep] at hstep
  split at hstep
  · rename_i hcond
    rcases hcond with ⟨hrm, _⟩
    simp only [Option.some.injEq] at hstep
    subst rmap'
    simp only [ramSchema, List.getElem?_map] at hschema
    cases hget : wr[idx]? with
    | none => simp [hget] at hschema
    | some p =>
        rcases p with ⟨aStored, wStored⟩
        simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hschema
        rcases hschema with ⟨rfl, hstoredTy⟩
        have hwValTy : wVal.type = target := (MutWireValue.decode_spec hdec).1.trans hwTy
        have hwWid : tyWidth decls target = wireVal.words.length := by
          rw [← hwValTy]; exact tyWidth_of_decode hdecls hdec
        obtain ⟨storedWords, hencStored, hrmStored⟩ := hmap.1 (aStored, wStored) (List.mem_of_getElem? hget)
        rw [hstoredTy, hwWid] at hrmStored
        have hwordsEq : storedWords = wireVal.words := Option.some.inj (hrmStored.symm.trans hrm)
        subst hwordsEq
        have hencWire : wStored.encode decls = some wireVal := by
          cases wireVal with
          | mk ty ws =>
              dsimp only at hwTy
              subst hwTy
              simpa [hstoredTy] using hencStored
        have hdecStored : wireVal.decode decls = some wStored :=
          encode_decode_roundtrip htags hencWire
        have hwEq : wStored = wVal := Option.some.inj (hdecStored.symm.trans hdec)
        subst hwEq
        obtain ⟨sCell, hsCell, hrepCell⟩ := forall₂_getElem?_right hsync.rel hget
        refine ⟨rfl, sCell, ?_, hrepCell⟩
        simp [readRam, hsCell, hrepCell.type_eq, hstoredTy]
  · cases hstep

theorem WidthRamSync.write_step [Field F] [DecidableEq F]
    {decls : MutDeclarations} {rom : MutROM F} {heap : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    {rmap rmap' : OfflineRam.RamMap F}
    {target : MutTy} {idx : Nat} {addr : F}
    {wireNew : MutWireValue F} {wNew : MutValue F} {sNew : MutSourceValue F}
    {prevTs : F} {curTsNat : Nat} {oldVal : List F}
    (hdecls : checkMutDeclarations decls = .ok ())
    (hsync : WidthRamSync decls rom heap ram wr)
    (hmap : RamMapSync decls rmap wr)
    (hschema : (ramSchema wr)[idx]? = some (addr, target))
    (hdec : wireNew.decode decls = some wNew)
    (hwTy : wireNew.type = target)
    (hrepNew : Represents rom heap (ramSchema wr) sNew wNew)
    (hstep : OfflineRam.replayStep rmap
      ⟨wireNew.words.length, addr, .write, prevTs, curTsNat, oldVal, wireNew.words⟩ =
        some rmap') :
    let wr' := wr.set idx (addr, wNew)
    ramSchema wr' = ramSchema wr ∧
    writeRam ram (.mutPtr target idx) sNew = .ok (ram.set idx sNew) ∧
    WidthRamSync decls rom heap (ram.set idx sNew) wr' ∧
    RamMapSync decls rmap' wr' := by
  simp only [OfflineRam.replayStep] at hstep
  split at hstep
  · simp only [Option.some.injEq] at hstep
    subst rmap'
    have hschema' := hschema
    simp only [ramSchema, List.getElem?_map] at hschema'
    cases hget : wr[idx]? with
    | none => simp [hget] at hschema'
    | some p =>
        rcases p with ⟨aStored, wOld⟩
        simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hschema'
        rcases hschema' with ⟨rfl, holdTy⟩
        have hnewTy : wNew.type = target := (MutWireValue.decode_spec hdec).1.trans hwTy
        have hwWid : tyWidth decls target = wireNew.words.length := by
          rw [← hnewTy]; exact tyWidth_of_decode hdecls hdec
        have hencNew : wNew.encode decls = some ⟨wNew.type, wireNew.words⟩ := by
          have := decode_encode_roundtrip hdecls hdec
          cases wireNew with
          | mk ty ws =>
              dsimp only at hwTy
              subst hwTy
              simpa [hnewTy] using this
        have hltWr : idx < wr.length := (List.getElem?_eq_some_iff.mp hget).1
        have hschemaEq : ramSchema (wr.set idx (aStored, wNew)) = ramSchema wr := by
          unfold ramSchema
          rw [List.map_set]
          have hlt : idx < (wr.map fun p => (p.1, p.2.type)).length := by simpa using hltWr
          have heqAt : (wr.map fun p => (p.1, p.2.type))[idx] = (aStored, wNew.type) := by
            have := (List.getElem?_eq_some_iff.mp hget).2
            simp [this, holdTy, hnewTy]
          rw [← heqAt]
          exact List.set_getElem_self hlt
        have hnodup' :
            ((wr.set idx (aStored, wNew)).map fun p => (tyWidth decls p.2.type, p.1)).Nodup := by
          rw [List.map_set]
          have hlt : idx < (wr.map fun p => (tyWidth decls p.2.type, p.1)).length := by
            simpa using hltWr
          have heqAt : (wr.map fun p => (tyWidth decls p.2.type, p.1))[idx] =
              (tyWidth decls wNew.type, aStored) := by
            have := (List.getElem?_eq_some_iff.mp hget).2
            simp [this, holdTy, hnewTy]
          rw [← heqAt, List.set_getElem_self hlt]
          exact hsync.widthNodup
        obtain ⟨sOld, hsOld, hrepOld⟩ := forall₂_getElem?_right hsync.rel hget
        have hwrite : writeRam ram (.mutPtr target idx) sNew = .ok (ram.set idx sNew) := by
          simp [writeRam, hsOld, hrepOld.type_eq, hrepNew.type_eq, holdTy, hnewTy]
        have hrel' : List.Forall₂
            (fun s p => Represents rom heap (ramSchema wr) s p.2)
            (ram.set idx sNew) (wr.set idx (aStored, wNew)) := by
          have go : ∀ {xs : List (MutSourceValue F)} {ys : List (F × MutValue F)} {k : Nat},
              List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2) xs ys →
              List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2)
                (xs.set k sNew) (ys.set k (aStored, wNew)) := by
            intro xs ys k hr
            induction hr generalizing k with
            | nil => simp
            | cons hd tl ih =>
                cases k with
                | zero => exact .cons hrepNew tl
                | succ k => exact .cons hd (ih (k := k))
          exact go hsync.rel
        have hmap' : RamMapSync decls
            (Function.update rmap (wireNew.words.length, aStored) (some wireNew.words))
            (wr.set idx (aStored, wNew)) := by
          constructor
          · intro q hq
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
            by_cases hji : j = idx
            · subst hji
              rw [List.getElem?_set_self hltWr, Option.some.injEq] at hj
              subst q
              exact ⟨wireNew.words, hencNew, by simp [Function.update, hnewTy, hwWid]⟩
            · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
              obtain ⟨words, hencQ, hrmQ⟩ := hmap.1 q (List.mem_of_getElem? hj)
              have hneKey : (tyWidth decls q.2.type, q.1) ≠ (wireNew.words.length, aStored) := by
                intro heq
                have hki : (wr.map fun p => (tyWidth decls p.2.type, p.1))[idx]? =
                    some (wireNew.words.length, aStored) := by
                  simp [List.getElem?_map, hget, holdTy, hwWid]
                have hkj : (wr.map fun p => (tyWidth decls p.2.type, p.1))[j]? =
                    some (wireNew.words.length, aStored) := by
                  simp [List.getElem?_map, hj, heq]
                exact hji (Compiler.nodup_index hsync.widthNodup hkj hki)
              exact ⟨words, hencQ, by simp [Function.update, hneKey, hrmQ]⟩
          · intro w a words hrm
            by_cases heq : (w, a) = (wireNew.words.length, aStored)
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              refine ⟨(a, wNew), ?_, by rw [hnewTy, hwWid], rfl⟩
              exact List.mem_of_getElem? (List.getElem?_set_self hltWr)
            · simp only [Function.update, heq, ↓reduceDIte] at hrm
              obtain ⟨q, hq, hqw, hqa⟩ := hmap.2 w a words hrm
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
              have hji : j ≠ idx := by
                intro hEq; subst hEq
                rw [hget, Option.some.injEq] at hj
                subst q
                exact heq (Prod.ext (by rw [← hqw, holdTy, hwWid]) hqa.symm)
              refine ⟨q, List.mem_of_getElem? (i := j) ?_, hqw, hqa⟩
              rw [List.getElem?_set_ne (Ne.symm hji)]
              exact hj
        refine ⟨hschemaEq, hwrite, ⟨hnodup', ?_⟩, hmap'⟩
        rw [hschemaEq]
        exact hrel'
  · cases hstep

/-! ## 2. Compiler `RamOp` Invariants and Active Event ↔ Step Lockstep -/

namespace Compiler

/-- Compiler invariant on `ramOps` and `tsChecks`: every emitted `RamOp` has matching word width,
every `.read` preserves `newValue = oldValue`, and every non-`.alloc` op has a matching 3-limb
`TsRangeCheck` in `state.tsChecks`. -/
def RamOpsWellFormed (state : BuildState F) : Prop :=
  ∀ op ∈ state.ramOps.toList,
    op.newValue.words.length = op.width ∧
    (op.kind = .read → op.newValue = op.oldValue) ∧
    (op.kind ≠ .alloc →
      ∃ chk ∈ state.tsChecks.toList,
        chk.curTs = op.curTs ∧ chk.prevTs = op.prevTs ∧
        chk.enable = op.enable ∧ chk.limbs.length = 3)

private theorem ramOpsWellFormed_empty : RamOpsWellFormed ({} : BuildState F) := by
  intro _ h; cases h

private theorem ramOpsWellFormed_of_pureStep {s₁ s₂ : BuildState F}
    (hp : PureStep s₁ s₂) (h : RamOpsWellFormed s₁) : RamOpsWellFormed s₂ := by
  intro op hop
  rw [hp.ramOps] at hop
  obtain ⟨hw, hr, hts⟩ := h op hop
  exact ⟨hw, hr, fun hne => by rw [hp.tsChecks]; exact hts hne⟩

private theorem ramOpsWellFormed_requireCell {enable addr : ArithExpr F} {val : Symbolic F}
    {s₁ s₂ : BuildState F}
    (hreq : requireCell enable addr val s₁ = .ok ((), s₂))
    (h : RamOpsWellFormed s₁) : RamOpsWellFormed s₂ := by
  simp only [requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at hreq
  rw [← hreq]; exact h

private theorem ramOpsWellFormed_emitSend {send : MutSend F} {s₁ s₂ : BuildState F}
    (hsend : emitSend send s₁ = .ok ((), s₂))
    (h : RamOpsWellFormed s₁) : RamOpsWellFormed s₂ := by
  simp only [emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at hsend
  rw [← hsend]; exact h

private theorem ramOpsWellFormed_emitSliceInit {op : SliceInitOp F} {s₁ s₂ : BuildState F}
    (hsi : emitSliceInit op s₁ = .ok ((), s₂))
    (h : RamOpsWellFormed s₁) : RamOpsWellFormed s₂ := by
  simp only [emitSliceInit_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at hsi
  rw [← hsi]; exact h

private theorem ramOpsWellFormed_emitRange48 [Field F] {enable val : ArithExpr F}
    {s₁ s₂ : BuildState F}
    (hr : emitRange48 enable val s₁ = .ok ((), s₂))
    (h : RamOpsWellFormed s₁) : RamOpsWellFormed s₂ := by
  have hm := emitRange48_mono hr
  intro op hop
  rw [hm.2.2.2.1] at hop
  obtain ⟨hw, hrd, hts⟩ := h op hop
  exact ⟨hw, hrd, fun hne => by rw [hm.2.2.2.2.1]; exact hts hne⟩

mutual
  private theorem lowerExpr_ramOpsWellFormed [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F}
      {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Lowered F}
      {before after : BuildState F}
      (compiled : lowerExpr program function isMutable locals enable curTs expr before =
        .ok (res, after))
      (hbefore : RamOpsWellFormed before) : RamOpsWellFormed after := by
    cases expr with
    | literal _ =>
        obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr] using compiled)
        exact hbefore
    | var name =>
        cases hf : locals.find? (·.1 == name) with
        | none => simp [lowerExpr, hf] at compiled
        | some _ =>
            obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr, hf] using compiled)
            exact hbefore
    | tuple items =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, hargs, fin⟩ := bind_ok.mp compiled
        obtain ⟨_, rfl⟩ := pure_ok.mp fin
        exact lowerArgs_ramOpsWellFormed hargs hbefore
    | construct name ctor args =>
        cases hf : program.enums.findEnum? name with
        | none => simp [lowerExpr, hf] at compiled
        | some defn =>
            cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
            | none => simp [lowerExpr, hf, hi] at compiled
            | some _ =>
                simp only [lowerExpr, hf, hi] at compiled
                obtain ⟨_, _, hargs, r1⟩ := bind_ok.mp compiled
                split at r1
                · simp at r1
                · obtain ⟨_, _, hl, r2⟩ := bind_ok.mp r1
                  obtain ⟨_, rfl⟩ := getLayout_eq hl
                  split at r2
                  · simp at r2
                  · obtain ⟨_, rfl⟩ := pure_ok.mp r2
                    exact lowerArgs_ramOpsWellFormed hargs hbefore
    | project e idx =>
        simp only [lowerExpr] at compiled
        obtain ⟨v, _, he, r1⟩ := bind_ok.mp compiled
        rcases v with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | ptr _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | tuple _ =>
            dsimp only at r1
            obtain ⟨items, _, hs, r2⟩ := bind_ok.mp r1
            obtain ⟨rfl, _, _, _⟩ := splitValues_spec hs
            cases hp : items[idx]? with
            | none => simp [hp] at r2
            | some _ =>
                obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [hp] using r2)
                exact lowerExpr_ramOpsWellFormed he hbefore
    | letValue pat val body =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, h4, fin⟩ := bind_ok.mp r3
        obtain ⟨_, rfl⟩ := pure_ok.mp fin
        exact lowerExpr_ramOpsWellFormed h4
          (ramOpsWellFormed_of_pureStep ((lowerPattern_pure h2).trans (guarded_pure h3))
            (lowerExpr_ramOpsWellFormed h1 hbefore))
    | store operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨_, _, h5, fin⟩ := bind_ok.mp r4
        obtain ⟨_, rfl⟩ := pure_ok.mp fin
        exact ramOpsWellFormed_requireCell h5
          (ramOpsWellFormed_of_pureStep
            (((fresh_pure h2).trans (boolean_pure h3)).trans (validateValue_pure h4))
            (lowerExpr_ramOpsWellFormed h1 hbefore))
    | load operand =>
        simp only [lowerExpr] at compiled
        obtain ⟨pRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
                  obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
                  obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
                  obtain ⟨_, _, h5, fin⟩ := bind_ok.mp r4
                  obtain ⟨_, rfl⟩ := pure_ok.mp fin
                  exact ramOpsWellFormed_requireCell h5
                    (ramOpsWellFormed_of_pureStep
                      (((freshValue_pure h2).trans (boolean_pure h3)).trans (validateValue_pure h4))
                      (lowerExpr_ramOpsWellFormed h1 hbefore))
    | alloc operand =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨vRes, _, h1, r1⟩ := bind_ok.mp compiled
          obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
          obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
          obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
          obtain ⟨_, _, h5, fin⟩ := bind_ok.mp r4
          obtain ⟨_, rfl⟩ := pure_ok.mp fin
          have h4' := ramOpsWellFormed_of_pureStep
            (((fresh_pure h2).trans (boolean_pure h3)).trans (validateValue_pure h4))
            (lowerExpr_ramOpsWellFormed h1 hbefore)
          simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
          rw [← h5]
          intro op hop
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
          rcases hop with hop | rfl
          · exact h4' op hop
          · exact ⟨rfl, (fun h => by cases h), (fun h => (h rfl).elim)⟩
    | read operand =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨pRes, _, h1, r1⟩ := bind_ok.mp compiled
          rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
          cases ty with
          | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
          | mutPtr _ =>
              cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨val, _, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨tPrev, _, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨l0, _, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨l1, _, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨l2, _, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨_, _, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨_, _, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨_, _, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨_, _, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨_, _, h11, fin⟩ := bind_ok.mp r10
                    obtain ⟨_, rfl⟩ := pure_ok.mp fin
                    have h9' := ramOpsWellFormed_of_pureStep
                      ((((((((freshValue_pure h2).trans (fresh_pure h3)).trans
                        (fresh_pure h4)).trans (fresh_pure h5)).trans
                        (fresh_pure h6)).trans (boolean_pure h7)).trans
                        (validateValue_pure h8)).trans (guarded_pure h9))
                      (lowerExpr_ramOpsWellFormed h1 hbefore)
                    simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h10
                    simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                    rw [← h11, ← h10]
                    intro op hop
                    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                    rcases hop with hop | rfl
                    · obtain ⟨hw, hr, hts⟩ := h9' op hop
                      exact ⟨hw, hr, fun hne => by
                        obtain ⟨chk, hchk, hrest⟩ := hts hne
                        exact ⟨chk, by simp [hchk], hrest⟩⟩
                    · exact ⟨by simp [MutWireValue.map], (fun _ => rfl), (fun _ =>
                        ⟨⟨ts, .var tPrev, [l0, l1, l2], enable⟩, by simp, rfl, rfl, rfl, rfl⟩)⟩
    | write ptrExpr valExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨pRes, _, h1, r1⟩ := bind_ok.mp compiled
          rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
          cases ty with
          | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
          | mutPtr _ =>
              cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨vRes, _, h2, r2⟩ := bind_ok.mp r1
                    split at r2
                    · simp at r2
                    · obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨tPrev, _, h4, r4⟩ := bind_ok.mp r3
                      obtain ⟨l0, _, h5, r5⟩ := bind_ok.mp r4
                      obtain ⟨l1, _, h6, r6⟩ := bind_ok.mp r5
                      obtain ⟨l2, _, h7, r7⟩ := bind_ok.mp r6
                      obtain ⟨_, _, h8, r8⟩ := bind_ok.mp r7
                      obtain ⟨_, _, h9, r9⟩ := bind_ok.mp r8
                      obtain ⟨_, _, h10, r10⟩ := bind_ok.mp r9
                      obtain ⟨_, _, h11, r11⟩ := bind_ok.mp r10
                      obtain ⟨_, _, h12, fin⟩ := bind_ok.mp r11
                      obtain ⟨_, rfl⟩ := pure_ok.mp fin
                      have h10' := ramOpsWellFormed_of_pureStep
                        ((((((((freshValue_pure h3).trans (fresh_pure h4)).trans
                          (fresh_pure h5)).trans (fresh_pure h6)).trans
                          (fresh_pure h7)).trans (boolean_pure h8)).trans
                          (validateValue_pure h9)).trans (guarded_pure h10))
                        (lowerExpr_ramOpsWellFormed h2 (lowerExpr_ramOpsWellFormed h1 hbefore))
                      simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                      simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                      rw [← h12, ← h11]
                      intro op hop
                      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                      rcases hop with hop | rfl
                      · obtain ⟨hw, hr, hts⟩ := h10' op hop
                        exact ⟨hw, hr, fun hne => by
                          obtain ⟨chk, hchk, hrest⟩ := hts hne
                          exact ⟨chk, by simp [hchk], hrest⟩⟩
                      · exact ⟨rfl, (fun h => by cases h), (fun _ =>
                          ⟨⟨vRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩, by simp, rfl, rfl, rfl, rfl⟩)⟩
    | allocSlice initExpr lenExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
          obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
          obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
          obtain ⟨_, rfl⟩ := asField_ok h3
          obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
          obtain ⟨_, _, h5, r5⟩ := bind_ok.mp r4
          obtain ⟨_, _, h6, r6⟩ := bind_ok.mp r5
          obtain ⟨_, _, h7, r7⟩ := bind_ok.mp r6
          obtain ⟨_, _, h8, r8⟩ := bind_ok.mp r7
          obtain ⟨_, _, h9, r9⟩ := bind_ok.mp r8
          obtain ⟨_, _, h10, r10⟩ := bind_ok.mp r9
          obtain ⟨_, _, h11, r11⟩ := bind_ok.mp r10
          obtain ⟨_, _, h12, r12⟩ := bind_ok.mp r11
          obtain ⟨_, _, h13, r13⟩ := bind_ok.mp r12
          obtain ⟨_, _, h14, r14⟩ := bind_ok.mp r13
          obtain ⟨_, _, h15, r15⟩ := bind_ok.mp r14
          obtain ⟨_, _, h16, r16⟩ := bind_ok.mp r15
          obtain ⟨_, _, h17, r17⟩ := bind_ok.mp r16
          obtain ⟨_, _, h18, r18⟩ := bind_ok.mp r17
          obtain ⟨_, _, h19, fin⟩ := bind_ok.mp r18
          obtain ⟨_, rfl⟩ := pure_ok.mp fin
          have hp2_18 :=
            ((((((((((((((fresh_pure h4).trans (fresh_pure h5)).trans (fresh_pure h6)).trans
              (fresh_pure h7)).trans (fresh_pure h8)).trans (boolean_pure h9)).trans
              (validateValue_pure h10)).trans (boolean_pure h11)).trans (guarded_pure h12)).trans
              (constrain_pure h13)).trans (boolean_pure h14)).trans (constrain_pure h15)).trans
              (constrain_pure h16)).trans (constrain_pure h17)).trans (constrain_pure h18)
          exact ramOpsWellFormed_emitSliceInit h19
            (ramOpsWellFormed_of_pureStep hp2_18
              (lowerExpr_ramOpsWellFormed h2 (lowerExpr_ramOpsWellFormed h1 hbefore)))
    | sliceLen sliceExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    obtain ⟨_, rfl⟩ := pure_ok.mp r1
                    exact lowerExpr_ramOpsWellFormed h1 hbefore
    | sliceRead sliceExpr idxExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
          rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
          cases ty with
          | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
          | mutSlice _ =>
              cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | nil => simp at r1
                | cons _ ws => cases ws with
                  | cons => simp at r1
                  | nil =>
                      dsimp only at r1
                      obtain ⟨iRes, _, h2, r2⟩ := bind_ok.mp r1
                      obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, rfl⟩ := asField_ok h3
                      obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
                      obtain ⟨_, _, h5, r5⟩ := bind_ok.mp r4
                      obtain ⟨val, _, h6, r6⟩ := bind_ok.mp r5
                      obtain ⟨tPrev, _, h7, r7⟩ := bind_ok.mp r6
                      obtain ⟨l0, _, h8, r8⟩ := bind_ok.mp r7
                      obtain ⟨l1, _, h9, r9⟩ := bind_ok.mp r8
                      obtain ⟨l2, _, h10, r10⟩ := bind_ok.mp r9
                      obtain ⟨_, _, h11, r11⟩ := bind_ok.mp r10
                      obtain ⟨_, _, h12, r12⟩ := bind_ok.mp r11
                      obtain ⟨_, _, h13, r13⟩ := bind_ok.mp r12
                      obtain ⟨_, _, h14, r14⟩ := bind_ok.mp r13
                      obtain ⟨_, _, h15, fin⟩ := bind_ok.mp r14
                      obtain ⟨_, rfl⟩ := pure_ok.mp fin
                      have h13' := ramOpsWellFormed_of_pureStep
                        ((((((((freshValue_pure h6).trans (fresh_pure h7)).trans
                          (fresh_pure h8)).trans (fresh_pure h9)).trans
                          (fresh_pure h10)).trans (boolean_pure h11)).trans
                          (validateValue_pure h12)).trans (guarded_pure h13))
                        (ramOpsWellFormed_emitRange48 h5 (ramOpsWellFormed_emitRange48 h4
                          (lowerExpr_ramOpsWellFormed h2 (lowerExpr_ramOpsWellFormed h1 hbefore))))
                      simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
                      simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                      rw [← h15, ← h14]
                      intro op hop
                      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                      rcases hop with hop | rfl
                      · obtain ⟨hw, hr, hts⟩ := h13' op hop
                        exact ⟨hw, hr, fun hne => by
                          obtain ⟨chk, hchk, hrest⟩ := hts hne
                          exact ⟨chk, by simp [hchk], hrest⟩⟩
                      · exact ⟨by simp [MutWireValue.map], (fun _ => rfl), (fun _ =>
                          ⟨⟨iRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩, by simp, rfl, rfl, rfl, rfl⟩)⟩
    | sliceWrite sliceExpr idxExpr valExpr =>
        simp only [lowerExpr] at compiled
        split at compiled
        · simp at compiled
        · obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
          rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
          cases ty with
          | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
          | mutSlice _ =>
              cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | nil => simp at r1
                | cons _ ws => cases ws with
                  | cons => simp at r1
                  | nil =>
                      dsimp only at r1
                      obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
                      obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
                      obtain ⟨_, rfl⟩ := asField_ok h3
                      obtain ⟨vRes, _, h4, r4⟩ := bind_ok.mp r3
                      split at r4
                      · simp at r4
                      · obtain ⟨_, _, h5, r5⟩ := bind_ok.mp r4
                        obtain ⟨_, _, h6, r6⟩ := bind_ok.mp r5
                        obtain ⟨_, _, h7, r7⟩ := bind_ok.mp r6
                        obtain ⟨tPrev, _, h8, r8⟩ := bind_ok.mp r7
                        obtain ⟨l0, _, h9, r9⟩ := bind_ok.mp r8
                        obtain ⟨l1, _, h10, r10⟩ := bind_ok.mp r9
                        obtain ⟨l2, _, h11, r11⟩ := bind_ok.mp r10
                        obtain ⟨_, _, h12, r12⟩ := bind_ok.mp r11
                        obtain ⟨_, _, h13, r13⟩ := bind_ok.mp r12
                        obtain ⟨_, _, h14, r14⟩ := bind_ok.mp r13
                        obtain ⟨_, _, h15, r15⟩ := bind_ok.mp r14
                        obtain ⟨_, _, h16, fin⟩ := bind_ok.mp r15
                        obtain ⟨_, rfl⟩ := pure_ok.mp fin
                        have h14' := ramOpsWellFormed_of_pureStep
                          ((((((((freshValue_pure h7).trans (fresh_pure h8)).trans
                            (fresh_pure h9)).trans (fresh_pure h10)).trans
                            (fresh_pure h11)).trans (boolean_pure h12)).trans
                            (validateValue_pure h13)).trans (guarded_pure h14))
                          (ramOpsWellFormed_emitRange48 h6 (ramOpsWellFormed_emitRange48 h5
                            (lowerExpr_ramOpsWellFormed h4 (lowerExpr_ramOpsWellFormed h2
                              (lowerExpr_ramOpsWellFormed h1 hbefore)))))
                        simp only [emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                        simp only [emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
                        rw [← h16, ← h15]
                        intro op hop
                        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hop
                        rcases hop with hop | rfl
                        · obtain ⟨hw, hr, hts⟩ := h14' op hop
                          exact ⟨hw, hr, fun hne => by
                            obtain ⟨chk, hchk, hrest⟩ := hts hne
                            exact ⟨chk, by simp [hchk], hrest⟩⟩
                        · exact ⟨rfl, (fun h => by cases h), (fun _ =>
                            ⟨⟨vRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩, by simp, rfl, rfl, rfl, rfl⟩)⟩
    | sliceSub sliceExpr startExpr newLenExpr =>
        simp only [lowerExpr] at compiled
        obtain ⟨sRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, _, _⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice _ =>
            cases ws with
            | nil => simp at r1
            | cons _ ws => cases ws with
              | nil => simp at r1
              | cons _ ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
                    obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
                    obtain ⟨_, rfl⟩ := asField_ok h3
                    obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
                    obtain ⟨_, _, h5, r5⟩ := bind_ok.mp r4
                    obtain ⟨_, rfl⟩ := asField_ok h5
                    obtain ⟨_, _, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨_, _, h7, r7⟩ := bind_ok.mp r6
                    obtain ⟨_, _, h8, r8⟩ := bind_ok.mp r7
                    obtain ⟨_, _, h9, r9⟩ := bind_ok.mp r8
                    obtain ⟨_, _, h10, r10⟩ := bind_ok.mp r9
                    obtain ⟨_, _, h11, r11⟩ := bind_ok.mp r10
                    obtain ⟨_, _, h12, r12⟩ := bind_ok.mp r11
                    obtain ⟨_, _, h13, r13⟩ := bind_ok.mp r12
                    obtain ⟨_, _, h14, r14⟩ := bind_ok.mp r13
                    obtain ⟨_, _, h15, r15⟩ := bind_ok.mp r14
                    obtain ⟨_, _, h16, fin⟩ := bind_ok.mp r15
                    obtain ⟨_, rfl⟩ := pure_ok.mp fin
                    have hp8_16 :=
                      (((((((fresh_pure h9).trans (fresh_pure h10)).trans (fresh_pure h11)).trans
                        (boolean_pure h12)).trans (guarded_pure h13)).trans (guarded_pure h14)).trans
                        (guarded_pure h15)).trans (guarded_pure h16)
                    exact ramOpsWellFormed_of_pureStep hp8_16
                      (ramOpsWellFormed_emitRange48 h8 (ramOpsWellFormed_emitRange48 h7
                        (ramOpsWellFormed_emitRange48 h6
                          (lowerExpr_ramOpsWellFormed h4 (lowerExpr_ramOpsWellFormed h2
                            (lowerExpr_ramOpsWellFormed h1 hbefore))))))
    | neg e =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, fin⟩ := bind_ok.mp r1
        obtain ⟨_, rfl⟩ := asField_ok h2
        obtain ⟨_, rfl⟩ := pure_ok.mp fin
        exact lowerExpr_ramOpsWellFormed h1 hbefore
    | hint type key _ =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        split at r1
        · simp at r1
        · obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
          obtain ⟨_, _, h3, fin⟩ := bind_ok.mp r2
          obtain ⟨_, rfl⟩ := pure_ok.mp fin
          exact ramOpsWellFormed_of_pureStep
            ((freshValue_pure h2).trans (validateValue_pure h3))
            (lowerExpr_ramOpsWellFormed h1 hbefore)
    | assertEq _ left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
        split at r2
        · simp at r2
        · obtain ⟨_, _, h3, fin⟩ := bind_ok.mp r2
          obtain ⟨_, rfl⟩ := pure_ok.mp fin
          exact ramOpsWellFormed_of_pureStep (constrainValue_pure h3)
            (lowerExpr_ramOpsWellFormed h2 (lowerExpr_ramOpsWellFormed h1 hbefore))
    | ptrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, _, _⟩
        cases t1 with
        | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
        | ptr _ =>
            cases ws1 with
            | nil => simp at r1
            | cons _ ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, _, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, _, _⟩
                  cases t2 with
                  | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r2
                  | ptr _ =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons _ ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨_, _, h3, fin⟩ := bind_ok.mp r2
                              obtain ⟨_, rfl⟩ := pure_ok.mp fin
                              exact ramOpsWellFormed_of_pureStep (equalIndicator_pure h3)
                                (lowerExpr_ramOpsWellFormed h2 (lowerExpr_ramOpsWellFormed h1 hbefore))
    | mutPtrEq left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨lRes, _, h1, r1⟩ := bind_ok.mp compiled
        rcases lRes with ⟨⟨t1, ws1⟩, _, _⟩
        cases t1 with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr _ =>
            cases ws1 with
            | nil => simp at r1
            | cons _ ws1 => cases ws1 with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨rRes, _, h2, r2⟩ := bind_ok.mp r1
                  rcases rRes with ⟨⟨t2, ws2⟩, _, _⟩
                  cases t2 with
                  | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r2
                  | mutPtr _ =>
                      cases ws2 with
                      | nil => simp at r2
                      | cons _ ws2 => cases ws2 with
                        | cons => simp at r2
                        | nil =>
                            dsimp only at r2
                            split at r2
                            · simp at r2
                            · obtain ⟨_, _, h3, fin⟩ := bind_ok.mp r2
                              obtain ⟨_, rfl⟩ := pure_ok.mp fin
                              exact ramOpsWellFormed_of_pureStep (equalIndicator_pure h3)
                                (lowerExpr_ramOpsWellFormed h2 (lowerExpr_ramOpsWellFormed h1 hbefore))
    | binary op left right =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨_, rfl⟩ := asField_ok h2
        obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨_, rfl⟩ := asField_ok h4
        have h3' := lowerExpr_ramOpsWellFormed h3 (lowerExpr_ramOpsWellFormed h1 hbefore)
        cases op with
        | add | sub | mul =>
            obtain ⟨_, rfl⟩ := pure_ok.mp r4
            exact h3'
        | div =>
            obtain ⟨_, _, h5, r5⟩ := bind_ok.mp r4
            obtain ⟨_, _, h6, fin⟩ := bind_ok.mp r5
            obtain ⟨_, rfl⟩ := pure_ok.mp fin
            exact ramOpsWellFormed_of_pureStep ((fresh_pure h5).trans (guarded_pure h6)) h3'
    | call name args =>
        cases hf : program.findSignature? name with
        | none => simp [lowerExpr, hf] at compiled
        | some callee =>
            simp only [lowerExpr, hf] at compiled
            split at compiled
            · simp at compiled
            · obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
              split at r1
              · simp at r1
              · obtain ⟨_, _, h2, r2⟩ := bind_ok.mp r1
                obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
                obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
                obtain ⟨_, _, h5, r5⟩ := bind_ok.mp r4
                have h5' := ramOpsWellFormed_of_pureStep
                  ((((freshValue_pure h2).trans (boolean_pure h3)).trans
                    (validateValues_pure h4)).trans (validateValue_pure h5))
                  (lowerArgs_ramOpsWellFormed h1 hbefore)
                cases hcm : callee.isMutable with
                | true =>
                    simp only [hcm, ↓reduceIte] at r5
                    obtain ⟨_, _, h6, r6⟩ := bind_ok.mp r5
                    obtain ⟨_, _, h7, fin⟩ := bind_ok.mp r6
                    obtain ⟨_, rfl⟩ := pure_ok.mp fin
                    exact ramOpsWellFormed_emitSend h7 (ramOpsWellFormed_of_pureStep (fresh_pure h6) h5')
                | false =>
                    simp only [hcm, Bool.false_eq_true, ↓reduceIte] at r5
                    obtain ⟨_, _, h6, fin⟩ := bind_ok.mp r5
                    obtain ⟨_, rfl⟩ := pure_ok.mp fin
                    exact ramOpsWellFormed_emitSend h6 h5'
    | matchValue scrutinee arms =>
        simp only [lowerExpr] at compiled
        obtain ⟨_, _, hc, r0⟩ := bind_ok.mp compiled
        obtain ⟨_, rfl⟩ := lift_eq_ok hc
        obtain ⟨_, _, ht, r1⟩ := bind_ok.mp r0
        obtain ⟨_, rfl⟩ := lift_eq_ok ht
        obtain ⟨_, _, h1, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, h2, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, h3, r4⟩ := bind_ok.mp r3
        have h3' := ramOpsWellFormed_of_pureStep
          ((freshValue_pure h2).trans (validateValue_pure h3))
          (lowerExpr_ramOpsWellFormed h1 hbefore)
        cases isMutable with
        | true =>
            simp only [↓reduceIte] at r4
            obtain ⟨_, _, h4, r5⟩ := bind_ok.mp r4
            obtain ⟨_, _, h5, r6⟩ := bind_ok.mp r5
            obtain ⟨_, _, h6, r7⟩ := bind_ok.mp r6
            obtain ⟨_, _, h7, fin⟩ := bind_ok.mp r7
            obtain ⟨_, rfl⟩ := pure_ok.mp fin
            exact ramOpsWellFormed_of_pureStep ((excludePairs_pure h6).trans (constrain_pure h7))
              (lowerArms_ramOpsWellFormed h5 (ramOpsWellFormed_of_pureStep (fresh_pure h4) h3'))
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at r4
            obtain ⟨_, _, h5, r6⟩ := bind_ok.mp r4
            obtain ⟨_, _, h6, r7⟩ := bind_ok.mp r6
            obtain ⟨_, _, h7, fin⟩ := bind_ok.mp r7
            obtain ⟨_, rfl⟩ := pure_ok.mp fin
            exact ramOpsWellFormed_of_pureStep ((excludePairs_pure h6).trans (constrain_pure h7))
              (lowerArms_ramOpsWellFormed h5 h3')
  termination_by sizeOf expr

  private theorem lowerArgs_ramOpsWellFormed [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F}
      {enable curTs : ArithExpr F} {args : List (MutExpr F)}
      {res : List (Symbolic F) × ArithExpr F × List (MutEvent F)}
      {before after : BuildState F}
      (compiled : lowerArgs program function isMutable locals enable curTs args before =
        .ok (res, after))
      (hbefore : RamOpsWellFormed before) : RamOpsWellFormed after := by
    cases args with
    | nil =>
        obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
        exact hbefore
    | cons arg rest =>
        simp only [lowerArgs] at compiled
        obtain ⟨_, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨_, _, h2, fin⟩ := bind_ok.mp r1
        obtain ⟨_, rfl⟩ := pure_ok.mp fin
        exact lowerArgs_ramOpsWellFormed h2 (lowerExpr_ramOpsWellFormed h1 hbefore)
  termination_by sizeOf args

  private theorem lowerArms_ramOpsWellFormed [Field F] [DecidableEq F] {program : MutProgram F}
      {function : String} {isMutable : Bool} {locals : Locals F}
      {scrutinee : Symbolic F} {scrutTs : ArithExpr F} {result : Symbolic F}
      {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
      {arms : List (MutPattern F × MutExpr F)}
      {armInfo : List (ArithExpr F × List (MutEvent F))}
      {before after : BuildState F}
      (compiled : lowerArms program function isMutable locals scrutinee scrutTs result
        tJoinOpt remaining arms before = .ok (armInfo, after))
      (hbefore : RamOpsWellFormed before) : RamOpsWellFormed after := by
    match arms with
    | [] =>
        obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
        exact hbefore
    | (pat, body) :: rest =>
        simp only [lowerArms] at compiled
        obtain ⟨⟨test, _⟩, _, h1, r1⟩ := bind_ok.mp compiled
        obtain ⟨selVar, _, h2, r2⟩ := bind_ok.mp r1
        obtain ⟨_, _, h3, r3⟩ := bind_ok.mp r2
        obtain ⟨_, _, h4, r4⟩ := bind_ok.mp r3
        obtain ⟨bRes, _, h5, r5⟩ := bind_ok.mp r4
        obtain ⟨_, _, h6, r6⟩ := bind_ok.mp r5
        have h6' := ramOpsWellFormed_of_pureStep (constrainValue_pure h6)
          (lowerExpr_ramOpsWellFormed h5
            (ramOpsWellFormed_of_pureStep
              ((((lowerPattern_pure h1).trans (fresh_pure h2)).trans
                (boolean_pure h3)).trans (constrain_pure h4)) hbefore))
        have h7 : ∃ s7, RamOpsWellFormed s7 ∧
            (if pat.irrefutable program.enums = true then
                pure [(.var selVar, bRes.events)]
             else do
                let restInfo ← lowerArms program function isMutable locals scrutinee scrutTs
                  result tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
                pure ((.var selVar, bRes.events) :: restInfo) : Build F _) s7 = .ok (armInfo, after) := by
          cases hopt : tJoinOpt with
          | none =>
              rw [hopt] at r6
              exact ⟨_, h6', by simpa [hopt] using r6⟩
          | some tJoin =>
              rw [hopt] at r6
              obtain ⟨_, _, hg, r7⟩ := bind_ok.mp r6
              exact ⟨_, ramOpsWellFormed_of_pureStep (guarded_pure hg) h6', by simpa [hopt] using r7⟩
        obtain ⟨s7, hs7, r7⟩ := h7
        split at r7
        · obtain ⟨_, rfl⟩ := pure_ok.mp r7
          exact hs7
        · obtain ⟨_, _, h8, fin⟩ := bind_ok.mp r7
          obtain ⟨_, rfl⟩ := pure_ok.mp fin
          exact lowerArms_ramOpsWellFormed h8 hs7
  termination_by sizeOf arms
end

end Compiler

/-- Every `RamOp` emitted by a compiled chip has exact word width `op.width`, preserves
`newValue = oldValue` on `.read`, and carries a matching 3-limb `TsRangeCheck` on non-`.alloc`. -/
theorem compile_ramOps_props [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {c : MutChip F} (hmem : c ∈ system.chips) :
    ∀ op ∈ c.ramOps,
      op.newValue.words.length = op.width ∧
      (op.kind = .read → op.newValue = op.oldValue) ∧
      (op.kind ≠ .alloc →
        ∃ chk ∈ c.tsChecks,
          chk.curTs = op.curTs ∧ chk.prevTs = op.prevTs ∧
          chk.enable = op.enable ∧ chk.limbs.length = 3) := by
  obtain ⟨func, _, hlow⟩ := compile_chip_lowered compiled hmem
  cases hm : func.isMutable with
  | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :=
        Compiler.lowerFunction_stages_mut hm hlow
      have hp05 := ((((Compiler.freshValues_pure h1).trans (Compiler.freshValue_pure h2)).trans
        (Compiler.fresh_pure h3)).trans (Compiler.validateValues_pure h4)).trans
        (Compiler.validateValue_pure h5)
      exact Compiler.ramOpsWellFormed_of_pureStep (Compiler.constrainValue_pure h7)
        (Compiler.lowerExpr_ramOpsWellFormed h6
          (Compiler.ramOpsWellFormed_of_pureStep hp05 Compiler.ramOpsWellFormed_empty))
  | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, rfl⟩ :=
        Compiler.lowerFunction_stages_pure hm hlow
      have hp04 := (((Compiler.freshValues_pure h1).trans (Compiler.freshValue_pure h2)).trans
        (Compiler.validateValues_pure h3)).trans (Compiler.validateValue_pure h4)
      exact Compiler.ramOpsWellFormed_of_pureStep (Compiler.constrainValue_pure h6)
        (Compiler.lowerExpr_ramOpsWellFormed h5
          (Compiler.ramOpsWellFormed_of_pureStep hp04 Compiler.ramOpsWellFormed_empty))

/-- Unified call-bus payload for telescoping execution trees, keeping user mutable function
calls (`fnCall`) strictly disjoint from bulk `<SLICE_INIT:w>` allocations (`sliceInit`).
Erasing the source `MutTy` on `sliceInit` matches the raw word vector `init : List F`
carried by `<SLICE_INIT:w>` AIR tables, while tagging the two constructors prevents any
channel-name collision with user function names. -/
inductive MutExecPayload (F : Type) where
  | fnCall (payload : MutCallPayload F)
  | sliceInit (width : Nat) (len : F) (init : List F) (base : F)
  deriving Repr, DecidableEq

/-- Lift a user mutable function call claim into `MutExecPayload`. -/
def liftFnCallClaim (c : Telescoping.CallClaim (MutCallPayload F) F) :
    Telescoping.CallClaim (MutExecPayload F) F :=
  ⟨.fnCall c.msg, c.tIn, c.tOut⟩

/-- Convert a `Slice.SliceInitCall F` into a `Telescoping.CallClaim (MutExecPayload F) F`. -/
def sliceInitCallToExecClaim (c : Slice.SliceInitCall F) :
    Telescoping.CallClaim (MutExecPayload F) F :=
  ⟨.sliceInit c.width c.len c.init c.base, c.tStart, c.tOut⟩

/-- Convert a symbolic `SliceInitOp` under assignment `a` into a `Slice.SliceInitCall F`. -/
def SliceInitOp.toSliceInitCall [Field F] (op : SliceInitOp F) (a : Var → F) :
    Slice.SliceInitCall F :=
  { width := op.width
    tStart := op.tIn.denote a
    len := op.len.denote a
    init := (op.init.map (ArithExpr.denote a)).words
    base := op.base.denote a
    tOut := op.tOut.denote a }

/-- Convert a symbolic `SliceInitOp` under assignment `a` into its `MutExecPayload` call claim. -/
def SliceInitOp.execCallClaim [Field F] (op : SliceInitOp F) (a : Var → F) :
    Telescoping.CallClaim (MutExecPayload F) F :=
  sliceInitCallToExecClaim (op.toSliceInitCall a)

/-- Convert a `MutSend` under assignment `a` into its `MutExecPayload` call claim, if mutable. -/
def MutSend.execCallClaim? [Field F] (send : MutSend F) (a : Var → F) :
    Option (Telescoping.CallClaim (MutExecPayload F) F) :=
  (send.callClaim? a).map liftFnCallClaim

/-- Project one `ActiveEvent` into its corresponding `Telescoping.MutStep (MutExecPayload F) F`. -/
def activeEventToExecStep [Field F] (a : Var → F) :
    ActiveEvent F → Telescoping.MutStep (MutExecPayload F) F
  | .ram op => .ramTick (op.curTs.denote a)
  | .call send =>
      match send.execCallClaim? a with
      | some c => .mutCall c
      | none => .ramTick 0
  | .sliceInit op => .mutCall (op.execCallClaim a)

/-- Pointwise timing-shape equivalence between `MutStep` lists over possibly different message types. -/
private def SameTimingStep {M₁ M₂ F : Type} :
    Telescoping.MutStep M₁ F → Telescoping.MutStep M₂ F → Prop
  | .ramTick t₁, .ramTick t₂ => t₁ = t₂
  | .mutCall c₁, .mutCall c₂ => c₁.tIn = c₂.tIn ∧ c₁.tOut = c₂.tOut
  | _, _ => False

private theorem validSteps_iff_of_sameTiming {M₁ M₂ F : Type} [Add F] [One F]
    {s₁ : List (Telescoping.MutStep M₁ F)} {s₂ : List (Telescoping.MutStep M₂ F)}
    (h : List.Forall₂ SameTimingStep s₁ s₂) :
    ∀ {cur fin : F}, Telescoping.ValidSteps cur s₁ fin ↔ Telescoping.ValidSteps cur s₂ fin := by
  induction h with
  | nil => intro cur fin; rfl
  | @cons a b l₁ l₂ hab _ ih =>
      intro cur fin
      cases a with
      | ramTick t₁ =>
          cases b with
          | ramTick t₂ =>
              simp only [SameTimingStep] at hab
              subst hab
              simp only [Telescoping.ValidSteps, ih]
          | mutCall _ => cases hab
      | mutCall c₁ =>
          cases b with
          | ramTick _ => cases hab
          | mutCall c₂ =>
              rcases hab with ⟨hin, hout⟩
              simp only [Telescoping.ValidSteps, hin, hout, ih]

private theorem ramTick_length_eq_of_sameTiming {M₁ M₂ F : Type}
    {s₁ : List (Telescoping.MutStep M₁ F)} {s₂ : List (Telescoping.MutStep M₂ F)}
    (h : List.Forall₂ SameTimingStep s₁ s₂) :
    (s₁.filter Telescoping.MutStep.isRamTick).length =
      (s₂.filter Telescoping.MutStep.isRamTick).length := by
  induction h with
  | nil => rfl
  | @cons a b l₁ l₂ hab _ ih =>
      cases a <;> cases b <;> try cases hab
      · simp [Telescoping.MutStep.isRamTick, List.filter_cons, ih]
      · simp [Telescoping.MutStep.isRamTick, ih]

/- Every `.call` event in a well-formed `MutEvent` list has `timing.isSome = true`, so
`MutEvent.activeSteps` and `(MutEvent.activeEvents).map (activeEventToExecStep a)` have
identical step timing, and filtering `.ram`/`.sliceInit` recovers `activeRamOps`/`activeSliceInits`. -/
mutual
  theorem activeEventsOf_spec [Field F] [DecidableEq F] {numVars : Nat} {a : Var → F}
      {e : MutEvent F} (hb : e.inBounds numVars = true) :
      List.Forall₂ SameTimingStep (e.activeStepsOf a)
        ((e.activeEventsOf a).map (activeEventToExecStep a)) ∧
      (∀ s, ActiveEvent.call s ∈ e.activeEventsOf a → s.timing.isSome = true ∧ s.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.ram op ∈ e.activeEventsOf a → op.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.sliceInit op ∈ e.activeEventsOf a → op.enable.denote a ≠ 0) ∧
      (e.activeEventsOf a).filterMap (fun | .ram op => some op | .call _ | .sliceInit _ => none) =
        e.activeRamOpsOf a ∧
      (e.activeEventsOf a).filterMap (fun | .sliceInit op => some op | .ram _ | .call _ => none) =
        e.activeSliceInitsOf a := by
    cases e with
    | ram op =>
        simp only [MutEvent.activeStepsOf, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf,
          MutEvent.activeSliceInitsOf]
        split
        · rename_i h1
          refine ⟨.cons rfl .nil, ?_, ?_, ?_, by simp, by simp⟩
          · intro s hs; simp at hs
          · intro op' hop'; simp only [List.mem_singleton, ActiveEvent.ram.injEq] at hop'
            subst hop'; exact h1
          · intro op' hop'; simp at hop'
        · simp
    | call send =>
        simp only [MutEvent.inBounds, Bool.and_eq_true] at hb
        simp only [MutEvent.activeStepsOf, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf,
          MutEvent.activeSliceInitsOf]
        split
        · rename_i h1
          cases htim : send.timing with
          | none => simp [htim] at hb
          | some pair =>
              have hcc : send.callClaim? a =
                  some ⟨(send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.callClaim?, MutMessage.callClaim?, MutSend.message, htim]
              have hec : send.execCallClaim? a =
                  some ⟨.fnCall (send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.execCallClaim?, liftFnCallClaim, hcc]
              refine ⟨by simp only [hcc, List.map_singleton, activeEventToExecStep, hec]
                         exact .cons ⟨rfl, rfl⟩ .nil, ?_, ?_, ?_, by simp, by simp⟩
              · intro s hs
                simp only [List.mem_singleton, ActiveEvent.call.injEq] at hs
                subst hs; exact ⟨hb.2, h1⟩
              · intro op hop; simp at hop
              · intro op hop; simp at hop
        · simp
    | sliceInit op =>
        simp only [MutEvent.activeStepsOf, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf,
          MutEvent.activeSliceInitsOf]
        split
        · rename_i hne
          refine ⟨by simp only [List.map_singleton, activeEventToExecStep]
                     exact .cons ⟨rfl, rfl⟩ .nil, ?_, ?_, ?_, by simp, by simp⟩
          · intro s hs; simp at hs
          · intro op' hop'; simp at hop'
          · intro op' hop'
            simp only [List.mem_singleton, ActiveEvent.sliceInit.injEq] at hop'
            subst hop'; exact hne
        · simp
    | choice arms =>
        simp only [MutEvent.inBounds] at hb
        simpa only [MutEvent.activeStepsOf, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf,
          MutEvent.activeSliceInitsOf] using activeEventsArms_spec (a := a) hb
  termination_by sizeOf e

  theorem activeEvents_spec [Field F] [DecidableEq F] {numVars : Nat} {a : Var → F}
      {es : List (MutEvent F)} (hb : MutEvent.listInBounds numVars es = true) :
      List.Forall₂ SameTimingStep (MutEvent.activeSteps a es)
        ((MutEvent.activeEvents a es).map (activeEventToExecStep a)) ∧
      (∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents a es →
        s.timing.isSome = true ∧ s.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.ram op ∈ MutEvent.activeEvents a es → op.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.sliceInit op ∈ MutEvent.activeEvents a es → op.enable.denote a ≠ 0) ∧
      (MutEvent.activeEvents a es).filterMap
        (fun | .ram op => some op | .call _ | .sliceInit _ => none) =
        MutEvent.activeRamOps a es ∧
      (MutEvent.activeEvents a es).filterMap
        (fun | .sliceInit op => some op | .ram _ | .call _ => none) =
        MutEvent.activeSliceInits a es := by
    cases es with
    | nil => simp
    | cons e es =>
        simp only [MutEvent.listInBounds_cons, Bool.and_eq_true] at hb
        obtain ⟨hs1, hc1, hr1, hsi1, hf1, hfs1⟩ := activeEventsOf_spec (a := a) hb.1
        obtain ⟨hs2, hc2, hr2, hsi2, hf2, hfs2⟩ := activeEvents_spec (a := a) hb.2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [MutEvent.activeSteps_cons, MutEvent.activeEvents_cons, List.map_append]
          exact Compiler.forall₂_append hs1 hs2
        · intro s hs
          rw [MutEvent.activeEvents_cons, List.mem_append] at hs
          rcases hs with hs | hs
          · exact hc1 s hs
          · exact hc2 s hs
        · intro op hop
          rw [MutEvent.activeEvents_cons, List.mem_append] at hop
          rcases hop with hop | hop
          · exact hr1 op hop
          · exact hr2 op hop
        · intro op hop
          rw [MutEvent.activeEvents_cons, List.mem_append] at hop
          rcases hop with hop | hop
          · exact hsi1 op hop
          · exact hsi2 op hop
        · simp [MutEvent.activeEvents_cons, MutEvent.activeRamOps_cons, List.filterMap_append,
            hf1, hf2]
        · simp [MutEvent.activeEvents_cons, MutEvent.activeSliceInits_cons, List.filterMap_append,
            hfs1, hfs2]
  termination_by sizeOf es

  theorem activeEventsArms_spec [Field F] [DecidableEq F] {numVars : Nat} {a : Var → F}
      {arms : List (ArithExpr F × List (MutEvent F))}
      (hb : MutEvent.armsInBounds numVars arms = true) :
      List.Forall₂ SameTimingStep (MutEvent.activeStepsArms a arms)
        ((MutEvent.activeEventsArms a arms).map (activeEventToExecStep a)) ∧
      (∀ s, ActiveEvent.call s ∈ MutEvent.activeEventsArms a arms →
        s.timing.isSome = true ∧ s.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.ram op ∈ MutEvent.activeEventsArms a arms → op.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.sliceInit op ∈ MutEvent.activeEventsArms a arms → op.enable.denote a ≠ 0) ∧
      (MutEvent.activeEventsArms a arms).filterMap
        (fun | .ram op => some op | .call _ | .sliceInit _ => none) =
        MutEvent.activeRamOpsArms a arms ∧
      (MutEvent.activeEventsArms a arms).filterMap
        (fun | .sliceInit op => some op | .ram _ | .call _ => none) =
        MutEvent.activeSliceInitsArms a arms := by
    match arms with
    | [] =>
        simp [MutEvent.activeStepsArms, MutEvent.activeEventsArms,
          MutEvent.activeRamOpsArms, MutEvent.activeSliceInitsArms]
    | (sel, evs) :: rest =>
        simp only [MutEvent.armsInBounds, Bool.and_eq_true] at hb
        obtain ⟨hs1, hc1, hr1, hsi1, hf1, hfs1⟩ := activeEvents_spec (a := a) hb.1.2
        obtain ⟨hs2, hc2, hr2, hsi2, hf2, hfs2⟩ := activeEventsArms_spec (a := a) hb.2
        simp only [MutEvent.activeStepsArms, MutEvent.activeEventsArms,
          MutEvent.activeRamOpsArms, MutEvent.activeSliceInitsArms]
        split
        · refine ⟨by rw [List.map_append]; exact Compiler.forall₂_append hs1 hs2,
            ?_, ?_, ?_, by simp [List.filterMap_append, hf1, hf2],
            by simp [List.filterMap_append, hfs1, hfs2]⟩
          · intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · exact hc1 s hs
            · exact hc2 s hs
          · intro op hop
            rcases List.mem_append.mp hop with hop | hop
            · exact hr1 op hop
            · exact hr2 op hop
          · intro op hop
            rcases List.mem_append.mp hop with hop | hop
            · exact hsi1 op hop
            · exact hsi2 op hop
        · exact ⟨hs2, hc2, hr2, hsi2, hf2, hfs2⟩
  termination_by sizeOf arms
end

/-- Extract the ordered list of `MutExecPayload` child claims (both mutable function calls
and `<SLICE_INIT:w>` allocations) from `ActiveEvent`s. -/
def activeEventExecClaims [Field F] (a : Var → F) (evs : List (ActiveEvent F)) :
    List (Telescoping.CallClaim (MutExecPayload F) F) :=
  evs.filterMap fun
    | .ram _ => none
    | .call send => send.execCallClaim? a
    | .sliceInit op => some (op.execCallClaim a)

theorem activeEventExecClaims_append [Field F] (a : Var → F)
    (e₁ e₂ : List (ActiveEvent F)) :
    activeEventExecClaims a (e₁ ++ e₂) =
      activeEventExecClaims a e₁ ++ activeEventExecClaims a e₂ :=
  List.filterMap_append

theorem activeEventExecClaims_eq_steps [Field F] (a : Var → F) (evs : List (ActiveEvent F))
    (htim : ∀ s, ActiveEvent.call s ∈ evs → s.timing.isSome = true) :
    activeEventExecClaims a evs =
      (evs.map (activeEventToExecStep a)).filterMap Telescoping.MutStep.mutCall? := by
  induction evs with
  | nil => simp [activeEventExecClaims]
  | cons ev rest ih =>
      have hrest := ih (fun s hs => htim s (List.mem_cons_of_mem _ hs))
      cases ev with
      | ram op =>
          simpa only [activeEventExecClaims, List.filterMap_cons, List.map_cons,
            activeEventToExecStep, Telescoping.MutStep.mutCall?] using hrest
      | call send =>
          have hsome := htim send List.mem_cons_self
          cases ht : send.timing with
          | none => simp [ht] at hsome
          | some pair =>
              have hcc : send.execCallClaim? a =
                  some ⟨.fnCall (send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.execCallClaim?, liftFnCallClaim, MutSend.callClaim?,
                  MutMessage.callClaim?, MutSend.message, ht]
              simpa only [activeEventExecClaims, List.filterMap_cons, List.map_cons,
                activeEventToExecStep, Telescoping.MutStep.mutCall?, hcc] using
                congrArg (List.cons _) hrest
      | sliceInit op =>
          simpa only [activeEventExecClaims, List.filterMap_cons, List.map_cons,
            activeEventToExecStep, Telescoping.MutStep.mutCall?] using
            congrArg (List.cons _) hrest

/-- Count of child-subtree events (`.call` or `.sliceInit`) in a list of `ActiveEvent`s. -/
def countActiveChildEvents (evs : List (ActiveEvent F)) : Nat :=
  (evs.filter fun | .call _ | .sliceInit _ => true | .ram _ => false).length

@[simp] theorem countActiveChildEvents_nil :
    countActiveChildEvents ([] : List (ActiveEvent F)) = 0 := rfl

theorem countActiveChildEvents_append (e₁ e₂ : List (ActiveEvent F)) :
    countActiveChildEvents (e₁ ++ e₂) =
      countActiveChildEvents e₁ + countActiveChildEvents e₂ := by
  simp [countActiveChildEvents, List.filter_append]

private theorem activeEventExecClaims_length_eq_count [Field F] (a : Var → F)
    (evs : List (ActiveEvent F))
    (htim : ∀ s, ActiveEvent.call s ∈ evs → s.timing.isSome = true) :
    (activeEventExecClaims a evs).length = countActiveChildEvents evs := by
  induction evs with
  | nil => simp [activeEventExecClaims, countActiveChildEvents]
  | cons ev rest ih =>
      have hrest := ih (fun s hs => htim s (List.mem_cons_of_mem _ hs))
      cases ev with
      | ram _ =>
          simpa only [activeEventExecClaims, countActiveChildEvents, List.filterMap_cons,
            List.filter_cons, Bool.false_eq_true, ↓reduceIte] using hrest
      | call send =>
          have hsome := htim send List.mem_cons_self
          cases ht : send.timing with
          | none => simp [ht] at hsome
          | some pair =>
              have hcc : send.execCallClaim? a =
                  some ⟨.fnCall (send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.execCallClaim?, liftFnCallClaim, MutSend.callClaim?,
                  MutMessage.callClaim?, MutSend.message, ht]
              simpa only [activeEventExecClaims, countActiveChildEvents, List.filterMap_cons,
                List.filter_cons, ↓reduceIte, hcc, List.length_cons] using congrArg Nat.succ hrest
      | sliceInit op =>
          simpa only [activeEventExecClaims, countActiveChildEvents, List.filterMap_cons,
            List.filter_cons, ↓reduceIte, List.length_cons] using congrArg Nat.succ hrest

theorem activeEventExecClaims_perm_split [Field F] (a : Var → F) (evs : List (ActiveEvent F)) :
    (activeEventExecClaims a evs).Perm
      ((evs.filterMap fun | .call s => s.callClaim? a | .ram _ | .sliceInit _ => none).map
          liftFnCallClaim ++
       (evs.filterMap fun | .sliceInit op => some (op.toSliceInitCall a) | .ram _ | .call _ => none).map
          sliceInitCallToExecClaim) := by
  induction evs with
  | nil => simp [activeEventExecClaims]
  | cons ev rest ih =>
      cases ev with
      | ram _ => simpa [activeEventExecClaims] using ih
      | call send =>
          cases hcc : send.callClaim? a with
          | none =>
              have hec : send.execCallClaim? a = none := by
                simp [MutSend.execCallClaim?, hcc]
              simpa [activeEventExecClaims, hec, hcc] using ih
          | some c =>
              have hec : send.execCallClaim? a = some (liftFnCallClaim c) := by
                simp [MutSend.execCallClaim?, hcc]
              simpa [activeEventExecClaims, hec, hcc] using ih.cons (liftFnCallClaim c)
      | sliceInit op =>
          simp only [activeEventExecClaims, List.filterMap_cons, List.map_cons,
            SliceInitOp.execCallClaim]
          exact (ih.cons _).trans List.perm_middle.symm

/-- Active mutable rows projected for `Telescoping` using `MutCallPayload`. -/
def activeMutRows [Field F] [DecidableEq F] (mutRows : List (MutChip F × Row F)) :
    List (Telescoping.ActiveMutRow (MutCallPayload F) F) :=
  mutRows.map fun p => p.1.toActiveMutRow p.2

@[simp] theorem activeMutRows_length [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) :
    (activeMutRows mutRows).length = mutRows.length :=
  List.length_map _

@[simp] theorem activeMutRows_getElem [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (i : Nat) (hi : i < (activeMutRows mutRows).length) :
    (activeMutRows mutRows)[i] =
      (mutRows[i]'(by simpa using hi)).1.toActiveMutRow (mutRows[i]'(by simpa using hi)).2 :=
  List.getElem_map _

/-- Construct the `Telescoping.ActiveMutRow (MutExecPayload F) F` for a concrete mutable chip row. -/
def MutChip.toExecMutRow [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    Telescoping.ActiveMutRow (MutExecPayload F) F :=
  let a := row.assignment
  let payload : MutCallPayload F :=
    (chip.name,
     chip.inputs.map (MutWireValue.map a),
     chip.output.map (ArithExpr.denote a))
  let tInVal := match chip.tIn with | some v => a v | none => 0
  let tOutVal := match chip.tOut with | some e => e.denote a | none => 0
  { claim := ⟨.fnCall payload, tInVal, tOutVal⟩
    steps := (MutEvent.activeEvents a chip.events).map (activeEventToExecStep a) }

/-- Active mutable function call claims (excluding `<SLICE_INIT:w>`) emitted by a chip row. -/
def MutChip.activeFnMutCalls [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    List (Telescoping.CallClaim (MutCallPayload F) F) :=
  (MutEvent.activeEvents row.assignment chip.events).filterMap fun
    | .call send => send.callClaim? row.assignment
    | .ram _ | .sliceInit _ => none

/-- Active `<SLICE_INIT:w>` bus calls emitted by a chip row. -/
def MutChip.activeSliceInitCalls [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    List (Slice.SliceInitCall F) :=
  (chip.activeSliceInits row).map (·.toSliceInitCall row.assignment)

theorem MutChip.toExecMutRow_validTiming_and_ownTicks [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F} (compiled : compile program = .ok system)
    {c : MutChip F} (hmem : c ∈ system.chips) (hmut : c.isMutable = true)
    {row : Row F} (hsat : Satisfies c.constraints row.assignment) :
    (c.toExecMutRow row).ValidTiming ∧
    (c.toExecMutRow row).ownTicks = (c.toActiveMutRow row).ownTicks ∧
    (c.toExecMutRow row).ownTicks ≤ 1 + c.ramOps.length := by
  have hwf := (compile_wellFormed compiled hmem).1
  have hevInBounds : MutEvent.listInBounds c.numVars c.events = true := by
    simp only [MutChip.wellFormed, Bool.and_eq_true] at hwf
    exact hwf.2
  have hsame := (activeEvents_spec (a := row.assignment) hevInBounds).1
  obtain ⟨hvt, hown, _, _, _⟩ := compile_mutable_validTiming compiled hmem hmut hsat
  refine ⟨?_, ?_, ?_⟩
  · exact (validSteps_iff_of_sameTiming hsame).mp hvt
  · simp only [MutChip.toExecMutRow, MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign,
      Telescoping.ActiveMutRow.ownTicks]
    exact congrArg (1 + ·) (ramTick_length_eq_of_sameTiming hsame).symm
  · have hEq : (c.toExecMutRow row).ownTicks = (c.toActiveMutRow row).ownTicks := by
      simp only [MutChip.toExecMutRow, MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign,
        Telescoping.ActiveMutRow.ownTicks]
      exact congrArg (1 + ·) (ramTick_length_eq_of_sameTiming hsame).symm
    omega

/-- A concrete `<SLICE_INIT:w>` segment extracted by `Slice.sliceInit_segments_sound`. -/
structure SliceSegment (F : Type) where
  width : Nat
  len : Nat
  base : F
  tStart : F
  init : List F
  deriving Repr, DecidableEq

/-- Bus call emitted by a `SliceSegment`. -/
def SliceSegment.toSliceInitCall [NatCast F] [Add F] (seg : SliceSegment F) :
    Slice.SliceInitCall F :=
  { width := seg.width
    tStart := seg.tStart
    len := (seg.len : F)
    init := seg.init
    base := seg.base
    tOut := seg.tStart + (seg.len : F) }

/-- Allocation entries emitted by a `SliceSegment`. -/
def SliceSegment.toAllocs [NatCast F] [Add F] (seg : SliceSegment F) :
    List (OfflineRam.AllocEntry F) :=
  (List.range seg.len).map fun (k : Nat) =>
    { width := seg.width, addr := seg.base + (k : F) }

/-- RAM push tuples emitted by a `SliceSegment`. -/
def SliceSegment.toRamTuples [NatCast F] [Add F] (seg : SliceSegment F) :
    List (OfflineRam.RamTuple F) :=
  (List.range seg.len).map fun (k : Nat) =>
    (seg.width, seg.base + (k : F), seg.tStart + (k : F), seg.init)

/-- Leaf `Telescoping.ActiveMutRow (MutExecPayload F) F` for a `<SLICE_INIT:w>` segment:
with `1 ≤ seg.len`, `claim.tIn = tStart`, `claim.tOut = tStart + len`, `ownTicks = len`,
and `mutCalls = []`. -/
def SliceSegment.toActiveMutRow [Field F] (seg : SliceSegment F) :
    Telescoping.ActiveMutRow (MutExecPayload F) F :=
  { claim := sliceInitCallToExecClaim seg.toSliceInitCall
    steps := (List.range (seg.len - 1)).map fun (k : Nat) =>
      .ramTick (seg.tStart + ((k + 1 : Nat) : F)) }

theorem SliceSegment.validTiming [Field F] {seg : SliceSegment F} (hpos : 1 ≤ seg.len) :
    seg.toActiveMutRow.ValidTiming := by
  have go : ∀ (k : Nat) (base : F),
      Telescoping.ValidSteps (base + 1)
        ((List.range k).map fun (j : Nat) =>
          Telescoping.MutStep.ramTick (Msg := MutExecPayload F) (base + ((j + 1 : Nat) : F)))
        (base + ((k + 1 : Nat) : F)) := by
    intro k
    induction k with
    | zero => intro base; simp [Telescoping.ValidSteps]
    | succ m ih =>
        intro base
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Telescoping.ValidSteps, Nat.zero_add, Nat.cast_one, true_and]
        have hsub := ih (base + 1)
        have hmap :
            ((List.range m).map ((fun (j : Nat) =>
                Telescoping.MutStep.ramTick (Msg := MutExecPayload F) (base + ((j + 1 : Nat) : F))) ∘
                (· + 1))) =
            (List.range m).map (fun (j : Nat) =>
              Telescoping.MutStep.ramTick (Msg := MutExecPayload F) ((base + 1) + ((j + 1 : Nat) : F))) := by
          apply List.map_congr_left
          intro j _
          simp only [Function.comp_def, Telescoping.MutStep.ramTick.injEq]
          push_cast
          ring
        rw [hmap]
        have hfin : (base + 1) + ((m + 1 : Nat) : F) = base + ((m + 1 + 1 : Nat) : F) := by
          push_cast; ring
        rwa [hfin] at hsub
  have hlenEq : (seg.len - 1) + 1 = seg.len := by omega
  simpa [SliceSegment.toActiveMutRow, sliceInitCallToExecClaim, SliceSegment.toSliceInitCall,
    Telescoping.ActiveMutRow.ValidTiming, hlenEq] using go (seg.len - 1) seg.tStart

theorem SliceSegment.ownTicks_eq [Field F] {seg : SliceSegment F} (hpos : 1 ≤ seg.len) :
    seg.toActiveMutRow.ownTicks = seg.len := by
  have hfilt : (((List.range (seg.len - 1)).map fun (k : Nat) =>
      Telescoping.MutStep.ramTick (Msg := MutExecPayload F)
        (seg.tStart + ((k + 1 : Nat) : F))).filter Telescoping.MutStep.isRamTick) =
      (List.range (seg.len - 1)).map fun (k : Nat) =>
        Telescoping.MutStep.ramTick (Msg := MutExecPayload F)
          (seg.tStart + ((k + 1 : Nat) : F)) := by
    rw [List.filter_eq_self]
    intro s hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    rfl
  simp only [SliceSegment.toActiveMutRow, Telescoping.ActiveMutRow.ownTicks, hfilt,
    List.length_map, List.length_range]
  omega

theorem SliceSegment.mutCalls_nil [Field F] (seg : SliceSegment F) :
    seg.toActiveMutRow.mutCalls = [] := by
  simp only [SliceSegment.toActiveMutRow, Telescoping.ActiveMutRow.mutCalls, List.filterMap_map]
  have hfn : (Telescoping.MutStep.mutCall? ∘ fun (k : Nat) =>
      Telescoping.MutStep.ramTick (Msg := MutExecPayload F)
        (seg.tStart + ((k + 1 : Nat) : F))) = fun _ => none := rfl
  rw [hfn]
  induction List.range (seg.len - 1) with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- A single node in the unified execution tree: either an active mutable function row or a
`<SLICE_INIT:w>` leaf segment. -/
inductive ExecRow (F : Type) where
  | func (chip : MutChip F) (row : Row F)
  | slice (seg : SliceSegment F)
  deriving Repr

/-- Project an `ExecRow` to `Telescoping.ActiveMutRow (MutExecPayload F) F`. -/
def ExecRow.toActiveMutRow [Field F] [DecidableEq F] :
    ExecRow F → Telescoping.ActiveMutRow (MutExecPayload F) F
  | .func chip row => chip.toExecMutRow row
  | .slice seg => seg.toActiveMutRow

/-- Project a list of `ExecRow`s for `Telescoping`. -/
def activeExecRows [Field F] [DecidableEq F] (execRows : List (ExecRow F)) :
    List (Telescoping.ActiveMutRow (MutExecPayload F) F) :=
  execRows.map ExecRow.toActiveMutRow

@[simp] theorem activeExecRows_length [Field F] [DecidableEq F]
    (execRows : List (ExecRow F)) :
    (activeExecRows execRows).length = execRows.length :=
  List.length_map _

@[simp] theorem activeExecRows_getElem [Field F] [DecidableEq F]
    (execRows : List (ExecRow F)) (i : Nat) (hi : i < (activeExecRows execRows).length) :
    (activeExecRows execRows)[i] =
      (execRows[i]'(by simpa using hi)).toActiveMutRow :=
  List.getElem_map _

@[simp] theorem activeExecRows_getElem_fin [Field F] [DecidableEq F]
    (execRows : List (ExecRow F)) (i : Fin (activeExecRows execRows).length) :
    (activeExecRows execRows)[i] =
      (execRows[i.val]'(by simpa using i.isLt)).toActiveMutRow :=
  List.getElem_map _

/-- Chronological walk of active events collecting `(OfflineRam.RamEvent F, fieldCurTs)` pairs
for both single-cell RAM ops and child subtrees (mutable function calls and `<SLICE_INIT:w>` leaves). -/
def walkActiveEventPairsWith [Field F] (a : Var → F) :
    List (ActiveEvent F) →
    List (Nat → Nat × List (OfflineRam.RamEvent F × F)) →
    Nat → Nat × List (OfflineRam.RamEvent F × F)
  | [], _, cur => (cur, [])
  | .ram op :: rest, children, cur =>
      let (fin, restEvs) := walkActiveEventPairsWith a rest children (cur + 1)
      (fin, (op.toOfflineEvent a cur, op.curTs.denote a) :: restEvs)
  | .call _ :: rest, [], cur =>
      walkActiveEventPairsWith a rest [] cur
  | .call _ :: rest, childFn :: restFns, cur =>
      let (afterChild, childEvs) := childFn cur
      let (fin, restEvs) := walkActiveEventPairsWith a rest restFns afterChild
      (fin, childEvs ++ restEvs)
  | .sliceInit _ :: rest, [], cur =>
      walkActiveEventPairsWith a rest [] cur
  | .sliceInit _ :: rest, childFn :: restFns, cur =>
      let (afterChild, childEvs) := childFn cur
      let (fin, restEvs) := walkActiveEventPairsWith a rest restFns afterChild
      (fin, childEvs ++ restEvs)

/-- Pre-order walk of an execution `MutTree` producing `(endNat, List (RamEvent × fieldCurTs))`. -/
def walkExecTreeRamEventPairs [Field F] [DecidableEq F]
    (execRows : List (ExecRow F)) :
    Telescoping.MutTree (activeExecRows execRows) →
    Nat → Nat × List (OfflineRam.RamEvent F × F)
  | .node idx children, start =>
      match execRows[idx.val]'(by simpa using idx.isLt) with
      | .func chip row =>
          walkActiveEventPairsWith row.assignment (MutEvent.activeEvents row.assignment chip.events)
            (children.attach.map fun ⟨c, _⟩ => walkExecTreeRamEventPairs execRows c) (start + 1)
      | .slice seg =>
          (start + seg.len,
           (List.range seg.len).map fun (k : Nat) =>
             ({ width := seg.width
                addr := seg.base + (k : F)
                kind := .alloc
                prevTs := 0
                curTs := start + k
                oldVal := []
                newVal := seg.init },
              seg.tStart + (k : F)))

@[simp] theorem walkExecTreeRamEventPairs_node [Field F] [DecidableEq F]
    (execRows : List (ExecRow F))
    (idx : Fin (activeExecRows execRows).length)
    (children : List (Telescoping.MutTree (activeExecRows execRows))) (start : Nat) :
    walkExecTreeRamEventPairs execRows (.node idx children) start =
      match execRows[idx.val]'(by simpa using idx.isLt) with
      | .func chip row =>
          walkActiveEventPairsWith row.assignment (MutEvent.activeEvents row.assignment chip.events)
            (children.map (walkExecTreeRamEventPairs execRows)) (start + 1)
      | .slice seg =>
          (start + seg.len,
           (List.range seg.len).map fun (k : Nat) =>
             ({ width := seg.width
                addr := seg.base + (k : F)
                kind := .alloc
                prevTs := 0
                curTs := start + k
                oldVal := []
                newVal := seg.init },
              seg.tStart + (k : F))) := by
  simp [walkExecTreeRamEventPairs]

/-- Chronological walk of active events producing `OfflineRam.RamEvent F` directly. -/
def walkActiveEventsWith [Field F] (a : Var → F) :
    List (ActiveEvent F) →
    List (Nat → Nat × List (OfflineRam.RamEvent F)) →
    Nat → Nat × List (OfflineRam.RamEvent F)
  | [], _, cur => (cur, [])
  | .ram op :: rest, children, cur =>
      let (fin, restEvs) := walkActiveEventsWith a rest children (cur + 1)
      (fin, op.toOfflineEvent a cur :: restEvs)
  | .call _ :: rest, [], cur =>
      walkActiveEventsWith a rest [] cur
  | .call _ :: rest, childFn :: restFns, cur =>
      let (afterChild, childEvs) := childFn cur
      let (fin, restEvs) := walkActiveEventsWith a rest restFns afterChild
      (fin, childEvs ++ restEvs)
  | .sliceInit _ :: rest, [], cur =>
      walkActiveEventsWith a rest [] cur
  | .sliceInit _ :: rest, childFn :: restFns, cur =>
      let (afterChild, childEvs) := childFn cur
      let (fin, restEvs) := walkActiveEventsWith a rest restFns afterChild
      (fin, childEvs ++ restEvs)

/-- Pre-order walk of an execution `MutTree` producing `(endNat, List (OfflineRam.RamEvent F))`. -/
def walkExecTreeRamEvents [Field F] [DecidableEq F]
    (execRows : List (ExecRow F)) :
    Telescoping.MutTree (activeExecRows execRows) →
    Nat → Nat × List (OfflineRam.RamEvent F)
  | .node idx children, start =>
      match execRows[idx.val]'(by simpa using idx.isLt) with
      | .func chip row =>
          walkActiveEventsWith row.assignment (MutEvent.activeEvents row.assignment chip.events)
            (children.attach.map fun ⟨c, _⟩ => walkExecTreeRamEvents execRows c) (start + 1)
      | .slice seg =>
          (start + seg.len,
           Slice.segmentToOfflineRamEvents seg.width seg.len seg.base start seg.init)

@[simp] theorem walkExecTreeRamEvents_node [Field F] [DecidableEq F]
    (execRows : List (ExecRow F))
    (idx : Fin (activeExecRows execRows).length)
    (children : List (Telescoping.MutTree (activeExecRows execRows))) (start : Nat) :
    walkExecTreeRamEvents execRows (.node idx children) start =
      match execRows[idx.val]'(by simpa using idx.isLt) with
      | .func chip row =>
          walkActiveEventsWith row.assignment (MutEvent.activeEvents row.assignment chip.events)
            (children.map (walkExecTreeRamEvents execRows)) (start + 1)
      | .slice seg =>
          (start + seg.len,
           Slice.segmentToOfflineRamEvents seg.width seg.len seg.base start seg.init) := by
  simp [walkExecTreeRamEvents]

/-- Pre-order chronological `OfflineRam.RamEvent F` stream of an execution `MutTree` starting at `0`. -/
def execTreeRamEvents [Field F] [DecidableEq F]
    (execRows : List (ExecRow F))
    (t : Telescoping.MutTree (activeExecRows execRows)) :
    List (OfflineRam.RamEvent F) :=
  (walkExecTreeRamEvents execRows t 0).2

theorem walkActiveEventPairsWith_fst [Field F] (a : Var → F)
    (evs : List (ActiveEvent F))
    {childPairs : List (Nat → Nat × List (OfflineRam.RamEvent F × F))}
    {childEvs : List (Nat → Nat × List (OfflineRam.RamEvent F))}
    (hrel : List.Forall₂ (fun f g => ∀ k, (f k).1 = (g k).1 ∧ (f k).2.map Prod.fst = (g k).2)
      childPairs childEvs)
    (cur : Nat) :
    (walkActiveEventPairsWith a evs childPairs cur).1 =
      (walkActiveEventsWith a evs childEvs cur).1 ∧
    (walkActiveEventPairsWith a evs childPairs cur).2.map Prod.fst =
      (walkActiveEventsWith a evs childEvs cur).2 := by
  induction evs generalizing childPairs childEvs cur with
  | nil => simp [walkActiveEventPairsWith, walkActiveEventsWith]
  | cons ev rest ih =>
      cases ev with
      | ram op =>
          obtain ⟨h1, h2⟩ := ih hrel (cur + 1)
          simp [walkActiveEventPairsWith, walkActiveEventsWith, h1, h2]
      | call _ | sliceInit _ =>
          cases hrel with
          | nil => exact ih .nil cur
          | @cons f g fs gs hd tl =>
              obtain ⟨hc1, hc2⟩ := hd cur
              obtain ⟨hr1, hr2⟩ := ih tl (g cur).1
              simp only [walkActiveEventPairsWith, walkActiveEventsWith, hc1, List.map_append,
                hc2, hr1, hr2, and_self]

theorem walkExecTreeRamEventPairs_fst [Field F] [DecidableEq F]
    (execRows : List (ExecRow F))
    (t : Telescoping.MutTree (activeExecRows execRows)) (start : Nat) :
    (walkExecTreeRamEventPairs execRows t start).1 = (walkExecTreeRamEvents execRows t start).1 ∧
    (walkExecTreeRamEventPairs execRows t start).2.map Prod.fst =
      (walkExecTreeRamEvents execRows t start).2 := by
  match t with
  | .node idx children =>
      simp only [walkExecTreeRamEventPairs_node, walkExecTreeRamEvents_node]
      cases hrow : execRows[idx.val]'(by simpa using idx.isLt) with
      | func chip row =>
          have hrel : List.Forall₂
              (fun f g => ∀ k, (f k).1 = (g k).1 ∧ (f k).2.map Prod.fst = (g k).2)
              (children.map (walkExecTreeRamEventPairs execRows))
              (children.map (walkExecTreeRamEvents execRows)) := by
            have go : ∀ cs : List (Telescoping.MutTree (activeExecRows execRows)),
                (∀ c ∈ cs, ∀ k,
                  (walkExecTreeRamEventPairs execRows c k).1 =
                    (walkExecTreeRamEvents execRows c k).1 ∧
                  (walkExecTreeRamEventPairs execRows c k).2.map Prod.fst =
                    (walkExecTreeRamEvents execRows c k).2) →
                List.Forall₂
                  (fun f g => ∀ k, (f k).1 = (g k).1 ∧ (f k).2.map Prod.fst = (g k).2)
                  (cs.map (walkExecTreeRamEventPairs execRows))
                  (cs.map (walkExecTreeRamEvents execRows)) := by
              intro cs hcs
              induction cs with
              | nil => exact .nil
              | cons c rest ih =>
                  exact .cons (hcs c List.mem_cons_self)
                    (ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)))
            exact go children (fun c _ k => walkExecTreeRamEventPairs_fst execRows c k)
          exact walkActiveEventPairsWith_fst _ _ hrel _
      | slice seg =>
          simp [Slice.segmentToOfflineRamEvents, List.map_map, Function.comp_def]
termination_by t

/-- Project a `(RamEvent, fieldCurTs)` pair into its raw field-timestamped tuple
`(width, addr, kind, prevTs, fieldCurTs, oldVal, newVal)`. -/
def RamEventPair.toRawTuple (p : OfflineRam.RamEvent F × F) :
    Nat × F × OfflineRam.RamOpKind × F × F × List F × List F :=
  (p.1.width, p.1.addr, p.1.kind, p.1.prevTs, p.2, p.1.oldVal, p.1.newVal)

/-- Project an `OfflineRam.RamEvent F` into its field-timestamped tuple using `(e.curTs : F)`. -/
def offlineEventToFieldTuple [NatCast F] (e : OfflineRam.RamEvent F) :
    Nat × F × OfflineRam.RamOpKind × F × F × List F × List F :=
  (e.width, e.addr, e.kind, e.prevTs, (e.curTs : F), e.oldVal, e.newVal)

/-- Project an evaluated `RamOpEval F` into the same field-timestamped tuple format. -/
def RamOpEval.toFieldTuple (ev : RamOpEval F) :
    Nat × F × OfflineRam.RamOpKind × F × F × List F × List F :=
  (ev.width, ev.address, ev.kind.toOffline, ev.prevTs, ev.curTs,
    ev.oldValue.words, ev.newValue.words)

/-- Project a raw `<SLICE_INIT:w>` RAM push tuple into the same field-timestamped tuple format. -/
def sliceRamTupleToFieldTuple [Zero F] (t : OfflineRam.RamTuple F) :
    Nat × F × OfflineRam.RamOpKind × F × F × List F × List F :=
  (t.1, t.2.1, .alloc, 0, t.2.2.1, [], t.2.2.2)

/-- Raw field-timestamped RAM event tuples produced by a single `ExecRow`. -/
def ExecRow.rawRamTuples [Field F] [DecidableEq F] :
    ExecRow F → List (Nat × F × OfflineRam.RamOpKind × F × F × List F × List F)
  | .func chip row => (chip.activeRamOps row).map fun op => (op.eval row.assignment).toFieldTuple
  | .slice seg => seg.toRamTuples.map sliceRamTupleToFieldTuple

/-- Origin metadata for a `(RamEvent, fieldCurTs)` pair in an execution tree walk:
either it came from an active `RamOp` of a `.fn` row, or it came from a `.slice` leaf segment. -/
private def PairOrigin [Field F] [DecidableEq F] (execRows : List (ExecRow F))
    (pair : OfflineRam.RamEvent F × F) : Prop :=
  (∃ chip row, ExecRow.func chip row ∈ execRows ∧ ∃ op ∈ chip.activeRamOps row,
    pair = (op.toOfflineEvent row.assignment pair.1.curTs, op.curTs.denote row.assignment)) ∨
  (∃ seg, ExecRow.slice seg ∈ execRows ∧ pair.1.kind = .alloc ∧
    pair.1.newVal = seg.init ∧ pair.1.width = seg.width)

/-- Full specification of walking an execution subtree starting at natural timestamp `start`. -/
private def ExecTreeWalkSpec [Field F] [DecidableEq F]
    (execRows : List (ExecRow F))
    (t : Telescoping.MutTree (activeExecRows execRows)) : Prop :=
  ∀ start : Nat, ((activeExecRows execRows)[t.rootIdx]).claim.tIn = (start : F) →
    let res := walkExecTreeRamEventPairs execRows t start
    res.1 = start + t.totalOwnTicks ∧
    ((activeExecRows execRows)[t.rootIdx]).claim.tOut = (res.1 : F) ∧
    (∀ pair ∈ res.2, start ≤ pair.1.curTs ∧ pair.1.curTs < res.1 ∧
      pair.2 = (pair.1.curTs : F)) ∧
    (∀ chip row, execRows[t.rootIdx.val]'(by simpa using t.rootIdx.isLt) = .func chip row →
      ∀ pair ∈ res.2, start + 1 ≤ pair.1.curTs) ∧
    (res.2.map fun p => p.1.curTs).Pairwise (· < ·) ∧
    (res.2.map RamEventPair.toRawTuple).Perm
      (t.indices.flatMap fun i => (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) ∧
    (∀ pair ∈ res.2, PairOrigin execRows pair)

private theorem walkActiveEventPairs_spec [Field F] [DecidableEq F]
    {execRows : List (ExecRow F)} {chip : MutChip F} {row : Row F}
    (hfnMem : ExecRow.func chip row ∈ execRows)
    (evs : List (ActiveEvent F))
    (htim : ∀ s, ActiveEvent.call s ∈ evs → s.timing.isSome = true)
    (hsubRam : ∀ op, ActiveEvent.ram op ∈ evs → op ∈ chip.activeRamOps row)
    (children : List (Telescoping.MutTree (activeExecRows execRows)))
    (cur : Nat) (finF : F)
    (hmatch : children.map (fun c => ((activeExecRows execRows)[c.rootIdx]).claim) =
      activeEventExecClaims row.assignment evs)
    (hchildSpec : ∀ c ∈ children, ExecTreeWalkSpec execRows c)
    (hsteps : Telescoping.ValidSteps (cur : F)
      (evs.map (activeEventToExecStep row.assignment)) finF) :
    let res := walkActiveEventPairsWith row.assignment evs
      (children.map (walkExecTreeRamEventPairs execRows)) cur
    res.1 = cur + ((evs.map (activeEventToExecStep row.assignment)).filter
        Telescoping.MutStep.isRamTick).length +
        (children.map Telescoping.MutTree.totalOwnTicks).sum ∧
    finF = (res.1 : F) ∧
    (∀ pair ∈ res.2, cur ≤ pair.1.curTs ∧ pair.1.curTs < res.1 ∧
      pair.2 = (pair.1.curTs : F)) ∧
    (res.2.map fun p => p.1.curTs).Pairwise (· < ·) ∧
    (res.2.map RamEventPair.toRawTuple).Perm
      ((evs.filterMap fun | .ram op => some ((op.eval row.assignment).toFieldTuple)
                          | .call _ | .sliceInit _ => none) ++
        children.flatMap fun c => c.indices.flatMap fun i =>
          (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) ∧
    (∀ pair ∈ res.2, PairOrigin execRows pair) := by
  induction evs generalizing children cur with
  | nil =>
      simp only [activeEventExecClaims, List.filterMap_nil] at hmatch
      have hnil : children = [] := List.map_eq_nil_iff.mp hmatch
      subst hnil
      simp only [List.map_nil, Telescoping.ValidSteps] at hsteps
      simp [walkActiveEventPairsWith, hsteps]
  | cons ev rest ih =>
      have htimRest : ∀ s, ActiveEvent.call s ∈ rest → s.timing.isSome = true :=
        fun s hs => htim s (List.mem_cons_of_mem _ hs)
      have hsubRest : ∀ op, ActiveEvent.ram op ∈ rest → op ∈ chip.activeRamOps row :=
        fun op hop => hsubRam op (List.mem_cons_of_mem _ hop)
      cases ev with
      | ram op =>
          simp only [List.map_cons, activeEventToExecStep, Telescoping.ValidSteps] at hsteps
          rcases hsteps with ⟨hts, hrest⟩
          have hrest' : Telescoping.ValidSteps ((cur + 1 : Nat) : F)
              (rest.map (activeEventToExecStep row.assignment)) finF := by
            simpa [Nat.cast_add, Nat.cast_one] using hrest
          have hmatch' : children.map (fun c => ((activeExecRows execRows)[c.rootIdx]).claim) =
              activeEventExecClaims row.assignment rest := by
            simpa [activeEventExecClaims] using hmatch
          have hih := ih htimRest hsubRest children (cur + 1) hmatch' hchildSpec hrest'
          rcases hih with ⟨hfin, hfinF, hpairs, hpw, hperm, horig⟩
          simp only [walkActiveEventPairsWith, List.map_cons, activeEventToExecStep,
            List.filter_cons, Telescoping.MutStep.isRamTick, ↓reduceIte, List.length_cons,
            List.filterMap_cons, List.cons_append]
          refine ⟨by omega, hfinF, ?_, ?_, ?_, ?_⟩
          · intro pair hpair
            rcases List.mem_cons.mp hpair with rfl | hpair'
            · exact ⟨le_rfl, by simp [RamOp.toOfflineEvent]; omega, hts⟩
            · have ⟨hlo, hhi, hval⟩ := hpairs pair hpair'
              exact ⟨by omega, hhi, hval⟩
          · rw [List.pairwise_cons]
            refine ⟨?_, hpw⟩
            intro t ht
            obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp ht
            have ⟨hlo, _, _⟩ := hpairs pair hpair
            simp [RamOp.toOfflineEvent]; omega
          · have hhead : RamEventPair.toRawTuple
                (op.toOfflineEvent row.assignment cur, op.curTs.denote row.assignment) =
                (op.eval row.assignment).toFieldTuple := rfl
            rw [hhead]
            exact hperm.cons _
          · intro pair hpair
            rcases List.mem_cons.mp hpair with rfl | hpair'
            · exact Or.inl ⟨chip, row, hfnMem, op, hsubRam op List.mem_cons_self, rfl⟩
            · exact horig pair hpair'
      | call send =>
          have hsome := htim send List.mem_cons_self
          cases ht : send.timing with
          | none => simp [ht] at hsome
          | some pairTim =>
              have hcc : send.execCallClaim? row.assignment =
                  some ⟨.fnCall (send.message row.assignment).payload,
                    pairTim.1.denote row.assignment, row.assignment pairTim.2⟩ := by
                simp [MutSend.execCallClaim?, liftFnCallClaim, MutSend.callClaim?,
                  MutMessage.callClaim?, MutSend.message, ht]
              simp only [List.map_cons, activeEventToExecStep, hcc,
                Telescoping.ValidSteps] at hsteps
              rcases hsteps with ⟨hIn, hrest⟩
              cases children with
              | nil => simp [activeEventExecClaims, hcc] at hmatch
              | cons child restChildren =>
                  simp only [List.map_cons, activeEventExecClaims, List.filterMap_cons,
                    hcc, List.cons.injEq] at hmatch
                  rcases hmatch with ⟨hclaim, hmatchRest⟩
                  have hcIn : ((activeExecRows execRows)[child.rootIdx]).claim.tIn = (cur : F) := by
                    rw [hclaim]; exact hIn
                  have hcSpec := hchildSpec child List.mem_cons_self cur hcIn
                  rcases hcSpec with ⟨hAft, hcOut, hcPairs, _, hcPw, hcPerm, hcOrig⟩
                  have hcOut' : row.assignment pairTim.2 =
                      ((walkExecTreeRamEventPairs execRows child cur).1 : F) := by
                    have h1 : ((activeExecRows execRows)[child.rootIdx]).claim.tOut =
                        row.assignment pairTim.2 := congrArg Telescoping.CallClaim.tOut hclaim
                    exact h1.symm.trans hcOut
                  have hrest' : Telescoping.ValidSteps
                      ((walkExecTreeRamEventPairs execRows child cur).1 : F)
                      (rest.map (activeEventToExecStep row.assignment)) finF := by
                    rwa [← hcOut']
                  have hrestSpec := ih htimRest hsubRest restChildren
                    (walkExecTreeRamEventPairs execRows child cur).1 hmatchRest
                    (fun d hd => hchildSpec d (List.mem_cons_of_mem _ hd)) hrest'
                  rcases hrestSpec with ⟨hfin, hfinF, hrPairs, hrPw, hrPerm, hrOrig⟩
                  have hAftPos : cur < (walkExecTreeRamEventPairs execRows child cur).1 := by
                    cases child with
                    | node cIdx cKids =>
                        have := ((activeExecRows execRows)[cIdx]).ownTicks_pos
                        simp only [Telescoping.MutTree.totalOwnTicks_node] at hAft
                        omega
                  simp only [walkActiveEventPairsWith, List.map_cons, activeEventToExecStep, hcc,
                    List.filter_cons, Telescoping.MutStep.isRamTick, Bool.false_eq_true, ↓reduceIte,
                    List.sum_cons, List.filterMap_cons, List.flatMap_cons]
                  refine ⟨by omega, hfinF, ?_, ?_, ?_, ?_⟩
                  · intro pair hpair
                    rcases List.mem_append.mp hpair with hp | hp
                    · have ⟨hlo, hhi, hval⟩ := hcPairs pair hp
                      exact ⟨hlo, by omega, hval⟩
                    · have ⟨hlo, hhi, hval⟩ := hrPairs pair hp
                      exact ⟨by omega, hhi, hval⟩
                  · rw [List.map_append, List.pairwise_append]
                    refine ⟨hcPw, hrPw, fun a ha b hb => ?_⟩
                    obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
                    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hb
                    have ⟨_, haHi, _⟩ := hcPairs pa hpa
                    have ⟨hbLo, _, _⟩ := hrPairs pb hpb
                    omega
                  · rw [List.map_append]
                    have h1 := hcPerm.append hrPerm
                    have h2 :
                        List.Perm
                          ((child.indices.flatMap fun i =>
                              (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) ++
                            ((rest.filterMap fun
                                | .ram op => some ((op.eval row.assignment).toFieldTuple)
                                | .call _ | .sliceInit _ => none) ++
                              restChildren.flatMap fun d => d.indices.flatMap fun i =>
                                (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples))
                          ((rest.filterMap fun
                              | .ram op => some ((op.eval row.assignment).toFieldTuple)
                              | .call _ | .sliceInit _ => none) ++
                            ((child.indices.flatMap fun i =>
                                (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) ++
                              restChildren.flatMap fun d => d.indices.flatMap fun i =>
                                (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples)) := by
                      rw [← List.append_assoc, ← List.append_assoc]
                      exact List.perm_append_comm.append_right _
                    exact h1.trans h2
                  · intro pair hpair
                    rcases List.mem_append.mp hpair with hp | hp
                    · exact hcOrig pair hp
                    · exact hrOrig pair hp
      | sliceInit op =>
          simp only [List.map_cons, activeEventToExecStep, Telescoping.ValidSteps] at hsteps
          rcases hsteps with ⟨hIn, hrest⟩
          cases children with
          | nil => simp [activeEventExecClaims] at hmatch
          | cons child restChildren =>
              simp only [List.map_cons, activeEventExecClaims, List.filterMap_cons,
                List.cons.injEq] at hmatch
              rcases hmatch with ⟨hclaim, hmatchRest⟩
              have hcIn : ((activeExecRows execRows)[child.rootIdx]).claim.tIn = (cur : F) := by
                rw [hclaim]; exact hIn
              have hcSpec := hchildSpec child List.mem_cons_self cur hcIn
              rcases hcSpec with ⟨hAft, hcOut, hcPairs, _, hcPw, hcPerm, hcOrig⟩
              have hcOut' : (op.execCallClaim row.assignment).tOut =
                  ((walkExecTreeRamEventPairs execRows child cur).1 : F) := by
                have h1 : ((activeExecRows execRows)[child.rootIdx]).claim.tOut =
                    (op.execCallClaim row.assignment).tOut :=
                  congrArg Telescoping.CallClaim.tOut hclaim
                exact h1.symm.trans hcOut
              have hrest' : Telescoping.ValidSteps
                  ((walkExecTreeRamEventPairs execRows child cur).1 : F)
                  (rest.map (activeEventToExecStep row.assignment)) finF := by
                rwa [← hcOut']
              have hrestSpec := ih htimRest hsubRest restChildren
                (walkExecTreeRamEventPairs execRows child cur).1 hmatchRest
                (fun d hd => hchildSpec d (List.mem_cons_of_mem _ hd)) hrest'
              rcases hrestSpec with ⟨hfin, hfinF, hrPairs, hrPw, hrPerm, hrOrig⟩
              have hAftPos : cur < (walkExecTreeRamEventPairs execRows child cur).1 := by
                cases child with
                | node cIdx cKids =>
                    have := ((activeExecRows execRows)[cIdx]).ownTicks_pos
                    simp only [Telescoping.MutTree.totalOwnTicks_node] at hAft
                    omega
              simp only [walkActiveEventPairsWith, List.map_cons, activeEventToExecStep,
                List.filter_cons, Telescoping.MutStep.isRamTick, Bool.false_eq_true, ↓reduceIte,
                List.sum_cons, List.filterMap_cons, List.flatMap_cons]
              refine ⟨by omega, hfinF, ?_, ?_, ?_, ?_⟩
              · intro pair hpair
                rcases List.mem_append.mp hpair with hp | hp
                · have ⟨hlo, hhi, hval⟩ := hcPairs pair hp
                  exact ⟨hlo, by omega, hval⟩
                · have ⟨hlo, hhi, hval⟩ := hrPairs pair hp
                  exact ⟨by omega, hhi, hval⟩
              · rw [List.map_append, List.pairwise_append]
                refine ⟨hcPw, hrPw, fun a ha b hb => ?_⟩
                obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
                obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hb
                have ⟨_, haHi, _⟩ := hcPairs pa hpa
                have ⟨hbLo, _, _⟩ := hrPairs pb hpb
                omega
              · rw [List.map_append]
                have h1 := hcPerm.append hrPerm
                have h2 :
                    List.Perm
                      ((child.indices.flatMap fun i =>
                          (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) ++
                        ((rest.filterMap fun
                            | .ram op => some ((op.eval row.assignment).toFieldTuple)
                            | .call _ | .sliceInit _ => none) ++
                          restChildren.flatMap fun d => d.indices.flatMap fun i =>
                            (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples))
                      ((rest.filterMap fun
                          | .ram op => some ((op.eval row.assignment).toFieldTuple)
                          | .call _ | .sliceInit _ => none) ++
                        ((child.indices.flatMap fun i =>
                            (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) ++
                          restChildren.flatMap fun d => d.indices.flatMap fun i =>
                            (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples)) := by
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.perm_append_comm.append_right _
                exact h1.trans h2
              · intro pair hpair
                rcases List.mem_append.mp hpair with hp | hp
                · exact hcOrig pair hp
                · exact hrOrig pair hp

private theorem walkExecTreeRamEventPairs_spec [Field F] [DecidableEq F]
    {execRows : List (ExecRow F)}
    (hwfRows : ∀ r ∈ execRows,
      match r with
      | .func chip _ => chip.wellFormed = true
      | .slice seg => 1 ≤ seg.len)
    (htiming : ∀ r ∈ activeExecRows execRows, r.ValidTiming)
    (t : Telescoping.MutTree (activeExecRows execRows))
    (htWf : t.WellFormed) :
    ExecTreeWalkSpec execRows t := by
  match t with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at htWf
      rcases htWf with ⟨hmatch, hchildrenWf⟩
      have hchildRec : ∀ c ∈ children, ExecTreeWalkSpec execRows c :=
        fun c hc => walkExecTreeRamEventPairs_spec hwfRows htiming c (hchildrenWf c hc)
      intro start hstart
      simp only [Telescoping.MutTree.rootIdx] at hstart ⊢
      have hrowMem : execRows[idx.val]'(by simpa using idx.isLt) ∈ execRows :=
        List.getElem_mem (by simpa using idx.isLt)
      have hrowWf := hwfRows _ hrowMem
      have hrowTim := htiming ((activeExecRows execRows)[idx]) (List.getElem_mem idx.isLt)
      cases hrow : execRows[idx.val]'(by simpa using idx.isLt) with
      | func chip row =>
          rw [hrow] at hrowMem hrowWf
          have hevInBounds : MutEvent.listInBounds chip.numVars chip.events = true := by
            simp only [MutChip.wellFormed, Bool.and_eq_true] at hrowWf
            exact hrowWf.2
          obtain ⟨_, hcallTim, _, _, hramFilter, _⟩ :=
            activeEvents_spec (a := row.assignment) hevInBounds
          have hmatchEvs :
              children.map (fun c => ((activeExecRows execRows)[c.rootIdx]).claim) =
              activeEventExecClaims row.assignment (MutEvent.activeEvents row.assignment chip.events) := by
            rw [hmatch]
            have hstepsEq : ((activeExecRows execRows)[idx]).steps =
                (MutEvent.activeEvents row.assignment chip.events).map
                  (activeEventToExecStep row.assignment) := by
              simp [hrow, ExecRow.toActiveMutRow, MutChip.toExecMutRow]
            rw [Telescoping.ActiveMutRow.mutCalls, hstepsEq,
              activeEventExecClaims_eq_steps _ _ (fun s hs => (hcallTim s hs).1)]
          have hsteps : Telescoping.ValidSteps ((start + 1 : Nat) : F)
              ((MutEvent.activeEvents row.assignment chip.events).map
                (activeEventToExecStep row.assignment))
              ((activeExecRows execRows)[idx]).claim.tOut := by
            have hvt : Telescoping.ValidSteps
                (((activeExecRows execRows)[idx]).claim.tIn + 1)
                ((activeExecRows execRows)[idx]).steps
                ((activeExecRows execRows)[idx]).claim.tOut := hrowTim
            have hstepsEq : ((activeExecRows execRows)[idx]).steps =
                (MutEvent.activeEvents row.assignment chip.events).map
                  (activeEventToExecStep row.assignment) := by
              simp [hrow, ExecRow.toActiveMutRow, MutChip.toExecMutRow]
            rw [hstepsEq, hstart] at hvt
            simpa [Nat.cast_add, Nat.cast_one] using hvt
          have hsubRam : ∀ op, ActiveEvent.ram op ∈ MutEvent.activeEvents row.assignment chip.events →
              op ∈ chip.activeRamOps row := by
            intro op hop
            change op ∈ MutEvent.activeRamOps row.assignment chip.events
            rw [← hramFilter]
            exact List.mem_filterMap.mpr ⟨.ram op, hop, rfl⟩
          have hwalk := walkActiveEventPairs_spec hrowMem
            (MutEvent.activeEvents row.assignment chip.events)
            (fun s hs => (hcallTim s hs).1) hsubRam children (start + 1)
            ((activeExecRows execRows)[idx]).claim.tOut hmatchEvs hchildRec hsteps
          rcases hwalk with ⟨hfin, hfinF, hpairs, hpw, hperm, horig⟩
          have hownEq : ((activeExecRows execRows)[idx]).ownTicks =
              1 + (((MutEvent.activeEvents row.assignment chip.events).map
                (activeEventToExecStep row.assignment)).filter
                  Telescoping.MutStep.isRamTick).length := by
            simp [hrow, ExecRow.toActiveMutRow, MutChip.toExecMutRow,
              Telescoping.ActiveMutRow.ownTicks]
          have hheadMap :
              ((MutEvent.activeEvents row.assignment chip.events).filterMap
                fun | .ram op => some ((op.eval row.assignment).toFieldTuple)
                    | .call _ | .sliceInit _ => none) =
              (ExecRow.func chip row).rawRamTuples := by
            have hcomp :
                (MutEvent.activeEvents row.assignment chip.events).filterMap
                  (fun | .ram op => some ((op.eval row.assignment).toFieldTuple)
                       | .call _ | .sliceInit _ => none) =
                ((MutEvent.activeEvents row.assignment chip.events).filterMap
                  (fun | .ram op => some op | .call _ | .sliceInit _ => none)).map
                  (fun op => (op.eval row.assignment).toFieldTuple) := by
              induction (MutEvent.activeEvents row.assignment chip.events) with
              | nil => rfl
              | cons ev rest ih => cases ev <;> simp [ih]
            rw [hcomp, hramFilter]
            rfl
          simp only [walkExecTreeRamEventPairs_node, hrow, Telescoping.MutTree.totalOwnTicks_node,
            Telescoping.MutTree.indices_node, List.flatMap_cons, List.flatMap_assoc]
          refine ⟨by omega, hfinF, fun pair hp => ?_, fun _ _ _ pair hp => (hpairs pair hp).1,
            hpw, ?_, horig⟩
          · have ⟨hlo, hhi, hval⟩ := hpairs pair hp
            exact ⟨by omega, hhi, hval⟩
          · rw [← hheadMap]
            simpa only [hrow] using hperm
      | slice seg =>
          rw [hrow] at hrowMem hrowWf
          have hmutNil : ((activeExecRows execRows)[idx]).mutCalls = [] := by
            simp [hrow, ExecRow.toActiveMutRow, SliceSegment.mutCalls_nil]
          rw [hmutNil] at hmatch
          have hkidsNil : children = [] := List.map_eq_nil_iff.mp hmatch
          subst hkidsNil
          have htStartEq : seg.tStart = (start : F) := by
            simpa [hrow, ExecRow.toActiveMutRow, SliceSegment.toActiveMutRow,
              sliceInitCallToExecClaim, SliceSegment.toSliceInitCall] using hstart
          have hownEq : ((activeExecRows execRows)[idx]).ownTicks = seg.len := by
            simpa [hrow, ExecRow.toActiveMutRow] using SliceSegment.ownTicks_eq hrowWf
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [walkExecTreeRamEventPairs_node, hrow, Telescoping.MutTree.totalOwnTicks_node,
              ExecRow.toActiveMutRow, SliceSegment.ownTicks_eq hrowWf]
          · simp [walkExecTreeRamEventPairs_node, hrow, ExecRow.toActiveMutRow,
              SliceSegment.toActiveMutRow, sliceInitCallToExecClaim, SliceSegment.toSliceInitCall,
              htStartEq, Nat.cast_add]
          · intro pair hpair
            simp only [walkExecTreeRamEventPairs_node, hrow] at hpair ⊢
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpair
            rw [List.mem_range] at hk
            refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
            simp [htStartEq, Nat.cast_add]
          · intro _ _ h
            cases h
          · simp only [walkExecTreeRamEventPairs_node, hrow, List.map_map]
            have hfn : ((fun p : OfflineRam.RamEvent F × F => p.1.curTs) ∘ fun (k : Nat) =>
                (({ width := seg.width, addr := seg.base + (k : F), kind := .alloc,
                    prevTs := 0, curTs := start + k, oldVal := [], newVal := seg.init } :
                    OfflineRam.RamEvent F), seg.tStart + (k : F))) = (fun k => start + k) := rfl
            rw [hfn, List.pairwise_map]
            exact List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h start
          · simp only [walkExecTreeRamEventPairs_node, hrow, Telescoping.MutTree.indices_node,
              List.flatMap_nil, List.flatMap_cons, List.append_nil,
              ExecRow.rawRamTuples, SliceSegment.toRamTuples,
              List.map_map, Function.comp_def, RamEventPair.toRawTuple, sliceRamTupleToFieldTuple]
            exact List.Perm.refl _
          · intro pair hpair
            simp only [walkExecTreeRamEventPairs_node, hrow] at hpair
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hpair
            exact Or.inr ⟨seg, hrowMem, rfl, rfl, rfl⟩
termination_by t

/-- Splitting `walkActiveEventsWith` across appended active event lists `e₁ ++ e₂`. -/
theorem walkActiveEventsWith_append [Field F] (a : Var → F)
    (e₁ e₂ : List (ActiveEvent F))
    (children : List (Nat → Nat × List (OfflineRam.RamEvent F)))
    (hlen : countActiveChildEvents e₁ ≤ children.length) (cur : Nat) :
    let k := countActiveChildEvents e₁
    let r₁ := walkActiveEventsWith a e₁ (children.take k) cur
    let r₂ := walkActiveEventsWith a e₂ (children.drop k) r₁.1
    walkActiveEventsWith a (e₁ ++ e₂) children cur = (r₂.1, r₁.2 ++ r₂.2) := by
  induction e₁ generalizing children cur with
  | nil => simp [walkActiveEventsWith]
  | cons ev rest ih =>
      cases ev with
      | ram op =>
          have hle : countActiveChildEvents rest ≤ children.length := by
            simpa [countActiveChildEvents] using hlen
          have hsub := ih children hle (cur + 1)
          simp only [List.cons_append, walkActiveEventsWith, countActiveChildEvents,
            List.filter_cons, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
          rw [hsub]
      | call send =>
          cases children with
          | nil => simp [countActiveChildEvents] at hlen
          | cons f fs =>
              have hle : countActiveChildEvents rest ≤ fs.length := by
                simp only [countActiveChildEvents, List.filter_cons, ↓reduceIte,
                  List.length_cons] at hlen ⊢
                omega
              have hsub := ih fs hle (f cur).1
              have hk : countActiveChildEvents (ActiveEvent.call send :: rest) =
                  countActiveChildEvents rest + 1 := by
                simp [countActiveChildEvents]
              simp only [List.cons_append, walkActiveEventsWith, hk,
                List.take_succ_cons, List.drop_succ_cons]
              rw [hsub]
              simp [List.append_assoc]
      | sliceInit op =>
          cases children with
          | nil => simp [countActiveChildEvents] at hlen
          | cons f fs =>
              have hle : countActiveChildEvents rest ≤ fs.length := by
                simp only [countActiveChildEvents, List.filter_cons, ↓reduceIte,
                  List.length_cons] at hlen ⊢
                omega
              have hsub := ih fs hle (f cur).1
              have hk : countActiveChildEvents (ActiveEvent.sliceInit op :: rest) =
                  countActiveChildEvents rest + 1 := by
                simp [countActiveChildEvents]
              simp only [List.cons_append, walkActiveEventsWith, hk,
                List.take_succ_cons, List.drop_succ_cons]
              rw [hsub]
              simp [List.append_assoc]

/-! ## 3. Tree-Free Unordered Bus Ledgers (Function Calls, `<SLICE_INIT:w>`, ALLOC, RAM) -/

/-- All active RAM operations across `mutRows`, evaluated in unordered table order. -/
def activeRamOpsEval [Field F] [DecidableEq F] (mutRows : List (MutChip F × Row F)) :
    List (RamOpEval F) :=
  mutRows.flatMap fun p => (p.1.activeRamOps p.2).map (·.eval p.2.assignment)

/-- For compiled mutable chips, `activeRamOpsEval` equals filtering each chip's flat `c.ramOps`
by `op.enable = 1`. -/
theorem activeRamOpsEval_eq_filter_ramOps [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F} (compiled : compile program = .ok system)
    {mutRows : List (MutChip F × Row F)}
    (hvalid : ∀ p ∈ mutRows, p.1 ∈ system.chips ∧ p.1.isMutable = true ∧
      Satisfies p.1.constraints p.2.assignment) :
    activeRamOpsEval mutRows =
      mutRows.flatMap fun p =>
        (p.1.ramOps.filter (fun op => decide (op.enable.denote p.2.assignment = 1))).map
          (·.eval p.2.assignment) := by
  unfold activeRamOpsEval
  apply List.flatMap_congr
  intro p hp
  obtain ⟨hmem, hmut, hsat⟩ := hvalid p hp
  have heq := (compile_mutable_validTiming compiled hmem hmut hsat).2.2.2.1
  simp [MutChip.activeRamOps, heq]

/-- All `<SLICE_INIT:w>` calls provided by `isStart = 1` rows across `sliceInitTables`. -/
def allSliceInitProvidedCalls [Field F] [DecidableEq F]
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F))) :
    List (Slice.SliceInitCall F) :=
  sliceInitTables.flatMap fun t => Slice.sliceInitCalls t.1 t.2

/-- All `<SLICE_INIT:w>` calls demanded by active `.sliceInit` operations across `mutRows`. -/
def allSliceInitDemandedCalls [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) :
    List (Slice.SliceInitCall F) :=
  mutRows.flatMap fun p => p.1.activeSliceInitCalls p.2

/-- All `ALLOC` bus entries emitted by active rows across `sliceInitTables`. -/
def allSliceInitAllocs [Field F] [DecidableEq F]
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F))) :
    List (OfflineRam.AllocEntry F) :=
  sliceInitTables.flatMap fun t => Slice.sliceInitAllocs t.1 t.2

/-- All `RAM` bus push tuples emitted by active rows across `sliceInitTables`. -/
def allSliceInitRamEvents [Field F] [DecidableEq F]
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F))) :
    List (OfflineRam.RamTuple F) :=
  sliceInitTables.flatMap fun t => Slice.sliceInitRamEvents t.1 t.2

/-- Exact multiset balance on the mutable function `CALL` bus (excluding `<SLICE_INIT:w>` calls). -/
def fnMutCallBalanced [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (rootClaim : Telescoping.CallClaim (MutCallPayload F) F) : Prop :=
  (mutRows.map fun p => (p.1.toActiveMutRow p.2).claim).Perm
    (rootClaim :: mutRows.flatMap fun p => p.1.activeFnMutCalls p.2)

/-- Field-valued mutable function provide ledger. -/
noncomputable def fnMutProvideFieldLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) :
    Telescoping.CallClaim (MutCallPayload F) F →₀ F :=
  Telescoping.listLedger (mutRows.map fun p => (p.1.toActiveMutRow p.2).claim)

/-- Field-valued mutable function demand ledger (root + mutable function subcalls). -/
noncomputable def fnMutDemandFieldLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (rootClaim : Telescoping.CallClaim (MutCallPayload F) F) :
    Telescoping.CallClaim (MutCallPayload F) F →₀ F :=
  Telescoping.listLedger (rootClaim :: mutRows.flatMap fun p => p.1.activeFnMutCalls p.2)

/-- Exact 1-to-1 multiset balance on the `<SLICE_INIT:w>` call bus. -/
def sliceInitCallBalanced [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F))) : Prop :=
  (allSliceInitProvidedCalls sliceInitTables).Perm (allSliceInitDemandedCalls mutRows)

/-- Field-valued `<SLICE_INIT:w>` call bus ledger: `(table provides) - (row demands)`. -/
noncomputable def sliceInitCallFieldLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F))) :
    Slice.SliceInitCall F →₀ F :=
  Telescoping.listLedger (allSliceInitProvidedCalls sliceInitTables) -
    Telescoping.listLedger (allSliceInitDemandedCalls mutRows)

private theorem list_perm_of_field_listLedger_zero {α F : Type} [DecidableEq α] [Field F]
    {xs ys : List α} {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hBound : max xs.length ys.length < bound)
    (hZero : Telescoping.listLedger (F := F) xs - Telescoping.listLedger (F := F) ys = 0) :
    xs.Perm ys := by
  have heq : Telescoping.listLedger (F := F) xs = Telescoping.listLedger (F := F) ys :=
    sub_eq_zero.mp hZero
  rw [List.perm_iff_count]
  intro c
  have hc : (xs.count c : F) = (ys.count c : F) := by
    have := congrArg (fun f => f c) heq
    simpa only [Telescoping.listLedger_apply] using this
  have hxc : xs.count c < bound := Nat.lt_of_le_of_lt List.count_le_length (by omega)
  have hyc : ys.count c < bound := Nat.lt_of_le_of_lt List.count_le_length (by omega)
  exact OfflineRam.smallCast_inj small hxc hyc hc

theorem fnMutCallBalanced_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {rootClaim : Telescoping.CallClaim (MutCallPayload F) F}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hBound : max mutRows.length
      (1 + (mutRows.flatMap fun p => p.1.activeFnMutCalls p.2).length) < bound)
    (hField : fnMutProvideFieldLedger mutRows - fnMutDemandFieldLedger mutRows rootClaim = 0) :
    fnMutCallBalanced mutRows rootClaim :=
  list_perm_of_field_listLedger_zero small (by simpa [Nat.add_comm] using hBound) hField

theorem sliceInitCallBalanced_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hBound : max (allSliceInitProvidedCalls sliceInitTables).length
      (allSliceInitDemandedCalls mutRows).length < bound)
    (hField : sliceInitCallFieldLedger mutRows sliceInitTables = 0) :
    sliceInitCallBalanced mutRows sliceInitTables :=
  list_perm_of_field_listLedger_zero small hBound hField

/-- Net integer allocation-bus ledger on unordered `mutRows` (without slice-init tables). -/
noncomputable def rawAllocLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) :
    OfflineRam.AllocTuple F →₀ ℤ :=
  OfflineRam.allocPushLedger allocs -
  ((activeRamOpsEval mutRows).map fun ev =>
    if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum

/-- Exact integer allocation-bus balance on unordered `mutRows` (without slice-init tables). -/
def rawAllocBalance [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) : Prop :=
  rawAllocLedger mutRows allocs = 0

/-- Field-valued allocation-bus ledger on unordered `mutRows` (without slice-init tables). -/
noncomputable def rawAllocFieldLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) :
    OfflineRam.AllocTuple F →₀ F :=
  (allocs.map fun a => Finsupp.single (a.width, a.addr) (1 : F)).sum -
  ((activeRamOpsEval mutRows).map fun ev =>
    if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : F) else 0).sum

/-- Net integer allocation-bus ledger combining `mutRows` and `sliceInitTables`. -/
noncomputable def rawAllocLedgerWithSlices [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)))
    (allocs : List (OfflineRam.AllocEntry F)) :
    OfflineRam.AllocTuple F →₀ ℤ :=
  rawAllocLedger mutRows allocs -
    OfflineRam.allocPushLedger (allSliceInitAllocs sliceInitTables)

/-- Exact integer allocation-bus balance combining `mutRows` and `sliceInitTables`. -/
def rawAllocBalanceWithSlices [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)))
    (allocs : List (OfflineRam.AllocEntry F)) : Prop :=
  rawAllocLedgerWithSlices mutRows sliceInitTables allocs = 0

/-- Field-valued allocation-bus ledger combining `mutRows` and `sliceInitTables`. -/
noncomputable def rawAllocFieldLedgerWithSlices [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)))
    (allocs : List (OfflineRam.AllocEntry F)) :
    OfflineRam.AllocTuple F →₀ F :=
  rawAllocFieldLedger mutRows allocs -
    ((allSliceInitAllocs sliceInitTables).map fun a => Finsupp.single (a.width, a.addr) (1 : F)).sum

@[simp] theorem rawAllocLedgerWithSlices_nil [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) :
    rawAllocLedgerWithSlices mutRows [] allocs = rawAllocLedger mutRows allocs := by
  simp [rawAllocLedgerWithSlices, allSliceInitAllocs, OfflineRam.allocPushLedger]

@[simp] theorem rawAllocFieldLedgerWithSlices_nil [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) :
    rawAllocFieldLedgerWithSlices mutRows [] allocs = rawAllocFieldLedger mutRows allocs := by
  simp [rawAllocFieldLedgerWithSlices, allSliceInitAllocs]

/-- Net integer RAM-bus ledger on unordered `mutRows` (without slice-init tables). -/
noncomputable def rawRamLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (finals : List (OfflineRam.FinalEntry F)) :
    OfflineRam.RamTuple F →₀ ℤ :=
  ((activeRamOpsEval mutRows).map fun ev =>
    Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum -
  ((activeRamOpsEval mutRows).map fun ev =>
    if ev.kind ≠ .alloc then
      Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : ℤ)
    else 0).sum -
  OfflineRam.ramFinalPullLedger finals

/-- Exact integer RAM-bus balance on unordered `mutRows` (without slice-init tables). -/
def rawRamBalance [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (finals : List (OfflineRam.FinalEntry F)) : Prop :=
  rawRamLedger mutRows finals = 0

/-- Field-valued RAM-bus ledger on unordered `mutRows` (without slice-init tables). -/
noncomputable def rawRamFieldLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (finals : List (OfflineRam.FinalEntry F)) :
    OfflineRam.RamTuple F →₀ F :=
  ((activeRamOpsEval mutRows).map fun ev =>
    Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : F)).sum -
  ((activeRamOpsEval mutRows).map fun ev =>
    if ev.kind ≠ .alloc then
      Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : F)
    else 0).sum -
  (finals.map fun f => Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : F)).sum

/-- Net integer RAM-bus ledger combining `mutRows` and `sliceInitTables`. -/
noncomputable def rawRamLedgerWithSlices [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)))
    (finals : List (OfflineRam.FinalEntry F)) :
    OfflineRam.RamTuple F →₀ ℤ :=
  rawRamLedger mutRows finals +
    ((allSliceInitRamEvents sliceInitTables).map fun t => Finsupp.single t (1 : ℤ)).sum

/-- Exact integer RAM-bus balance combining `mutRows` and `sliceInitTables`. -/
def rawRamBalanceWithSlices [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)))
    (finals : List (OfflineRam.FinalEntry F)) : Prop :=
  rawRamLedgerWithSlices mutRows sliceInitTables finals = 0

/-- Field-valued RAM-bus ledger combining `mutRows` and `sliceInitTables`. -/
noncomputable def rawRamFieldLedgerWithSlices [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)))
    (finals : List (OfflineRam.FinalEntry F)) :
    OfflineRam.RamTuple F →₀ F :=
  rawRamFieldLedger mutRows finals +
    ((allSliceInitRamEvents sliceInitTables).map fun t => Finsupp.single t (1 : F)).sum

@[simp] theorem rawRamLedgerWithSlices_nil [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (finals : List (OfflineRam.FinalEntry F)) :
    rawRamLedgerWithSlices mutRows [] finals = rawRamLedger mutRows finals := by
  simp [rawRamLedgerWithSlices, allSliceInitRamEvents]

@[simp] theorem rawRamFieldLedgerWithSlices_nil [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (finals : List (OfflineRam.FinalEntry F)) :
    rawRamFieldLedgerWithSlices mutRows [] finals = rawRamFieldLedger mutRows finals := by
  simp [rawRamFieldLedgerWithSlices, allSliceInitRamEvents]

private theorem single_int_sum_apply {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (x : β) :
    (l.map fun a => Finsupp.single (f a) (1 : ℤ)).sum x =
      (l.countP (fun a => decide (f a = x)) : ℤ) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.countP_cons]
      by_cases h : f hd = x <;> simp [h, add_comm]

private theorem single_ite_int_sum_apply {α β : Type*} [DecidableEq β]
    (l : List α) (p : α → Prop) [DecidablePred p] (f : α → β) (x : β) :
    (l.map fun a => if p a then Finsupp.single (f a) (1 : ℤ) else 0).sum x =
      (l.countP (fun a => decide (p a ∧ f a = x)) : ℤ) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.countP_cons]
      by_cases hp : p hd
      · by_cases hf : f hd = x <;> simp [hp, hf, add_comm]
      · simp [hp]

private theorem single_field_sum_apply {α β F : Type*} [Ring F]
    (l : List α) (f : α → β) (x : β) :
    (l.map fun a => Finsupp.single (f a) (1 : F)).sum x =
      (((l.map fun a => Finsupp.single (f a) (1 : ℤ)).sum x : ℤ) : F) := by
  classical
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Int.cast_add, ih]
      by_cases h : f hd = x <;> simp [h]

private theorem single_ite_field_sum_apply {α β F : Type*} [Ring F]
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

/-- Lift a zero field-valued allocation ledger (with slice-init tables) to exact integer balance. -/
theorem rawAllocBalanceWithSlices_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {allocs : List (OfflineRam.AllocEntry F)}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hAllocs : allocs.length < bound)
    (hOps : (activeRamOpsEval mutRows).length + (allSliceInitAllocs sliceInitTables).length < bound)
    (hField : rawAllocFieldLedgerWithSlices mutRows sliceInitTables allocs = 0) :
    rawAllocBalanceWithSlices mutRows sliceInitTables allocs := by
  ext t
  have hcast : ((rawAllocLedgerWithSlices mutRows sliceInitTables allocs t : ℤ) : F) = 0 := by
    have h1 : rawAllocFieldLedgerWithSlices mutRows sliceInitTables allocs t =
        ((rawAllocLedgerWithSlices mutRows sliceInitTables allocs t : ℤ) : F) := by
      simp only [rawAllocFieldLedgerWithSlices, rawAllocLedgerWithSlices,
        rawAllocFieldLedger, rawAllocLedger, OfflineRam.allocPushLedger,
        Finsupp.sub_apply, Int.cast_sub]
      rw [single_field_sum_apply allocs, single_ite_field_sum_apply (activeRamOpsEval mutRows),
        single_field_sum_apply (allSliceInitAllocs sliceInitTables)]
    rw [← h1, hField]; rfl
  have hpush : OfflineRam.allocPushLedger allocs t ≤ allocs.length := by
    rw [OfflineRam.allocPushLedger_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpush_nn : 0 ≤ OfflineRam.allocPushLedger allocs t := by
    rw [OfflineRam.allocPushLedger_apply]; exact Int.natCast_nonneg _
  have hpull1 : ((activeRamOpsEval mutRows).map fun ev =>
      if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum t ≤
      (activeRamOpsEval mutRows).length := by
    rw [single_ite_int_sum_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpull1_nn : 0 ≤ ((activeRamOpsEval mutRows).map fun ev =>
      if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum t := by
    rw [single_ite_int_sum_apply]; exact Int.natCast_nonneg _
  have hpull2 : OfflineRam.allocPushLedger (allSliceInitAllocs sliceInitTables) t ≤
      (allSliceInitAllocs sliceInitTables).length := by
    rw [OfflineRam.allocPushLedger_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpull2_nn : 0 ≤ OfflineRam.allocPushLedger (allSliceInitAllocs sliceInitTables) t := by
    rw [OfflineRam.allocPushLedger_apply]; exact Int.natCast_nonneg _
  have habs : (rawAllocLedgerWithSlices mutRows sliceInitTables allocs t).natAbs < bound := by
    have hdef : rawAllocLedgerWithSlices mutRows sliceInitTables allocs t =
        OfflineRam.allocPushLedger allocs t -
        ((activeRamOpsEval mutRows).map fun ev =>
          if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum t -
        OfflineRam.allocPushLedger (allSliceInitAllocs sliceInitTables) t := rfl
    omega
  exact OfflineRam.smallCast_int_eq_zero small habs hcast

/-- Lift a zero field-valued unordered allocation ledger (without slice-init tables) to integer balance. -/
theorem rawAllocBalance_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)} {allocs : List (OfflineRam.AllocEntry F)}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hAllocs : allocs.length < bound)
    (hOps : (activeRamOpsEval mutRows).length < bound)
    (hField : rawAllocFieldLedger mutRows allocs = 0) :
    rawAllocBalance mutRows allocs := by
  simpa [rawAllocBalance, rawAllocBalanceWithSlices] using
    rawAllocBalanceWithSlices_of_field_ledger (sliceInitTables := []) small hAllocs
      (by simpa [allSliceInitAllocs] using hOps) (by simpa using hField)

/-- Lift a zero field-valued RAM ledger (with slice-init tables) to exact integer balance. -/
theorem rawRamBalanceWithSlices_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {finals : List (OfflineRam.FinalEntry F)}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hPushBound : (activeRamOpsEval mutRows).length + (allSliceInitRamEvents sliceInitTables).length < bound)
    (hPullBound : (activeRamOpsEval mutRows).length + finals.length < bound)
    (hField : rawRamFieldLedgerWithSlices mutRows sliceInitTables finals = 0) :
    rawRamBalanceWithSlices mutRows sliceInitTables finals := by
  ext t
  have hcast : ((rawRamLedgerWithSlices mutRows sliceInitTables finals t : ℤ) : F) = 0 := by
    have h1 : rawRamFieldLedgerWithSlices mutRows sliceInitTables finals t =
        ((rawRamLedgerWithSlices mutRows sliceInitTables finals t : ℤ) : F) := by
      simp only [rawRamFieldLedgerWithSlices, rawRamLedgerWithSlices,
        rawRamFieldLedger, rawRamLedger, OfflineRam.ramFinalPullLedger,
        Finsupp.add_apply, Finsupp.sub_apply, Int.cast_add, Int.cast_sub]
      rw [single_field_sum_apply (activeRamOpsEval mutRows),
        single_ite_field_sum_apply (activeRamOpsEval mutRows),
        single_field_sum_apply finals,
        single_field_sum_apply (allSliceInitRamEvents sliceInitTables)]
    rw [← h1, hField]; rfl
  have hpush1 : ((activeRamOpsEval mutRows).map fun ev =>
      Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum t ≤
      (activeRamOpsEval mutRows).length := by
    rw [single_int_sum_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpush1_nn : 0 ≤ ((activeRamOpsEval mutRows).map fun ev =>
      Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum t := by
    rw [single_int_sum_apply]; exact Int.natCast_nonneg _
  have hpush2 : ((allSliceInitRamEvents sliceInitTables).map fun u =>
      Finsupp.single u (1 : ℤ)).sum t ≤ (allSliceInitRamEvents sliceInitTables).length := by
    rw [single_int_sum_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpush2_nn : 0 ≤ ((allSliceInitRamEvents sliceInitTables).map fun u =>
      Finsupp.single u (1 : ℤ)).sum t := by
    rw [single_int_sum_apply]; exact Int.natCast_nonneg _
  have hepull : ((activeRamOpsEval mutRows).map fun ev =>
      if ev.kind ≠ .alloc then
        Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : ℤ)
      else 0).sum t ≤ (activeRamOpsEval mutRows).length := by
    rw [single_ite_int_sum_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hepull_nn : 0 ≤ ((activeRamOpsEval mutRows).map fun ev =>
      if ev.kind ≠ .alloc then
        Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : ℤ)
      else 0).sum t := by
    rw [single_ite_int_sum_apply]; exact Int.natCast_nonneg _
  have hfpull : OfflineRam.ramFinalPullLedger finals t ≤ finals.length := by
    rw [OfflineRam.ramFinalPullLedger_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hfpull_nn : 0 ≤ OfflineRam.ramFinalPullLedger finals t := by
    rw [OfflineRam.ramFinalPullLedger_apply]; exact Int.natCast_nonneg _
  have habs : (rawRamLedgerWithSlices mutRows sliceInitTables finals t).natAbs < bound := by
    have hdef : rawRamLedgerWithSlices mutRows sliceInitTables finals t =
        (((activeRamOpsEval mutRows).map fun ev =>
          Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum t -
        ((activeRamOpsEval mutRows).map fun ev =>
          if ev.kind ≠ .alloc then
            Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : ℤ)
          else 0).sum t -
        OfflineRam.ramFinalPullLedger finals t) +
        ((allSliceInitRamEvents sliceInitTables).map fun u => Finsupp.single u (1 : ℤ)).sum t := rfl
    omega
  exact OfflineRam.smallCast_int_eq_zero small habs hcast

/-- Lift a zero field-valued unordered RAM ledger (without slice-init tables) to integer balance. -/
theorem rawRamBalance_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)} {finals : List (OfflineRam.FinalEntry F)}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hLen : (activeRamOpsEval mutRows).length + finals.length < bound)
    (hField : rawRamFieldLedger mutRows finals = 0) :
    rawRamBalance mutRows finals := by
  simpa [rawRamBalance, rawRamBalanceWithSlices] using
    rawRamBalanceWithSlices_of_field_ledger (sliceInitTables := []) small
      (by simp [allSliceInitRamEvents]; omega) hLen (by simpa using hField)

private theorem perm_flatMap_fin {α β : Type*} (f : α → List β) {xs ys : List α}
    (h : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Extract concrete `SliceSegment`s from a list of valid `<SLICE_INIT:w>` tables. -/
theorem sliceInitTables_segments_sound [Field F] [DecidableEq F]
    {tables : List (Nat × List (Slice.SliceInitRow F))}
    (hValid : ∀ t ∈ tables, Slice.ValidSliceInitTable t.1 t.2)
    (hBound : ∀ t ∈ tables, t.2.length < sliceBound)
    (hSmall : ∀ t ∈ tables, OfflineRam.SmallCast F (t.2.length + 2)) :
    ∃ segs : List (SliceSegment F),
      (∀ s ∈ segs, 1 ≤ s.len ∧ s.len < sliceBound ∧ (s.len : F) ≠ 0 ∧ s.init.length = s.width) ∧
      (segs.map (·.len)).sum ≤ (tables.map fun t => t.2.length).sum ∧
      allSliceInitProvidedCalls tables = segs.map SliceSegment.toSliceInitCall ∧
      allSliceInitAllocs tables = segs.flatMap SliceSegment.toAllocs ∧
      allSliceInitRamEvents tables = segs.flatMap SliceSegment.toRamTuples := by
  induction tables with
  | nil =>
      exact ⟨[], by simp, by simp, rfl, rfl, rfl⟩
  | cons tbl rest ih =>
      rcases tbl with ⟨w, rows⟩
      obtain ⟨rawSegs, hRaw, hSum1, hCalls1, hAllocs1, hRam1⟩ :=
        Slice.sliceInit_segments_sound (hValid (w, rows) List.mem_cons_self)
          (hSmall (w, rows) List.mem_cons_self)
      have hRowsLt : rows.length < sliceBound := hBound (w, rows) List.mem_cons_self
      let segs1 : List (SliceSegment F) :=
        rawSegs.map fun s => ⟨w, s.1, s.2.1, s.2.2.1, s.2.2.2⟩
      obtain ⟨segs2, hSegs2, hSum2, hCalls2, hAllocs2, hRam2⟩ :=
        ih (fun t ht => hValid t (List.mem_cons_of_mem _ ht))
           (fun t ht => hBound t (List.mem_cons_of_mem _ ht))
           (fun t ht => hSmall t (List.mem_cons_of_mem _ ht))
      refine ⟨segs1 ++ segs2, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
          obtain ⟨h1, h2, h3, h4⟩ := hRaw r hr
          exact ⟨h1, lt_of_le_of_lt h2 hRowsLt, h3, h4⟩
        · exact hSegs2 s hs
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, segs1,
          List.map_map, Function.comp_def]
        have hSum1' : (rawSegs.map (·.1)).sum ≤ rows.length := hSum1
        omega
      · simp only [allSliceInitProvidedCalls, List.flatMap_cons, List.map_append, segs1,
          List.map_map, Function.comp_def]
        rw [hCalls1, ← hCalls2]
        rfl
      · simp only [allSliceInitAllocs, List.flatMap_cons, List.flatMap_append, segs1,
          List.flatMap_map]
        rw [hAllocs1, ← hAllocs2]
        rfl
      · simp only [allSliceInitRamEvents, List.flatMap_cons, List.flatMap_append, segs1,
          List.flatMap_map]
        rw [hRam1, ← hRam2]
        rfl

/-- Combine separate `fnMutCallBalanced` (`CALL` bus) and `sliceInitCallBalanced` (`SLICE_INIT`
bus) into unified `Telescoping.MutCallBalanced` over `MutExecPayload`. -/
theorem execMutCallBalanced_of_parts [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {segs : List (SliceSegment F)}
    {rootClaim : Telescoping.CallClaim (MutCallPayload F) F}
    (hwfRows : ∀ p ∈ mutRows, p.1.wellFormed = true)
    (hFnBal : fnMutCallBalanced mutRows rootClaim)
    (hSliceBal : sliceInitCallBalanced mutRows sliceInitTables)
    (hCallsEq : allSliceInitProvidedCalls sliceInitTables = segs.map SliceSegment.toSliceInitCall) :
    let execRows := (mutRows.map fun p => ExecRow.func p.1 p.2) ++ (segs.map ExecRow.slice)
    Telescoping.MutCallBalanced (activeExecRows execRows) (liftFnCallClaim rootClaim) := by
  intro execRows
  unfold Telescoping.MutCallBalanced
  have hLHS : (activeExecRows execRows).map (·.claim) =
      (mutRows.map fun p => (p.1.toActiveMutRow p.2).claim).map liftFnCallClaim ++
        (allSliceInitProvidedCalls sliceInitTables).map sliceInitCallToExecClaim := by
    rw [hCallsEq]
    simp only [execRows, activeExecRows, List.map_append, List.map_map, Function.comp_def,
      ExecRow.toActiveMutRow, MutChip.toExecMutRow, MutChip.toActiveMutRow,
      MutChip.toActiveMutRowAssign, liftFnCallClaim, SliceSegment.toActiveMutRow]
    rfl
  have hRowCallsPerm : ∀ p ∈ mutRows,
      ((p.1.toExecMutRow p.2).mutCalls).Perm
        ((p.1.activeFnMutCalls p.2).map liftFnCallClaim ++
         (p.1.activeSliceInitCalls p.2).map sliceInitCallToExecClaim) := by
    intro p hp
    have hwf := hwfRows p hp
    have hevInBounds : MutEvent.listInBounds p.1.numVars p.1.events = true := by
      simp only [MutChip.wellFormed, Bool.and_eq_true] at hwf; exact hwf.2
    obtain ⟨_, hcallTim, _, _, _, hsiFilter⟩ := activeEvents_spec (a := p.2.assignment) hevInBounds
    have hmc : (p.1.toExecMutRow p.2).mutCalls =
        activeEventExecClaims p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events) := by
      simp only [MutChip.toExecMutRow, Telescoping.ActiveMutRow.mutCalls]
      exact (activeEventExecClaims_eq_steps _ _ (fun s hs => (hcallTim s hs).1)).symm
    rw [hmc]
    have hsiEq :
        ((MutEvent.activeEvents p.2.assignment p.1.events).filterMap fun
          | .sliceInit op => some (op.toSliceInitCall p.2.assignment)
          | .ram _ | .call _ => none) =
        p.1.activeSliceInitCalls p.2 := by
      have hcomp :
          ((MutEvent.activeEvents p.2.assignment p.1.events).filterMap fun
            | .sliceInit op => some (op.toSliceInitCall p.2.assignment)
            | .ram _ | .call _ => none) =
          ((MutEvent.activeEvents p.2.assignment p.1.events).filterMap fun
            | .sliceInit op => some op | .ram _ | .call _ => none).map
            (·.toSliceInitCall p.2.assignment) := by
        induction (MutEvent.activeEvents p.2.assignment p.1.events) with
        | nil => rfl
        | cons ev rest ih => cases ev <;> simp [ih]
      rw [hcomp, hsiFilter]; rfl
    simpa only [MutChip.activeFnMutCalls, hsiEq] using
      activeEventExecClaims_perm_split p.2.assignment
        (MutEvent.activeEvents p.2.assignment p.1.events)
  have hFlatPerm : ∀ (ms : List (MutChip F × Row F)),
      (∀ p ∈ ms, ((p.1.toExecMutRow p.2).mutCalls).Perm
        ((p.1.activeFnMutCalls p.2).map liftFnCallClaim ++
         (p.1.activeSliceInitCalls p.2).map sliceInitCallToExecClaim)) →
      (ms.flatMap fun p => (p.1.toExecMutRow p.2).mutCalls).Perm
        ((ms.flatMap fun p => p.1.activeFnMutCalls p.2).map liftFnCallClaim ++
         (ms.flatMap fun p => p.1.activeSliceInitCalls p.2).map sliceInitCallToExecClaim) := by
    intro ms hms
    induction ms with
    | nil => simp
    | cons p rest ih =>
        have hp := hms p List.mem_cons_self
        have hrest := ih (fun q hq => hms q (List.mem_cons_of_mem _ hq))
        simp only [List.flatMap_cons, List.map_append]
        have h1 := hp.append hrest
        have h2 :
            List.Perm
              (((p.1.activeFnMutCalls p.2).map liftFnCallClaim ++
                (p.1.activeSliceInitCalls p.2).map sliceInitCallToExecClaim) ++
               ((rest.flatMap fun q => q.1.activeFnMutCalls q.2).map liftFnCallClaim ++
                (rest.flatMap fun q => q.1.activeSliceInitCalls q.2).map sliceInitCallToExecClaim))
              (((p.1.activeFnMutCalls p.2).map liftFnCallClaim ++
                (rest.flatMap fun q => q.1.activeFnMutCalls q.2).map liftFnCallClaim) ++
               ((p.1.activeSliceInitCalls p.2).map sliceInitCallToExecClaim ++
                (rest.flatMap fun q => q.1.activeSliceInitCalls q.2).map sliceInitCallToExecClaim)) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        exact h1.trans h2
  have hSliceNil : ((segs.map ExecRow.slice).map ExecRow.toActiveMutRow).flatMap (·.mutCalls) = [] := by
    simp [ExecRow.toActiveMutRow, SliceSegment.mutCalls_nil]
  have hRHS : ((activeExecRows execRows).flatMap (·.mutCalls)).Perm
      ((mutRows.flatMap fun p => p.1.activeFnMutCalls p.2).map liftFnCallClaim ++
       (allSliceInitDemandedCalls mutRows).map sliceInitCallToExecClaim) := by
    simp only [execRows, activeExecRows, List.map_append, List.flatMap_append, hSliceNil,
      List.append_nil, List.flatMap_map, ExecRow.toActiveMutRow]
    exact hFlatPerm mutRows hRowCallsPerm
  rw [hLHS]
  have hFnLift := hFnBal.map liftFnCallClaim
  have hSliceLift := hSliceBal.map sliceInitCallToExecClaim
  exact (hFnLift.append hSliceLift).trans (by
    simp only [List.map_cons, List.cons_append]
    exact hRHS.symm.cons (liftFnCallClaim rootClaim))

private theorem finRange_flatMap_execRows [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (segs : List (SliceSegment F)) :
    let execRows := (mutRows.map fun p => ExecRow.func p.1 p.2) ++ (segs.map ExecRow.slice)
    ((List.finRange (activeExecRows execRows).length).flatMap fun i =>
      (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) =
    (activeRamOpsEval mutRows).map RamOpEval.toFieldTuple ++
      (segs.flatMap SliceSegment.toRamTuples).map sliceRamTupleToFieldTuple := by
  intro execRows
  have hmapFin :
      (List.finRange (activeExecRows execRows).length).map
        (fun i => execRows[i.val]'(by simpa using i.isLt)) = execRows := by
    apply List.ext_getElem (by simp)
    intro k hk _
    simp
  have h1 :
      ((List.finRange (activeExecRows execRows).length).flatMap fun i =>
        (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) =
      execRows.flatMap ExecRow.rawRamTuples := by
    conv_rhs => rw [← hmapFin]
    rw [List.flatMap_map]
  rw [h1]
  simp only [execRows, List.flatMap_append, List.flatMap_map,
    ExecRow.rawRamTuples, activeRamOpsEval, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro p _
  simp [List.map_map, Function.comp_def]

/-- Under `execTreeRamEvents_perm_raw`, unordered `rawAllocBalanceWithSlices` and chronological
`OfflineRam.allocBalance` are equivalent. -/
theorem allocBalance_execTree_iff_raw [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {allocs : List (OfflineRam.AllocEntry F)}
    {events : List (OfflineRam.RamEvent F)}
    (hAllocsMap : (allSliceInitRamEvents sliceInitTables).map (fun u => (⟨u.1, u.2.1⟩ : OfflineRam.AllocEntry F)) =
      allSliceInitAllocs sliceInitTables)
    (hperm : (events.map offlineEventToFieldTuple).Perm
      ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple ++
       (allSliceInitRamEvents sliceInitTables).map sliceRamTupleToFieldTuple)) :
    OfflineRam.allocBalance events allocs ↔
      rawAllocBalanceWithSlices mutRows sliceInitTables allocs := by
  have hpull : OfflineRam.allocPullLedger events =
      ((activeRamOpsEval mutRows).map fun ev =>
        if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum +
      OfflineRam.allocPushLedger (allSliceInitAllocs sliceInitTables) := by
    ext x
    rw [OfflineRam.allocPullLedger_apply, Finsupp.add_apply, single_ite_int_sum_apply,
      OfflineRam.allocPushLedger_apply]
    have hc1 : events.countP (fun e => decide (e.kind = .alloc ∧ (e.width, e.addr) = x)) =
        (events.map offlineEventToFieldTuple).countP
          (fun u => decide (u.2.2.1 = .alloc ∧ (u.1, u.2.1) = x)) := by
      rw [List.countP_map]; rfl
    have hc2 : (activeRamOpsEval mutRows).countP (fun ev => decide (ev.kind = .alloc ∧ (ev.width, ev.address) = x)) =
        ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple).countP
          (fun u => decide (u.2.2.1 = .alloc ∧ (u.1, u.2.1) = x)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro ev _
      simp only [Function.comp_def, RamOpEval.toFieldTuple, RamOpKind.toOffline_eq_alloc]
    have hc3 : (allSliceInitAllocs sliceInitTables).countP (fun a => decide ((a.width, a.addr) = x)) =
        ((allSliceInitRamEvents sliceInitTables).map sliceRamTupleToFieldTuple).countP
          (fun u => decide (u.2.2.1 = .alloc ∧ (u.1, u.2.1) = x)) := by
      rw [← hAllocsMap, List.countP_map, List.countP_map]
      apply List.countP_congr
      intro u _
      simp only [Function.comp_def, sliceRamTupleToFieldTuple, true_and]
    rw [hc1, hperm.countP_eq, List.countP_append, ← hc2, ← hc3]
    push_cast
    rfl
  simp only [OfflineRam.allocBalance, OfflineRam.allocLedger, rawAllocBalanceWithSlices,
    rawAllocLedgerWithSlices, rawAllocLedger, hpull, sub_add_eq_sub_sub]

/-- Under `execTreeRamEvents_perm_raw`, unordered `rawRamBalanceWithSlices` and chronological
`OfflineRam.ramBalance` are equivalent. -/
theorem ramBalance_execTree_iff_raw [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {sliceInitTables : List (Nat × List (Slice.SliceInitRow F))}
    {finals : List (OfflineRam.FinalEntry F)}
    {events : List (OfflineRam.RamEvent F)}
    (hperm : (events.map offlineEventToFieldTuple).Perm
      ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple ++
       (allSliceInitRamEvents sliceInitTables).map sliceRamTupleToFieldTuple)) :
    OfflineRam.ramBalance events finals ↔
      rawRamBalanceWithSlices mutRows sliceInitTables finals := by
  have hpush : OfflineRam.ramPushLedger events =
      ((activeRamOpsEval mutRows).map fun ev =>
        Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum +
      ((allSliceInitRamEvents sliceInitTables).map fun t => Finsupp.single t (1 : ℤ)).sum := by
    ext x
    rw [OfflineRam.ramPushLedger_apply, Finsupp.add_apply, single_int_sum_apply, single_int_sum_apply]
    have hc1 : events.countP (fun e => decide ((e.width, e.addr, (e.curTs : F), e.newVal) = x)) =
        (events.map offlineEventToFieldTuple).countP
          (fun u => decide ((u.1, u.2.1, u.2.2.2.2.1, u.2.2.2.2.2.2) = x)) := by
      rw [List.countP_map]; rfl
    have hc2 : (activeRamOpsEval mutRows).countP
        (fun ev => decide ((ev.width, ev.address, ev.curTs, ev.newValue.words) = x)) =
        ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple).countP
          (fun u => decide ((u.1, u.2.1, u.2.2.2.2.1, u.2.2.2.2.2.2) = x)) := by
      rw [List.countP_map]; rfl
    have hc3 : (allSliceInitRamEvents sliceInitTables).countP (fun u => decide (u = x)) =
        ((allSliceInitRamEvents sliceInitTables).map sliceRamTupleToFieldTuple).countP
          (fun u => decide ((u.1, u.2.1, u.2.2.2.2.1, u.2.2.2.2.2.2) = x)) := by
      rw [List.countP_map]; rfl
    rw [hc1, hperm.countP_eq, List.countP_append, ← hc2, ← hc3]
    push_cast
    rfl
  have hepull : OfflineRam.ramEventPullLedger events =
      ((activeRamOpsEval mutRows).map fun ev =>
        if ev.kind ≠ .alloc then
          Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : ℤ)
        else 0).sum := by
    ext x
    rw [OfflineRam.ramEventPullLedger_apply, single_ite_int_sum_apply]
    have hc1 : events.countP
        (fun e => decide (e.kind ≠ .alloc ∧ (e.width, e.addr, e.prevTs, e.oldVal) = x)) =
        (events.map offlineEventToFieldTuple).countP
          (fun u => decide (u.2.2.1 ≠ .alloc ∧ (u.1, u.2.1, u.2.2.2.1, u.2.2.2.2.2.1) = x)) := by
      rw [List.countP_map]; rfl
    have hc2 : (activeRamOpsEval mutRows).countP
        (fun ev => decide (ev.kind ≠ .alloc ∧ (ev.width, ev.address, ev.prevTs, ev.oldValue.words) = x)) =
        ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple).countP
          (fun u => decide (u.2.2.1 ≠ .alloc ∧ (u.1, u.2.1, u.2.2.2.1, u.2.2.2.2.2.1) = x)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro ev _
      simp only [Function.comp_def, RamOpEval.toFieldTuple, decide_eq_true_eq, ne_eq,
        RamOpKind.toOffline_eq_alloc]
    have hc3 : ((allSliceInitRamEvents sliceInitTables).map sliceRamTupleToFieldTuple).countP
        (fun u => decide (u.2.2.1 ≠ .alloc ∧ (u.1, u.2.1, u.2.2.2.1, u.2.2.2.2.2.1) = x)) = 0 := by
      rw [List.countP_eq_zero]
      intro u hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      simp [sliceRamTupleToFieldTuple]
    rw [hc1, hperm.countP_eq, List.countP_append, ← hc2, hc3, Nat.add_zero]
  simp only [OfflineRam.ramBalance, OfflineRam.ramLedger, rawRamBalanceWithSlices,
    rawRamLedgerWithSlices, rawRamLedger, hpush, hepull]
  have hrearr : ∀ (a b c d : OfflineRam.RamTuple F →₀ ℤ),
      a + b - c - d = a - c - d + b := fun a b c d => by abel
  rw [hrearr]

private theorem allSliceInitRamEvents_map_allocs [Field F] [DecidableEq F]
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

/-! ## 4. Pure Derivation (`PureDerives`), Global `no_memoize` Bridge, `AcceptedMutTrace`, and `acceptedMutTrace_tree_and_ram` -/

/-- Finite closed derivation of a pure call claim over pure chips (`isMutable = false`)
and precommitted `MapClaim`s. -/
inductive PureDerives [Field F] [DecidableEq F] (system : MutSystem F) (rom : MutWireROM F) :
    MutMessage F → Prop where
  | map {msg : MutMessage F} (hmap : system.MapClaim msg) :
      PureDerives system rom msg
  | chip {chip : MutChip F} {row : Row F}
      (hmem : chip ∈ system.chips)
      (hpure : chip.isMutable = false)
      (hvalid : chip.ValidRow rom row)
      (hpremises : ∀ msg ∈ chip.premises row, PureDerives system rom msg) :
      PureDerives system rom (chip.receive row)

/-- Pure call claim provided (with fixed unit multiplicity `1` under global `no_memoize`)
by a valid pure chip row `(chip, row)`. -/
def pureRowClaim [Field F] (p : MutChip F × Row F) : MutMessage F :=
  p.1.receive p.2

/-- All enabled pure subcalls emitted by a valid pure chip row `(chip, row)`. -/
def pureRowSubcalls [Field F] [DecidableEq F] (p : MutChip F × Row F) : List (MutMessage F) :=
  p.1.premises p.2

/-- Project a pure chip row `(chip, row)` to a `NoMemoize.PureRow (MutMessage F)`. -/
def toNoMemoizePureRow [Field F] [DecidableEq F] (p : MutChip F × Row F) :
    NoMemoize.PureRow (MutMessage F) :=
  ⟨pureRowClaim p, pureRowSubcalls p⟩

/-- Project a list of pure chip rows to `List (NoMemoize.PureRow (MutMessage F))`. -/
def toNoMemoizePureRows [Field F] [DecidableEq F] (pureRows : List (MutChip F × Row F)) :
    List (NoMemoize.PureRow (MutMessage F)) :=
  pureRows.map toNoMemoizePureRow

/-- Total number of enabled pure subcalls emitted across `pureRows`. -/
def totalPureSubcalls [Field F] [DecidableEq F] (pureRows : List (MutChip F × Row F)) : Nat :=
  (pureRows.flatMap pureRowSubcalls).length

theorem totalPureSubcalls_eq_flatMap [Field F] [DecidableEq F]
    (pureRows : List (MutChip F × Row F)) :
    ((toNoMemoizePureRows pureRows).flatMap (·.subcalls)).length = totalPureSubcalls pureRows := by
  simp [toNoMemoizePureRows, toNoMemoizePureRow, totalPureSubcalls, List.flatMap_map]

/-- Lift a finite acyclic `NoMemoize.PureTree` over valid pure chip rows to `PureDerives`. -/
theorem pureTree_to_pureDerives [Field F] [DecidableEq F]
    {system : MutSystem F} {rom : MutWireROM F}
    {pureRows : List (MutChip F × Row F)}
    (hPureValid : ∀ p ∈ pureRows, p.1 ∈ system.chips ∧ p.1.isMutable = false ∧ p.1.ValidRow rom p.2)
    {isMap : MutMessage F → Bool}
    (hIsMap : ∀ m, isMap m = true → system.MapClaim m)
    {m : MutMessage F}
    (ht : NoMemoize.PureTree (fun x => isMap x = true) (toNoMemoizePureRows pureRows) m) :
    PureDerives system rom m := by
  induction ht with
  | map hm => exact .map (hIsMap _ hm)
  | @row r hmem _ ih =>
      obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨hchip, hpure, hval⟩ := hPureValid p hpMem
      exact .chip hchip hpure hval ih

/-- **Cycle-Free Pure Derivation Soundness under Global `no_memoize`
(`noMemoize_pureDerives_of_fieldLedger`):**
Given a compiled system, valid ROM, finite list of valid pure chip rows (each receiving
with fixed unit multiplicity `1` — no `mult_col`), demanded `roots`, a sound decidable
map-claim filter `isMap`, `SmallCast` above `max pureRows.length (roots.length + totalPureSubcalls) + 1`,
and field-balanced pure call ledger (`provideLedger - demandLedger = 0`), every demanded root
admits a finite closed `PureDerives` — even for arbitrarily recursive pure functions with
zero `Depth` pass and zero timestamps. -/
theorem noMemoize_pureDerives_of_fieldLedger [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (_compiled : compile program = .ok system)
    {rom : MutWireROM F} (_hrom : rom.Valid)
    {pureRows : List (MutChip F × Row F)}
    (hPureValid : ∀ p ∈ pureRows, p.1 ∈ system.chips ∧ p.1.isMutable = false ∧ p.1.ValidRow rom p.2)
    {roots : List (MutMessage F)}
    {isMap : MutMessage F → Bool}
    (hIsMap : ∀ m, isMap m = true → system.MapClaim m)
    (hSmall : OfflineRam.SmallCast F
      (max pureRows.length (roots.length + totalPureSubcalls pureRows) + 1))
    (hField :
      NoMemoize.provideLedger (F := F) (toNoMemoizePureRows pureRows) -
        NoMemoize.demandLedger (F := F) (toNoMemoizePureRows pureRows) roots isMap = 0) :
    ∀ m ∈ roots, PureDerives system rom m := by
  have hSmall' : OfflineRam.SmallCast F
      (max (toNoMemoizePureRows pureRows).length
        (roots.length + ((toNoMemoizePureRows pureRows).flatMap (·.subcalls)).length) + 1) := by
    rw [totalPureSubcalls_eq_flatMap, toNoMemoizePureRows, List.length_map]
    exact hSmall
  have hTrees := NoMemoize.noMemoize_pureTree_of_fieldLedger_zero hSmall' hField
  intro m hm
  exact pureTree_to_pureDerives hPureValid hIsMap (hTrees m hm)

/-- All pure subcall demands (`timing = none`) emitted by active mutable rows `mutRows`. -/
def mutRowsPureDemands [Field F] [DecidableEq F] (mutRows : List (MutChip F × Row F)) :
    List (MutMessage F) :=
  mutRows.flatMap fun p => (p.1.premises p.2).filter fun m => m.timing.isNone

/-- Complete accepted trace of a compiled `MutSystem` for a mutable root claim `root`,
with optional `<SLICE_INIT:w>` tables (default `[]`). -/
structure AcceptedMutTrace [Field F] [DecidableEq F]
    (system : MutSystem F) (root : MutMessage F) where
  rom : MutWireROM F
  romValid : rom.Valid
  mutRows : List (MutChip F × Row F)
  mutRowsValid : ∀ p ∈ mutRows, p.1 ∈ system.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2
  pureValid : ∀ p ∈ mutRows, ∀ msg ∈ p.1.premises p.2, msg.timing = none →
    PureDerives system rom msg
  rootClaim : Telescoping.CallClaim (MutCallPayload F) F
  rootClaimEq : root.callClaim? = some rootClaim
  rootTInZero : rootClaim.tIn = 0
  sliceInitTables : List (Nat × List (Slice.SliceInitRow F)) := []
  sliceInitTablesValid : ∀ t ∈ sliceInitTables, Slice.ValidSliceInitTable t.1 t.2 := by simp
  sliceInitTablesBound : ∀ t ∈ sliceInitTables, t.2.length < sliceBound := by simp
  mutCallBal : fnMutCallBalanced mutRows rootClaim
  sliceInitCallBal : sliceInitCallBalanced mutRows sliceInitTables := by
    simp [sliceInitCallBalanced, allSliceInitProvidedCalls, allSliceInitDemandedCalls]
  allocs : List (OfflineRam.AllocEntry F)
  allocsValid : OfflineRam.AllocTableValid allocs
  finals : List (OfflineRam.FinalEntry F)
  allocBal : rawAllocBalanceWithSlices mutRows sliceInitTables allocs
  ramBal : rawRamBalanceWithSlices mutRows sliceInitTables finals

/-- Active mutable function rows of an `AcceptedMutTrace` projected for `Telescoping`. -/
abbrev AcceptedMutTrace.activeRows [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) :
    List (Telescoping.ActiveMutRow (MutCallPayload F) F) :=
  activeMutRows trace.mutRows

/-- Total number of rows across all `<SLICE_INIT:w>` tables in `trace`. -/
def AcceptedMutTrace.totalSliceInitRows [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) : Nat :=
  (trace.sliceInitTables.map fun t => t.2.length).sum

/-- Total own-tick budget across all active mutable function rows and `<SLICE_INIT:w>` tables. -/
def AcceptedMutTrace.totalOwnTicks [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) : Nat :=
  (trace.activeRows.map (·.ownTicks)).sum + trace.totalSliceInitRows

/-- Unified execution-tree rows combining `trace.mutRows` with extracted `<SLICE_INIT:w>` segments. -/
def AcceptedMutTrace.execRows [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) (segs : List (SliceSegment F)) :
    List (ExecRow F) :=
  (trace.mutRows.map fun p => ExecRow.func p.1 p.2) ++ (segs.map ExecRow.slice)

/-- Root call claim lifted into `MutExecPayload`. -/
def AcceptedMutTrace.execRootClaim [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) :
    Telescoping.CallClaim (MutExecPayload F) F :=
  liftFnCallClaim trace.rootClaim

/-- Every timestamp range check in every active mutable row of `trace` is valid. -/
theorem AcceptedMutTrace.tsChecksValid [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) :
    ∀ p ∈ trace.mutRows, ∀ chk ∈ p.1.tsChecks, chk.Valid p.2.assignment :=
  fun p hp => (trace.mutRowsValid p hp).2.2.2.2.2.2.1

/-- Every 48-bit `<RANGE16>` check in every active mutable row of `trace` is valid. -/
theorem AcceptedMutTrace.rangeChecksValid [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) :
    ∀ p ∈ trace.mutRows, ∀ rc ∈ p.1.rangeChecks, rc.Valid p.2.assignment :=
  fun p hp => (trace.mutRowsValid p hp).2.2.2.2.2.2.2

/-- Construct an `AcceptedMutTrace` directly from zero field-valued bus ledgers
(mutable function call ledger, `<SLICE_INIT:w>` call ledger, unordered allocation ledger,
and unordered RAM ledger) under a `SmallCast` characteristic bound. -/
def AcceptedMutTrace.ofFieldLedgers [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (rom : MutWireROM F) (romValid : rom.Valid)
    (mutRows : List (MutChip F × Row F))
    (mutRowsValid : ∀ p ∈ mutRows, p.1 ∈ system.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2)
    (pureValid : ∀ p ∈ mutRows, ∀ msg ∈ p.1.premises p.2, msg.timing = none →
      PureDerives system rom msg)
    (rootClaim : Telescoping.CallClaim (MutCallPayload F) F)
    (rootClaimEq : root.callClaim? = some rootClaim)
    (rootTInZero : rootClaim.tIn = 0)
    (allocs : List (OfflineRam.AllocEntry F))
    (allocsValid : OfflineRam.AllocTableValid allocs)
    (finals : List (OfflineRam.FinalEntry F))
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hCallBound : max mutRows.length
      (1 + (mutRows.flatMap fun p => p.1.activeFnMutCalls p.2).length) < bound)
    (hAllocBound : allocs.length < bound)
    (hRamBound : (activeRamOpsEval mutRows).length + finals.length < bound)
    (hMutCallField :
      fnMutProvideFieldLedger mutRows - fnMutDemandFieldLedger mutRows rootClaim = 0)
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)) := [])
    (sliceInitTablesValid : ∀ t ∈ sliceInitTables, Slice.ValidSliceInitTable t.1 t.2 := by simp)
    (sliceInitTablesBound : ∀ t ∈ sliceInitTables, t.2.length < sliceBound := by simp)
    (hSliceCallBound : max (allSliceInitProvidedCalls sliceInitTables).length
      (allSliceInitDemandedCalls mutRows).length < bound := by
        simp [allSliceInitProvidedCalls, allSliceInitDemandedCalls]; omega)
    (hSliceRamBound : (activeRamOpsEval mutRows).length +
      (allSliceInitRamEvents sliceInitTables).length < bound := by
        simp [allSliceInitRamEvents]; omega)
    (hSliceCallField : sliceInitCallFieldLedger mutRows sliceInitTables = 0 := by
        simp [sliceInitCallFieldLedger, allSliceInitProvidedCalls, allSliceInitDemandedCalls])
    (hAllocField : rawAllocFieldLedgerWithSlices mutRows sliceInitTables allocs = 0)
    (hRamField : rawRamFieldLedgerWithSlices mutRows sliceInitTables finals = 0) :
    AcceptedMutTrace system root :=
  have hAllocOpsBound :
      (activeRamOpsEval mutRows).length + (allSliceInitAllocs sliceInitTables).length < bound := by
    have hLenEq : (allSliceInitAllocs sliceInitTables).length =
        (allSliceInitRamEvents sliceInitTables).length := by
      rw [← allSliceInitRamEvents_map_allocs sliceInitTables, List.length_map]
    omega
  { rom, romValid, mutRows, mutRowsValid, pureValid, rootClaim, rootClaimEq, rootTInZero
    sliceInitTables, sliceInitTablesValid, sliceInitTablesBound
    mutCallBal := fnMutCallBalanced_of_field_ledger small hCallBound hMutCallField
    sliceInitCallBal := sliceInitCallBalanced_of_field_ledger small hSliceCallBound hSliceCallField
    allocs, allocsValid, finals
    allocBal := rawAllocBalanceWithSlices_of_field_ledger small hAllocBound hAllocOpsBound hAllocField
    ramBal := rawRamBalanceWithSlices_of_field_ledger small hSliceRamBound hRamBound hRamField }

/-- Construct an `AcceptedMutTrace` directly from zero field-valued bus ledgers under global
`no_memoize` (`system.noMemoize = true`), discharging `pureValid` automatically from
field-balanced unit-multiplicity pure chip rows via `noMemoize_pureDerives_of_fieldLedger`
(zero `Depth` pass, zero `PureDerives` premise). -/
def AcceptedMutTrace.ofNoMemoizeFieldLedgers [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F} {root : MutMessage F}
    (compiled : compile program = .ok system)
    (_hNoMemoize : system.noMemoize = true)
    (rom : MutWireROM F) (romValid : rom.Valid)
    (mutRows : List (MutChip F × Row F))
    (mutRowsValid : ∀ p ∈ mutRows, p.1 ∈ system.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2)
    (pureRows : List (MutChip F × Row F))
    (pureRowsValid : ∀ p ∈ pureRows, p.1 ∈ system.chips ∧ p.1.isMutable = false ∧ p.1.ValidRow rom p.2)
    (isMap : MutMessage F → Bool)
    (hIsMap : ∀ m, isMap m = true → system.MapClaim m)
    (rootClaim : Telescoping.CallClaim (MutCallPayload F) F)
    (rootClaimEq : root.callClaim? = some rootClaim)
    (rootTInZero : rootClaim.tIn = 0)
    (allocs : List (OfflineRam.AllocEntry F))
    (allocsValid : OfflineRam.AllocTableValid allocs)
    (finals : List (OfflineRam.FinalEntry F))
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hCallBound : max mutRows.length
      (1 + (mutRows.flatMap fun p => p.1.activeFnMutCalls p.2).length) < bound)
    (hPureBound : max pureRows.length
      ((mutRowsPureDemands mutRows).length + totalPureSubcalls pureRows) + 1 ≤ bound)
    (hAllocBound : allocs.length < bound)
    (hRamBound : (activeRamOpsEval mutRows).length + finals.length < bound)
    (hMutCallField :
      fnMutProvideFieldLedger mutRows - fnMutDemandFieldLedger mutRows rootClaim = 0)
    (hPureCallField :
      NoMemoize.provideLedger (F := F) (toNoMemoizePureRows pureRows) -
        NoMemoize.demandLedger (F := F) (toNoMemoizePureRows pureRows)
          (mutRowsPureDemands mutRows) isMap = 0)
    (sliceInitTables : List (Nat × List (Slice.SliceInitRow F)) := [])
    (sliceInitTablesValid : ∀ t ∈ sliceInitTables, Slice.ValidSliceInitTable t.1 t.2 := by simp)
    (sliceInitTablesBound : ∀ t ∈ sliceInitTables, t.2.length < sliceBound := by simp)
    (hSliceCallBound : max (allSliceInitProvidedCalls sliceInitTables).length
      (allSliceInitDemandedCalls mutRows).length < bound := by
        simp [allSliceInitProvidedCalls, allSliceInitDemandedCalls]; omega)
    (hSliceRamBound : (activeRamOpsEval mutRows).length +
      (allSliceInitRamEvents sliceInitTables).length < bound := by
        simp [allSliceInitRamEvents]; omega)
    (hSliceCallField : sliceInitCallFieldLedger mutRows sliceInitTables = 0 := by
        simp [sliceInitCallFieldLedger, allSliceInitProvidedCalls, allSliceInitDemandedCalls])
    (hAllocField : rawAllocFieldLedgerWithSlices mutRows sliceInitTables allocs = 0)
    (hRamField : rawRamFieldLedgerWithSlices mutRows sliceInitTables finals = 0) :
    AcceptedMutTrace system root :=
  let hPureSmall : OfflineRam.SmallCast F
      (max pureRows.length ((mutRowsPureDemands mutRows).length + totalPureSubcalls pureRows) + 1) :=
    OfflineRam.smallCast_mono small hPureBound
  let hPureAll := noMemoize_pureDerives_of_fieldLedger compiled romValid pureRowsValid
    hIsMap hPureSmall hPureCallField
  AcceptedMutTrace.ofFieldLedgers rom romValid mutRows mutRowsValid
    (fun p hp msg hprem hnone =>
      hPureAll msg (List.mem_flatMap.mpr ⟨p, hp, List.mem_filter.mpr ⟨hprem, by simp [hnone]⟩⟩))
    rootClaim rootClaimEq rootTInZero allocs allocsValid finals small
    hCallBound hAllocBound hRamBound hMutCallField
    sliceInitTables sliceInitTablesValid sliceInitTablesBound
    hSliceCallBound hSliceRamBound hSliceCallField hAllocField hRamField

/-- Core bridge lemma (`acceptedMutTrace_tree_and_ram`):
Composes `Slice.sliceInit_segments_sound` + `compile_mutable_validTiming` +
`Telescoping.rooted_tree_unique` + `TsRangeCheck.valid_implies_diff_bound` +
`OfflineRam.ram_replay_sound` to show that every `AcceptedMutTrace` meeting
`SmallCast F (trace.totalOwnTicks + 2 ^ 50)` partitions all `<SLICE_INIT:w>` tables into
valid segments `segs` and determines a unique complete finite execution `MutTree` visiting
every active mutable function row and `<SLICE_INIT:w>` leaf exactly once, whose
chronological `execTreeRamEvents` have strictly increasing timestamps in
`[1, trace.totalOwnTicks)` and replay cleanly from the empty store. -/
theorem acceptedMutTrace_tree_and_ram [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {root : MutMessage F} (trace : AcceptedMutTrace system root)
    (hSmall : OfflineRam.SmallCast F (trace.totalOwnTicks + 2 ^ 50)) :
    ∃ segs : List (SliceSegment F),
      (∀ s ∈ segs, 1 ≤ s.len ∧ s.len < sliceBound ∧ (s.len : F) ≠ 0 ∧ s.init.length = s.width) ∧
      (segs.map (·.len)).sum ≤ trace.totalSliceInitRows ∧
      allSliceInitProvidedCalls trace.sliceInitTables = segs.map SliceSegment.toSliceInitCall ∧
      allSliceInitAllocs trace.sliceInitTables = segs.flatMap SliceSegment.toAllocs ∧
      allSliceInitRamEvents trace.sliceInitTables = segs.flatMap SliceSegment.toRamTuples ∧
      let execRows := trace.execRows segs
      ∃! t : Telescoping.MutTree (activeExecRows execRows),
        t.WellFormed ∧
        ((activeExecRows execRows)[t.rootIdx]).claim = trace.execRootClaim ∧
        t.indices.Perm (List.finRange (activeExecRows execRows).length) ∧
        (execTreeRamEvents execRows t).Pairwise (fun a b => a.curTs < b.curTs) ∧
        (∀ e ∈ execTreeRamEvents execRows t, 1 ≤ e.curTs ∧ e.curTs < trace.totalOwnTicks) ∧
        (∃ finalState, OfflineRam.replay (fun _ => none) (execTreeRamEvents execRows t) =
          some finalState) := by
  have hTableSmall : ∀ t ∈ trace.sliceInitTables, OfflineRam.SmallCast F (t.2.length + 2) := by
    intro t ht
    have hlt : t.2.length < sliceBound := trace.sliceInitTablesBound t ht
    refine OfflineRam.smallCast_mono hSmall ?_
    unfold sliceBound at hlt
    omega
  obtain ⟨segs, hSegs, hSegSum, hCallsEq, hAllocsEq, hRamEq⟩ :=
    sliceInitTables_segments_sound trace.sliceInitTablesValid trace.sliceInitTablesBound hTableSmall
  let execRows := trace.execRows segs
  have hwfMut : ∀ p ∈ trace.mutRows, p.1.wellFormed = true :=
    fun p hp => (trace.mutRowsValid p hp).2.2.1
  have hwfExec : ∀ r ∈ execRows,
      match r with
      | .func chip _ => chip.wellFormed = true
      | .slice seg => 1 ≤ seg.len := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact hwfMut p hp
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact (hSegs s hs).1
  have htiming : ∀ r ∈ activeExecRows execRows, r.ValidTiming := by
    intro r hr
    obtain ⟨er, her, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp her with her | her
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp her
      obtain ⟨hmem, hmut, hval⟩ := trace.mutRowsValid p hp
      exact (MutChip.toExecMutRow_validTiming_and_ownTicks compiled hmem hmut hval.2.2.1).1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp her
      exact SliceSegment.validTiming (hSegs s hs).1
  have hTotalLe : ((activeExecRows execRows).map (·.ownTicks)).sum ≤ trace.totalOwnTicks := by
    have hFnSum :
        ((trace.mutRows.map fun p => ExecRow.func p.1 p.2).map
          fun er => er.toActiveMutRow.ownTicks).sum =
        (trace.activeRows.map (·.ownTicks)).sum := by
      simp only [List.map_map, Function.comp_def, AcceptedMutTrace.activeRows, activeMutRows]
      congr 1
      apply List.map_congr_left
      intro p hp
      obtain ⟨hmem, hmut, hval⟩ := trace.mutRowsValid p hp
      exact (MutChip.toExecMutRow_validTiming_and_ownTicks compiled hmem hmut hval.2.2.1).2.1
    have hSegSumEq :
        ((segs.map ExecRow.slice).map fun er => er.toActiveMutRow.ownTicks).sum =
        (segs.map (·.len)).sum := by
      simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro s hs
      exact SliceSegment.ownTicks_eq (hSegs s hs).1
    have hSplit : ((activeExecRows execRows).map (·.ownTicks)).sum =
        ((trace.mutRows.map fun p => ExecRow.func p.1 p.2).map
          fun er => er.toActiveMutRow.ownTicks).sum +
        ((segs.map ExecRow.slice).map fun er => er.toActiveMutRow.ownTicks).sum := by
      simp [execRows, AcceptedMutTrace.execRows, activeExecRows, List.map_append, List.sum_append,
        List.map_map, Function.comp_def]
    rw [hSplit, hFnSum, hSegSumEq]
    unfold AcceptedMutTrace.totalOwnTicks AcceptedMutTrace.totalSliceInitRows
    omega
  have hchar : ∀ k : Nat, 0 < k → k ≤ ((activeExecRows execRows).map (·.ownTicks)).sum →
      (k : F) ≠ 0 := by
    intro k hkpos hkle hzero
    have hklt : k < trace.totalOwnTicks + 2 ^ 50 := by omega
    have := hSmall k hklt hzero
    omega
  have hExecBal : Telescoping.MutCallBalanced (activeExecRows execRows) trace.execRootClaim :=
    execMutCallBalanced_of_parts hwfMut trace.mutCallBal trace.sliceInitCallBal hCallsEq
  obtain ⟨t, ⟨htWf, hrootClaim, hpermIdx⟩, huniq⟩ :=
    Telescoping.rooted_tree_unique hExecBal htiming hchar
  have hRootStart : ((activeExecRows execRows)[t.rootIdx]).claim.tIn = ((0 : Nat) : F) := by
    rw [hrootClaim]
    simpa [AcceptedMutTrace.execRootClaim, liftFnCallClaim] using trace.rootTInZero
  have hwalk := walkExecTreeRamEventPairs_spec hwfExec htiming t htWf 0 hRootStart
  rcases hwalk with ⟨hEndEq, _, hPairsBound, hRootFnGe1, hPairsPw, hPairsPerm, hPairsOrig⟩
  have hRootIsFn : ∃ chip row,
      execRows[t.rootIdx.val]'(by simpa using t.rootIdx.isLt) = .func chip row := by
    cases hrow : execRows[t.rootIdx.val]'(by simpa using t.rootIdx.isLt) with
    | func chip row => exact ⟨chip, row, rfl⟩
    | slice seg =>
        exfalso
        have hc := hrootClaim
        simp only [activeExecRows_getElem_fin, hrow, ExecRow.toActiveMutRow,
          SliceSegment.toActiveMutRow, sliceInitCallToExecClaim,
          AcceptedMutTrace.execRootClaim, liftFnCallClaim, Telescoping.CallClaim.mk.injEq] at hc
        cases hc.1
  have hTreeTicks : t.totalOwnTicks = ((activeExecRows execRows).map (·.ownTicks)).sum := by
    rw [t.totalOwnTicks_eq_indices_sum, (hpermIdx.map _).sum_eq]
    have hmapFin : (List.finRange (activeExecRows execRows).length).map
        (fun i => (activeExecRows execRows)[i].ownTicks) =
        (activeExecRows execRows).map (·.ownTicks) := by
      apply List.ext_getElem (by simp)
      intro k hk _
      simp
    exact congrArg List.sum hmapFin
  have hEndLe : (walkExecTreeRamEventPairs execRows t 0).1 ≤ trace.totalOwnTicks := by
    omega
  have hfst := (walkExecTreeRamEventPairs_fst execRows t 0).2
  have hSorted : (execTreeRamEvents execRows t).Pairwise (fun a b => a.curTs < b.curTs) := by
    have hcurMap : (execTreeRamEvents execRows t).map (·.curTs) =
        (walkExecTreeRamEventPairs execRows t 0).2.map (fun p => p.1.curTs) := by
      unfold execTreeRamEvents
      rw [← hfst, List.map_map]
      rfl
    exact List.pairwise_map.mp (hcurMap ▸ hPairsPw)
  have hEventBounds : ∀ e ∈ execTreeRamEvents execRows t,
      1 ≤ e.curTs ∧ e.curTs < trace.totalOwnTicks := by
    intro e he
    unfold execTreeRamEvents at he
    rw [← hfst] at he
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp he
    obtain ⟨chip, row, hfn⟩ := hRootIsFn
    have hge1 := hRootFnGe1 chip row hfn pair hpair
    have ⟨_, hlt, _⟩ := hPairsBound pair hpair
    exact ⟨hge1, lt_of_lt_of_le hlt hEndLe⟩
  have hEvMeta : ∀ e ∈ execTreeRamEvents execRows t,
      (e.kind = .read → e.newVal = e.oldVal) ∧
      e.newVal.length = e.width ∧
      OfflineRam.TsRangeBound F 48 e := by
    intro e he
    unfold execTreeRamEvents at he
    rw [← hfst] at he
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp he
    have htsCast : pair.2 = (pair.1.curTs : F) := (hPairsBound pair hpair).2.2
    rcases hPairsOrig pair hpair with ⟨chip, row, hfnMem, op, hopActive, hpairEq⟩ |
        ⟨seg, hsegMem, hkindAlloc, hvalEq, hwidEq⟩
    · have hpMem : (chip, row) ∈ trace.mutRows := by
        rcases List.mem_append.mp hfnMem with h1 | h2
        · obtain ⟨q, hq, hEq⟩ := List.mem_map.mp h1
          cases hEq; exact hq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2
          cases hEq
      obtain ⟨hmemChip, hmutChip, hvalChip⟩ := trace.mutRowsValid (chip, row) hpMem
      have hramFilter := (compile_mutable_validTiming compiled hmemChip hmutChip hvalChip.2.2.1).2.2.2.1
      have hopInFilter : op ∈ chip.ramOps.filter (fun o => decide (o.enable.denote row.assignment = 1)) := by
        simpa [MutChip.activeRamOps, ← hramFilter] using hopActive
      obtain ⟨hopInChip, hopEn⟩ := List.mem_filter.mp hopInFilter
      have hopEn1 : op.enable.denote row.assignment = 1 := of_decide_eq_true hopEn
      obtain ⟨hwidOp, hreadOp, htsOp⟩ := compile_ramOps_props compiled hmemChip op hopInChip
      have hpair1 : pair.1 = op.toOfflineEvent row.assignment pair.1.curTs :=
        congrArg Prod.fst hpairEq
      have hpair2 : pair.2 = op.curTs.denote row.assignment :=
        congrArg Prod.snd hpairEq
      have hcurCast : op.curTs.denote row.assignment = (pair.1.curTs : F) :=
        hpair2.symm.trans htsCast
      refine ⟨?_, ?_, ?_⟩
      · intro hkind
        rw [hpair1] at hkind ⊢
        have hk : op.kind = .read := (RamOpKind.toOffline_eq_read op.kind).mp hkind
        simp [RamOp.toOfflineEvent, hreadOp hk]
      · rw [hpair1]
        simp [RamOp.toOfflineEvent, MutWireValue.map, hwidOp]
      · intro hne
        rw [hpair1] at hne ⊢
        have hk : op.kind ≠ .alloc := fun h => hne ((RamOpKind.toOffline_eq_alloc op.kind).mpr h)
        obtain ⟨chk, hchkMem, hchkCur, hchkPrev, hchkEn, hchkLen⟩ := htsOp hk
        have hchkValid := hvalChip.2.2.2.2.1 chk hchkMem
        have hchkEn1 : chk.enable.denote row.assignment = 1 := by rwa [hchkEn]
        obtain ⟨d, hd, hdiff⟩ := TsRangeCheck.valid_implies_diff_bound hchkValid hchkEn1 hchkLen
        rw [hchkCur, hchkPrev, hcurCast] at hdiff
        exact ⟨d, hd, hdiff⟩
    · have hsMem : seg ∈ segs := by
        rcases List.mem_append.mp hsegMem with h1 | h2
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h1
          cases hEq
        · obtain ⟨s, hs, hEq⟩ := List.mem_map.mp h2
          cases hEq; exact hs
      have hInitLen : seg.init.length = seg.width := (hSegs seg hsMem).2.2.2
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [hkindAlloc] at h; cases h
      · rw [hvalEq, hwidEq, hInitLen]
      · intro h; exact (h hkindAlloc).elim
  have hpermRaw : ((execTreeRamEvents execRows t).map offlineEventToFieldTuple).Perm
      ((activeRamOpsEval trace.mutRows).map RamOpEval.toFieldTuple ++
       (allSliceInitRamEvents trace.sliceInitTables).map sliceRamTupleToFieldTuple) := by
    have hmapEq : (execTreeRamEvents execRows t).map offlineEventToFieldTuple =
        (walkExecTreeRamEventPairs execRows t 0).2.map RamEventPair.toRawTuple := by
      unfold execTreeRamEvents
      rw [← hfst, List.map_map]
      apply List.map_congr_left
      intro pair hpair
      have htsEq : pair.2 = (pair.1.curTs : F) := (hPairsBound pair hpair).2.2
      simp [offlineEventToFieldTuple, RamEventPair.toRawTuple, htsEq]
    rw [hmapEq, hRamEq]
    have hflatPerm := perm_flatMap_fin
      (fun i : Fin (activeExecRows execRows).length =>
        (execRows[i.val]'(by simpa using i.isLt)).rawRamTuples) hpermIdx
    exact hPairsPerm.trans (finRange_flatMap_execRows trace.mutRows segs ▸ hflatPerm)
  have hAllocBal : OfflineRam.allocBalance (execTreeRamEvents execRows t) trace.allocs :=
    (allocBalance_execTree_iff_raw (allSliceInitRamEvents_map_allocs trace.sliceInitTables)
      hpermRaw).mpr trace.allocBal
  have hRamBal : OfflineRam.ramBalance (execTreeRamEvents execRows t) trace.finals :=
    (ramBalance_execTree_iff_raw hpermRaw).mpr trace.ramBal
  have hSmall48 : OfflineRam.SmallCast F (trace.totalOwnTicks + 2 ^ 48) :=
    OfflineRam.smallCast_mono hSmall (by omega)
  have hReplay := OfflineRam.ram_replay_sound (T_max := trace.totalOwnTicks) (K := 48)
    hSorted (fun e he => (hEventBounds e he).2)
    (fun e he => (hEvMeta e he).1) (fun e he => (hEvMeta e he).2.1)
    trace.allocsValid hAllocBal hRamBal
    (fun e he => (hEvMeta e he).2.2) hSmall48
  refine ⟨segs, hSegs, hSegSum, hCallsEq, hAllocsEq, hRamEq, t,
    ⟨htWf, hrootClaim, hpermIdx, hSorted, hEventBounds, hReplay⟩, ?_⟩
  intro t' ⟨htWf', hroot', hperm', _, _, _⟩
  exact huniq t' ⟨htWf', hroot', hperm'⟩

/-! ## 5. Width-Partitioned Expression Soundness, `pureDerives_sound`, and `mutTree_evalFn_sound` -/

/-- Semantic soundness oracle for an enabled pure send (`timing = none`) under width-partitioned
RAM sync `WidthRamSync`: produces a big-step `EvalFn` leaving `ram` identically unchanged. -/
def PureSendSoundWidth [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutROM F)
    (a : Var → F) (send : MutSend F) : Prop :=
  send.timing = none → send.enable.denote a = 1 →
    ∀ (heap : MutHeap F) (ram : MutRam F) (wr : List (F × MutValue F))
      (wArgs : List (MutValue F)) (wRes : MutValue F) (sArgs : List (MutSourceValue F)),
      WidthRamSync program.enums rom heap ram wr →
      Compiler.DecodesValues program.enums
        (send.args.map (MutWireValue.map (ArithExpr.denote a))) wArgs →
      (send.result.map a).decode program.enums = some wRes →
      List.Forall₂ (Represents rom heap (ramSchema wr)) sArgs wArgs →
      ∃ sRes heap',
        EvalFn program send.channel sArgs (heap, ram) sRes (heap', ram) ∧
        heap <+: heap' ∧
        Represents rom heap' (ramSchema wr) sRes wRes

/-- Semantic oracle for a single child subtree in an execution `MutTree`:
either a mutable function call (`fnCall`) or a `<SLICE_INIT:w>` bulk allocation leaf (`sliceInit`). -/
structure ChildExecEntry [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutROM F) where
  claim : Telescoping.CallClaim (MutExecPayload F) F
  walk : Nat → Nat × List (OfflineRam.RamEvent F)
  soundFn : ∀ {name args res tIn tOut},
      claim = ⟨.fnCall (name, args, res), tIn, tOut⟩ →
      ∀ (start : Nat) (rmap rmap' : OfflineRam.RamMap F)
        (heap : MutHeap F) (ram : MutRam F) (wr : List (F × MutValue F))
        (wArgs : List (MutValue F)) (wRes : MutValue F) (sArgs : List (MutSourceValue F)),
        OfflineRam.replay rmap (walk start).2 = some rmap' →
        WidthRamSync program.enums rom heap ram wr →
        RamMapSync program.enums rmap wr →
        Compiler.DecodesValues program.enums args wArgs →
        res.decode program.enums = some wRes →
        List.Forall₂ (Represents rom heap (ramSchema wr)) sArgs wArgs →
        ∃ sRes heap' ram' wr',
          EvalFn program name sArgs (heap, ram) sRes (heap', ram') ∧
          heap <+: heap' ∧
          ramSchema wr <+: ramSchema wr' ∧
          WidthRamSync program.enums rom heap' ram' wr' ∧
          RamMapSync program.enums rmap' wr' ∧
          Represents rom heap' (ramSchema wr') sRes wRes
  soundSlice : ∀ {w lenF initWords baseF tIn tOut},
      claim = ⟨.sliceInit w lenF initWords baseF, tIn, tOut⟩ →
      ∃ lenNat : Nat,
        1 ≤ lenNat ∧ lenNat < sliceBound ∧
        lenF = (lenNat : F) ∧
        initWords.length = w ∧
        ∀ start : Nat,
          (walk start).2 = Slice.segmentToOfflineRamEvents w lenNat baseF start initWords

/-- Single-row soundness bundle on a compiler `BuildState` using width-partitioned `PureSendSoundWidth`. -/
structure WidthBuildSound [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (a : Var → F) (state : Compiler.BuildState F) : Prop where
  constraints : Satisfies state.constraints.toList a
  memory : ∀ m ∈ state.memory.toList, m.Valid rom a
  rangeChecks : ∀ rc ∈ state.rangeChecks.toList, rc.Valid a
  pureCalls : ∀ s ∈ state.sends.toList, PureSendSoundWidth program (rom.decode program.enums) a s

theorem WidthBuildSound.of_mono [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {a : Var → F} {s₁ s₂ : Compiler.BuildState F}
    (hm : Compiler.StateMono s₁ s₂) (h : WidthBuildSound program rom a s₂) :
    WidthBuildSound program rom a s₁ :=
  ⟨hm.satisfies h.constraints,
   fun m hmem => h.memory m (hm.memory.subset hmem),
   fun rc hrc => h.rangeChecks rc (hm.rangeChecks.subset hrc),
   fun s hs => h.pureCalls s (hm.sends.subset hs)⟩

private theorem emitRange48_width_sound [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {enable val : ArithExpr F} {before after : Compiler.BuildState F}
    (compiled : Compiler.emitRange48 enable val before = .ok ((), after))
    {a : Var → F} (hsound : WidthBuildSound program rom a after)
    (hact : enable.denote a = 1) :
    Slice.InRange48 F (val.denote a) := by
  simp only [Compiler.emitRange48] at compiled
  obtain ⟨l0, _, _, r1⟩ := Compiler.bind_ok.mp compiled
  obtain ⟨l1, _, _, r2⟩ := Compiler.bind_ok.mp r1
  obtain ⟨l2, _, _, r3⟩ := Compiler.bind_ok.mp r2
  obtain ⟨⟨⟩, _, _, r4⟩ := Compiler.bind_ok.mp r3
  obtain ⟨⟨⟩, _, _, h6⟩ := Compiler.bind_ok.mp r4
  simp only [Compiler.emitRangeCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
  subst after
  have hchk := hsound.rangeChecks ⟨val, [l0, l1, l2], enable⟩ (by simp)
  exact Range48Check.valid_implies_inRange48 hchk (by rw [hact]; exact one_ne_zero)

/-- Split child execution entries and `OfflineRam.replay` cleanly across `e₁ ++ e₂`. -/
private theorem split_activeEvents_replay [Field F] [DecidableEq F]
    {program : MutProgram F} {rom : MutROM F} {a : Var → F}
    {e₁ e₂ : List (ActiveEvent F)}
    {childSpecs : List (ChildExecEntry program rom)}
    {cur : Nat} {rmap rmap' : OfflineRam.RamMap F}
    (hclaims : childSpecs.map (·.claim) = activeEventExecClaims a (e₁ ++ e₂))
    (htim : ∀ s, ActiveEvent.call s ∈ e₁ ++ e₂ → s.timing.isSome = true)
    (hrep : OfflineRam.replay rmap
      (walkActiveEventsWith a (e₁ ++ e₂) (childSpecs.map (·.walk)) cur).2 = some rmap') :
    let k := countActiveChildEvents e₁
    let c₁ := childSpecs.take k
    let c₂ := childSpecs.drop k
    let midCur := (walkActiveEventsWith a e₁ (c₁.map (·.walk)) cur).1
    c₁.map (·.claim) = activeEventExecClaims a e₁ ∧
    c₂.map (·.claim) = activeEventExecClaims a e₂ ∧
    (∀ s, ActiveEvent.call s ∈ e₁ → s.timing.isSome = true) ∧
    (∀ s, ActiveEvent.call s ∈ e₂ → s.timing.isSome = true) ∧
    ∃ rmapMid,
      OfflineRam.replay rmap (walkActiveEventsWith a e₁ (c₁.map (·.walk)) cur).2 = some rmapMid ∧
      OfflineRam.replay rmapMid (walkActiveEventsWith a e₂ (c₂.map (·.walk)) midCur).2 = some rmap' := by
  have htim₁ : ∀ s, ActiveEvent.call s ∈ e₁ → s.timing.isSome = true :=
    fun s hs => htim s (List.mem_append_left _ hs)
  have htim₂ : ∀ s, ActiveEvent.call s ∈ e₂ → s.timing.isSome = true :=
    fun s hs => htim s (List.mem_append_right _ hs)
  have hkEq : countActiveChildEvents e₁ = (activeEventExecClaims a e₁).length :=
    (activeEventExecClaims_length_eq_count a e₁ htim₁).symm
  rw [activeEventExecClaims_append] at hclaims
  have htake : (childSpecs.take (countActiveChildEvents e₁)).map (·.claim) =
      activeEventExecClaims a e₁ := by
    rw [List.map_take, hclaims, hkEq, List.take_left]
  have hdrop : (childSpecs.drop (countActiveChildEvents e₁)).map (·.claim) =
      activeEventExecClaims a e₂ := by
    rw [List.map_drop, hclaims, hkEq, List.drop_left]
  have hle : countActiveChildEvents e₁ ≤ (childSpecs.map (·.walk)).length := by
    have hlenAll : childSpecs.length =
        (activeEventExecClaims a e₁).length + (activeEventExecClaims a e₂).length := by
      simpa using congrArg List.length hclaims
    rw [List.length_map, hlenAll, hkEq]
    omega
  have hwalk := walkActiveEventsWith_append a e₁ e₂ (childSpecs.map (·.walk)) hle cur
  rw [hwalk] at hrep
  have hmapTake : (childSpecs.map (·.walk)).take (countActiveChildEvents e₁) =
      (childSpecs.take (countActiveChildEvents e₁)).map (·.walk) := List.map_take.symm
  have hmapDrop : (childSpecs.map (·.walk)).drop (countActiveChildEvents e₁) =
      (childSpecs.drop (countActiveChildEvents e₁)).map (·.walk) := List.map_drop.symm
  simp only [hmapTake, hmapDrop] at hrep
  obtain ⟨rmapMid, hr1, hr2⟩ := offlineReplay_append hrep
  exact ⟨htake, hdrop, htim₁, htim₂, rmapMid, hr1, hr2⟩

private theorem split_activeEvents_pure_or_mut [Field F] [DecidableEq F]
    {program : MutProgram F} {rom : MutROM F} {a : Var → F}
    {isMutable : Bool} {e₁ e₂ : List (ActiveEvent F)}
    {childSpecs : List (ChildExecEntry program rom)}
    {cur : Nat} {rmap rmap' : OfflineRam.RamMap F}
    (hclaims : childSpecs.map (·.claim) = activeEventExecClaims a (e₁ ++ e₂))
    (htim : ∀ s, ActiveEvent.call s ∈ e₁ ++ e₂ → s.timing.isSome = true)
    (hrep : isMutable = true → OfflineRam.replay rmap
      (walkActiveEventsWith a (e₁ ++ e₂) (childSpecs.map (·.walk)) cur).2 = some rmap') :
    let k := countActiveChildEvents e₁
    let c₁ := childSpecs.take k
    let c₂ := childSpecs.drop k
    let midCur := (walkActiveEventsWith a e₁ (c₁.map (·.walk)) cur).1
    c₁.map (·.claim) = activeEventExecClaims a e₁ ∧
    c₂.map (·.claim) = activeEventExecClaims a e₂ ∧
    (∀ s, ActiveEvent.call s ∈ e₁ → s.timing.isSome = true) ∧
    (∀ s, ActiveEvent.call s ∈ e₂ → s.timing.isSome = true) ∧
    ∃ rmapMid,
      (isMutable = true →
        OfflineRam.replay rmap (walkActiveEventsWith a e₁ (c₁.map (·.walk)) cur).2 = some rmapMid) ∧
      (isMutable = true →
        OfflineRam.replay rmapMid (walkActiveEventsWith a e₂ (c₂.map (·.walk)) midCur).2 = some rmap') := by
  cases isMutable with
  | true =>
      obtain ⟨h1, h2, h3, h4, rmapMid, hr1, hr2⟩ :=
        split_activeEvents_replay hclaims htim (hrep rfl)
      exact ⟨h1, h2, h3, h4, rmapMid, fun _ => hr1, fun _ => hr2⟩
  | false =>
      have htim₁ : ∀ s, ActiveEvent.call s ∈ e₁ → s.timing.isSome = true :=
        fun s hs => htim s (List.mem_append_left _ hs)
      have htim₂ : ∀ s, ActiveEvent.call s ∈ e₂ → s.timing.isSome = true :=
        fun s hs => htim s (List.mem_append_right _ hs)
      have hkEq : countActiveChildEvents e₁ = (activeEventExecClaims a e₁).length :=
        (activeEventExecClaims_length_eq_count a e₁ htim₁).symm
      rw [activeEventExecClaims_append] at hclaims
      refine ⟨by rw [List.map_take, hclaims, hkEq, List.take_left],
        by rw [List.map_drop, hclaims, hkEq, List.drop_left],
        htim₁, htim₂, rmap, (fun h => by cases h), (fun h => by cases h)⟩

private def LowerExprWidthP [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutWireROM F)
    (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Compiler.Lowered F}
    {before after : Compiler.BuildState F},
    sizeOf expr ≤ n →
    Compiler.lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after) →
    ∀ {a : Var → F}, WidthBuildSound program rom a after →
    enable.denote a = 1 →
    ∀ {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F},
    Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals →
    ∀ {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
      {rmap rmap' : OfflineRam.RamMap F} {cur : Nat}
      {childSpecs : List (ChildExecEntry program (rom.decode program.enums))},
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    WidthRamSync program.enums (rom.decode program.enums) heap ram wr →
    (isMutable = true → RamMapSync program.enums rmap wr) →
    childSpecs.map (·.claim) = activeEventExecClaims a (MutEvent.activeEvents a res.events) →
    (∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents a res.events → s.timing.isSome = true) →
    (isMutable = true →
      OfflineRam.replay rmap
        (walkActiveEventsWith a (MutEvent.activeEvents a res.events)
          (childSpecs.map (·.walk)) cur).2 = some rmap') →
    ∃ wVal sVal heap' ram' wr',
      (res.value.map (ArithExpr.denote a)).decode program.enums = some wVal ∧
      EvalExpr program sLocals expr (heap, ram) sVal (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      WidthRamSync program.enums (rom.decode program.enums) heap' ram' wr' ∧
      (isMutable = true → RamMapSync program.enums rmap' wr') ∧
      (isMutable = false → ram' = ram ∧ wr' = wr) ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sVal wVal

private def LowerArgsWidthP [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutWireROM F)
    (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {args : List (MutExpr F)}
    {vals : List (Compiler.Symbolic F)} {nextTs : ArithExpr F} {evs : List (MutEvent F)}
    {before after : Compiler.BuildState F},
    sizeOf args ≤ n →
    Compiler.lowerArgs program function isMutable locals enable curTs args before =
      .ok ((vals, nextTs, evs), after) →
    ∀ {a : Var → F}, WidthBuildSound program rom a after →
    enable.denote a = 1 →
    ∀ {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F},
    Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals →
    ∀ {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
      {rmap rmap' : OfflineRam.RamMap F} {cur : Nat}
      {childSpecs : List (ChildExecEntry program (rom.decode program.enums))},
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    WidthRamSync program.enums (rom.decode program.enums) heap ram wr →
    (isMutable = true → RamMapSync program.enums rmap wr) →
    childSpecs.map (·.claim) = activeEventExecClaims a (MutEvent.activeEvents a evs) →
    (∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents a evs → s.timing.isSome = true) →
    (isMutable = true →
      OfflineRam.replay rmap
        (walkActiveEventsWith a (MutEvent.activeEvents a evs)
          (childSpecs.map (·.walk)) cur).2 = some rmap') →
    ∃ wVals sVals heap' ram' wr',
      Compiler.DecodesValues program.enums (vals.map (MutWireValue.map (ArithExpr.denote a))) wVals ∧
      EvalArgs program sLocals args (heap, ram) sVals (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      WidthRamSync program.enums (rom.decode program.enums) heap' ram' wr' ∧
      (isMutable = true → RamMapSync program.enums rmap' wr') ∧
      (isMutable = false → ram' = ram ∧ wr' = wr) ∧
      List.Forall₂ (Represents (rom.decode program.enums) heap' (ramSchema wr')) sVals wVals

private def LowerArmsWidthP [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutWireROM F)
    (n : Nat) : Prop :=
  ∀ {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {scrutinee : Compiler.Symbolic F} {scrutTs : ArithExpr F} {result : Compiler.Symbolic F}
    {tJoinOpt : Option (ArithExpr F)} {remaining : ArithExpr F}
    {arms : List (MutPattern F × MutExpr F)}
    {armInfo : List (ArithExpr F × List (MutEvent F))}
    {before after : Compiler.BuildState F},
    sizeOf arms ≤ n →
    Compiler.lowerArms program function isMutable locals scrutinee scrutTs result
      tJoinOpt remaining arms before = .ok (armInfo, after) →
    ∀ {a : Var → F}, WidthBuildSound program rom a after →
    remaining.denote a = 1 →
    ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 →
    ∀ {wScrut : MutValue F} {sScrut : MutSourceValue F},
    (scrutinee.map (ArithExpr.denote a)).decode program.enums = some wScrut →
    ∀ {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
      {rmap rmap' : OfflineRam.RamMap F} {cur : Nat}
      {childSpecs : List (ChildExecEntry program (rom.decode program.enums))},
    Represents (rom.decode program.enums) heap (ramSchema wr) sScrut wScrut →
    ∀ {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F},
    Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals →
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    WidthRamSync program.enums (rom.decode program.enums) heap ram wr →
    (isMutable = true → RamMapSync program.enums rmap wr) →
    childSpecs.map (·.claim) = activeEventExecClaims a (MutEvent.activeEventsArms a armInfo) →
    (∀ s, ActiveEvent.call s ∈ MutEvent.activeEventsArms a armInfo → s.timing.isSome = true) →
    (isMutable = true →
      OfflineRam.replay rmap
        (walkActiveEventsWith a (MutEvent.activeEventsArms a armInfo)
          (childSpecs.map (·.walk)) cur).2 = some rmap') →
    ∃ bindings body wOut sOut heap' ram' wr',
      selectArm sScrut arms = some (bindings, body) ∧
      (result.map (ArithExpr.denote a)).decode program.enums = some wOut ∧
      EvalExpr program (bindings ++ sLocals) body (heap, ram) sOut (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      WidthRamSync program.enums (rom.decode program.enums) heap' ram' wr' ∧
      (isMutable = true → RamMapSync program.enums rmap' wr') ∧
      (isMutable = false → ram' = ram ∧ wr' = wr) ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sOut wOut

private theorem lowerExpr_width_step [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid) {n : Nat}
    (ihExpr : LowerExprWidthP program rom n)
    (ihArgs : LowerArgsWidthP program rom n)
    (ihArms : LowerArmsWidthP program rom n) :
    LowerExprWidthP program rom (n + 1) := by
  intro function isMutable locals enable curTs expr res before after hsz compiled a hsound hact
    sLocals wLocals hdecLoc heap ram wr rmap rmap' cur childSpecs
    hrepLoc hsync hmap hclaims htim hrep
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  have hromD : (rom.decode program.enums).Valid := MutWireROM.decode_valid hrom
  cases expr with
  | literal value =>
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [Compiler.lowerExpr] using compiled)
      have hrmEq : isMutable = true → rmap' = rmap := by
        intro hm
        have := hrep hm
        simp [walkActiveEventsWith, OfflineRam.replay] at this
        exact this.symm
      exact ⟨.field value, .field value, heap, ram, wr,
        Compiler.decode_field program.enums value, .literal,
        List.prefix_refl _, List.prefix_refl _, hsync,
        fun hm => hrmEq hm ▸ hmap hm, fun _ => ⟨rfl, rfl⟩, .field value⟩
  | var name =>
      cases hf : locals.find? (·.1 == name) with
      | none => simp [Compiler.lowerExpr, hf] at compiled
      | some pair =>
          rcases pair with ⟨key, val⟩
          have hkey : key = name := by simpa using List.find?_some hf
          subst key
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp
            (by simpa only [Compiler.lowerExpr, hf] using compiled)
          have hrmEq : isMutable = true → rmap' = rmap := by
            intro hm
            have := hrep hm
            simp [walkActiveEventsWith, OfflineRam.replay] at this
            exact this.symm
          obtain ⟨wVal, hwFind, hwDec⟩ :=
            Compiler.DecodesEnvironment.find hdecLoc name (Compiler.localsEnvironment_find hf)
          obtain ⟨sVal, hsFind, hsRep⟩ := RepresentsEnv.find hrepLoc name hwFind
          exact ⟨wVal, sVal, heap, ram, wr, hwDec, .var hsFind,
            List.prefix_refl _, List.prefix_refl _, hsync,
            fun hm => hrmEq hm ▸ hmap hm, fun _ => ⟨rfl, rfl⟩, hsRep⟩
  | tuple items =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨⟨vals, ts', evs⟩, _, hargs, fin⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      obtain ⟨wVals, sVals, h', r', wr', hdec, heval, hHp, hSp, hSy, hMp, hPu, hRep⟩ :=
        ihArgs (by simp at hsz; omega) hargs hsound hact hdecLoc hrepLoc hsync hmap
          hclaims htim hrep
      exact ⟨.tuple wVals, .tuple sVals, h', r', wr',
        by simpa only [Compiler.MutWireValue.map_tuple] using
          Compiler.decode_tuple hdecls htags hdec,
        .tuple heval, hHp, hSp, hSy, hMp, hPu, .tuple hRep⟩
  | construct name ctor args =>
      cases hf : program.enums.findEnum? name with
      | none => simp [Compiler.lowerExpr, hf] at compiled
      | some defn =>
          cases hi : defn.constructors[defn.constructors.findIdx (·.name == ctor)]? with
          | none => simp [Compiler.lowerExpr, hf, hi] at compiled
          | some constructor =>
              have hctorName : constructor.name = ctor := by
                simpa using List.findIdx_of_getElem?_eq_some hi
              simp only [Compiler.lowerExpr, hf, hi] at compiled
              obtain ⟨⟨vals, ts', evs⟩, _, hargs, r1⟩ := Compiler.bind_ok.mp compiled
              split at r1
              · simp at r1
              · rename_i htys
                have htys' : vals.map MutWireValue.type = constructor.fields := by simpa using htys
                obtain ⟨layout, _, hl, r2⟩ := Compiler.bind_ok.mp r1
                obtain ⟨hlay, rfl⟩ := Compiler.getLayout_eq hl
                split at r2
                · simp at r2
                · obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r2
                  obtain ⟨wVals, sVals, h', r', wr', hdec, heval, hHp, hSp, hSy, hMp, hPu, hRep⟩ :=
                    ihArgs (by simp at hsz; omega) hargs hsound hact hdecLoc hrepLoc hsync hmap
                      hclaims htim hrep
                  have hdecCon := Compiler.decode_construct hdecls htags hf hi hdec
                    (by simpa [List.map_map, Function.comp_def] using htys') hlay
                  have hmapWire :
                      (MutWireValue.mk (.enum name)
                        (MutLayout.enumWords defn.constructors.length
                          (.const ((defn.constructors.findIdx (·.name == ctor) : Nat) : F))
                          (vals.flatMap MutWireValue.words ++
                            List.replicate (layout.width -
                              MutLayout.tagWidth defn.constructors.length -
                              (vals.flatMap MutWireValue.words).length) (.const 0)))).map
                        (ArithExpr.denote a) =
                      MutWireValue.mk (.enum name)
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
                  exact ⟨.construct name ctor wVals, .construct name ctor sVals, h', r', wr',
                    by rw [hmapWire]; exact hdecCon,
                    .construct heval, hHp, hSp, hSy, hMp, hPu, .construct hRep⟩
  | project e idx =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨v, _, he, r1⟩ := Compiler.bind_ok.mp compiled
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
              obtain ⟨wVal, sVal, h', r', wr', hdec, heval, hHp, hSp, hSy, hMp, hPu, hRep⟩ :=
                ihExpr (by simp at hsz; omega) he hsound hact hdecLoc hrepLoc hsync hmap
                  hclaims htim hrep
              obtain ⟨wVals, rfl, hdecItems⟩ := Compiler.splitValues_decode hdecls hs hdec
              obtain ⟨wItem, hwAt, hwDec⟩ := Compiler.DecodesValues.getElem hdecItems
                (i := idx) (w := proj.map (ArithExpr.denote a)) (by simp [List.getElem?_map, hp])
              cases hRep with
              | tuple hitems =>
                  obtain ⟨sItem, hsAt, hsRep⟩ := forall₂_getElem?_right hitems hwAt
                  exact ⟨wItem, sItem, h', r', wr', hwDec,
                    .project heval (by simp [projectValue, hsAt]), hHp, hSp, hSy, hMp, hPu, hsRep⟩
  | letValue pat val body =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨⟨test, patBinds⟩, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨bRes, s4, h4, fin⟩ := Compiler.bind_ok.mp r3
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      have hbMono := (Compiler.lowerExpr_timing h4 hsound.constraints).mono
      have hs3Sound := hsound.of_mono hbMono
      have hs2Sound := hs3Sound.of_mono (Compiler.guarded_pure h3).toMono
      have hs1Sound := hs2Sound.of_mono (Compiler.lowerPattern_pure h2).toMono
      rw [MutEvent.activeEvents_append] at hclaims htim hrep
      obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
        split_activeEvents_pure_or_mut hclaims htim hrep
      obtain ⟨wVal, sVal, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap hc1 ht1 hr1
      have htest1 : test.denote a = 1 := by
        simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h3
        have heq := hs3Sound.constraints (.mul enable (.sub test (.const 1))) (by rw [← h3]; simp)
        change enable.denote a * (test.denote a - 1) = 0 at heq
        simpa [hact, sub_eq_zero] using heq
      have hpat := (Compiler.lowerPattern_sound hdecls htags h2 hs2Sound.constraints).2 wVal hdec1
      rw [htest1] at hpat
      rcases hpat with ⟨wBinds, hwMatch, _, hdecBinds⟩ | ⟨_, h01⟩
      · obtain ⟨sBinds, hsMatch, hrepBinds⟩ := (hRep1.pattern_bindings (pat := pat)).1 wBinds hwMatch
        have hdecLoc' : Compiler.DecodesEnvironment program.enums
            (Compiler.localsEnvironment (patBinds ++ locals) a) (wBinds ++ wLocals) := by
          rw [Compiler.localsEnvironment_append]
          exact Compiler.forall₂_append hdecBinds hdecLoc
        have hrepLoc' : RepresentsEnv (rom.decode program.enums) h1' (ramSchema wr1)
            (sBinds ++ sLocals) (wBinds ++ wLocals) :=
          Compiler.forall₂_append hrepBinds (hrepLoc.mono hHp1 hSp1)
        obtain ⟨wOut, sOut, h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
          ihExpr (by simp at hsz; omega) h4 hsound hact hdecLoc' hrepLoc' hSy1 hMp1 hc2 ht2 hr2
        exact ⟨wOut, sOut, h2', r2', wr2, hdec2, .letValue heval1 hsMatch heval2,
          hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
          fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩, hRep2⟩
      · exact (one_ne_zero h01).elim
  | store operand =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      simp only [Compiler.requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
      have hmono5 : Compiler.StateMono s4 s5 := by
        rw [← h5]
        exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _,
          ⟨[⟨.var addr, vRes.value, enable⟩], by simp⟩, List.prefix_refl _, List.prefix_refl _,
          List.prefix_refl _, List.prefix_refl _⟩
      have hp14 := ((Compiler.fresh_pure h2).trans (Compiler.boolean_pure h3)).trans
        (Compiler.validateValue_pure h4)
      have hs1Sound := (hsound.of_mono hmono5).of_mono hp14.toMono
      obtain ⟨wVal, sVal, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
          hclaims htim hrep
      have hinRomWire : (a addr, vRes.value.map (ArithExpr.denote a)) ∈ rom.entries := by
        have hm := hsound.memory ⟨.var addr, vRes.value, enable⟩ (by rw [← h5]; simp)
        exact hm hact
      have hinRom : (a addr, wVal) ∈ (rom.decode program.enums).entries :=
        MutWireROM.mem_decode.mpr ⟨_, hinRomWire, hdec1⟩
      obtain ⟨hwTy, _, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
      have hcn : vRes.value.type.checkNames program.enums = .ok () :=
        Compiler.layout_checkNames hlay
      have hHpNew : h1' <+: h1' ++ [sVal] := ⟨[sVal], rfl⟩
      have hSyNew := hSy1.mono_heap hHpNew
      have hRepNew : Represents (rom.decode program.enums) (h1' ++ [sVal]) (ramSchema wr1)
          (.ptr sVal.type h1'.length) (.ptr vRes.value.type (a addr)) := by
        rw [hRep1.type_eq, hwTy]
        exact .ptr (by simp) hinRom (hRep1.type_eq.trans hwTy) hwTy
          (hRep1.mono hHpNew (List.prefix_refl _))
      exact ⟨.ptr vRes.value.type (a addr), .ptr sVal.type h1'.length, h1' ++ [sVal], r1', wr1,
        Compiler.decode_ptr hcn (a addr), .store heval1,
        hHp1.trans hHpNew, hSp1, hSyNew, hMp1, hPu1, hRepNew⟩
  | load operand =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | mutPtr _ | mutSlice _ | «enum» _ => simp at r1
      | ptr target =>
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
                simp only [Compiler.requireCell_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
                have hmono5 : Compiler.StateMono s4 s5 := by
                  rw [← h5]
                  exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _,
                    ⟨[⟨addr, resV.map ArithExpr.var, enable⟩], by simp⟩,
                    List.prefix_refl _, List.prefix_refl _,
                    List.prefix_refl _, List.prefix_refl _⟩
                have hp14 := ((Compiler.freshValue_pure h2).trans (Compiler.boolean_pure h3)).trans
                  (Compiler.validateValue_pure h4)
                have hs4Sound := hsound.of_mono hmono5
                have hs1Sound := hs4Sound.of_mono hp14.toMono
                obtain ⟨wPtr, sPtr, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
                  ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                    hclaims htim hrep
                have hwPtrEq : wPtr = .ptr target (addr.denote a) :=
                  Compiler.ptr_decoded_eq hdec1
                subst hwPtrEq
                cases hRep1 with
                | ptr hInH hInR hSrcTy hWireTy hCont =>
                    obtain ⟨wLoaded, hwLoaded⟩ :=
                      Compiler.validateValue_sound hdecls h4 hs4Sound.constraints hact
                    have hLoadedTy : wLoaded.type = target := by
                      have hsp := (MutWireValue.decode_spec hwLoaded).1
                      have hresTy := (Compiler.freshValue_spec h2).2.2.1
                      simpa [hresTy] using hsp
                    have hInRomW : (addr.denote a, (resV.map ArithExpr.var).map (ArithExpr.denote a))
                        ∈ rom.entries :=
                      (hsound.memory ⟨addr, resV.map ArithExpr.var, enable⟩ (by rw [← h5]; simp)) hact
                    have hInRomLoaded : (addr.denote a, wLoaded) ∈ (rom.decode program.enums).entries :=
                      MutWireROM.mem_decode.mpr ⟨_, hInRomW, hwLoaded⟩
                    have hEqW : wLoaded = _ :=
                      hromD (addr.denote a, wLoaded) hInRomLoaded (addr.denote a, _) hInR rfl
                        (hLoadedTy.trans hWireTy.symm)
                    subst hEqW
                    exact ⟨wLoaded, _, h1', r1', wr1, hwLoaded,
                      .load heval1 (by simp [loadValue, hInH, hSrcTy]), hHp1, hSp1, hSy1, hMp1, hPu1, hCont⟩
  | alloc operand =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hmutNeg
        have hmut : isMutable = true := by simpa using hmutNeg
        subst hmut
        obtain ⟨vRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        obtain ⟨addr, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
        obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
        obtain ⟨⟨⟩, s5, h5, fin⟩ := Compiler.bind_ok.mp r4
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h5
        have hmono5 : Compiler.StateMono s4 s5 := by
          rw [← h5]
          exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
            Compiler.prefix_push _ _, List.prefix_refl _,
            List.prefix_refl _, List.prefix_refl _⟩
        have hp14 := ((Compiler.fresh_pure h2).trans (Compiler.boolean_pure h3)).trans
          (Compiler.validateValue_pure h4)
        have hs1Sound := (hsound.of_mono hmono5).of_mono hp14.toMono
        rw [MutEvent.activeEvents_append] at hclaims htim hrep
        obtain ⟨hc1, _, ht1, _, rmapMid, hr1, hrOp⟩ :=
          split_activeEvents_replay hclaims htim (hrep rfl)
        obtain ⟨wVal, sVal, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, _, hRep1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
            hc1 ht1 (fun _ => hr1)
        simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
          MutEvent.activeEventsOf, hact, ↓reduceIte, walkActiveEventsWith,
          OfflineRam.replay] at hrOp
        have hstepOp : OfflineRam.replayStep rmapMid
            ⟨(vRes.value.map (ArithExpr.denote a)).words.length, a addr, .alloc,
              (ArithExpr.const 0).denote a,
              (walkActiveEventsWith a (MutEvent.activeEvents a vRes.events)
                ((childSpecs.take (countActiveChildEvents (MutEvent.activeEvents a vRes.events))).map (·.walk))
                cur).1,
              [], (vRes.value.map (ArithExpr.denote a)).words⟩ = some rmap' := by
          simp only [RamOp.toOfflineEvent, RamOpKind.toOffline, MutWireValue.map,
            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, List.length_map,
            List.map_take, List.map_nil] at hrOp ⊢
          cases hs : OfflineRam.replayStep rmapMid _ with
          | none => rw [hs] at hrOp; cases hrOp
          | some st => rw [hs] at hrOp; exact hrOp
        obtain ⟨hSp2, hSy2, hMp2, hRep2⟩ :=
          hSy1.alloc_step hdecls (hMp1 rfl) hdec1 hRep1 hstepOp
        obtain ⟨hwTy, _, _, hlay, _⟩ := MutWireValue.decode_spec hdec1
        have hcn : vRes.value.type.checkNames program.enums = .ok () :=
          Compiler.layout_checkNames hlay
        rw [hwTy] at hRep2
        exact ⟨.mutPtr vRes.value.type (a addr), .mutPtr sVal.type r1'.length, h1',
          r1' ++ [sVal], wr1 ++ [(a addr, wVal)],
          Compiler.decode_mutPtr hcn (a addr), .alloc heval1,
          hHp1, hSp1.trans hSp2, hSy2, fun _ => hMp2, (fun h => by cases h), hRep2⟩
  | read operand =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hmutNeg
        have hmut : isMutable = true := by simpa using hmutNeg
        subst hmut
        obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts, evs⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target =>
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
                  simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h10
                  simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                  have hmono11 : Compiler.StateMono s9 s11 := by
                    rw [← h11, ← h10]
                    exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                      Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                      List.prefix_refl _, List.prefix_refl _⟩
                  have hp18 := ((((((Compiler.freshValue_pure h2).trans (Compiler.fresh_pure h3)).trans
                    (Compiler.fresh_pure h4)).trans (Compiler.fresh_pure h5)).trans
                    (Compiler.fresh_pure h6)).trans (Compiler.boolean_pure h7)).trans
                    (Compiler.validateValue_pure h8)
                  have hs8Sound := (hsound.of_mono hmono11).of_mono (Compiler.guarded_pure h9).toMono
                  have hs1Sound := hs8Sound.of_mono hp18.toMono
                  rw [MutEvent.activeEvents_append] at hclaims htim hrep
                  obtain ⟨hc1, _, ht1, _, rmapMid, hr1, hrOp⟩ :=
                    split_activeEvents_replay hclaims htim (hrep rfl)
                  obtain ⟨wPtr, sPtr, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, _, hRep1⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                      hc1 ht1 (fun _ => hr1)
                  have hwPtrEq : wPtr = .mutPtr target (addr.denote a) :=
                    Compiler.mutPtr_decoded_eq hdec1
                  subst hwPtrEq
                  obtain ⟨wVal, hwVal⟩ :=
                    Compiler.validateValue_sound hdecls h8 hs8Sound.constraints hact
                  have hwValTy : ((val.map ArithExpr.var).map (ArithExpr.denote a)).type = target := by
                    simpa [MutWireValue.map] using (Compiler.freshValue_spec h2).2.2.1
                  simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
                    MutEvent.activeEventsOf, hact, ↓reduceIte, walkActiveEventsWith,
                    OfflineRam.replay] at hrOp
                  have hstepOp : OfflineRam.replayStep rmapMid
                      ⟨((val.map ArithExpr.var).map (ArithExpr.denote a)).words.length,
                        addr.denote a, .read, a tPrev,
                        (walkActiveEventsWith a (MutEvent.activeEvents a evs)
                          ((childSpecs.take (countActiveChildEvents (MutEvent.activeEvents a evs))).map (·.walk))
                          cur).1,
                        ((val.map ArithExpr.var).map (ArithExpr.denote a)).words,
                        ((val.map ArithExpr.var).map (ArithExpr.denote a)).words⟩ = some rmap' := by
                    simp only [RamOp.toOfflineEvent, RamOpKind.toOffline, MutWireValue.map,
                      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, List.length_map,
                      List.map_take] at hrOp ⊢
                    cases hs : OfflineRam.replayStep rmapMid _ with
                    | none => rw [hs] at hrOp; cases hrOp
                    | some st => rw [hs] at hrOp; exact hrOp
                  cases hRep1 with
                  | mutPtr hInS =>
                      obtain ⟨hrmEq, sCell, hread, hrepCell⟩ :=
                        hSy1.read_step hdecls htags (hMp1 rfl) hInS hwVal hwValTy hstepOp
                      subst hrmEq
                      exact ⟨wVal, sCell, h1', r1', wr1, hwVal, .read heval1 hread,
                        hHp1, hSp1, hSy1, hMp1, (fun h => by cases h), hrepCell⟩
  | write ptrExpr valExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hmutNeg
        have hmut : isMutable = true := by simpa using hmutNeg
        subst hmut
        obtain ⟨pRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases pRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutSlice _ | «enum» _ => simp at r1
        | mutPtr target =>
            cases ws with
            | nil => simp at r1
            | cons addr ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨vRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  split at r2
                  · simp at r2
                  · rename_i htyNe
                    have hvTy : vRes.value.type = target := by simpa using htyNe
                    obtain ⟨oldVal, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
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
                    simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
                    simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                    have hmono12 : Compiler.StateMono s10 s12 := by
                      rw [← h12, ← h11]
                      exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                        Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                        List.prefix_refl _, List.prefix_refl _⟩
                    have hp210 := (((((((Compiler.freshValue_pure h3).trans (Compiler.fresh_pure h4)).trans
                      (Compiler.fresh_pure h5)).trans (Compiler.fresh_pure h6)).trans
                      (Compiler.fresh_pure h7)).trans (Compiler.boolean_pure h8)).trans
                      (Compiler.validateValue_pure h9)).trans (Compiler.guarded_pure h10)
                    have hs2Sound := (hsound.of_mono hmono12).of_mono hp210.toMono
                    have hs1Sound := hs2Sound.of_mono
                      (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                    rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hclaims htim hrep
                    obtain ⟨hc12, _, ht12, _, rmap2, hr12, hrOp⟩ :=
                      split_activeEvents_replay hclaims htim (hrep rfl)
                    obtain ⟨hc1, hc2, ht1, ht2, rmap1, hr1, hr2⟩ :=
                      split_activeEvents_replay hc12 ht12 hr12
                    obtain ⟨wPtr, sPtr, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, _, hRep1⟩ :=
                      ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                        hc1 ht1 (fun _ => hr1)
                    have hwPtrEq : wPtr = .mutPtr target (addr.denote a) :=
                      Compiler.mutPtr_decoded_eq hdec1
                    subst hwPtrEq
                    obtain ⟨wVal, sVal, h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, _, hRep2⟩ :=
                      ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                        (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 (fun _ => hr2)
                    have hRepPtr2 := hRep1.mono hHp2 hSp2
                    simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                      List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte,
                      walkActiveEventsWith, OfflineRam.replay] at hrOp
                    have hstepOp : OfflineRam.replayStep rmap2
                        ⟨(vRes.value.map (ArithExpr.denote a)).words.length,
                          addr.denote a, .write, a tPrev,
                          (walkActiveEventsWith a
                            (MutEvent.activeEvents a evs1 ++ MutEvent.activeEvents a vRes.events)
                            ((childSpecs.take (countActiveChildEvents
                              (MutEvent.activeEvents a evs1 ++ MutEvent.activeEvents a vRes.events))).map (·.walk))
                            cur).1,
                          ((oldVal.map ArithExpr.var).map (ArithExpr.denote a)).words,
                          (vRes.value.map (ArithExpr.denote a)).words⟩ = some rmap' := by
                      simp only [RamOp.toOfflineEvent, RamOpKind.toOffline, MutWireValue.map,
                        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, List.length_map,
                        List.map_take] at hrOp ⊢
                      cases hs : OfflineRam.replayStep rmap2 _ with
                      | none => rw [hs] at hrOp; cases hrOp
                      | some st => rw [hs] at hrOp; exact hrOp
                    cases hRepPtr2 with
                    | @mutPtr _ idx _ hInS =>
                        obtain ⟨hSchEq, hwrOk, hSy3, hMp3⟩ :=
                          hSy2.write_step hdecls (hMp2 rfl) hInS hdec2
                            (by simpa [MutWireValue.map] using hvTy) hRep2 hstepOp
                        refine ⟨.tuple [], .tuple [], h2', r2'.set idx sVal,
                          wr2.set idx (addr.denote a, wVal),
                          by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil] using
                            Compiler.decode_tuple hdecls htags .nil,
                          .write heval1 heval2 hwrOk, hHp1.trans hHp2, ?_, hSy3,
                          fun _ => hMp3, (fun h => by cases h), .tuple .nil⟩
                        rw [hSchEq]
                        exact hSp1.trans hSp2
  | allocSlice initExpr lenExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hmutNeg
        have hmut : isMutable = true := by simpa using hmutNeg
        subst hmut
        obtain ⟨iRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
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
        simp only [Compiler.emitSliceInit_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h19
        have hmono19 : Compiler.StateMono s18 s19 := by
          rw [← h19]
          exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
            List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
            Compiler.prefix_push _ _⟩
        have hp11_18 : Compiler.PureStep s11 s18 :=
          ((((((Compiler.guarded_pure h12).trans (Compiler.constrain_pure h13)).trans
            (Compiler.boolean_pure h14)).trans (Compiler.constrain_pure h15)).trans
            (Compiler.constrain_pure h16)).trans (Compiler.constrain_pure h17)).trans
            (Compiler.constrain_pure h18)
        have hp12_18 : Compiler.PureStep s12 s18 :=
          (((((Compiler.constrain_pure h13).trans (Compiler.boolean_pure h14)).trans
            (Compiler.constrain_pure h15)).trans (Compiler.constrain_pure h16)).trans
            (Compiler.constrain_pure h17)).trans (Compiler.constrain_pure h18)
        have hp13_18 : Compiler.PureStep s13 s18 :=
          ((((Compiler.boolean_pure h14).trans (Compiler.constrain_pure h15)).trans
            (Compiler.constrain_pure h16)).trans (Compiler.constrain_pure h17)).trans
            (Compiler.constrain_pure h18)
        have hp16_18 : Compiler.PureStep s16 s18 :=
          (Compiler.constrain_pure h17).trans (Compiler.constrain_pure h18)
        have hp2_18 : Compiler.PureStep s2 s18 :=
          ((((((((Compiler.fresh_pure h4).trans (Compiler.fresh_pure h5)).trans
            (Compiler.fresh_pure h6)).trans (Compiler.fresh_pure h7)).trans
            (Compiler.fresh_pure h8)).trans (Compiler.boolean_pure h9)).trans
            (Compiler.validateValue_pure h10)).trans (Compiler.boolean_pure h11)).trans hp11_18
        have hs18Sat := hmono19.satisfies hsound.constraints
        have hs2Sound := (hsound.of_mono hmono19).of_mono hp2_18.toMono
        have hs1Sound := hs2Sound.of_mono
          (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
        rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hclaims htim hrep
        obtain ⟨hc12, hcOp, ht12, _, rmap2, hr12, hrOp⟩ :=
          split_activeEvents_replay hclaims htim (hrep rfl)
        obtain ⟨hc1, hc2, ht1, ht2, rmap1, hr1, hr2⟩ :=
          split_activeEvents_replay hc12 ht12 hr12
        obtain ⟨wInit, sInit, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, _, hRep1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
            hc1 ht1 (fun _ => hr1)
        obtain ⟨wLen, sLen, h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, _, hRep2⟩ :=
          ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
            (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 (fun _ => hr2)
        rw [hlenVal] at hdec2
        have hwLenEq : wLen = .field (lenField.denote a) := by
          simpa [Compiler.decode_field] using hdec2.symm
        subst hwLenEq
        cases hRep2
        have hizBool : a isZeroVar = 0 ∨ a isZeroVar = 1 := by
          have hs11Sat := hp11_18.toMono.satisfies hs18Sat
          simp only [Compiler.boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h11
          have heq := hs11Sat (.mul (.var isZeroVar) (.sub (.var isZeroVar) (.const 1)))
            (by rw [← h11]; simp)
          change a isZeroVar * (a isZeroVar - 1) = 0 at heq
          rcases mul_eq_zero.mp heq with h0 | h1'
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1')
        have hneEq : a nonEmptyVar = 1 - a isZeroVar := by
          have hs13Sat := hp13_18.toMono.satisfies hs18Sat
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h13
          have heq := hs13Sat
            (.sub (.var nonEmptyVar) (.mul enable (.sub (.const 1) (.var isZeroVar))))
            (by rw [← h13]; simp)
          change a nonEmptyVar - enable.denote a * (1 - a isZeroVar) = 0 at heq
          simpa [hact, sub_eq_zero] using heq
        obtain ⟨hwInitTy, _, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
        have hcn : iRes.value.type.checkNames program.enums = .ok () :=
          Compiler.layout_checkNames hlay1
        have hRepInit2 := hRep1.mono hHp2 hSp2
        rcases hizBool with hiz0 | hiz1
        · have hne1 : a nonEmptyVar = 1 := by simp [hneEq, hiz0]
          simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
            MutEvent.activeEventsOf, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
            hne1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
            activeEventExecClaims, List.filterMap_cons, List.filterMap_nil] at hcOp
          cases hdrop : childSpecs.drop (countActiveChildEvents
              (MutEvent.activeEvents a iRes.events ++ MutEvent.activeEvents a lRes.events)) with
          | nil =>
              rw [hdrop] at hcOp
              simp at hcOp
          | cons entry restEntries =>
              rw [hdrop] at hcOp
              simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hcOp
              rcases hcOp with ⟨hentryClaim, rfl⟩
              have hentryEq : entry.claim =
                  ⟨.sliceInit (iRes.value.map (ArithExpr.denote a)).words.length
                    (lenField.denote a) (iRes.value.map (ArithExpr.denote a)).words (a baseVar),
                    lRes.nextTs.denote a, a tAfterVar⟩ := by
                simpa [SliceInitOp.execCallClaim, sliceInitCallToExecClaim,
                  SliceInitOp.toSliceInitCall, MutWireValue.map, ArithExpr.denote,
                  Scalar.Circuit.ArithExpr.denote, List.length_map] using hentryClaim
              obtain ⟨lenNat, hlenPos, hlenLt, hlenCast, _, hwalkEq⟩ :=
                entry.soundSlice hentryEq
              simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
                MutEvent.activeEventsOf, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
                hne1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
                hdrop, List.map_cons, List.map_nil, walkActiveEventsWith,
                List.append_nil] at hrOp
              rw [hwalkEq] at hrOp
              obtain ⟨hSp3, hSy3, hMp3, hRep3⟩ :=
                hSy2.allocSlice_step hdecls (hMp2 rfl) hdec1 hRepInit2 hlenPos hlenLt hrOp
              rw [hwInitTy] at hRep3
              rw [hlenCast] at heval2
              exact ⟨.mutSlice iRes.value.type (a baseVar) (lenNat : F),
                .mutSlice sInit.type (if lenNat = 0 then 0 else r2'.length) lenNat,
                h2', r2' ++ List.replicate lenNat sInit,
                wr2 ++ (List.range lenNat).map (fun (k : Nat) => (a baseVar + (k : F), wInit)),
                by simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                    Scalar.Circuit.ArithExpr.denote, hlenCast]
                   exact Compiler.decode_mutSlice hcn (a baseVar) (lenNat : F),
                .allocSlice heval1 heval2 hlenLt,
                hHp1.trans hHp2, (hSp1.trans hSp2).trans hSp3, hSy3, fun _ => hMp3,
                (fun h => by cases h), hRep3⟩
        · have hne0 : a nonEmptyVar = 0 := by simp [hneEq, hiz1]
          have hlenZero : lenField.denote a = 0 := by
            have hs12Sat := hp12_18.toMono.satisfies hs18Sat
            simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
            have heq := hs12Sat (.mul enable (.mul (.var isZeroVar) lenField))
              (by rw [← h12]; simp)
            change enable.denote a * (a isZeroVar * lenField.denote a) = 0 at heq
            simpa [hact, hiz1] using heq
          have hbaseZero : a baseVar = 0 := by
            have hs16Sat := hp16_18.toMono.satisfies hs18Sat
            simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
            have heq := hs16Sat (.mul (.sub enable (.var nonEmptyVar)) (.var baseVar))
              (by rw [← h16]; simp)
            change (enable.denote a - a nonEmptyVar) * a baseVar = 0 at heq
            simpa [hact, hne0] using heq
          simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
            MutEvent.activeEventsOf, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
            hne0, ne_eq, not_true_eq_false, ↓reduceIte, walkActiveEventsWith,
            OfflineRam.replay, Option.some.injEq] at hrOp
          subst hrOp
          have hlen0' : lenField.denote a = ((0 : Nat) : F) := by simpa using hlenZero
          rw [hlen0'] at heval2
          have htyEq : sInit.type = iRes.value.type := hRep1.type_eq.trans hwInitTy
          refine ⟨.mutSlice iRes.value.type 0 ((0 : Nat) : F),
            .mutSlice sInit.type (if 0 = 0 then 0 else r2'.length) 0,
            h2', r2' ++ List.replicate 0 sInit, wr2,
            by simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hbaseZero, hlen0']
               exact Compiler.decode_mutSlice hcn 0 ((0 : Nat) : F),
            .allocSlice heval1 heval2 (by unfold sliceBound; norm_num),
            hHp1.trans hHp2, hSp1.trans hSp2, by simpa using hSy2, hMp2,
            (fun h => by cases h), ?_⟩
          simp only [↓reduceIte, htyEq]
          exact .mutSlice (by unfold sliceBound; norm_num) (fun _ => ⟨rfl, rfl⟩)
            (fun k hk => (Nat.not_lt_zero k hk).elim)
  | sliceLen sliceExpr =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts, evs⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target =>
          cases ws with
          | nil => simp at r1
          | cons base ws => cases ws with
            | nil => simp at r1
            | cons len ws => cases ws with
              | cons => simp at r1
              | nil =>
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [] using r1)
                  obtain ⟨wSlice, sSlice, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hsound hact hdecLoc hrepLoc hsync hmap
                      hclaims htim hrep
                  have hwEq := Compiler.mutSlice_decoded_eq hdec1
                  subst hwEq
                  obtain ⟨sBase, sLen, rfl, hLenEq, _, _, _⟩ := hRep1.inv_mutSlice
                  exact ⟨.field (sLen : F), .field (sLen : F), h1', r1', wr1,
                    by simpa [Compiler.MutWireValue.map_field, hLenEq] using
                      Compiler.decode_field program.enums (sLen : F),
                    .sliceLen heval1, hHp1, hSp1, hSy1, hMp1, hPu1, .field _⟩
  | sliceRead sliceExpr idxExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hmutNeg
        have hmut : isMutable = true := by simpa using hmutNeg
        subst hmut
        obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨idx, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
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
                    simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
                    simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                    have hmono15 : Compiler.StateMono s13 s15 := by
                      rw [← h15, ← h14]
                      exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                        Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                        List.prefix_refl _, List.prefix_refl _⟩
                    have hp5_12 := ((((((Compiler.freshValue_pure h6).trans (Compiler.fresh_pure h7)).trans
                      (Compiler.fresh_pure h8)).trans (Compiler.fresh_pure h9)).trans
                      (Compiler.fresh_pure h10)).trans (Compiler.boolean_pure h11)).trans
                      (Compiler.validateValue_pure h12)
                    have hs12Sound := (hsound.of_mono hmono15).of_mono (Compiler.guarded_pure h13).toMono
                    have hs5Sound := hs12Sound.of_mono hp5_12.toMono
                    have hs4Sound := hs5Sound.of_mono (Compiler.emitRange48_mono h5).1
                    have hs2Sound := hs4Sound.of_mono (Compiler.emitRange48_mono h4).1
                    have hs1Sound := hs2Sound.of_mono
                      (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                    rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hclaims htim hrep
                    obtain ⟨hc12, _, ht12, _, rmap2, hr12, hrOp⟩ :=
                      split_activeEvents_replay hclaims htim (hrep rfl)
                    obtain ⟨hc1, hc2, ht1, ht2, rmap1, hr1, hr2⟩ :=
                      split_activeEvents_replay hc12 ht12 hr12
                    obtain ⟨wSlice, sSlice, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, _, hRep1⟩ :=
                      ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                        hc1 ht1 (fun _ => hr1)
                    obtain ⟨wIdx, sIdx, h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, _, hRep2⟩ :=
                      ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                        (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 (fun _ => hr2)
                    have hwSliceEq := Compiler.mutSlice_decoded_eq hdec1
                    subst hwSliceEq
                    rw [hidxVal] at hdec2
                    have hwIdxEq : wIdx = .field (idx.denote a) := by
                      simpa [Compiler.decode_field] using hdec2.symm
                    subst hwIdxEq
                    cases hRep2
                    have hRep1' := hRep1.mono hHp2 hSp2
                    obtain ⟨sBase, sLen, rfl, hLenEq, hlen, hzero, hcells⟩ := hRep1'.inv_mutSlice
                    have hIdxR := emitRange48_width_sound h4 hs4Sound hact
                    have hRemR := emitRange48_width_sound h5 hs5Sound hact
                    change Slice.InRange48 F (len.denote a - 1 - idx.denote a) at hRemR
                    rw [hLenEq] at hRemR
                    obtain ⟨idxNat, hIdxLt, hIdxCast⟩ := Slice.boundsCheck_nat_lt
                      (OfflineRam.smallCast_mono hSmall (by norm_num)) hlen hIdxR hRemR
                    obtain ⟨wVal, hwVal⟩ :=
                      Compiler.validateValue_sound hdecls h12 hs12Sound.constraints hact
                    have hwValTy : ((val.map ArithExpr.var).map (ArithExpr.denote a)).type = target := by
                      simpa [MutWireValue.map] using (Compiler.freshValue_spec h6).2.2.1
                    simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                      List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte,
                      walkActiveEventsWith, OfflineRam.replay] at hrOp
                    have hstepOp : OfflineRam.replayStep rmap2
                        ⟨((val.map ArithExpr.var).map (ArithExpr.denote a)).words.length,
                          base.denote a + (idxNat : F), .read, a tPrev,
                          (walkActiveEventsWith a
                            (MutEvent.activeEvents a evs1 ++ MutEvent.activeEvents a iRes.events)
                            ((childSpecs.take (countActiveChildEvents
                              (MutEvent.activeEvents a evs1 ++ MutEvent.activeEvents a iRes.events))).map (·.walk))
                            cur).1,
                          ((val.map ArithExpr.var).map (ArithExpr.denote a)).words,
                          ((val.map ArithExpr.var).map (ArithExpr.denote a)).words⟩ = some rmap' := by
                      simp only [RamOp.toOfflineEvent, RamOpKind.toOffline, MutWireValue.map,
                        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, List.length_map,
                        List.map_take, hIdxCast] at hrOp ⊢
                      cases hs : OfflineRam.replayStep rmap2 _ with
                      | none => rw [hs] at hrOp; cases hrOp
                      | some st => rw [hs] at hrOp; exact hrOp
                    obtain ⟨hrmEq, sCell, hread, hrepCell⟩ :=
                      hSy2.read_step hdecls htags (hMp2 rfl) (hcells idxNat hIdxLt) hwVal hwValTy hstepOp
                    subst hrmEq
                    obtain ⟨_, _, hPtrEq, hget, htyCell⟩ := readRam_ok hread
                    rcases MutValue.mutPtr.inj hPtrEq with ⟨rfl, rfl⟩
                    rw [hIdxCast] at heval2
                    exact ⟨wVal, sCell, h2', r2', wr2, hwVal,
                      .sliceRead heval1 heval2 (lt_trans hIdxLt hlen) hIdxLt hget htyCell,
                      hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
                      (fun h => by cases h), hrepCell⟩
  | sliceWrite sliceExpr idxExpr valExpr =>
      simp only [Compiler.lowerExpr] at compiled
      split at compiled
      · simp at compiled
      · rename_i hmutNeg
        have hmut : isMutable = true := by simpa using hmutNeg
        subst hmut
        obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
        rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
        cases ty with
        | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
        | mutSlice target =>
            cases ws with
            | nil => simp at r1
            | cons base ws => cases ws with
              | nil => simp at r1
              | cons len ws => cases ws with
                | cons => simp at r1
                | nil =>
                    dsimp only at r1
                    obtain ⟨iRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                    obtain ⟨idx, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                    obtain ⟨hidxVal, rfl⟩ := Compiler.asField_ok h3
                    obtain ⟨vRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                    split at r4
                    · simp at r4
                    · rename_i htyNe
                      have hvTy : vRes.value.type = target := by simpa using htyNe
                      obtain ⟨⟨⟩, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
                      obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
                      obtain ⟨oldVal, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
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
                      simp only [Compiler.emitTsCheck_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                      simp only [Compiler.emitRamOp_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
                      have hmono16 : Compiler.StateMono s14 s16 := by
                        rw [← h16, ← h15]
                        exact ⟨le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                          Compiler.prefix_push _ _, Compiler.prefix_push _ _,
                          List.prefix_refl _, List.prefix_refl _⟩
                      have hp6_14 := (((((((Compiler.freshValue_pure h7).trans (Compiler.fresh_pure h8)).trans
                        (Compiler.fresh_pure h9)).trans (Compiler.fresh_pure h10)).trans
                        (Compiler.fresh_pure h11)).trans (Compiler.boolean_pure h12)).trans
                        (Compiler.validateValue_pure h13)).trans (Compiler.guarded_pure h14)
                      have hs6Sound := (hsound.of_mono hmono16).of_mono hp6_14.toMono
                      have hs5Sound := hs6Sound.of_mono (Compiler.emitRange48_mono h6).1
                      have hs4Sound := hs5Sound.of_mono (Compiler.emitRange48_mono h5).1
                      have hs2Sound := hs4Sound.of_mono
                        (Compiler.lowerExpr_timing h4 hs4Sound.constraints).mono
                      have hs1Sound := hs2Sound.of_mono
                        (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                      rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append,
                        MutEvent.activeEvents_append] at hclaims htim hrep
                      obtain ⟨hc123, _, ht123, _, rmap3, hr123, hrOp⟩ :=
                        split_activeEvents_replay hclaims htim (hrep rfl)
                      obtain ⟨hc12, hc3, ht12, ht3, rmap2, hr12, hr3⟩ :=
                        split_activeEvents_replay hc123 ht123 hr123
                      obtain ⟨hc1, hc2, ht1, ht2, rmap1, hr1, hr2⟩ :=
                        split_activeEvents_replay hc12 ht12 hr12
                      obtain ⟨wSlice, sSlice, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, _, hRep1⟩ :=
                        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                          hc1 ht1 (fun _ => hr1)
                      obtain ⟨wIdx, sIdx, h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, _, hRep2⟩ :=
                        ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                          (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 (fun _ => hr2)
                      obtain ⟨wVal, sVal, h3', r3', wr3, hdec3, heval3, hHp3, hSp3, hSy3, hMp3, _, hRep3⟩ :=
                        ihExpr (by simp at hsz; omega) h4 hs4Sound hact hdecLoc
                          (hrepLoc.mono (hHp1.trans hHp2) (hSp1.trans hSp2)) hSy2 hMp2 hc3 ht3 (fun _ => hr3)
                      have hwSliceEq := Compiler.mutSlice_decoded_eq hdec1
                      subst hwSliceEq
                      rw [hidxVal] at hdec2
                      have hwIdxEq : wIdx = .field (idx.denote a) := by
                        simpa [Compiler.decode_field] using hdec2.symm
                      subst hwIdxEq
                      cases hRep2
                      have hRep1' := hRep1.mono (hHp2.trans hHp3) (hSp2.trans hSp3)
                      obtain ⟨sBase, sLen, rfl, hLenEq, hlen, hzero, hcells⟩ := hRep1'.inv_mutSlice
                      have hIdxR := emitRange48_width_sound h5 hs5Sound hact
                      have hRemR := emitRange48_width_sound h6 hs6Sound hact
                      change Slice.InRange48 F (len.denote a - 1 - idx.denote a) at hRemR
                      rw [hLenEq] at hRemR
                      obtain ⟨idxNat, hIdxLt, hIdxCast⟩ := Slice.boundsCheck_nat_lt
                        (OfflineRam.smallCast_mono hSmall (by norm_num)) hlen hIdxR hRemR
                      simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                        List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte,
                        walkActiveEventsWith, OfflineRam.replay] at hrOp
                      have hstepOp : OfflineRam.replayStep rmap3
                          ⟨(vRes.value.map (ArithExpr.denote a)).words.length,
                            base.denote a + (idxNat : F), .write, a tPrev,
                            (walkActiveEventsWith a
                              ((MutEvent.activeEvents a evs1 ++ MutEvent.activeEvents a iRes.events) ++
                                MutEvent.activeEvents a vRes.events)
                              ((childSpecs.take (countActiveChildEvents
                                ((MutEvent.activeEvents a evs1 ++ MutEvent.activeEvents a iRes.events) ++
                                  MutEvent.activeEvents a vRes.events))).map (·.walk))
                              cur).1,
                            ((oldVal.map ArithExpr.var).map (ArithExpr.denote a)).words,
                            (vRes.value.map (ArithExpr.denote a)).words⟩ = some rmap' := by
                        simp only [RamOp.toOfflineEvent, RamOpKind.toOffline, MutWireValue.map,
                          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, List.length_map,
                          List.map_take, hIdxCast] at hrOp ⊢
                        cases hs : OfflineRam.replayStep rmap3 _ with
                        | none => rw [hs] at hrOp; cases hrOp
                        | some st => rw [hs] at hrOp; exact hrOp
                      obtain ⟨hSchEq, hwrOk, hSy4, hMp4⟩ :=
                        hSy3.write_step hdecls (hMp3 rfl) (hcells idxNat hIdxLt) hdec3
                          (by simpa [MutWireValue.map] using hvTy) hRep3 hstepOp
                      obtain ⟨_, _, existing, hPtrEq, hcellAt, hexTy, hvalTy, _⟩ := writeRam_ok hwrOk
                      rcases MutValue.mutPtr.inj hPtrEq with ⟨rfl, rfl⟩
                      rw [hIdxCast] at heval2
                      refine ⟨.tuple [], .tuple [], h3', r3'.set (sBase + idxNat) sVal,
                        wr3.set (sBase + idxNat) (base.denote a + (idxNat : F), wVal),
                        by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil] using
                          Compiler.decode_tuple hdecls htags .nil,
                        .sliceWrite heval1 heval2 heval3 (lt_trans hIdxLt hlen) hIdxLt
                          hcellAt hexTy hvalTy,
                        (hHp1.trans hHp2).trans hHp3, ?_, hSy4, fun _ => hMp4,
                        (fun h => by cases h), .tuple .nil⟩
                      rw [hSchEq]
                      exact (hSp1.trans hSp2).trans hSp3
  | sliceSub sliceExpr startExpr newLenExpr =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨sRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases sRes with ⟨⟨ty, ws⟩, ts1, evs1⟩
      cases ty with
      | field | tuple _ | ptr _ | mutPtr _ | «enum» _ => simp at r1
      | mutSlice target =>
          cases ws with
          | nil => simp at r1
          | cons base ws => cases ws with
            | nil => simp at r1
            | cons len ws => cases ws with
              | cons => simp at r1
              | nil =>
                  dsimp only at r1
                  obtain ⟨stRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
                  obtain ⟨start, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
                  obtain ⟨hstVal, rfl⟩ := Compiler.asField_ok h3
                  obtain ⟨nlRes, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
                  obtain ⟨newLen, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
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
                  have hp12_16 : Compiler.PureStep s12 s16 :=
                    (((Compiler.guarded_pure h13).trans (Compiler.guarded_pure h14)).trans
                      (Compiler.guarded_pure h15)).trans (Compiler.guarded_pure h16)
                  have hp13_16 : Compiler.PureStep s13 s16 :=
                    ((Compiler.guarded_pure h14).trans (Compiler.guarded_pure h15)).trans
                      (Compiler.guarded_pure h16)
                  have hp14_16 : Compiler.PureStep s14 s16 :=
                    (Compiler.guarded_pure h15).trans (Compiler.guarded_pure h16)
                  have hp15_16 : Compiler.PureStep s15 s16 := Compiler.guarded_pure h16
                  have hp8_16 : Compiler.PureStep s8 s16 :=
                    ((((Compiler.fresh_pure h9).trans (Compiler.fresh_pure h10)).trans
                      (Compiler.fresh_pure h11)).trans (Compiler.boolean_pure h12)).trans hp12_16
                  have hs8Sound := hsound.of_mono hp8_16.toMono
                  have hs7Sound := hs8Sound.of_mono (Compiler.emitRange48_mono h8).1
                  have hs6Sound := hs7Sound.of_mono (Compiler.emitRange48_mono h7).1
                  have hs4Sound := hs6Sound.of_mono (Compiler.emitRange48_mono h6).1
                  have hs2Sound := hs4Sound.of_mono
                    (Compiler.lowerExpr_timing h4 hs4Sound.constraints).mono
                  have hs1Sound := hs2Sound.of_mono
                    (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                  rw [MutEvent.activeEvents_append, MutEvent.activeEvents_append] at hclaims htim hrep
                  obtain ⟨hc12, hc3, ht12, ht3, rmap2, hr12, hr3⟩ :=
                    split_activeEvents_pure_or_mut hclaims htim hrep
                  obtain ⟨hc1, hc2, ht1, ht2, rmap1, hr1, hr2⟩ :=
                    split_activeEvents_pure_or_mut hc12 ht12 hr12
                  obtain ⟨wSlice, sSlice, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
                    ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                      hc1 ht1 hr1
                  obtain ⟨wStart, sStart, h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
                    ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                      (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
                  obtain ⟨wNewLen, sNewLen, h3', r3', wr3, hdec3, heval3, hHp3, hSp3, hSy3, hMp3, hPu3, hRep3⟩ :=
                    ihExpr (by simp at hsz; omega) h4 hs4Sound hact hdecLoc
                      (hrepLoc.mono (hHp1.trans hHp2) (hSp1.trans hSp2)) hSy2 hMp2 hc3 ht3 hr3
                  have hwSliceEq := Compiler.mutSlice_decoded_eq hdec1
                  subst hwSliceEq
                  rw [hstVal] at hdec2
                  have hwStartEq : wStart = .field (start.denote a) := by
                    simpa [Compiler.decode_field] using hdec2.symm
                  subst hwStartEq
                  cases hRep2
                  rw [hnlVal] at hdec3
                  have hwNewLenEq : wNewLen = .field (newLen.denote a) := by
                    simpa [Compiler.decode_field] using hdec3.symm
                  subst hwNewLenEq
                  cases hRep3
                  obtain ⟨_, _, _, hlay1, _⟩ := MutWireValue.decode_spec hdec1
                  have hcn : target.checkNames program.enums = .ok () := by
                    simpa [MutTy.checkNames] using Compiler.layout_checkNames hlay1
                  have hRep1' := hRep1.mono (hHp2.trans hHp3) (hSp2.trans hSp3)
                  obtain ⟨sBase, sLen, rfl, hLenEq, hlen, hzero, hcells⟩ := hRep1'.inv_mutSlice
                  have hStartR := emitRange48_width_sound h6 hs6Sound hact
                  have hNewLenR := emitRange48_width_sound h7 hs7Sound hact
                  have hRemR := emitRange48_width_sound h8 hs8Sound hact
                  change Slice.InRange48 F (len.denote a - start.denote a - newLen.denote a) at hRemR
                  rw [hLenEq] at hRemR
                  obtain ⟨startNat, newLenNat, hLe, hStartCast, hNewLenCast⟩ :=
                    Slice.subSliceBounds_nat_le hSmall hlen hStartR hNewLenR hRemR
                  have hizBool : a isZeroVar = 0 ∨ a isZeroVar = 1 := by
                    have hs12Sat := hp12_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.boolean_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h12
                    have heq := hs12Sat
                      (.mul (.var isZeroVar) (.sub (.var isZeroVar) (.const 1)))
                      (by rw [← h12]; simp)
                    change a isZeroVar * (a isZeroVar - 1) = 0 at heq
                    rcases mul_eq_zero.mp heq with h0 | h1'
                    · exact Or.inl h0
                    · exact Or.inr (sub_eq_zero.mp h1')
                  have hizZeroNew : a isZeroVar * newLen.denote a = 0 := by
                    have hs13Sat := hp13_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h13
                    have heq := hs13Sat (.mul enable (.mul (.var isZeroVar) newLen))
                      (by rw [← h13]; simp)
                    change enable.denote a * (a isZeroVar * newLen.denote a) = 0 at heq
                    simpa [hact] using heq
                  have hizInv : (1 - a isZeroVar) * (1 - newLen.denote a * a invNewVar) = 0 := by
                    have hs14Sat := hp14_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h14
                    have heq := hs14Sat (.mul enable
                      (.mul (.sub (.const 1) (.var isZeroVar))
                        (.sub (.const 1) (.mul newLen (.var invNewVar)))))
                      (by rw [← h14]; simp)
                    change enable.denote a *
                      ((1 - a isZeroVar) * (1 - newLen.denote a * a invNewVar)) = 0 at heq
                    simpa [hact] using heq
                  have hizBase0 : a isZeroVar * a outBaseVar = 0 := by
                    have hs15Sat := hp15_16.toMono.satisfies hsound.constraints
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h15
                    have heq := hs15Sat (.mul enable (.mul (.var isZeroVar) (.var outBaseVar)))
                      (by rw [← h15]; simp)
                    change enable.denote a * (a isZeroVar * a outBaseVar) = 0 at heq
                    simpa [hact] using heq
                  have hizBaseAdd :
                      (1 - a isZeroVar) * (a outBaseVar - (base.denote a + start.denote a)) = 0 := by
                    simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h16
                    have heq := hsound.constraints (.mul enable
                      (.mul (.sub (.const 1) (.var isZeroVar))
                        (.sub (.var outBaseVar) (.add base start))))
                      (by rw [← h16]; simp)
                    change enable.denote a *
                      ((1 - a isZeroVar) * (a outBaseVar - (base.denote a + start.denote a))) = 0 at heq
                    simpa [hact] using heq
                  have hStartBound : startNat < sliceBound := by omega
                  have hNewLenBound : newLenNat < sliceBound := by omega
                  have hRepOut : Represents (rom.decode program.enums) h3' (ramSchema wr3)
                      (.mutSlice target (if newLenNat = 0 then 0 else sBase + startNat) newLenNat)
                      (.mutSlice target (a outBaseVar) (newLenNat : F)) := by
                    refine .mutSlice hNewLenBound ?_ ?_
                    · intro h0
                      have hnl0 : newLen.denote a = 0 := by simpa [h0] using hNewLenCast
                      have hiz1 : a isZeroVar = 1 := by
                        rcases hizBool with hz0 | hz1
                        · simp [hz0, hnl0] at hizInv
                        · exact hz1
                      have hout0 : a outBaseVar = 0 := by simpa [hiz1] using hizBase0
                      simp [h0, hout0]
                    · intro k hk
                      have hne0 : newLenNat ≠ 0 := by omega
                      have hnlNe : newLen.denote a ≠ 0 := by
                        rw [hNewLenCast]
                        intro hz
                        have hSmall48 : OfflineRam.SmallCast F sliceBound :=
                          OfflineRam.smallCast_mono hSmall (by unfold sliceBound; norm_num)
                        exact hne0 (hSmall48 newLenNat hNewLenBound hz)
                      have hiz0 : a isZeroVar = 0 := by
                        rcases hizBool with hz0 | hz1
                        · exact hz0
                        · simp [hz1, hnlNe] at hizZeroNew
                      have houtEq : a outBaseVar = base.denote a + (startNat : F) := by
                        rw [hiz0, sub_zero, one_mul, sub_eq_zero, hStartCast] at hizBaseAdd
                        exact hizBaseAdd
                      simp only [hne0, ↓reduceIte, houtEq]
                      have hcell := hcells (startNat + k) (by omega)
                      rw [Nat.add_assoc]
                      simpa [Nat.cast_add, add_assoc] using hcell
                  rw [hStartCast] at heval2
                  rw [hNewLenCast] at heval3
                  exact ⟨.mutSlice target (a outBaseVar) (newLenNat : F),
                    .mutSlice target (if newLenNat = 0 then 0 else sBase + startNat) newLenNat,
                    h3', r3', wr3,
                    by simp only [Compiler.MutWireValue.map_mutSlice, ArithExpr.denote,
                        Scalar.Circuit.ArithExpr.denote, hNewLenCast]
                       exact Compiler.decode_mutSlice hcn (a outBaseVar) (newLenNat : F),
                    .sliceSub heval1 heval2 heval3 hStartBound hNewLenBound hLe,
                    (hHp1.trans hHp2).trans hHp3, (hSp1.trans hSp2).trans hSp3, hSy3, hMp3,
                    fun hp => ⟨(hPu3 hp).1.trans ((hPu2 hp).1.trans (hPu1 hp).1),
                               (hPu3 hp).2.trans ((hPu2 hp).2.trans (hPu1 hp).2)⟩,
                    hRepOut⟩
  | neg e =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨vRes, _, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨poly, _, h2, fin⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hval, rfl⟩ := Compiler.asField_ok h2
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
      obtain ⟨wVal, sVal, h', r', wr', hdec, heval, hHp, hSp, hSy, hMp, hPu, hRep⟩ :=
        ihExpr (by simp at hsz; omega) h1 hsound hact hdecLoc hrepLoc hsync hmap
          hclaims htim hrep
      rw [hval] at hdec
      have hwF : wVal = .field (poly.denote a) := by
        simpa [Compiler.decode_field] using hdec.symm
      subst hwF
      cases hRep
      exact ⟨.field (-(poly.denote a)), .field (-(poly.denote a)), h', r', wr',
        by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
          Compiler.decode_field program.enums (-(poly.denote a)),
        .neg heval rfl, hHp, hSp, hSy, hMp, hPu, .field _⟩
  | hint type key _ =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨kRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      split at r1
      · simp at r1
      · rename_i hpf
        have hpf' : type.pointerFree program.enums = true := by simpa using hpf
        obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
        obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r3
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hp := (Compiler.freshValue_pure h2).trans (Compiler.validateValue_pure h3)
        obtain ⟨_, _, h', r', wr', _, heval, hHp, hSp, hSy, hMp, hPu, _⟩ :=
          ihExpr (by simp at hsz; omega) h1 (hsound.of_mono hp.toMono) hact hdecLoc hrepLoc
            hsync hmap hclaims htim hrep
        obtain ⟨wRes, hwRes⟩ :=
          Compiler.validateValue_sound hdecls h3 hsound.constraints hact
        obtain ⟨htyRes, hwfRes, _, _, _⟩ := MutWireValue.decode_spec hwRes
        have hresTy : result.type = type := (Compiler.freshValue_spec h2).2.2.1
        have htyEq : wRes.type = type := by simpa [hresTy] using htyRes
        have hpfVal : wRes.pointerFree = true :=
          Compiler.pointerFree_of_type (htyEq ▸ hpf') hwfRes
        obtain ⟨c, hc⟩ := Compiler.exists_constant hpfVal
        subst hc
        have hcWT : c.WellTyped program.enums type := by
          simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by simpa [MutConstant.toValue] using htyEq,
            by simpa [MutConstant.toValue] using hwfRes⟩
        exact ⟨c.toValue, c.toValue, h', r', wr', hwRes, .hint heval hcWT,
          hHp, hSp, hSy, hMp, hPu, Represents.of_constant _ _ _ c⟩
  | assertEq assertion left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨rRes, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      split at r2
      · simp at r2
      · rename_i hpf
        have hpf' : lRes.value.type.pointerFree program.enums = true := by simpa using hpf
        obtain ⟨⟨⟩, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hs2Sound := hsound.of_mono (Compiler.constrainValue_pure h3).toMono
        have hs1Sound := hs2Sound.of_mono
          (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
        rw [MutEvent.activeEvents_append] at hclaims htim hrep
        obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
          split_activeEvents_pure_or_mut hclaims htim hrep
        obtain ⟨w1, s1', h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
          ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap hc1 ht1 hr1
        obtain ⟨w2, s2', h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
          ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
            (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
        have hwireEq := Compiler.constrainValue_sound h3 hsound.constraints hact
        rw [hwireEq] at hdec1
        have hwEq : w1 = w2 := Option.some.inj (hdec1.symm.trans hdec2)
        subst hwEq
        obtain ⟨hty1, hwf1, _, _, _⟩ := MutWireValue.decode_spec hdec2
        have hpfVal : w1.pointerFree = true :=
          Compiler.pointerFree_of_type (by rw [hty1, ← hwireEq]; exact hpf') hwf1
        obtain ⟨c1, hs1Eq, hw1Eq⟩ := (hRep1.mono hHp2 hSp2).eq_of_pointerFree hpfVal
        obtain ⟨c2, hs2Eq, hw2Eq⟩ := hRep2.eq_of_pointerFree hpfVal
        have hsEq : s1' = s2' := by
          have hcEq : (c1.toValue : MutValue F) = c2.toValue := hw1Eq.symm.trans hw2Eq
          -- Both c1 and c2 map to the same MutValue F, so c1 = c2 hence s1' = s2'
          have hinj : ∀ {x y : MutConstant F}, (x.toValue : MutValue F) = y.toValue →
              (x.toValue : MutSourceValue F) = y.toValue := by
            intro x y hxy
            have go : ∀ n, ∀ {x y : MutConstant F}, sizeOf x ≤ n →
                (x.toValue : MutValue F) = y.toValue →
                (x.toValue : MutSourceValue F) = y.toValue := by
              intro m
              induction m with
              | zero => intro x _ hx; cases x <;> simp at hx
              | succ m ihm =>
                  intro x y hx hxy
                  cases x with
                  | field fx =>
                      cases y with
                      | field fy => simpa [MutConstant.toValue, MutValue.mapAddress] using hxy
                      | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                      | tuple _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                  | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                  | tuple xs =>
                      cases y with
                      | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                      | field _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                      | tuple ys =>
                          simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.tuple.injEq] at hxy ⊢
                          have goL : ∀ {as bs : List (MutConstant F)},
                              (∀ a ∈ as, sizeOf a ≤ m) →
                              as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutValue F) =
                                bs.map (MutValue.mapAddress Empty.elim) →
                              as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutSourceValue F) =
                                bs.map (MutValue.mapAddress Empty.elim) := by
                            intro as bs hszL hL
                            induction as generalizing bs with
                            | nil => cases bs <;> simp_all
                            | cons a as ihL =>
                                cases bs with
                                | nil => simp at hL
                                | cons b bs =>
                                    simp only [List.map_cons, List.cons.injEq] at hL ⊢
                                    exact ⟨ihm (hszL a List.mem_cons_self) hL.1,
                                      ihL (fun z hz => hszL z (List.mem_cons_of_mem _ hz)) hL.2⟩
                          exact goL (fun a ha => by
                            have := List.sizeOf_lt_of_mem ha; simp at hx; omega) hxy
                  | construct n1 c1 xs =>
                      cases y with
                      | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                      | field _ | tuple _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                      | construct n2 c2 ys =>
                          simp only [MutConstant.toValue, MutValue.mapAddress,
                            MutValue.construct.injEq] at hxy ⊢
                          rcases hxy with ⟨rfl, rfl, hxy⟩
                          refine ⟨rfl, rfl, ?_⟩
                          have goL : ∀ {as bs : List (MutConstant F)},
                              (∀ a ∈ as, sizeOf a ≤ m) →
                              as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutValue F) =
                                bs.map (MutValue.mapAddress Empty.elim) →
                              as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutSourceValue F) =
                                bs.map (MutValue.mapAddress Empty.elim) := by
                            intro as bs hszL hL
                            induction as generalizing bs with
                            | nil => cases bs <;> simp_all
                            | cons a as ihL =>
                                cases bs with
                                | nil => simp at hL
                                | cons b bs =>
                                    simp only [List.map_cons, List.cons.injEq] at hL ⊢
                                    exact ⟨ihm (hszL a List.mem_cons_self) hL.1,
                                      ihL (fun z hz => hszL z (List.mem_cons_of_mem _ hz)) hL.2⟩
                          exact goL (fun a ha => by
                            have := List.sizeOf_lt_of_mem ha; simp at hx; omega) hxy
            exact go (sizeOf x) le_rfl hxy
          rw [hs1Eq, hs2Eq]
          exact hinj hcEq
        have hs2Pf : s2'.pointerFree = true := by
          rw [hs2Eq]
          have goPf : ∀ n, ∀ (x : MutConstant F), sizeOf x ≤ n →
              (x.toValue : MutSourceValue F).pointerFree = true := by
            intro m
            induction m with
            | zero => intro x hx; cases x <;> simp at hx
            | succ m ihm =>
                intro x hx
                cases x with
                | field _ => simp [MutConstant.toValue, MutValue.mapAddress, MutValue.pointerFree]
                | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                | tuple xs | construct _ _ xs =>
                    simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.pointerFree,
                      List.all_map, List.all_eq_true, Function.comp_def]
                    intro y hy
                    exact ihm y (by have := List.sizeOf_lt_of_mem hy; simp at hx; omega)
          exact goPf (sizeOf c2) c2 le_rfl
        exact ⟨.tuple [], .tuple [], h2', r2', wr2,
          by simpa only [Compiler.MutWireValue.map_tuple, List.map_nil] using
            Compiler.decode_tuple hdecls htags .nil,
          .assertEq heval1 heval2 (by simp [evalAssertEq, hsEq, hs2Pf]),
          hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
          fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩, .tuple .nil⟩
  | ptrEq left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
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
                          · rename_i ht
                            have htEq : target1 = target2 := by simpa using ht
                            subst htEq
                            obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                            have hs2Sound := hsound.of_mono (Compiler.equalIndicator_pure h3).toMono
                            have hs1Sound := hs2Sound.of_mono
                              (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                            rw [MutEvent.activeEvents_append] at hclaims htim hrep
                            obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
                              split_activeEvents_pure_or_mut hclaims htim hrep
                            obtain ⟨w1, s1', h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
                              ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc
                                hsync hmap hc1 ht1 hr1
                            obtain ⟨w2, s2', h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
                              ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                                (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
                            have hw1 := Compiler.ptr_decoded_eq hdec1
                            have hw2 := Compiler.ptr_decoded_eq hdec2
                            subst hw1; subst hw2
                            have hRep1' := hRep1.mono hHp2 hSp2
                            cases hRep1' with
                            | @ptr _ idx1 _ src1 wCell1 hH1 hR1 ht1' hwt1 hC1 =>
                                cases hRep2 with
                                | @ptr _ idx2 _ src2 wCell2 hH2 hR2 ht2' hwt2 hC2 =>
                                    have hind := Compiler.equalIndicator_sound h3 hsound.constraints
                                    change eqE.denote a =
                                      if a1.denote a - a2.denote a = 0 then 1 else 0 at hind
                                    simp only [sub_eq_zero] at hind
                                    let b : Bool := decide (a1.denote a = a2.denote a)
                                    have heqVal : eqE.denote a = if b then 1 else 0 := by
                                      dsimp only [b]; rw [hind]; split <;> simp [*]
                                    refine ⟨.field (if b then 1 else 0),
                                      .field (if b then 1 else 0), h2', r2', wr2,
                                      by simpa [heqVal] using Compiler.decode_field program.enums _,
                                      EvalExpr.ptrEq (equal := b) heval1 heval2
                                        (List.getElem?_eq_some_iff.mp hH1).1
                                        (List.getElem?_eq_some_iff.mp hH2).1 ?_,
                                      hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
                                      fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩,
                                      .field _⟩
                                    intro hb
                                    have haEq : a1.denote a = a2.denote a := by simpa [b] using hb
                                    have hR1' : (a2.denote a, wCell1) ∈ (rom.decode program.enums).entries :=
                                      haEq ▸ hR1
                                    exact Represents.heapValueEq_of_widthNodup hromD hSy2.widthNodup
                                      (OfflineRam.smallCast_mono hSmall (by unfold sliceBound; norm_num))
                                      (.ptr hH1 hR1' ht1' hwt1 hC1) (.ptr hH2 hR2 ht2' hwt2 hC2)
  | mutPtrEq left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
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
                          · rename_i ht
                            have htEq : target1 = target2 := by simpa using ht
                            subst htEq
                            obtain ⟨eqE, s3, h3, fin⟩ := Compiler.bind_ok.mp r2
                            obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                            have hs2Sound := hsound.of_mono (Compiler.equalIndicator_pure h3).toMono
                            have hs1Sound := hs2Sound.of_mono
                              (Compiler.lowerExpr_timing h2 hs2Sound.constraints).mono
                            rw [MutEvent.activeEvents_append] at hclaims htim hrep
                            obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
                              split_activeEvents_pure_or_mut hclaims htim hrep
                            obtain ⟨w1, s1', h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
                              ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc
                                hsync hmap hc1 ht1 hr1
                            obtain ⟨w2, s2', h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
                              ihExpr (by simp at hsz; omega) h2 hs2Sound hact hdecLoc
                                (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
                            have hw1 := Compiler.mutPtr_decoded_eq hdec1
                            have hw2 := Compiler.mutPtr_decoded_eq hdec2
                            subst hw1; subst hw2
                            have hRep1' := hRep1.mono hHp2 hSp2
                            cases hRep1' with
                            | @mutPtr _ idx1 _ hS1 =>
                                cases hRep2 with
                                | @mutPtr _ idx2 _ hS2 =>
                                    have hlen : r2'.length = wr2.length := hSy2.rel.length_eq
                                    have hlt1 : idx1 < r2'.length := by
                                      rw [hlen]
                                      simpa [ramSchema] using (List.getElem?_eq_some_iff.mp hS1).1
                                    have hlt2 : idx2 < r2'.length := by
                                      rw [hlen]
                                      simpa [ramSchema] using (List.getElem?_eq_some_iff.mp hS2).1
                                    have hiff : a1.denote a = a2.denote a ↔ idx1 = idx2 := by
                                      constructor
                                      · intro heq
                                        rw [heq] at hS1
                                        exact hSy2.schema_index_unique hS1 hS2
                                      · intro heq
                                        subst heq
                                        rw [hS1] at hS2
                                        exact (Prod.mk.inj (Option.some.inj hS2)).1
                                    have hind := Compiler.equalIndicator_sound h3 hsound.constraints
                                    change eqE.denote a =
                                      if a1.denote a - a2.denote a = 0 then 1 else 0 at hind
                                    have heqVal : eqE.denote a = if idx1 = idx2 then 1 else 0 := by
                                      rw [hind]; simp only [sub_eq_zero, hiff]
                                    exact ⟨.field (if idx1 = idx2 then 1 else 0),
                                      .field (if idx1 = idx2 then 1 else 0), h2', r2', wr2,
                                      by simpa [heqVal] using Compiler.decode_field program.enums _,
                                      .mutPtrEq heval1 heval2 hlt1 hlt2,
                                      hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
                                      fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩,
                                      .field _⟩
  | binary op left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨lPoly, _, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hlVal, rfl⟩ := Compiler.asField_ok h2
      obtain ⟨rRes, s2, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨rPoly, _, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨hrVal, rfl⟩ := Compiler.asField_ok h4
      cases op with
      | add =>
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
          have hs1Sound := hsound.of_mono (Compiler.lowerExpr_timing h3 hsound.constraints).mono
          rw [MutEvent.activeEvents_append] at hclaims htim hrep
          obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
            split_activeEvents_pure_or_mut hclaims htim hrep
          obtain ⟨w1, s1', h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap hc1 ht1 hr1
          obtain ⟨w2, s2', h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hsound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2; cases hRep1; cases hRep2
          exact ⟨.field (lPoly.denote a + rPoly.denote a), .field (lPoly.denote a + rPoly.denote a),
            h2', r2', wr2,
            by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
              Compiler.decode_field program.enums _,
            .binary heval1 heval2 rfl, hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
            fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩, .field _⟩
      | sub =>
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
          have hs1Sound := hsound.of_mono (Compiler.lowerExpr_timing h3 hsound.constraints).mono
          rw [MutEvent.activeEvents_append] at hclaims htim hrep
          obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
            split_activeEvents_pure_or_mut hclaims htim hrep
          obtain ⟨w1, s1', h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap hc1 ht1 hr1
          obtain ⟨w2, s2', h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hsound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2; cases hRep1; cases hRep2
          exact ⟨.field (lPoly.denote a - rPoly.denote a), .field (lPoly.denote a - rPoly.denote a),
            h2', r2', wr2,
            by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
              Compiler.decode_field program.enums _,
            .binary heval1 heval2 rfl, hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
            fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩, .field _⟩
      | mul =>
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r4
          have hs1Sound := hsound.of_mono (Compiler.lowerExpr_timing h3 hsound.constraints).mono
          rw [MutEvent.activeEvents_append] at hclaims htim hrep
          obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
            split_activeEvents_pure_or_mut hclaims htim hrep
          obtain ⟨w1, s1', h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap hc1 ht1 hr1
          obtain ⟨w2, s2', h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hsound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2; cases hRep1; cases hRep2
          exact ⟨.field (lPoly.denote a * rPoly.denote a), .field (lPoly.denote a * rPoly.denote a),
            h2', r2', wr2,
            by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using
              Compiler.decode_field program.enums _,
            .binary heval1 heval2 rfl, hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
            fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩, .field _⟩
      | div =>
          obtain ⟨invVar, s3, h5, r5⟩ := Compiler.bind_ok.mp r4
          obtain ⟨⟨⟩, s4, h6, fin⟩ := Compiler.bind_ok.mp r5
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
          have hp24 := (Compiler.fresh_pure h5).trans (Compiler.guarded_pure h6)
          have hs2Sound := hsound.of_mono hp24.toMono
          have hs1Sound := hs2Sound.of_mono (Compiler.lowerExpr_timing h3 hs2Sound.constraints).mono
          rw [MutEvent.activeEvents_append] at hclaims htim hrep
          obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
            split_activeEvents_pure_or_mut hclaims htim hrep
          obtain ⟨w1, s1', h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap hc1 ht1 hr1
          obtain ⟨w2, s2', h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
            ihExpr (by simp at hsz; omega) h3 hs2Sound hact hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
          rw [hlVal] at hdec1; rw [hrVal] at hdec2
          have hw1 : w1 = .field (lPoly.denote a) := by simpa [Compiler.decode_field] using hdec1.symm
          have hw2 : w2 = .field (rPoly.denote a) := by simpa [Compiler.decode_field] using hdec2.symm
          subst hw1; subst hw2; cases hRep1; cases hRep2
          have hmul1 : rPoly.denote a * a invVar = 1 := by
            simp only [Compiler.guarded_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
            have heq := hsound.constraints
              (.mul enable (.sub (.mul rPoly (.var invVar)) (.const 1))) (by rw [← h6]; simp)
            change enable.denote a * (rPoly.denote a * a invVar - 1) = 0 at heq
            simpa [hact, sub_eq_zero] using heq
          have hne0 : rPoly.denote a ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
          have hinvEq : a invVar = (rPoly.denote a)⁻¹ :=
            eq_inv_of_mul_eq_one_right hmul1
          have hdivEq : lPoly.denote a * a invVar = lPoly.denote a / rPoly.denote a := by
            rw [hinvEq, div_eq_mul_inv]
          exact ⟨.field (lPoly.denote a / rPoly.denote a),
            .field (lPoly.denote a / rPoly.denote a), h2', r2', wr2,
            by simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hdivEq] using
              Compiler.decode_field program.enums _,
            .binary heval1 heval2 (by simp [evalBinOp, hne0]),
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
            fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩, .field _⟩
  | call name args =>
      cases hf : program.findSignature? name with
      | none => simp [Compiler.lowerExpr, hf] at compiled
      | some callee =>
          simp only [Compiler.lowerExpr, hf] at compiled
          split at compiled
          · simp at compiled
          · rename_i hallow
            obtain ⟨⟨argVals, tArgs, evsArgs⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
            split at r1
            · simp at r1
            · obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r1
              obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
              obtain ⟨⟨⟩, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
              obtain ⟨⟨⟩, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
              have hp15 := (((Compiler.freshValue_pure h2).trans
                (Compiler.boolean_pure h3)).trans
                (Compiler.validateValues_pure h4)).trans
                (Compiler.validateValue_pure h5)
              cases hcm : callee.isMutable with
              | true =>
                  have hmut : isMutable = true := by
                    cases isMutable
                    · simp [hcm] at hallow
                    · rfl
                  subst hmut
                  simp only [hcm, ↓reduceIte] at r6
                  obtain ⟨tAfter, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  simp only [Compiler.emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
                  have hmono7 : Compiler.StateMono s6 s7 := by
                    rw [← h7]
                    exact ⟨le_rfl, List.prefix_refl _, Compiler.prefix_push _ _,
                      List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                      List.prefix_refl _, List.prefix_refl _⟩
                  have hs5Sound := (hsound.of_mono hmono7).of_mono (Compiler.fresh_pure h6).toMono
                  have hs1Sound := hs5Sound.of_mono hp15.toMono
                  obtain ⟨wRes, hwRes⟩ :=
                    Compiler.validateValue_sound hdecls h5 hs5Sound.constraints hact
                  rw [MutEvent.activeEvents_append] at hclaims htim hrep
                  obtain ⟨hc1, hcCall, ht1, _, rmapMid, hr1, hrCall⟩ :=
                    split_activeEvents_replay hclaims htim (hrep rfl)
                  obtain ⟨wArgs, sArgs, hMid, rMid, wrMid, hdecArgs, hevalArgs,
                    hHp1, hSp1, hSy1, hMp1, _, hRepArgs⟩ :=
                    ihArgs (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                      hc1 ht1 (fun _ => hr1)
                  let send : MutSend F := ⟨name, argVals, result, some (tArgs, tAfter), enable⟩
                  have hcc : send.execCallClaim? a =
                      some ⟨.fnCall (name, argVals.map (MutWireValue.map (ArithExpr.denote a)), result.map a),
                        tArgs.denote a, a tAfter⟩ := rfl
                  simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                    List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte,
                    activeEventExecClaims, List.filterMap_cons, List.filterMap_nil] at hcCall
                  cases hdrop : childSpecs.drop (countActiveChildEvents (MutEvent.activeEvents a evsArgs)) with
                  | nil =>
                      rw [hdrop] at hcCall
                      change [] = _ at hcCall
                      simp [send, hcc] at hcCall
                  | cons entry restEntries =>
                      rw [hdrop] at hcCall
                      simp only [List.map_cons] at hcCall
                      have hrestNil : restEntries = [] := by
                        have hlen := congrArg List.length hcCall
                        simp only [List.length_cons, List.length_map] at hlen
                        change restEntries.length + 1 =
                          (match send.execCallClaim? a with | none => [] | some b => [b]).length at hlen
                        rw [hcc] at hlen
                        exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
                      subst hrestNil
                      have hentryClaim : entry.claim =
                          ⟨.fnCall (name, argVals.map (MutWireValue.map (ArithExpr.denote a)), result.map a),
                            tArgs.denote a, a tAfter⟩ := by
                        have h1' : [entry.claim] = Option.toList (send.execCallClaim? a) := hcCall
                        rw [hcc] at h1'
                        exact (List.cons.inj h1').1
                      simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                        List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte,
                        hdrop, List.map_cons, List.map_nil, walkActiveEventsWith,
                        List.append_nil] at hrCall
                      have hwRes' : (result.map a).decode program.enums = some wRes := by
                        simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hwRes
                      obtain ⟨sRes, hOut, rOut, wrOut, hevalFn, hHp2, hSp2, hSy2, hMp2, hRepRes⟩ :=
                        entry.soundFn hentryClaim _ rmapMid rmap' hMid rMid wrMid wArgs wRes sArgs
                          hrCall hSy1 (hMp1 rfl) hdecArgs hwRes' hRepArgs
                      exact ⟨wRes, sRes, hOut, rOut, wrOut, hwRes, .call hevalArgs hevalFn,
                        hHp1.trans hHp2, hSp1.trans hSp2, hSy2, fun _ => hMp2,
                        (fun h => by cases h), hRepRes⟩
              | false =>
                  simp only [hcm, Bool.false_eq_true, ↓reduceIte] at r6
                  obtain ⟨⟨⟩, s6, h6, fin⟩ := Compiler.bind_ok.mp r6
                  obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
                  simp only [Compiler.emitSend_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h6
                  have hmono6 : Compiler.StateMono s5 s6 := by
                    rw [← h6]
                    exact ⟨le_rfl, List.prefix_refl _, Compiler.prefix_push _ _,
                      List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
                      List.prefix_refl _, List.prefix_refl _⟩
                  have hs5Sound := hsound.of_mono hmono6
                  have hs1Sound := hs5Sound.of_mono hp15.toMono
                  obtain ⟨wRes, hwRes⟩ :=
                    Compiler.validateValue_sound hdecls h5 hs5Sound.constraints hact
                  obtain ⟨wArgs, sArgs, hMid, rMid, wrMid, hdecArgs, hevalArgs,
                    hHp1, hSp1, hSy1, hMp1, hPu1, hRepArgs⟩ :=
                    ihArgs (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
                      hclaims htim hrep
                  have hwRes' : (result.map a).decode program.enums = some wRes := by
                    simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hwRes
                  have hpCall := hsound.pureCalls ⟨name, argVals, result, none, enable⟩
                    (by rw [← h6]; simp) rfl hact
                  obtain ⟨sRes, hOut, hevalFn, hHp2, hRepRes⟩ :=
                    hpCall hMid rMid wrMid wArgs wRes sArgs hSy1 hdecArgs hwRes' hRepArgs
                  exact ⟨wRes, sRes, hOut, rMid, wrMid, hwRes, .call hevalArgs hevalFn,
                    hHp1.trans hHp2, hSp1, hSy1.mono_heap hHp2, hMp1, hPu1, hRepRes⟩
  | matchValue scrutinee arms =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨⟨⟩, _, hc, r0⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨_, rfl⟩ := Compiler.lift_eq_ok hc
      obtain ⟨_, _, ht, r1⟩ := Compiler.bind_ok.mp r0
      obtain ⟨_, rfl⟩ := Compiler.lift_eq_ok ht
      obtain ⟨sRes, s1, h1, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨result, s2, h2, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s3, h3, r4⟩ := Compiler.bind_ok.mp r3
      have hp13 := (Compiler.freshValue_pure h2).trans (Compiler.validateValue_pure h3)
      cases isMutable with
      | true =>
          simp only [↓reduceIte] at r4
          obtain ⟨tJoin, s4, h4, r5⟩ := Compiler.bind_ok.mp r4
          obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r5
          obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
          obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
          have hp57 := (Compiler.excludePairs_pure h6).trans (Compiler.constrain_pure h7)
          have hs5Sound := hsound.of_mono hp57.toMono
          have hs4Sound := hs5Sound.of_mono (Compiler.lowerArms_timing h5 hs5Sound.constraints).1
          have hs1Sound := hs4Sound.of_mono (hp13.trans (Compiler.fresh_pure h4)).toMono
          have hsumEq : ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 := by
            simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
            have heq := hsound.constraints
              (.sub ((armInfo.map Prod.fst).foldl ArithExpr.add (.const 0)) enable)
              (by rw [← h7]; simp)
            simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
              Scalar.Circuit.ArithExpr.denote_foldl_add, hact, sub_eq_zero] using heq
          rw [MutEvent.activeEvents_append] at hclaims htim hrep
          obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
            split_activeEvents_replay hclaims htim (hrep rfl)
          simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil, List.append_nil,
            MutEvent.activeEventsOf] at hc2 ht2 hr2
          obtain ⟨wScrut, sScrut, hMid, rMid, wrMid, hdecS, hevalS,
            hHp1, hSp1, hSy1, hMp1, _, hRepS⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap
              hc1 ht1 (fun _ => hr1)
          obtain ⟨binds, body, wOut, sOut, hOut, rOut, wrOut,
            hsel, hdecOut, hevalB, hHp2, hSp2, hSy2, hMp2, _, hRepOut⟩ :=
            ihArms (by simp at hsz; omega) h5 hs5Sound hact hsumEq hdecS hRepS hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 (fun _ => hr2)
          exact ⟨wOut, sOut, hOut, rOut, wrOut, hdecOut, .matchValue hevalS hsel hevalB,
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2, (fun h => by cases h), hRepOut⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at r4
          obtain ⟨armInfo, s5, h5, r6⟩ := Compiler.bind_ok.mp r4
          obtain ⟨⟨⟩, s6, h6, r7⟩ := Compiler.bind_ok.mp r6
          obtain ⟨⟨⟩, s7, h7, fin⟩ := Compiler.bind_ok.mp r7
          obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
          have hp57 := (Compiler.excludePairs_pure h6).trans (Compiler.constrain_pure h7)
          have hs5Sound := hsound.of_mono hp57.toMono
          have hs3Sound := hs5Sound.of_mono (Compiler.lowerArms_timing h5 hs5Sound.constraints).1
          have hs1Sound := hs3Sound.of_mono hp13.toMono
          have hsumEq : ((armInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 := by
            simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h7
            have heq := hsound.constraints
              (.sub ((armInfo.map Prod.fst).foldl ArithExpr.add (.const 0)) enable)
              (by rw [← h7]; simp)
            simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
              Scalar.Circuit.ArithExpr.denote_foldl_add, hact, sub_eq_zero] using heq
          have hScrutNil : MutEvent.activeEvents a sRes.events = [] := by
            rw [Compiler.lowerExpr_pure_events h1]; simp
          have hArmsNil : MutEvent.activeEventsArms a armInfo = [] :=
            Compiler.lowerArms_pure_activeEvents h5 a
          obtain ⟨wScrut, sScrut, hMid, rMid, wrMid, hdecS, hevalS,
            hHp1, hSp1, hSy1, _, hPu1, hRepS⟩ :=
            ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync
              (fun h => by cases h) (childSpecs := []) (rmap := rmap) (rmap' := rmap) (cur := 0)
              (by simp [hScrutNil, activeEventExecClaims])
              (by simp [hScrutNil]) (fun h => by cases h)
          obtain ⟨binds, body, wOut, sOut, hOut, rOut, wrOut,
            hsel, hdecOut, hevalB, hHp2, hSp2, hSy2, _, hPu2, hRepOut⟩ :=
            ihArms (by simp at hsz; omega) h5 hs5Sound hact hsumEq hdecS hRepS hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1
              (fun h => by cases h) (childSpecs := []) (rmap := rmap) (rmap' := rmap) (cur := 0)
              (by simp [hArmsNil, activeEventExecClaims])
              (by simp [hArmsNil]) (fun h => by cases h)
          exact ⟨wOut, sOut, hOut, rOut, wrOut, hdecOut, .matchValue hevalS hsel hevalB,
            hHp1.trans hHp2, hSp1.trans hSp2, hSy2, (fun h => by cases h),
            fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩, hRepOut⟩

private theorem lowerArgs_width_step [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {n : Nat}
    (ihExpr : LowerExprWidthP program rom n)
    (ihArgs : LowerArgsWidthP program rom n) :
    LowerArgsWidthP program rom (n + 1) := by
  intro function isMutable locals enable curTs args vals nextTs evs before after hsz compiled
    a hsound hact sLocals wLocals hdecLoc heap ram wr rmap rmap' cur childSpecs
    hrepLoc hsync hmap hclaims htim hrep
  cases args with
  | nil =>
      simp only [Compiler.lowerArgs, Compiler.pure_ok, Prod.mk.injEq] at compiled
      rcases compiled with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      have hrmEq : isMutable = true → rmap' = rmap := by
        intro hm
        have := hrep hm
        simp [walkActiveEventsWith, OfflineRam.replay] at this
        exact this.symm
      exact ⟨[], [], heap, ram, wr, .nil, .nil, List.prefix_refl _, List.prefix_refl _, hsync,
        fun hm => hrmEq hm ▸ hmap hm, fun _ => ⟨rfl, rfl⟩, .nil⟩
  | cons arg rest =>
      simp only [Compiler.lowerArgs] at compiled
      obtain ⟨hRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨⟨tVals, tTs, tEvs⟩, s2, h2, fin⟩ := Compiler.bind_ok.mp r1
      obtain ⟨hEq, rfl⟩ := Compiler.pure_ok.mp fin
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      have hs1Sound := hsound.of_mono (Compiler.lowerArgs_timing h2 hsound.constraints).mono
      rw [MutEvent.activeEvents_append] at hclaims htim hrep
      obtain ⟨hc1, hc2, ht1, ht2, rmapMid, hr1, hr2⟩ :=
        split_activeEvents_pure_or_mut hclaims htim hrep
      obtain ⟨wH, sH, h1', r1', wr1, hdec1, heval1, hHp1, hSp1, hSy1, hMp1, hPu1, hRep1⟩ :=
        ihExpr (by simp at hsz; omega) h1 hs1Sound hact hdecLoc hrepLoc hsync hmap hc1 ht1 hr1
      obtain ⟨wT, sT, h2', r2', wr2, hdec2, heval2, hHp2, hSp2, hSy2, hMp2, hPu2, hRep2⟩ :=
        ihArgs (by simp at hsz; omega) h2 hsound hact hdecLoc
          (hrepLoc.mono hHp1 hSp1) hSy1 hMp1 hc2 ht2 hr2
      exact ⟨wH :: wT, sH :: sT, h2', r2', wr2, .cons hdec1 hdec2, .cons heval1 heval2,
        hHp1.trans hHp2, hSp1.trans hSp2, hSy2, hMp2,
        fun hp => ⟨(hPu2 hp).1.trans (hPu1 hp).1, (hPu2 hp).2.trans (hPu1 hp).2⟩,
        .cons (hRep1.mono hHp2 hSp2) hRep2⟩

private theorem lowerArms_width_step [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    {rom : MutWireROM F} {n : Nat}
    (ihExpr : LowerExprWidthP program rom n)
    (ihArms : LowerArmsWidthP program rom n) :
    LowerArmsWidthP program rom (n + 1) := by
  intro function isMutable locals scrutinee scrutTs result tJoinOpt remaining arms armInfo
    before after hsz compiled a hsound hrem hsum wScrut sScrut hdecScrut heap ram wr
    rmap rmap' cur childSpecs hrepScrut sLocals wLocals hdecLoc hrepLoc hsync hmap
    hclaims htim hrep
  have hdecls : checkMutDeclarations program.enums = .ok () := typecheck_declarations hcheck
  cases arms with
  | nil =>
      obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp (by simpa only [Compiler.lowerArms] using compiled)
      simp at hsum
  | cons arm rest =>
      rcases arm with ⟨pat, body⟩
      simp only [Compiler.lowerArms] at compiled
      obtain ⟨⟨test, patBinds⟩, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      obtain ⟨selVar, s2, h2, r2⟩ := Compiler.bind_ok.mp r1
      obtain ⟨⟨⟩, s3, h3, r3⟩ := Compiler.bind_ok.mp r2
      obtain ⟨⟨⟩, s4, h4, r4⟩ := Compiler.bind_ok.mp r3
      obtain ⟨bRes, s5, h5, r5⟩ := Compiler.bind_ok.mp r4
      obtain ⟨⟨⟩, s6, h6, r6⟩ := Compiler.bind_ok.mp r5
      have hp14 := (((Compiler.fresh_pure h2).trans (Compiler.boolean_pure h3)).trans
        (Compiler.constrain_pure h4))
      have hstep6 : ∃ s7, Compiler.PureStep s6 s7 ∧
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
            exact ⟨s6, .refl s6, by simpa [hopt] using r6⟩
        | some tJoin =>
            rw [hopt] at r6
            obtain ⟨_, s7, h7, r7⟩ := Compiler.bind_ok.mp r6
            exact ⟨s7, Compiler.guarded_pure h7, by simpa [hopt] using r7⟩
      obtain ⟨s7, hp67, r7⟩ := hstep6
      have hp56 := Compiler.constrainValue_pure h6
      have runHead : ∀ (hs7Sound : WidthBuildSound program rom a s7)
          (hrestNil : MutEvent.activeEventsArms a armInfo = MutEvent.activeEvents a bRes.events)
          (ht1 : test.denote a = 1),
          ∃ bindings body' wOut sOut heap' ram' wr',
            selectArm sScrut ((pat, body) :: rest) = some (bindings, body') ∧
            (result.map (ArithExpr.denote a)).decode program.enums = some wOut ∧
            EvalExpr program (bindings ++ sLocals) body' (heap, ram) sOut (heap', ram') ∧
            heap <+: heap' ∧
            ramSchema wr <+: ramSchema wr' ∧
            WidthRamSync program.enums (rom.decode program.enums) heap' ram' wr' ∧
            (isMutable = true → RamMapSync program.enums rmap' wr') ∧
            (isMutable = false → ram' = ram ∧ wr' = wr) ∧
            Represents (rom.decode program.enums) heap' (ramSchema wr') sOut wOut := by
        intro hs7Sound hrestNil ht1
        have hs6Sound := hs7Sound.of_mono hp67.toMono
        have hs5Sound := hs6Sound.of_mono hp56.toMono
        have hs4Sound := hs5Sound.of_mono
          (Compiler.lowerExpr_timing h5 hs5Sound.constraints).mono
        have hs1Sound := hs4Sound.of_mono hp14.toMono
        have hsel1 : a selVar = 1 := by
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
          have heq := hs4Sound.constraints
            (.sub (.var selVar) (.mul remaining test)) (by rw [← h4]; simp)
          change a selVar - remaining.denote a * test.denote a = 0 at heq
          simpa [hrem, ht1, sub_eq_zero] using heq
        have hpat := (Compiler.lowerPattern_sound hdecls htags h1 hs1Sound.constraints).2
          wScrut hdecScrut
        rw [ht1] at hpat
        rcases hpat with ⟨wBinds, hwMatch, _, hdecBinds⟩ | ⟨_, h01⟩
        · obtain ⟨sBinds, hsMatch, hrepBinds⟩ :=
            (hrepScrut.pattern_bindings (pat := pat)).1 wBinds hwMatch
          have hdecLoc' : Compiler.DecodesEnvironment program.enums
              (Compiler.localsEnvironment (patBinds ++ locals) a) (wBinds ++ wLocals) := by
            rw [Compiler.localsEnvironment_append]
            exact Compiler.forall₂_append hdecBinds hdecLoc
          have hrepLoc' : RepresentsEnv (rom.decode program.enums) heap (ramSchema wr)
              (sBinds ++ sLocals) (wBinds ++ wLocals) :=
            Compiler.forall₂_append hrepBinds hrepLoc
          rw [hrestNil] at hclaims htim hrep
          obtain ⟨wOut, sOut, hOut, rOut, wrOut, hdecOut, hevalB, hHp, hSp, hSy, hMp, hPu, hRepOut⟩ :=
            ihExpr (by simp at hsz; omega) h5 hs5Sound hsel1 hdecLoc' hrepLoc' hsync hmap
              hclaims htim hrep
          have hvalEq := Compiler.constrainValue_sound h6 hs6Sound.constraints hsel1
          exact ⟨sBinds, body, wOut, sOut, hOut, rOut, wrOut,
            by simp [selectArm, hsMatch], by rwa [hvalEq], hevalB, hHp, hSp, hSy, hMp, hPu, hRepOut⟩
        · exact (one_ne_zero h01).elim
      split at r7
      · rename_i hirref
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp r7
        have hs6Sound := hsound.of_mono hp67.toMono
        have hs5Sound := hs6Sound.of_mono hp56.toMono
        have hs4Sound := hs5Sound.of_mono
          (Compiler.lowerExpr_timing h5 hs5Sound.constraints).mono
        have hs1Sound := hs4Sound.of_mono hp14.toMono
        have ht1 := Compiler.lowerPattern_irrefutable hdecls htags h1 hirref
          hs1Sound.constraints hdecScrut
        have hsel1 : a selVar = 1 := by
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
          have heq := hs4Sound.constraints
            (.sub (.var selVar) (.mul remaining test)) (by rw [← h4]; simp)
          change a selVar - remaining.denote a * test.denote a = 0 at heq
          simpa [hrem, ht1, sub_eq_zero] using heq
        exact runHead hsound (by
          simp [MutEvent.activeEventsArms, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote, hsel1]) ht1
      · obtain ⟨tailInfo, _, h8, fin⟩ := Compiler.bind_ok.mp r7
        obtain ⟨rfl, rfl⟩ := Compiler.pure_ok.mp fin
        have hs7Sound := hsound.of_mono (Compiler.lowerArms_timing h8 hsound.constraints).1
        have hs6Sound := hs7Sound.of_mono hp67.toMono
        have hs5Sound := hs6Sound.of_mono hp56.toMono
        have hs4Sound := hs5Sound.of_mono
          (Compiler.lowerExpr_timing h5 hs5Sound.constraints).mono
        have hs1Sound := hs4Sound.of_mono hp14.toMono
        have hselEq : a selVar = test.denote a := by
          simp only [Compiler.constrain_apply, Except.ok.injEq, Prod.mk.injEq, true_and] at h4
          have heq := hs4Sound.constraints
            (.sub (.var selVar) (.mul remaining test)) (by rw [← h4]; simp)
          change a selVar - remaining.denote a * test.denote a = 0 at heq
          simpa [hrem, sub_eq_zero] using heq
        rcases (Compiler.lowerPattern_sound hdecls htags h1 hs1Sound.constraints).1 with ht0 | ht1
        · have hsel0 : a selVar = 0 := hselEq.trans ht0
          have hpat := (Compiler.lowerPattern_sound hdecls htags h1 hs1Sound.constraints).2
            wScrut hdecScrut
          rw [ht0] at hpat
          rcases hpat with ⟨_, _, h10, _⟩ | ⟨hwNone, _⟩
          · exact (zero_ne_one h10).elim
          · have hsNone := (hrepScrut.pattern_bindings (pat := pat)).2 hwNone
            have hrem' : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a = 1 := by
              simp [Scalar.Circuit.ArithExpr.denote, hrem, ht0]
            have hsum' : ((tailInfo.map Prod.fst).map (ArithExpr.denote a)).sum = 1 := by
              simpa [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hsel0] using hsum
            have hEvTailEq : MutEvent.activeEventsArms a ((.var selVar, bRes.events) :: tailInfo) =
                MutEvent.activeEventsArms a tailInfo := by
              simp [MutEvent.activeEventsArms, ArithExpr.denote,
                Scalar.Circuit.ArithExpr.denote, hsel0]
            rw [hEvTailEq] at hclaims htim hrep
            obtain ⟨binds, body', wOut, sOut, hOut, rOut, wrOut,
              hsel, hdecOut, hevalB, hHp, hSp, hSy, hMp, hPu, hRepOut⟩ :=
              ihArms (by simp at hsz; omega) h8 hsound hrem' hsum' hdecScrut hrepScrut
                hdecLoc hrepLoc hsync hmap hclaims htim hrep
            exact ⟨binds, body', wOut, sOut, hOut, rOut, wrOut,
              by simp [selectArm, hsNone, hsel], hdecOut, hevalB, hHp, hSp, hSy, hMp, hPu, hRepOut⟩
        · have hsel1 : a selVar = 1 := hselEq.trans ht1
          have hrem' : (ArithExpr.mul remaining (.sub (.const 1) test)).denote a = 0 := by
            simp [Scalar.Circuit.ArithExpr.denote, ht1]
          have htailNil := Compiler.lowerArms_remaining_zero h8 hsound.constraints hrem'
          exact runHead hs7Sound (by
            simp [MutEvent.activeEventsArms, ArithExpr.denote,
              Scalar.Circuit.ArithExpr.denote, hsel1, htailNil]) ht1

private theorem lowerWidth_aux [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid) :
    ∀ n : Nat, LowerExprWidthP program rom n ∧ LowerArgsWidthP program rom n ∧
      LowerArmsWidthP program rom n
  | 0 => by
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ _ _ expr _ _ _ hsz; cases expr <;> simp at hsz
      · intro _ _ _ _ _ args _ _ _ _ _ hsz; cases args <;> simp at hsz
      · intro _ _ _ _ _ _ _ _ arms _ _ _ hsz; cases arms <;> simp at hsz
  | n + 1 =>
      let ⟨ihE, ihA, ihM⟩ := lowerWidth_aux hcheck htags hSmall hrom n
      ⟨lowerExpr_width_step hcheck htags hSmall hrom ihE ihA ihM,
       lowerArgs_width_step ihE ihA,
       lowerArms_width_step hcheck htags ihE ihM⟩

/-- Unified expression soundness interleaving `EvalExpr` with width-partitioned `WidthRamSync`,
`RamMapSync`, and chronological `OfflineRam.replay`. -/
theorem lowerExpr_width_sound [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {rom : MutWireROM F} (hrom : rom.Valid)
    {function : String} {isMutable : Bool} {locals : Compiler.Locals F}
    {enable curTs : ArithExpr F} {expr : MutExpr F} {res : Compiler.Lowered F}
    {before after : Compiler.BuildState F}
    (compiled : Compiler.lowerExpr program function isMutable locals enable curTs expr before =
      .ok (res, after))
    {a : Var → F} (hsound : WidthBuildSound program rom a after)
    (hact : enable.denote a = 1)
    {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F}
    (hdecLoc : Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals)
    {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
    {rmap rmap' : OfflineRam.RamMap F} {cur : Nat}
    {childSpecs : List (ChildExecEntry program (rom.decode program.enums))}
    (hrepLoc : RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals)
    (hsync : WidthRamSync program.enums (rom.decode program.enums) heap ram wr)
    (hmap : isMutable = true → RamMapSync program.enums rmap wr)
    (hclaims : childSpecs.map (·.claim) = activeEventExecClaims a (MutEvent.activeEvents a res.events))
    (htim : ∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents a res.events → s.timing.isSome = true)
    (hrep : isMutable = true →
      OfflineRam.replay rmap
        (walkActiveEventsWith a (MutEvent.activeEvents a res.events)
          (childSpecs.map (·.walk)) cur).2 = some rmap') :
    ∃ wVal sVal heap' ram' wr',
      (res.value.map (ArithExpr.denote a)).decode program.enums = some wVal ∧
      EvalExpr program sLocals expr (heap, ram) sVal (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      WidthRamSync program.enums (rom.decode program.enums) heap' ram' wr' ∧
      (isMutable = true → RamMapSync program.enums rmap' wr') ∧
      (isMutable = false → ram' = ram ∧ wr' = wr) ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr') sVal wVal :=
  (lowerWidth_aux hcheck htags hSmall hrom (sizeOf expr)).1 le_rfl compiled hsound hact hdecLoc
    hrepLoc hsync hmap hclaims htim hrep

private theorem findDuplicate_none_nodup_s {names seen : List String}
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

private theorem typecheck_names_nodup [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) :
    (program.functions.map (·.name) ++ program.maps.map (·.name)).Nodup := by
  unfold typecheck at hcheck
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hcheck
  cases hd : findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] with
  | some _ => simp [hd, bind, Except.bind] at rest
  | none => exact (findDuplicate_none_nodup_s hd).1

private theorem typecheck_findFunction_mem [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) {func : MutFunction F} (hmem : func ∈ program.functions) :
    program.findFunction? func.name = some func := by
  have hnd := (List.nodup_append.mp (typecheck_names_nodup hcheck)).1
  unfold MutProgram.findFunction?
  generalize program.functions = fns at hnd hmem
  induction fns with
  | nil => cases hmem
  | cons f fs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem
      · simp
      · have hne : f.name ≠ func.name := by
          intro heq; apply hnd.1; rw [heq]
          exact List.mem_map.mpr ⟨func, hmem, rfl⟩
        simp [beq_false_of_ne hne, ih hnd.2 hmem]

private theorem typecheck_findMap_mem [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) {map : MutMapDecl} (hmem : map ∈ program.maps) :
    program.findFunction? map.name = none ∧ program.findMap? map.name = some map := by
  have ⟨_, hndMaps, hdisj⟩ := List.nodup_append.mp (typecheck_names_nodup hcheck)
  have hfnNone : program.findFunction? map.name = none := by
    apply List.find?_eq_none.mpr
    intro f hf hbeq
    have heq : f.name = map.name := by simpa using hbeq
    exact hdisj f.name (List.mem_map.mpr ⟨f, hf, rfl⟩)
      map.name (List.mem_map.mpr ⟨map, hmem, rfl⟩) heq
  have hmapSome : program.findMap? map.name = some map := by
    unfold MutProgram.findMap?
    generalize program.maps = ms at hndMaps hmem
    induction ms with
    | nil => cases hmem
    | cons m ms ih =>
        simp only [List.map_cons, List.nodup_cons] at hndMaps
        rcases List.mem_cons.mp hmem with rfl | hmem
        · simp
        · have hne : m.name ≠ map.name := by
            intro heq; apply hndMaps.1; rw [heq]
            exact List.mem_map.mpr ⟨map, hmem, rfl⟩
          simp [beq_false_of_ne hne, ih hndMaps.2 hmem]
  exact ⟨hfnNone, hmapSome⟩

private theorem checkArgs_forIn_ok [DecidableEq F] (decls : MutDeclarations) (name : String)
    {ps : List (String × MutTy)} {as : List (MutSourceValue F)}
    (hts : ps.map Prod.snd = as.map MutValue.type)
    (hwf : ∀ a ∈ as, a.wellFormed decls = true) :
    (forIn (ps.zip as) PUnit.unit fun x _ =>
        if x.1.2 ≠ x.2.type then do
          throw (MutEvalError.argumentTypeMismatch name x.1.2 x.2.type)
          if (!MutValue.wellFormed decls x.2) = true then do
              throw (MutEvalError.malformedValue x.2.type)
              pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit)
        else
          if (!MutValue.wellFormed decls x.2) = true then do
            throw (MutEvalError.malformedValue x.2.type)
            pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit) : Except MutEvalError PUnit) = .ok PUnit.unit := by
  induction ps generalizing as with
  | nil => cases as <;> rfl
  | cons p ps ih =>
      cases as with
      | nil => simp at hts
      | cons a as =>
          simp only [List.map_cons, List.cons.injEq] at hts
          rw [List.zip_cons_cons, List.forIn_cons]
          have hwa := hwf a (by simp)
          have hrest := ih hts.2 (fun x hx => hwf x (by simp [hx]))
          simpa [hts.1, hwa, bind, Except.bind, pure, Except.pure] using hrest

private theorem prepareCall_of_fn [DecidableEq F] {program : MutProgram F}
    {func : MutFunction F} (hfind : program.findFunction? func.name = some func)
    {args : List (MutSourceValue F)}
    (htys : func.params.map Prod.snd = args.map MutValue.type)
    (hwf : ∀ a ∈ args, a.wellFormed program.enums = true) :
    prepareCall program func.name args = .ok ((func.params.map Prod.fst).zip args, func.body) := by
  have hlen : func.params.length = args.length := by simpa using congrArg List.length htys
  unfold prepareCall
  simp only [hfind, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact congrArg
    (fun m : Except MutEvalError PUnit =>
      m >>= fun _ => pure ((func.params.map Prod.fst).zip args, func.body))
    (checkArgs_forIn_ok program.enums func.name htys hwf)

private theorem args_prep_of_represents [Field F] [DecidableEq F] {program : MutProgram F}
    {func : MutFunction F} {rom : MutROM F} {heap : MutHeap F} {schema : List (F × MutTy)}
    {inputs : List (MutWireValue Var)} {a : Var → F}
    {wArgs : List (MutValue F)} {sArgs : List (MutSourceValue F)}
    (hfind : program.findFunction? func.name = some func)
    (hinTys : inputs.map MutWireValue.type = func.params.map Prod.snd)
    (hdecIn : Compiler.DecodesValues program.enums (inputs.map (MutWireValue.map a)) wArgs)
    (hrepArgs : List.Forall₂ (Represents rom heap schema) sArgs wArgs) :
    prepareCall program func.name sArgs = .ok ((func.params.map Prod.fst).zip sArgs, func.body) ∧
    Compiler.DecodesEnvironment program.enums
      (Compiler.localsEnvironment
        ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) a)
      ((func.params.map Prod.fst).zip wArgs) := by
  have hwtEq : wArgs.map MutValue.type = inputs.map MutWireValue.type := by
    have go : ∀ {ws : List (MutWireValue F)} {vs : List (MutValue F)},
        Compiler.DecodesValues program.enums ws vs →
        vs.map MutValue.type = ws.map MutWireValue.type := by
      intro ws vs h
      induction h with
      | nil => rfl
      | cons hd _ ih => simp [(MutWireValue.decode_spec hd).1, ih]
    simpa [List.map_map, Function.comp_def] using go hdecIn
  have hstEq : sArgs.map MutValue.type = wArgs.map MutValue.type := by
    clear hdecIn hwtEq hinTys
    induction hrepArgs with
    | nil => rfl
    | cons hd _ ih => simp [hd.type_eq, ih]
  have hwfArgs : ∀ s ∈ sArgs, s.wellFormed program.enums = true := by
    have hwWf : ∀ w ∈ wArgs, w.wellFormed program.enums = true := by
      have go : ∀ {ws : List (MutWireValue F)} {vs : List (MutValue F)},
          Compiler.DecodesValues program.enums ws vs →
          ∀ v ∈ vs, v.wellFormed program.enums = true := by
        intro ws vs h
        induction h with
        | nil => simp
        | cons hd _ ih =>
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact (MutWireValue.decode_spec hd).2.1
            · exact ih v hv
      exact go hdecIn
    have go2 : ∀ {xs : List (MutSourceValue F)} {ys : List (MutValue F)},
        List.Forall₂ (Represents rom heap schema) xs ys →
        (∀ y ∈ ys, y.wellFormed program.enums = true) →
        ∀ x ∈ xs, x.wellFormed program.enums = true := by
      intro xs ys hr hall
      induction hr with
      | nil => intro _ hx; cases hx
      | cons hd _ ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hd.wellFormed (hall _ (by simp))
          · exact ih (fun y hy => hall y (by simp [hy])) x hx
    exact go2 hrepArgs hwWf
  have hprep := prepareCall_of_fn hfind (hinTys.symm.trans (hwtEq.symm.trans hstEq.symm)) hwfArgs
  have hlocEq : Compiler.localsEnvironment
      ((func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))) a =
      (func.params.map Prod.fst).zip (inputs.map (MutWireValue.map a)) := by
    clear hinTys hdecIn hwtEq
    unfold Compiler.localsEnvironment
    generalize func.params.map Prod.fst = names
    induction names generalizing inputs with
    | nil => simp
    | cons n ns ih =>
        cases inputs with
        | nil => simp
        | cons w ws =>
            simp [Compiler.MutWireValue.map_map, Function.comp_def,
              ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ih]
  exact ⟨hprep, hlocEq ▸ Compiler.DecodesEnvironment.zip hdecIn⟩

/-- Helper: every `MutConstant` evaluates via `toExpr` to its own `toValue` without altering the store. -/
private theorem evalExpr_mutConstant_toExpr [Field F] [DecidableEq F]
    {program : MutProgram F} {store : MutStore F} (c : MutConstant F) :
    EvalExpr program [] c.toExpr store c.toValue store := by
  have go : ∀ n, ∀ (c : MutConstant F), sizeOf c ≤ n →
      EvalExpr program [] c.toExpr store c.toValue store := by
    intro m
    induction m with
    | zero => intro c hc; cases c <;> simp at hc
    | succ m ihm =>
        intro c hc
        cases c with
        | field x =>
            simp only [MutConstant.toExpr, MutConstant.toValue, MutValue.mapAddress]
            exact EvalExpr.literal
        | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
        | tuple xs =>
            simp only [MutConstant.toExpr, MutConstant.toValue, MutValue.mapAddress]
            refine .tuple ?_
            have goL : ∀ {as : List (MutConstant F)}, (∀ a ∈ as, sizeOf a ≤ m) →
                EvalArgs program [] (as.map MutConstant.toExpr) store
                  (as.map (MutValue.mapAddress Empty.elim)) store := by
              intro as hsz
              induction as with
              | nil => exact .nil
              | cons a as ihL =>
                  exact .cons (ihm a (hsz a List.mem_cons_self))
                    (ihL (fun z hz => hsz z (List.mem_cons_of_mem _ hz)))
            exact goL (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp at hc; omega)
        | construct name ctor xs =>
            simp only [MutConstant.toExpr, MutConstant.toValue, MutValue.mapAddress]
            refine .construct ?_
            have goL : ∀ {as : List (MutConstant F)}, (∀ a ∈ as, sizeOf a ≤ m) →
                EvalArgs program [] (as.map MutConstant.toExpr) store
                  (as.map (MutValue.mapAddress Empty.elim)) store := by
              intro as hsz
              induction as with
              | nil => exact .nil
              | cons a as ihL =>
                  exact .cons (ihm a (hsz a List.mem_cons_self))
                    (ihL (fun z hz => hsz z (List.mem_cons_of_mem _ hz)))
            exact goL (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp at hc; omega)
  exact go (sizeOf c) c le_rfl

private theorem mutConstant_toConstant?_toValue (c : MutConstant F) :
    (c.toValue : MutSourceValue F).toConstant? = some c := by
  have go : ∀ n, ∀ (c : MutConstant F), sizeOf c ≤ n →
      (c.toValue : MutSourceValue F).toConstant? = some c := by
    intro m
    induction m with
    | zero => intro c hc; cases c <;> simp at hc
    | succ m ihm =>
        intro c hc
        cases c with
        | field x => simp [MutConstant.toValue, MutValue.mapAddress, MutValue.toConstant?]
        | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
        | tuple xs =>
            simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.toConstant?]
            have goL : ∀ {as : List (MutConstant F)}, (∀ a ∈ as, sizeOf a ≤ m) →
                (as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutSourceValue F)).mapM
                  MutValue.toConstant? = some as := by
              intro as hsz
              induction as with
              | nil => rfl
              | cons a as ihL =>
                  rw [List.map_cons, List.mapM_cons]
                  have ha := ihm a (hsz a List.mem_cons_self)
                  change (MutValue.mapAddress Empty.elim a).toConstant? = some a at ha
                  rw [ha, ihL (fun z hz => hsz z (List.mem_cons_of_mem _ hz))]
                  rfl
            rw [goL (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp at hc; omega)]
            rfl
        | construct name ctor xs =>
            simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.toConstant?]
            have goL : ∀ {as : List (MutConstant F)}, (∀ a ∈ as, sizeOf a ≤ m) →
                (as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutSourceValue F)).mapM
                  MutValue.toConstant? = some as := by
              intro as hsz
              induction as with
              | nil => rfl
              | cons a as ihL =>
                  rw [List.map_cons, List.mapM_cons]
                  have ha := ihm a (hsz a List.mem_cons_self)
                  change (MutValue.mapAddress Empty.elim a).toConstant? = some a at ha
                  rw [ha, ihL (fun z hz => hsz z (List.mem_cons_of_mem _ hz))]
                  rfl
            rw [goL (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp at hc; omega)]
            rfl
  exact go (sizeOf c) c le_rfl

private theorem typecheck_checkTables_ok [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) : checkTables program = .ok () := by
  unfold typecheck at hcheck
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hcheck
  cases hd : findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] with
  | some _ => simp [hd, bind, Except.bind] at rest
  | none =>
      simp only [hd] at rest
      obtain ⟨⟨⟩, htabs, _⟩ := Aiur.except_bind_ok.mp rest
      exact htabs

private theorem typecheck_checkMap_ok [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) {map : MutMapDecl} (hmem : map ∈ program.maps) :
    checkMap program map = .ok () := by
  have htabs := typecheck_checkTables_ok hcheck
  unfold checkTables at htabs
  cases hd : findDuplicate (program.tables.map (·.name)) [] with
  | some _ => simp [hd, bind, Except.bind] at htabs
  | none =>
      simp only [hd] at htabs
      obtain ⟨_, _, hmaps⟩ := Aiur.except_bind_ok.mp htabs
      have each := Aiur.forIn_ok (items := program.maps) (action := checkMap program)
        (by simpa only [bind, Except.bind, pure, Except.pure] using hmaps)
      exact each map hmem

private theorem typecheck_checkTable_ok [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) {table : MutTable F} (hmem : table ∈ program.tables) :
    checkTable program table = .ok () := by
  have htabs := typecheck_checkTables_ok hcheck
  unfold checkTables at htabs
  cases hd : findDuplicate (program.tables.map (·.name)) [] with
  | some _ => simp [hd, bind, Except.bind] at htabs
  | none =>
      simp only [hd] at htabs
      obtain ⟨_, hts, _⟩ := Aiur.except_bind_ok.mp htabs
      have each := Aiur.forIn_ok (items := program.tables) (action := checkTable program) (by
        have combined := congrArg (fun r : Except MutCheckError PUnit => r >>= fun _ =>
          (pure () : Except MutCheckError Unit)) hts
        simpa only [bind, Except.bind, pure, Except.pure] using combined)
      exact each table hmem

private theorem checkTable_row_spec {program : MutProgram F} {table : MutTable F}
    (hcheck : checkTable program table = .ok ()) {row : MutConstant F} (hmem : row ∈ table.rows) :
    row.type = table.rowType ∧ row.wellFormed program.enums = true := by
  unfold checkTable at hcheck
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hcheck
  obtain ⟨_, _, hrows⟩ := Aiur.except_bind_ok.mp rest
  have each := Aiur.forIn_ok (items := table.rows.zipIdx) (action := checkTableRow program table)
    (by simpa only [bind, Except.bind, pure, Except.pure] using hrows)
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hzipMem : (row, i) ∈ table.rows.zipIdx := by
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp [hi], by simp [hget]⟩
  have hrow := each (row, i) hzipMem
  simp only [checkTableRow] at hrow
  split at hrow
  · simp [bind, Except.bind] at hrow
  · split at hrow
    · simp at hrow
    · rename_i hty hwf
      exact ⟨by simpa using hty, by simpa using hwf⟩

private theorem find?_zip_nodup [DecidableEq α] {xs : List α} {ys : List β}
    (hnd : xs.Nodup) {x : α} {y : β} (hmem : (x, y) ∈ xs.zip ys) :
    (xs.zip ys).find? (fun p => decide (p.1 = x)) = some (x, y) := by
  induction xs generalizing ys with
  | nil => simp at hmem
  | cons a as ih =>
      cases ys with
      | nil => simp at hmem
      | cons b bs =>
          simp only [List.nodup_cons] at hnd
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
          simp only [List.zip_cons_cons, List.find?_cons]
          rcases hmem with ⟨rfl, rfl⟩ | hmem
          · simp
          · have hax : a ≠ x := by
              intro hEq; subst hEq
              exact hnd.1 (List.of_mem_zip hmem).1
            simp [hax, ih hnd.2 hmem]

/-- Soundness of precommitted pure map claims (`system.MapClaim msg`). -/
theorem mapClaim_sound [Field F] [DecidableEq F] {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {rom : MutROM F} {heap : MutHeap F} {ram : MutRam F} {schema : List (F × MutTy)}
    {msg : MutMessage F} (hmap : system.MapClaim msg)
    {wArgs : List (MutValue F)} {wRes : MutValue F} {sArgs : List (MutSourceValue F)}
    (hdecArgs : Compiler.DecodesValues program.enums msg.args wArgs)
    (hdecRes : msg.result.decode program.enums = some wRes)
    (hrepArgs : List.Forall₂ (Represents rom heap schema) sArgs wArgs) :
    ∃ sRes,
      EvalFn program msg.channel sArgs (heap, ram) sRes (heap, ram) ∧
      Represents rom heap schema sRes wRes := by
  obtain ⟨hcheck, htags, _, _, henums, htables, hmaps, _⟩ := compile_stages compiled
  unfold MutSystem.MapClaim MutSystem.mapClaims at hmap
  rw [List.mem_flatMap] at hmap
  obtain ⟨map, hmapMem, hmsgMem⟩ := hmap
  rw [hmaps] at hmapMem
  rw [List.mem_filterMap] at hmsgMem
  obtain ⟨entry, hentryMem, hencEntry⟩ := hmsgMem
  -- Tie `data.mapRows map` to `program.mapRows map`
  have hrowsEq : (MutProgram.mk [] system.enums system.tables system.maps false).mapRows map =
      program.mapRows map := by
    simp [MutProgram.mapRows, MutProgram.findTable?, htables]
  have hentryInProg : entry ∈ program.mapEntries map := by
    simpa [MutProgram.mapEntries, hrowsEq] using hentryMem
  rw [MutProgram.mapEntries, List.mem_filterMap] at hentryInProg
  obtain ⟨⟨inRow, outRow⟩, hrowMem, hrowSome⟩ := hentryInProg
  cases inRow with
  | field _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ => simp at hrowSome
  | tuple entryArgs =>
      simp only [Option.some.injEq] at hrowSome
      subst entry
      -- Unpack encodeMutMapEntry
      unfold encodeMutMapEntry at hencEntry
      rw [henums] at hencEntry
      obtain ⟨encArgs, hencArgs, rest⟩ := Option.bind_eq_some_iff.mp hencEntry
      obtain ⟨encRes, hencRes, hfin⟩ := Option.bind_eq_some_iff.mp rest
      simp only [Option.pure_def, Option.some.injEq] at hfin
      subst msg
      -- Decode args and result via encode_decode_roundtrip
      have hdecEncArgs : Compiler.DecodesValues program.enums encArgs
          (entryArgs.map MutConstant.toValue) := by
        have go : ∀ {cs : List (MutConstant F)} {ws : List (MutWireValue F)},
            cs.mapM (fun value => value.toValue.encode program.enums) = some ws →
            Compiler.DecodesValues program.enums ws (cs.map MutConstant.toValue) := by
          intro cs ws hcs
          induction cs generalizing ws with
          | nil =>
              simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
              subst ws; exact .nil
          | cons c cs ih =>
              simp only [List.mapM_cons] at hcs
              obtain ⟨w, hw, rest'⟩ := Option.bind_eq_some_iff.mp hcs
              obtain ⟨ws', hws', hfin'⟩ := Option.bind_eq_some_iff.mp rest'
              simp only [Option.pure_def, Option.some.injEq] at hfin'
              subst ws
              exact .cons (encode_decode_roundtrip htags hw) (ih hws')
        exact go hencArgs
      have hwArgsEq : wArgs = entryArgs.map MutConstant.toValue := by
        have go : ∀ {ws : List (MutWireValue F)} {v₁ v₂ : List (MutValue F)},
            Compiler.DecodesValues program.enums ws v₁ →
            Compiler.DecodesValues program.enums ws v₂ → v₁ = v₂ := by
          intro ws v₁ v₂ h1 h2
          induction h1 generalizing v₂ with
          | nil => cases h2; rfl
          | cons hd1 _ ih =>
              cases h2 with
              | cons hd2 tl2 =>
                  exact congrArg₂ List.cons (Option.some.inj (hd1.symm.trans hd2)) (ih tl2)
        exact go hdecArgs hdecEncArgs
      subst hwArgsEq
      have hwResEq : wRes = outRow.toValue :=
        Option.some.inj (hdecRes.symm.trans (encode_decode_roundtrip htags hencRes))
      subst hwResEq
      -- sArgs must equal entryArgs.map MutConstant.toValue because constants are pointer-free
      have hsArgsEq : sArgs = entryArgs.map MutConstant.toValue := by
        have go : ∀ {cs : List (MutConstant F)} {ss : List (MutSourceValue F)},
            List.Forall₂ (Represents rom heap schema) ss (cs.map MutConstant.toValue) →
            ss = cs.map MutConstant.toValue := by
          intro cs ss hr
          induction cs generalizing ss with
          | nil => cases hr; rfl
          | cons c cs ih =>
              cases hr with
              | cons hd tl =>
                  have hpf : (c.toValue : MutValue F).pointerFree = true := by
                    have goPf : ∀ n, ∀ (x : MutConstant F), sizeOf x ≤ n →
                        (x.toValue : MutValue F).pointerFree = true := by
                      intro m
                      induction m with
                      | zero => intro x hx; cases x <;> simp at hx
                      | succ m ihm =>
                          intro x hx
                          cases x with
                          | field _ => simp [MutConstant.toValue, MutValue.mapAddress, MutValue.pointerFree]
                          | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                          | tuple xs | construct _ _ xs =>
                              simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.pointerFree,
                                List.all_map, List.all_eq_true, Function.comp_def]
                              intro y hy
                              exact ihm y (by have := List.sizeOf_lt_of_mem hy; simp at hx; omega)
                    exact goPf (sizeOf c) c le_rfl
                  obtain ⟨c', hs', hw'⟩ := hd.eq_of_pointerFree hpf
                  have hsame : (c'.toValue : MutSourceValue F) = c.toValue := by
                    have hgo : ∀ n, ∀ {x y : MutConstant F}, sizeOf x ≤ n →
                        (x.toValue : MutValue F) = y.toValue →
                        (x.toValue : MutSourceValue F) = y.toValue := by
                      intro m
                      induction m with
                      | zero => intro x _ hx; cases x <;> simp at hx
                      | succ m ihm =>
                          intro x y hx hxy
                          cases x with
                          | field fx =>
                              cases y with
                              | field fy => simpa [MutConstant.toValue, MutValue.mapAddress] using hxy
                              | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                              | tuple _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                          | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                          | tuple xs =>
                              cases y with
                              | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                              | field _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                              | tuple ys =>
                                  simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.tuple.injEq] at hxy ⊢
                                  have goL : ∀ {as bs : List (MutConstant F)},
                                      (∀ a ∈ as, sizeOf a ≤ m) →
                                      as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutValue F) =
                                        bs.map (MutValue.mapAddress Empty.elim) →
                                      as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutSourceValue F) =
                                        bs.map (MutValue.mapAddress Empty.elim) := by
                                    intro as bs hszL hL
                                    induction as generalizing bs with
                                    | nil => cases bs <;> simp_all
                                    | cons a as ihL =>
                                        cases bs with
                                        | nil => simp at hL
                                        | cons b bs =>
                                            simp only [List.map_cons, List.cons.injEq] at hL ⊢
                                            exact ⟨ihm (hszL a List.mem_cons_self) hL.1,
                                              ihL (fun z hz => hszL z (List.mem_cons_of_mem _ hz)) hL.2⟩
                                  exact goL (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp at hx; omega) hxy
                          | construct n1 c1 xs =>
                              cases y with
                              | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
                              | field _ | tuple _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                              | construct n2 c2 ys =>
                                  simp only [MutConstant.toValue, MutValue.mapAddress,
                                    MutValue.construct.injEq] at hxy ⊢
                                  rcases hxy with ⟨rfl, rfl, hxy⟩
                                  refine ⟨rfl, rfl, ?_⟩
                                  have goL : ∀ {as bs : List (MutConstant F)},
                                      (∀ a ∈ as, sizeOf a ≤ m) →
                                      as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutValue F) =
                                        bs.map (MutValue.mapAddress Empty.elim) →
                                      as.map (MutValue.mapAddress Empty.elim : MutConstant F → MutSourceValue F) =
                                        bs.map (MutValue.mapAddress Empty.elim) := by
                                    intro as bs hszL hL
                                    induction as generalizing bs with
                                    | nil => cases bs <;> simp_all
                                    | cons a as ihL =>
                                        cases bs with
                                        | nil => simp at hL
                                        | cons b bs =>
                                            simp only [List.map_cons, List.cons.injEq] at hL ⊢
                                            exact ⟨ihm (hszL a List.mem_cons_self) hL.1,
                                              ihL (fun z hz => hszL z (List.mem_cons_of_mem _ hz)) hL.2⟩
                                  exact goL (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp at hx; omega) hxy
                    exact hgo (sizeOf c') le_rfl hw'.symm
                  rw [hs', hsame]
                  exact congrArg (List.cons _) (ih tl)
        exact go hrepArgs
      subst hsArgsEq
      -- Now derive `prepareCall program map.name (entryArgs.map MutConstant.toValue) = .ok ([], outRow.toExpr)`
      obtain ⟨hfnNone, hfindMap⟩ := typecheck_findMap_mem hcheck hmapMem
      have hcm := typecheck_checkMap_ok hcheck hmapMem
      unfold checkMap at hcm
      obtain ⟨_, _, rest1⟩ := Aiur.except_bind_ok.mp hcm
      obtain ⟨_, _, rest2⟩ := Aiur.except_bind_ok.mp rest1
      obtain ⟨_, _, rest3⟩ := Aiur.except_bind_ok.mp rest2
      obtain ⟨_, _, rest4⟩ := Aiur.except_bind_ok.mp rest3
      cases hd : findDuplicate (map.params.map Prod.fst) [] with
      | some _ => simp [hd, bind, Except.bind] at rest4
      | none =>
          simp only [hd] at rest4
          cases hinTab : program.findTable? map.input with
          | none => simp [hinTab] at rest4
          | some inTable =>
              simp only [hinTab] at rest4
              cases houtTab : program.findTable? map.output with
              | none => simp [houtTab] at rest4
              | some outTable =>
                  simp only [houtTab] at rest4
                  obtain ⟨_, hreqIn, rest5⟩ := Aiur.except_bind_ok.mp rest4
                  obtain ⟨_, hreqOut, rest6⟩ := Aiur.except_bind_ok.mp rest5
                  have hinTy := requireType_ok hreqIn
                  have houtTy := requireType_ok hreqOut
                  split at rest6
                  · simp [bind, Except.bind] at rest6
                  · split at rest6
                    · simp at rest6
                    · rename_i hnodupIn
                      have hndIn : inTable.rows.Nodup := by simpa using hnodupIn
                      have hrowZip : (MutValue.tuple entryArgs, outRow) ∈
                          inTable.rows.zip outTable.rows := by
                        simpa [MutProgram.mapRows, hinTab, houtTab] using hrowMem
                      have hinMem : MutValue.tuple entryArgs ∈ inTable.rows :=
                        (List.of_mem_zip hrowZip).1
                      have houtMem : outRow ∈ outTable.rows :=
                        (List.of_mem_zip hrowZip).2
                      have hinSpec := checkTable_row_spec
                        (typecheck_checkTable_ok hcheck (List.mem_of_find?_eq_some hinTab)) hinMem
                      have houtSpec := checkTable_row_spec
                        (typecheck_checkTable_ok hcheck (List.mem_of_find?_eq_some houtTab)) houtMem
                      have hparamTys : map.params.map Prod.snd =
                          (entryArgs.map (MutConstant.toValue : MutConstant F → MutSourceValue F)).map
                            MutValue.type := by
                        have h1 := hinSpec.1.trans hinTy.symm
                        simp only [MutValue.type, MutTy.tuple.injEq] at h1
                        simpa [List.map_map, Function.comp_def, MutConstant.toValue] using h1.symm
                      have hargsWf : ∀ a ∈ entryArgs.map (MutConstant.toValue : MutConstant F → MutSourceValue F),
                          a.wellFormed program.enums = true := by
                        intro a ha
                        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
                        have hwfT := (MutValue.wellFormed_tuple program.enums entryArgs).mp hinSpec.2 c hc
                        simpa [MutConstant.toValue] using hwfT
                      have hlenArgs : map.params.length =
                          (entryArgs.map (MutConstant.toValue : MutConstant F → MutSourceValue F)).length := by
                        simpa using congrArg List.length hparamTys
                      have hkeyEq : (MutValue.tuple
                          (entryArgs.map (MutConstant.toValue : MutConstant F → MutSourceValue F))).toConstant? =
                          some (.tuple entryArgs) := by
                        have h := mutConstant_toConstant?_toValue (F := F) (.tuple entryArgs)
                        change (MutValue.tuple (entryArgs.map (MutValue.mapAddress Empty.elim))).toConstant? =
                          some (.tuple entryArgs)
                        simpa only [MutConstant.toValue, MutValue.mapAddress] using h
                      have hfindRow : (program.mapRows map).find?
                          (fun row => decide (row.1 = .tuple entryArgs)) =
                          some (.tuple entryArgs, outRow) := by
                        simpa [MutProgram.mapRows, hinTab, houtTab] using
                          find?_zip_nodup hndIn hrowZip
                      have houtHasType : outRow.hasType program.enums map.result = true := by
                        simp [MutValue.hasType, houtSpec.1.trans houtTy.symm, houtSpec.2]
                      have hlookup : lookupMap program map.name
                          (entryArgs.map (MutConstant.toValue : MutConstant F → MutSourceValue F)) =
                          .ok outRow := by
                        unfold lookupMap
                        simp only [hfindMap, hlenArgs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                        have hfor := checkArgs_forIn_ok program.enums map.name hparamTys hargsWf
                        change (forIn _ PUnit.unit _ >>= fun _ => _) = _
                        rw [hfor]
                        simp [bind, Except.bind, hkeyEq, hfindRow, houtHasType, pure, Except.pure]
                      have hprep : prepareCall program map.name
                          (entryArgs.map (MutConstant.toValue : MutConstant F → MutSourceValue F)) =
                          .ok ([], outRow.toExpr) := by
                        simp [prepareCall, hfnNone, hlookup, bind, Except.bind, pure, Except.pure]
                      exact ⟨outRow.toValue,
                        .intro hprep (evalExpr_mutConstant_toExpr outRow),
                        Represents.of_constant _ _ _ outRow⟩

/-- Soundness of finite pure derivations (`PureDerives`): covers pure chips (both memoized
and `noMemoize`) and precommitted `MapClaim`s, producing a big-step `EvalFn` leaving `ram`
unchanged under width-partitioned `WidthRamSync`. -/
theorem pureDerives_sound [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {rom : MutWireROM F} (hrom : rom.Valid)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {msg : MutMessage F} (hderiv : PureDerives system rom msg) :
    ∀ {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
      {wArgs : List (MutValue F)} {wRes : MutValue F} {sArgs : List (MutSourceValue F)},
      WidthRamSync program.enums (rom.decode program.enums) heap ram wr →
      Compiler.DecodesValues program.enums msg.args wArgs →
      msg.result.decode program.enums = some wRes →
      List.Forall₂ (Represents (rom.decode program.enums) heap (ramSchema wr)) sArgs wArgs →
      ∃ sRes heap',
        EvalFn program msg.channel sArgs (heap, ram) sRes (heap', ram) ∧
        heap <+: heap' ∧
        Represents (rom.decode program.enums) heap' (ramSchema wr) sRes wRes := by
  obtain ⟨hcheck, htags, _, _, _, _, _, _⟩ := compile_stages compiled
  induction hderiv with
  | map hmap =>
      intro heap ram wr wArgs wRes sArgs _ hdecArgs hdecRes hrepArgs
      obtain ⟨sRes, heval, hrep⟩ := mapClaim_sound compiled hmap hdecArgs hdecRes hrepArgs
      exact ⟨sRes, heap, heval, List.prefix_refl _, hrep⟩
  | @chip chip row hmem hpure hvalid hpremises ih =>
      intro heap ram wr wArgs wRes sArgs hsync hdecArgs hdecRes hrepArgs
      obtain ⟨func, hfnMem, hlow⟩ := compile_chip_lowered compiled hmem
      have hnameEq : chip.name = func.name := (Compiler.lowerFunction_interface hlow).1
      have hfnPure : func.isMutable = false := by
        rw [← (Compiler.lowerFunction_interface hlow).2.1, hpure]
      obtain ⟨inputs, output, s₁, s₂, s₃, s₄, lowered, s₅, s₆,
        h1, h2, h3, h4, h5, h6, rfl⟩ := Compiler.lowerFunction_stages_pure hfnPure hlow
      have hfind := typecheck_findFunction_mem hcheck hfnMem
      obtain ⟨hprep, hdecLoc⟩ := args_prep_of_represents hfind
        (Compiler.freshValues_spec h1).2.2.1 hdecArgs hrepArgs
      have hpureSends : ∀ s ∈ s₆.sends.toList,
          PureSendSoundWidth program (rom.decode program.enums) row.assignment s := by
        intro s hs _ hen heap' ram' wr' wA wR sA hsy hda hdr hra
        have hprem : s.message row.assignment ∈
            MutChip.premises
              { name := func.name, isMutable := false,
                inputs := inputs, output := output.map ArithExpr.var,
                tIn := none, tOut := none, numVars := s₆.nextVar,
                constraints := s₆.constraints.toList, sends := s₆.sends.toList,
                memory := s₆.memory.toList, ramOps := s₆.ramOps.toList,
                tsChecks := s₆.tsChecks.toList, rangeChecks := s₆.rangeChecks.toList,
                sliceInits := s₆.sliceInits.toList, events := lowered.events } row := by
          simp only [MutChip.premises, List.mem_filterMap]
          exact ⟨s, hs, by simp [hen]⟩
        exact ih (s.message row.assignment) hprem hsy hda hdr hra
      have hs6Sound : WidthBuildSound program rom row.assignment s₆ :=
        ⟨hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.2, hpureSends⟩
      have hs5Sound := hs6Sound.of_mono (Compiler.constrainValue_pure h6).toMono
      have hevNil : MutEvent.activeEvents row.assignment lowered.events = [] := by
        rw [Compiler.lowerExpr_pure_events h5]; simp
      obtain ⟨wRes', sRes, h', r', wr', hdecLow, hevalBody, hHp, _, _, _, hPu, hRepRes⟩ :=
        lowerExpr_width_sound hcheck htags hSmall hrom h5 hs5Sound rfl hdecLoc
          (RepresentsEnv.zip hrepArgs) hsync (fun h => by cases h)
          (childSpecs := []) (rmap := fun _ => none) (rmap' := fun _ => none) (cur := 0)
          (by simp [hevNil, activeEventExecClaims]) (by simp [hevNil]) (fun h => by cases h)
      obtain ⟨rfl, rfl⟩ := hPu rfl
      have houtEq := Compiler.constrainValue_sound h6 hs6Sound.constraints rfl
      have hwResEq : wRes' = wRes := by
        rw [← houtEq] at hdecLow
        exact Option.some.inj (hdecLow.symm.trans hdecRes)
      subst hwResEq
      exact ⟨sRes, h', .intro hprep hevalBody, hHp, hRepRes⟩

/-- Companion specialization of `pureDerives_sound` for `CompileFacts.RamSync`. -/
theorem pureDerives_sound_ramSync [Field F] [DecidableEq F] {program : MutProgram F}
    {system : MutSystem F} (compiled : compile program = .ok system)
    {rom : MutWireROM F} (hrom : rom.Valid)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {msg : MutMessage F} (hderiv : PureDerives system rom msg)
    {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
    {wArgs : List (MutValue F)} {wRes : MutValue F} {sArgs : List (MutSourceValue F)}
    (hsync : RamSync (rom.decode program.enums) heap ram wr)
    (hdecArgs : Compiler.DecodesValues program.enums msg.args wArgs)
    (hdecRes : msg.result.decode program.enums = some wRes)
    (hrepArgs : List.Forall₂ (Represents (rom.decode program.enums) heap (ramSchema wr)) sArgs wArgs) :
    ∃ sRes heap',
      EvalFn program msg.channel sArgs (heap, ram) sRes (heap', ram) ∧
      heap <+: heap' ∧
      Represents (rom.decode program.enums) heap' (ramSchema wr) sRes wRes :=
  pureDerives_sound compiled hrom hSmall hderiv hsync.toWidthRamSync hdecArgs hdecRes hrepArgs

/-- Structural induction on `t : MutTree (activeExecRows (trace.execRows segs))`
(`mutTree_evalFn_sound`): threading `(heap, ram, wr, rmap)` through all `alloc`/`read`/`write`
ops, `<SLICE_INIT:w>` bulk-allocation leaves, pure subcalls, and mutable subcalls to produce
a big-step `EvalFn` derivation at every function node of `t`. -/
theorem mutTree_evalFn_sound [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {root : MutMessage F} (trace : AcceptedMutTrace system root)
    {segs : List (SliceSegment F)}
    (hSegs : ∀ s ∈ segs, 1 ≤ s.len ∧ s.len < sliceBound ∧ (s.len : F) ≠ 0 ∧ s.init.length = s.width)
    (t : Telescoping.MutTree (activeExecRows (trace.execRows segs)))
    (htWf : t.WellFormed)
    {chip : MutChip F} {row : Row F}
    (hRootFn : (trace.execRows segs)[t.rootIdx.val]'(by simpa using t.rootIdx.isLt) = .func chip row)
    (start : Nat) (rmap rmap' : OfflineRam.RamMap F)
    (heap : MutHeap F) (ram : MutRam F) (wr : List (F × MutValue F))
    (wArgs : List (MutValue F)) (wRes : MutValue F) (sArgs : List (MutSourceValue F))
    (hreplay : OfflineRam.replay rmap
      (walkExecTreeRamEvents (trace.execRows segs) t start).2 = some rmap')
    (hsync : WidthRamSync program.enums (trace.rom.decode program.enums) heap ram wr)
    (hmap : RamMapSync program.enums rmap wr)
    (hdecArgs : Compiler.DecodesValues program.enums
      (chip.inputs.map (MutWireValue.map row.assignment)) wArgs)
    (hdecRes : (chip.output.map (ArithExpr.denote row.assignment)).decode program.enums = some wRes)
    (hrepArgs : List.Forall₂ (Represents (trace.rom.decode program.enums) heap (ramSchema wr)) sArgs wArgs) :
    ∃ sRes heap' ram' wr',
      EvalFn program chip.name sArgs (heap, ram) sRes (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      WidthRamSync program.enums (trace.rom.decode program.enums) heap' ram' wr' ∧
      RamMapSync program.enums rmap' wr' ∧
      Represents (trace.rom.decode program.enums) heap' (ramSchema wr') sRes wRes := by
  obtain ⟨hcheck, htags, _, _, _, _, _, _⟩ := compile_stages compiled
  match t with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at htWf
      rcases htWf with ⟨hmatch, hchildrenWf⟩
      simp only [Telescoping.MutTree.rootIdx] at hRootFn
      have hpMem : (chip, row) ∈ trace.mutRows := by
        have hmem : ExecRow.func chip row ∈ trace.execRows segs :=
          hRootFn ▸ List.getElem_mem (by simpa using idx.isLt)
        rcases List.mem_append.mp hmem with h1 | h2
        · obtain ⟨q, hq, hEq⟩ := List.mem_map.mp h1
          cases hEq; exact hq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2
          cases hEq
      obtain ⟨hchipMem, hchipMut, hchipValid⟩ := trace.mutRowsValid (chip, row) hpMem
      obtain ⟨func, hfnMem, hlow⟩ := compile_chip_lowered compiled hchipMem
      have hfnMut : func.isMutable = true := by
        rw [← (Compiler.lowerFunction_interface hlow).2.1, hchipMut]
      have hwfChip : chip.wellFormed = true := hchipValid.1
      have hevInBounds : MutEvent.listInBounds chip.numVars chip.events = true := by
        simp only [MutChip.wellFormed, Bool.and_eq_true] at hwfChip
        exact hwfChip.2
      obtain ⟨_, hcallTim, _, _, _⟩ := activeEvents_spec (a := row.assignment) hevInBounds
      -- Build ChildExecEntry list from `children` using structural IH for `.func` and direct segment specs for `.slice`
      let mkChildEntry : (c : { c // c ∈ children }) →
          ChildExecEntry program (trace.rom.decode program.enums) := fun ⟨c, hc⟩ =>
        { claim := ((activeExecRows (trace.execRows segs))[c.rootIdx]).claim
          walk := walkExecTreeRamEvents (trace.execRows segs) c
          soundFn := fun {cName cArgs cRes cTIn cTOut} hclaimEq st rm rm' hp r wr0 wA wR sA
              hrep0 hsy0 hmp0 hda hdr hra => by
            cases hcRow : (trace.execRows segs)[c.rootIdx.val]'(by simpa using c.rootIdx.isLt) with
            | slice seg =>
                simp only [activeExecRows_getElem_fin, hcRow, ExecRow.toActiveMutRow,
                  SliceSegment.toActiveMutRow, sliceInitCallToExecClaim,
                  Telescoping.CallClaim.mk.injEq] at hclaimEq
                cases hclaimEq.1
            | func cChip cRow =>
                simp only [activeExecRows_getElem_fin, hcRow, ExecRow.toActiveMutRow,
                  MutChip.toExecMutRow, Telescoping.CallClaim.mk.injEq,
                  MutExecPayload.fnCall.injEq, Prod.mk.injEq] at hclaimEq
                rcases hclaimEq with ⟨⟨hcNameEq, hcArgsEq, hcResEq⟩, _, _⟩
                rw [← hcNameEq]
                exact mutTree_evalFn_sound compiled hSmall trace hSegs c (hchildrenWf c hc) hcRow
                  st rm rm' hp r wr0 wA wR sA hrep0 hsy0 hmp0
                  (hcArgsEq ▸ hda) (hcResEq ▸ hdr) hra
          soundSlice := fun {w lenF initWords baseF cTIn cTOut} hclaimEq => by
            cases hcRow : (trace.execRows segs)[c.rootIdx.val]'(by simpa using c.rootIdx.isLt) with
            | func cChip cRow =>
                simp only [activeExecRows_getElem_fin, hcRow, ExecRow.toActiveMutRow,
                  MutChip.toExecMutRow, Telescoping.CallClaim.mk.injEq] at hclaimEq
                cases hclaimEq.1
            | slice seg =>
                have hsegMem : seg ∈ segs := by
                  have hmem : ExecRow.slice seg ∈ trace.execRows segs :=
                    hcRow ▸ List.getElem_mem (by simpa using c.rootIdx.isLt)
                  rcases List.mem_append.mp hmem with h1 | h2
                  · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h1
                    cases hEq
                  · obtain ⟨s, hs, hEq⟩ := List.mem_map.mp h2
                    cases hEq; exact hs
                obtain ⟨hPos, hLt, _, hInitLen⟩ := hSegs seg hsegMem
                simp only [activeExecRows_getElem_fin, hcRow, ExecRow.toActiveMutRow,
                  SliceSegment.toActiveMutRow, sliceInitCallToExecClaim, SliceSegment.toSliceInitCall,
                  Telescoping.CallClaim.mk.injEq, MutExecPayload.sliceInit.injEq] at hclaimEq
                rcases hclaimEq with ⟨⟨hwEq, hlenEq, hinitEq, hbaseEq⟩, _, _⟩
                subst hwEq; subst hinitEq; subst hbaseEq
                refine ⟨seg.len, hPos, hLt, hlenEq.symm, hInitLen, fun st => ?_⟩
                cases c with
                | node cIdx cKids =>
                    simp only [Telescoping.MutTree.rootIdx] at hcRow
                    simp [walkExecTreeRamEvents_node, hcRow] }
      let childSpecs : List (ChildExecEntry program (trace.rom.decode program.enums)) :=
        children.attach.map mkChildEntry
      have hspecsClaim : childSpecs.map (·.claim) =
          activeEventExecClaims row.assignment (MutEvent.activeEvents row.assignment chip.events) := by
        have h1 : childSpecs.map (·.claim) =
            children.map (fun c => ((activeExecRows (trace.execRows segs))[c.rootIdx]).claim) := by
          dsimp only [childSpecs]
          rw [List.map_map]
          have hfn : ((fun x : ChildExecEntry program (trace.rom.decode program.enums) => x.claim) ∘
              mkChildEntry) = (fun x : { c // c ∈ children } =>
                ((activeExecRows (trace.execRows segs))[x.1.rootIdx]).claim) := by
            funext ⟨c, hc⟩; rfl
          rw [hfn]
          apply List.ext_getElem (by simp)
          intro k hk _
          simp
        rw [h1, hmatch]
        have hrowSteps : ((activeExecRows (trace.execRows segs))[idx]).steps =
            (MutEvent.activeEvents row.assignment chip.events).map
              (activeEventToExecStep row.assignment) := by
          simp [hRootFn, ExecRow.toActiveMutRow, MutChip.toExecMutRow]
        rw [Telescoping.ActiveMutRow.mutCalls, hrowSteps,
          activeEventExecClaims_eq_steps _ _ (fun s hs => (hcallTim s hs).1)]
      have hspecsWalk : childSpecs.map (·.walk) =
          children.map (walkExecTreeRamEvents (trace.execRows segs)) := by
        dsimp only [childSpecs]
        rw [List.map_map]
        have hfn : ((fun x : ChildExecEntry program (trace.rom.decode program.enums) => x.walk) ∘
            mkChildEntry) = (fun x : { c // c ∈ children } =>
              walkExecTreeRamEvents (trace.execRows segs) x.1) := by
          funext ⟨c, hc⟩; rfl
        rw [hfn]
        exact List.map_attach_eq_pmap.trans (by simp)
      have hreplayNode : OfflineRam.replay rmap
          (walkActiveEventsWith row.assignment (MutEvent.activeEvents row.assignment chip.events)
            (childSpecs.map (·.walk)) (start + 1)).2 = some rmap' := by
        rw [hspecsWalk]
        rw [walkExecTreeRamEvents_node] at hreplay
        simpa [hRootFn] using hreplay
      -- Unpack `lowerFunction` stages for the mutable chip `chip`
      obtain ⟨inputs, output, tInVar, s₁, s₂, s₃, s₄, s₅, lowered, s₆, s₇,
        h1, h2, h3, h4, h5, h6, h7, rfl⟩ := Compiler.lowerFunction_stages_mut hfnMut hlow
      have hfind := typecheck_findFunction_mem hcheck hfnMem
      have hpureSends : ∀ s ∈ s₇.sends.toList,
          PureSendSoundWidth program (trace.rom.decode program.enums) row.assignment s := by
        intro s hs htimNone hen heap0 ram0 wr0 wA wR sA hsy0 hda hdr hra
        have hprem : s.message row.assignment ∈
            MutChip.premises
              { name := func.name, isMutable := true, inputs := inputs,
                output := output.map ArithExpr.var, tIn := some tInVar, tOut := some lowered.nextTs,
                numVars := s₇.nextVar, constraints := s₇.constraints.toList,
                sends := s₇.sends.toList, memory := s₇.memory.toList,
                ramOps := s₇.ramOps.toList, tsChecks := s₇.tsChecks.toList,
                rangeChecks := s₇.rangeChecks.toList, sliceInits := s₇.sliceInits.toList,
                events := lowered.events } row := by
          simp only [MutChip.premises, List.mem_filterMap]
          exact ⟨s, hs, by simp [hen]⟩
        have hmsgTim : (s.message row.assignment).timing = none := by
          simp [MutSend.message, htimNone]
        exact pureDerives_sound compiled trace.romValid hSmall
          (trace.pureValid _ hpMem _ hprem hmsgTim) hsy0 hda hdr hra
      have hs7Sound : WidthBuildSound program trace.rom row.assignment s₇ :=
        ⟨hchipValid.2.2.1, hchipValid.2.2.2.1, hchipValid.2.2.2.2.2, hpureSends⟩
      have hs6Sound := hs7Sound.of_mono (Compiler.constrainValue_pure h7).toMono
      obtain ⟨hprep, hdecLoc⟩ := args_prep_of_represents hfind
        (Compiler.freshValues_spec h1).2.2.1 hdecArgs hrepArgs
      obtain ⟨wRes', sRes, hOut, rOut, wrOut, hdecLow, hevalBody, hHp, hSp, hSy, hMp, _, hRepRes⟩ :=
        lowerExpr_width_sound hcheck htags hSmall trace.romValid h6 hs6Sound rfl hdecLoc
          (RepresentsEnv.zip hrepArgs) hsync (fun _ => hmap) hspecsClaim
          (fun s hs => (hcallTim s hs).1) (fun _ => hreplayNode)
      have houtEq := Compiler.constrainValue_sound h7 hs7Sound.constraints rfl
      have hwResEq : wRes' = wRes := by
        rw [← houtEq] at hdecLow
        exact Option.some.inj (hdecLow.symm.trans hdecRes)
      subst hwResEq
      exact ⟨sRes, hOut, rOut, wrOut, .intro hprep hevalBody, hHp, hSp, hSy, hMp rfl, hRepRes⟩
termination_by t

/-! ## 6. Headline End-to-End Soundness Capstones -/

private theorem entryArgs_represents [Field F] [DecidableEq F]
    {program : MutProgram F} {name : String} {sig : MutSignature}
    (hsig : program.findSignature? name = some sig)
    (hentry : checkEntry program name = .ok ())
    {rom : MutROM F} {wires : List (MutWireValue F)} {args : List (MutSourceValue F)}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (htys : wires.map MutWireValue.type = sig.params.map Prod.snd) :
    List.Forall₂ (Represents rom [] []) args (entryValues args) := by
  obtain ⟨sig', hsig', hfreeTys⟩ := (checkEntry_ok program name).mp hentry
  rw [hsig] at hsig'
  cases hsig'
  have hwtEq : (entryValues args).map MutValue.type = wires.map MutWireValue.type := by
    have go : ∀ {ws : List (MutWireValue F)} {vs : List (MutValue F)},
        Compiler.DecodesValues program.enums ws vs →
        vs.map MutValue.type = ws.map MutWireValue.type := by
      intro ws vs h
      induction h with
      | nil => rfl
      | cons hd _ ih => simp [(MutWireValue.decode_spec hd).1, ih]
    exact go hargs
  have hwfEntry : ∀ v ∈ entryValues args, v.wellFormed program.enums = true := by
    have go : ∀ {ws : List (MutWireValue F)} {vs : List (MutValue F)},
        Compiler.DecodesValues program.enums ws vs →
        ∀ v ∈ vs, v.wellFormed program.enums = true := by
      intro ws vs h
      induction h with
      | nil => simp
      | cons hd _ ih =>
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact (MutWireValue.decode_spec hd).2.1
          · exact ih v hv
    exact go hargs
  have hmemTy : ∀ a ∈ args, a.type ∈ sig.params.map Prod.snd := by
    intro a ha
    rw [← htys, ← hwtEq]
    exact List.mem_map.mpr ⟨a.mapAddress (fun _ => 0),
      List.mem_map.mpr ⟨a, ha, rfl⟩, MutValue.type_mapAddress _ _⟩
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro a ha
  have haTyFree : a.type.pointerFree program.enums = true := hfreeTys a.type (hmemTy a ha)
  have haWf : a.wellFormed program.enums = true := by
    have h := hwfEntry (a.mapAddress (fun _ => 0)) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    simpa using h
  have haPf : a.pointerFree = true := Compiler.pointerFree_of_type haTyFree haWf
  obtain ⟨c, rfl⟩ := Compiler.exists_constant haPf
  have hmapConst : (c.toValue : MutSourceValue F).mapAddress (fun _ => (0 : F)) = c.toValue := by
    have go : ∀ n, ∀ (x : MutConstant F), sizeOf x ≤ n →
        (x.toValue : MutSourceValue F).mapAddress (fun _ => (0 : F)) = x.toValue := by
      intro m
      induction m with
      | zero => intro x hx; cases x <;> simp at hx
      | succ m ihm =>
          intro x hx
          cases x with
          | field _ => simp [MutConstant.toValue, MutValue.mapAddress]
          | ptr _ e | mutPtr _ e | mutSlice _ e _ => exact Empty.elim e
          | tuple xs =>
              simp only [MutConstant.toValue, MutValue.mapAddress, List.map_map,
                MutValue.tuple.injEq]
              apply List.map_congr_left
              intro y hy
              exact ihm y (by have := List.sizeOf_lt_of_mem hy; simp at hx; omega)
          | construct _ _ xs =>
              simp only [MutConstant.toValue, MutValue.mapAddress, List.map_map,
                MutValue.construct.injEq, true_and]
              apply List.map_congr_left
              intro y hy
              exact ihm y (by have := List.sizeOf_lt_of_mem hy; simp at hx; omega)
    exact go (sizeOf c) c le_rfl
  rw [hmapConst]
  exact Represents.of_constant rom [] [] c

/-- **Headline End-to-End Soundness (`mutable_circuit_sound`):**
For any field `F` satisfying `SmallCast F (trace.totalOwnTicks + 2 ^ 50)`, any compiled
`MutSystem F`, public pointer-free entry `name`, and `AcceptedMutTrace` (with optional
`<SLICE_INIT:w>` tables) for root claim `⟨name, wires, output, some (0, tOut)⟩` whose wires
decode `entryValues args` and `output` decodes `result`, there exist `(source, heap, ram, wr)`
with big-step `EvalFn` starting from empty heap and empty RAM `([], [])`, synchronized via
`WidthRamSync` and `Represents`. -/
theorem mutable_circuit_sound [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {wires : List (MutWireValue F)} {output : MutWireValue F} {tOut : F}
    (trace : AcceptedMutTrace system ⟨name, wires, output, some (0, tOut)⟩)
    (hSmall : OfflineRam.SmallCast F (trace.totalOwnTicks + 2 ^ 50))
    {args : List (MutSourceValue F)} {result : MutValue F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue F) (heap : MutHeap F) (ram : MutRam F)
      (wr : List (F × MutValue F)),
      EvalFn program name args ([], []) source (heap, ram) ∧
      WidthRamSync program.enums (trace.rom.decode program.enums) heap ram wr ∧
      Represents (trace.rom.decode program.enums) heap (ramSchema wr) source result := by
  obtain ⟨hcheck, _, _, _, _, _, _, _⟩ := compile_stages compiled
  obtain ⟨segs, hSegs, _, _, _, _, t,
    ⟨htWf, hrootClaim, _, _, _, ⟨finalState, hreplay⟩⟩, _⟩ :=
    acceptedMutTrace_tree_and_ram compiled trace hSmall
  have hrcEq : trace.rootClaim = ⟨(name, wires, output), 0, tOut⟩ := by
    have h := trace.rootClaimEq
    simp [MutMessage.callClaim?, MutMessage.payload] at h
    exact h.symm
  cases hRootRow : (trace.execRows segs)[t.rootIdx.val]'(by simpa using t.rootIdx.isLt) with
  | slice seg =>
      exfalso
      simp only [activeExecRows_getElem_fin, hRootRow, ExecRow.toActiveMutRow,
        SliceSegment.toActiveMutRow, sliceInitCallToExecClaim,
        AcceptedMutTrace.execRootClaim, liftFnCallClaim, Telescoping.CallClaim.mk.injEq] at hrootClaim
      cases hrootClaim.1
  | func chip row =>
      have hpMem : (chip, row) ∈ trace.mutRows := by
        have hmem : ExecRow.func chip row ∈ trace.execRows segs :=
          hRootRow ▸ List.getElem_mem (by simpa using t.rootIdx.isLt)
        rcases List.mem_append.mp hmem with h1 | h2
        · obtain ⟨q, hq, hEq⟩ := List.mem_map.mp h1
          cases hEq; exact hq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2
          cases hEq
      obtain ⟨hchipMem, _, _⟩ := trace.mutRowsValid (chip, row) hpMem
      obtain ⟨func, hfnMem, hlow⟩ := compile_chip_lowered compiled hchipMem
      simp only [activeExecRows_getElem_fin, hRootRow, ExecRow.toActiveMutRow,
        MutChip.toExecMutRow, liftFnCallClaim, AcceptedMutTrace.execRootClaim, hrcEq,
        Telescoping.CallClaim.mk.injEq, MutExecPayload.fnCall.injEq, Prod.mk.injEq] at hrootClaim
      rcases hrootClaim with ⟨⟨hrootName, hrootArgsEq, hrootOutEq⟩, _, _⟩
      have hfuncName : func.name = name :=
        (Compiler.lowerFunction_interface hlow).1.symm.trans hrootName
      have hfindFn : program.findFunction? name = some func := by
        rw [← hfuncName]; exact typecheck_findFunction_mem hcheck hfnMem
      have hsig : program.findSignature? name = some ⟨func.params, func.result, func.isMutable⟩ := by
        simp [MutProgram.findSignature?, hfindFn]
      have hwiresTys : wires.map MutWireValue.type = func.params.map Prod.snd := by
        rw [← hrootArgsEq]
        simpa [List.map_map, Function.comp_def] using (Compiler.lowerFunction_interface hlow).2.2.1
      have hrepArgs : List.Forall₂ (Represents (trace.rom.decode program.enums) [] [])
          args (entryValues args) :=
        entryArgs_represents hsig hentry hargs hwiresTys
      have hSmall50 : OfflineRam.SmallCast F (2 ^ 50) :=
        OfflineRam.smallCast_mono hSmall (by omega)
      obtain ⟨source, heap, ram, wr, heval, _, _, hsync, _, hrepRes⟩ :=
        mutTree_evalFn_sound compiled hSmall50 trace hSegs t htWf hRootRow 0 (fun _ => none)
          finalState [] [] [] (entryValues args) result args hreplay
          (WidthRamSync.nil program.enums (trace.rom.decode program.enums) [])
          (RamMapSync.nil program.enums)
          (hrootArgsEq ▸ hargs) (hrootOutEq ▸ hres) hrepArgs
      rw [hrootName] at heval
      exact ⟨source, heap, ram, wr, heval, hsync, hrepRes⟩

/-- Pointer-free output corollary of `mutable_circuit_sound`: when `result.pointerFree = true`,
the evaluated source output equals the claimed constant `c.toValue` directly. -/
theorem mutable_circuit_sound_pointerFree [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {wires : List (MutWireValue F)} {output : MutWireValue F} {tOut : F}
    (trace : AcceptedMutTrace system ⟨name, wires, output, some (0, tOut)⟩)
    (hSmall : OfflineRam.SmallCast F (trace.totalOwnTicks + 2 ^ 50))
    {args : List (MutSourceValue F)} {result : MutValue F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result)
    (hpf : result.pointerFree = true) :
    ∃ (c : MutConstant F) (heap : MutHeap F) (ram : MutRam F),
      EvalFn program name args ([], []) c.toValue (heap, ram) ∧
      result = c.toValue := by
  obtain ⟨source, heap, ram, wr, heval, _, hrep⟩ :=
    mutable_circuit_sound compiled hentry trace hSmall hargs hres
  obtain ⟨c, rfl, rfl⟩ := hrep.eq_of_pointerFree hpf
  exact ⟨c, heap, ram, heval, rfl⟩

/-- **Goldilocks Headline Soundness (`mutable_circuit_sound_goldilocks`):**
Concrete capstone over `F := Aiur.Library.U32.Goldilocks.F` with `trace.mutRows.length ≤ 2 ^ 39`,
`∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32`, and `trace.totalSliceInitRows ≤ 2 ^ 39`.
Discharges `Telescoping`, `OfflineRam`, and `Slice` characteristic bounds automatically —
ZERO characteristic hypothesis left for the caller. -/
theorem mutable_circuit_sound_goldilocks
    {program : MutProgram Aiur.Library.U32.Goldilocks.F}
    {system : MutSystem Aiur.Library.U32.Goldilocks.F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {wires : List (MutWireValue Aiur.Library.U32.Goldilocks.F)}
    {output : MutWireValue Aiur.Library.U32.Goldilocks.F}
    {tOut : Aiur.Library.U32.Goldilocks.F}
    (trace : AcceptedMutTrace system ⟨name, wires, output, some (0, tOut)⟩)
    (hlen : trace.mutRows.length ≤ 2 ^ 39)
    (hramBound : ∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32)
    (hsliceRows : trace.totalSliceInitRows ≤ 2 ^ 39)
    {args : List (MutSourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : MutValue Aiur.Library.U32.Goldilocks.F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : MutHeap Aiur.Library.U32.Goldilocks.F)
      (ram : MutRam Aiur.Library.U32.Goldilocks.F)
      (wr : List (Aiur.Library.U32.Goldilocks.F × MutValue Aiur.Library.U32.Goldilocks.F)),
      EvalFn program name args ([], []) source (heap, ram) ∧
      WidthRamSync program.enums (trace.rom.decode program.enums) heap ram wr ∧
      Represents (trace.rom.decode program.enums) heap (ramSchema wr) source result := by
  have hlenAct : trace.activeRows.length ≤ 2 ^ 39 := by
    simpa [AcceptedMutTrace.activeRows] using hlen
  have hownBound : ∀ r ∈ trace.activeRows, r.ownTicks ≤ 32 := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hmem, hmut, hval⟩ := trace.mutRowsValid p hp
    have hle := (compile_mutable_validTiming compiled hmem hmut hval.2.2.1).2.1
    exact hle.trans (hramBound p hp)
  have htot44 : (trace.activeRows.map (·.ownTicks)).sum ≤ 2 ^ 44 :=
    Telescoping.sum_ownTicks_le_of_bound hlenAct hownBound
  have hSmall : OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F (trace.totalOwnTicks + 2 ^ 50) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      unfold AcceptedMutTrace.totalOwnTicks
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      omega)
  exact mutable_circuit_sound compiled hentry trace hSmall hargs hres

/-- **Pure Entry Soundness (`mutable_circuit_sound_pure_entry`):**
Companion soundness theorem for pure entry points (covering memoized pure chips, `noMemoize`
pure chips, and precommitted `MapClaim`s), concluding big-step `EvalFn` with empty final RAM
(`ram = []`). -/
theorem mutable_circuit_sound_pure_entry [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {rom : MutWireROM F} (hrom : rom.Valid)
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {wires : List (MutWireValue F)} {output : MutWireValue F}
    (hderiv : PureDerives system rom ⟨name, wires, output, none⟩)
    {args : List (MutSourceValue F)} {result : MutValue F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue F) (heap : MutHeap F),
      EvalFn program name args ([], []) source (heap, []) ∧
      Represents (rom.decode program.enums) heap [] source result := by
  obtain ⟨hcheck, htags, _, _, henums, htables, hmaps, _⟩ := compile_stages compiled
  -- Extract parameter types from the root rule (`map` or `chip`)
  have hsigAndTys : ∃ sig, program.findSignature? name = some sig ∧
      wires.map MutWireValue.type = sig.params.map Prod.snd := by
    generalize hmsg : (⟨name, wires, output, none⟩ : MutMessage F) = rootMsg at hderiv
    cases hderiv with
    | map hmap =>
        subst hmsg
        unfold MutSystem.MapClaim MutSystem.mapClaims at hmap
        rw [List.mem_flatMap] at hmap
        obtain ⟨map, hmapMem, hmsgMem⟩ := hmap
        rw [hmaps] at hmapMem
        rw [List.mem_filterMap] at hmsgMem
        obtain ⟨entry, hentryMem, hencEntry⟩ := hmsgMem
        have hrowsEq : (MutProgram.mk [] system.enums system.tables system.maps false).mapRows map =
            program.mapRows map := by
          simp [MutProgram.mapRows, MutProgram.findTable?, htables]
        have hentryInProg : entry ∈ program.mapEntries map := by
          simpa [MutProgram.mapEntries, hrowsEq] using hentryMem
        rw [MutProgram.mapEntries, List.mem_filterMap] at hentryInProg
        obtain ⟨⟨inRow, outRow⟩, hrowMem, hrowSome⟩ := hentryInProg
        cases inRow with
        | field _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ => simp at hrowSome
        | tuple entryArgs =>
            simp only [Option.some.injEq] at hrowSome
            subst entry
            unfold encodeMutMapEntry at hencEntry
            rw [henums] at hencEntry
            obtain ⟨encArgs, hencArgs, rest⟩ := Option.bind_eq_some_iff.mp hencEntry
            obtain ⟨encRes, _, hfin⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq, MutMessage.mk.injEq] at hfin
            rcases hfin with ⟨hnameEq, hwiresEq, _, _⟩
            subst hnameEq; subst hwiresEq
            obtain ⟨hfnNone, hfindMap⟩ := typecheck_findMap_mem hcheck hmapMem
            have hcm := typecheck_checkMap_ok hcheck hmapMem
            unfold checkMap at hcm
            obtain ⟨_, _, rest1⟩ := Aiur.except_bind_ok.mp hcm
            obtain ⟨_, _, rest2⟩ := Aiur.except_bind_ok.mp rest1
            obtain ⟨_, _, rest3⟩ := Aiur.except_bind_ok.mp rest2
            obtain ⟨_, _, rest4⟩ := Aiur.except_bind_ok.mp rest3
            cases hd : findDuplicate (map.params.map Prod.fst) [] with
            | some _ => simp [hd, bind, Except.bind] at rest4
            | none =>
                simp only [hd] at rest4
                cases hinTab : program.findTable? map.input with
                | none => simp [hinTab] at rest4
                | some inTable =>
                    simp only [hinTab] at rest4
                    cases houtTab : program.findTable? map.output with
                    | none => simp [houtTab] at rest4
                    | some outTable =>
                        simp only [houtTab] at rest4
                        obtain ⟨_, hreqIn, _⟩ := Aiur.except_bind_ok.mp rest4
                        have hinTy := requireType_ok hreqIn
                        have hrowZip : (MutValue.tuple entryArgs, outRow) ∈
                            inTable.rows.zip outTable.rows := by
                          simpa [MutProgram.mapRows, hinTab, houtTab] using hrowMem
                        have hinSpec := checkTable_row_spec
                          (typecheck_checkTable_ok hcheck (List.mem_of_find?_eq_some hinTab))
                          (List.of_mem_zip hrowZip).1
                        have hparamTys : entryArgs.map MutValue.type = map.params.map Prod.snd := by
                          have h1 := hinSpec.1.trans hinTy.symm
                          simp only [MutValue.type, MutTy.tuple.injEq] at h1
                          exact h1
                        have hencTys : encArgs.map MutWireValue.type = entryArgs.map MutValue.type := by
                          have go : ∀ {cs : List (MutConstant F)} {ws : List (MutWireValue F)},
                              cs.mapM (fun value => value.toValue.encode program.enums) = some ws →
                              ws.map MutWireValue.type = cs.map MutValue.type := by
                            intro cs ws hcs
                            induction cs generalizing ws with
                            | nil =>
                                simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
                                subst ws; rfl
                            | cons c cs ih =>
                                simp only [List.mapM_cons] at hcs
                                obtain ⟨w, hw, rest'⟩ := Option.bind_eq_some_iff.mp hcs
                                obtain ⟨ws', hws', hfin'⟩ := Option.bind_eq_some_iff.mp rest'
                                simp only [Option.pure_def, Option.some.injEq] at hfin'
                                subst ws
                                have hwt := (MutValue.encode_spec hw).2.1
                                simp only [List.map_cons, List.cons.injEq]
                                exact ⟨by simpa [MutConstant.toValue] using hwt, ih hws'⟩
                          exact go hencArgs
                        refine ⟨⟨map.params, map.result, false⟩,
                          by simp [MutProgram.findSignature?, hfnNone, hfindMap],
                          hencTys.trans hparamTys⟩
    | @chip chip row hmem _ _ _ =>
        simp only [MutChip.receive, MutMessage.mk.injEq] at hmsg
        rcases hmsg with ⟨hnameEq, hwiresEq, _, _⟩
        subst hnameEq; subst hwiresEq
        obtain ⟨func, hfnMem, hlow⟩ := compile_chip_lowered compiled hmem
        have hnameEq' : chip.name = func.name := (Compiler.lowerFunction_interface hlow).1
        have hfindFn : program.findFunction? chip.name = some func := by
          rw [hnameEq']; exact typecheck_findFunction_mem hcheck hfnMem
        refine ⟨⟨func.params, func.result, func.isMutable⟩,
          by simp [MutProgram.findSignature?, hfindFn], ?_⟩
        simpa [List.map_map, Function.comp_def] using
          (Compiler.lowerFunction_interface hlow).2.2.1
  obtain ⟨sig, hsig, hwiresTys⟩ := hsigAndTys
  have hrepArgs : List.Forall₂ (Represents (rom.decode program.enums) [] [])
      args (entryValues args) :=
    entryArgs_represents hsig hentry hargs hwiresTys
  obtain ⟨source, heap, heval, _, hrep⟩ :=
    pureDerives_sound compiled hrom hSmall hderiv
      (WidthRamSync.nil program.enums (rom.decode program.enums) []) hargs hres hrepArgs
  exact ⟨source, heap, heval, hrep⟩

/-- **Headline Goldilocks Capstone for Pure Global-`no_memoize` Programs
(`noMemoize_pure_circuit_sound_goldilocks`):**
Given a compiled program, public pointer-free entry `name`, valid ROM, valid pure chip rows
over Goldilocks (`pureRows.length ≤ 2 ^ 39` and `∀ p ∈ pureRows, p.1.sends.length ≤ 2 ^ 16`),
and a field-balanced unit-multiplicity pure call ledger for `[⟨name, wires, output, none⟩]`
modulo `system.MapClaim`, concludes big-step `EvalFn` with empty final RAM — ZERO `PureDerives`
premise, ZERO `Depth` pass, ZERO timestamps, and ZERO characteristic hypothesis! -/
theorem noMemoize_pure_circuit_sound_goldilocks
    {program : MutProgram Aiur.Library.U32.Goldilocks.F}
    {system : MutSystem Aiur.Library.U32.Goldilocks.F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {rom : MutWireROM Aiur.Library.U32.Goldilocks.F} (hrom : rom.Valid)
    {pureRows : List (MutChip Aiur.Library.U32.Goldilocks.F × Row Aiur.Library.U32.Goldilocks.F)}
    (hPureValid : ∀ p ∈ pureRows,
      p.1 ∈ system.chips ∧ p.1.isMutable = false ∧ p.1.ValidRow rom p.2)
    (hRowsBound : pureRows.length ≤ 2 ^ 39)
    (hSendsBound : ∀ p ∈ pureRows, p.1.sends.length ≤ 2 ^ 16)
    {wires : List (MutWireValue Aiur.Library.U32.Goldilocks.F)}
    {output : MutWireValue Aiur.Library.U32.Goldilocks.F}
    {isMap : MutMessage Aiur.Library.U32.Goldilocks.F → Bool}
    (hIsMap : ∀ m, isMap m = true → system.MapClaim m)
    (hField :
      NoMemoize.provideLedger (F := Aiur.Library.U32.Goldilocks.F) (toNoMemoizePureRows pureRows) -
        NoMemoize.demandLedger (F := Aiur.Library.U32.Goldilocks.F) (toNoMemoizePureRows pureRows)
          [⟨name, wires, output, none⟩] isMap = 0)
    {args : List (MutSourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : MutValue Aiur.Library.U32.Goldilocks.F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : MutHeap Aiur.Library.U32.Goldilocks.F),
      EvalFn program name args ([], []) source (heap, []) ∧
      Represents (rom.decode program.enums) heap [] source result := by
  have hRows : (toNoMemoizePureRows pureRows).length ≤ 2 ^ 39 := by
    simpa [toNoMemoizePureRows] using hRowsBound
  have hRoots : ([⟨name, wires, output, none⟩] :
      List (MutMessage Aiur.Library.U32.Goldilocks.F)).length ≤ 2 ^ 39 := by
    simp
  have hSubcalls : ∀ r ∈ toNoMemoizePureRows pureRows, r.subcalls.length ≤ 2 ^ 16 := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hle : (pureRowSubcalls p).length ≤ p.1.sends.length := by
      unfold pureRowSubcalls MutChip.premises
      exact List.length_filterMap_le _ _
    exact hle.trans (hSendsBound p hp)
  have hBal : ∀ m : MutMessage Aiur.Library.U32.Goldilocks.F, isMap m = false →
      NoMemoize.provideLedger (F := Aiur.Library.U32.Goldilocks.F) (toNoMemoizePureRows pureRows) m =
        NoMemoize.demandLedger (F := Aiur.Library.U32.Goldilocks.F) (toNoMemoizePureRows pureRows)
          [⟨name, wires, output, none⟩] isMap m := by
    intro m _
    exact congrArg (fun f => f m) (sub_eq_zero.mp hField)
  have hTree := NoMemoize.noMemoize_pureTree_goldilocks hRows hRoots hSubcalls hBal
    ⟨name, wires, output, none⟩ (by simp)
  have hDeriv : PureDerives system rom ⟨name, wires, output, none⟩ :=
    pureTree_to_pureDerives hPureValid hIsMap hTree
  exact mutable_circuit_sound_pure_entry compiled hentry hrom Slice.goldilocks_smallCast_pow50
    hDeriv hargs hres

/-! ## 7. Goldilocks Non-Vacuity Witnesses -/

/-- Concrete 1-function mutable Goldilocks program exercising `alloc`, `write`, arithmetic,
and `read` in sequence: `bump(x) = let p = alloc x; let _ = write p (x + 1); read p`. -/
def nonvacuityProgram : MutProgram Aiur.Library.U32.Goldilocks.F :=
  { functions := [{
      name := "bump"
      isMutable := true
      params := [("x", .field)]
      result := .field
      body := .letValue (.bind "p") (.alloc (.var "x"))
                (.letValue .wildcard (.write (.var "p") (.binary .add (.var "x") (.literal 1)))
                  (.read (.var "p")))
    }] }

/-- Concrete non-vacuity witness for `mutable_circuit_sound_goldilocks` (and
`AcceptedMutTrace.ofFieldLedgers`, `acceptedMutTrace_tree_and_ram`, `mutTree_evalFn_sound`):
compiles `nonvacuityProgram` with `compile`, builds an explicit witness row and field-balanced
`AcceptedMutTrace` over `Goldilocks.F`, instantiates `mutable_circuit_sound_goldilocks`, and
derives big-step `EvalFn nonvacuityProgram "bump" [.field 41] ([], []) (.field 42) (heap, ram)`. -/
theorem mutable_circuit_sound_goldilocks_nonvacuity :
    ∃ (system : MutSystem Aiur.Library.U32.Goldilocks.F)
      (trace : AcceptedMutTrace system
        ⟨"bump", [⟨.field, [41]⟩], ⟨.field, [42]⟩, some (0, 4)⟩)
      (heap : MutHeap Aiur.Library.U32.Goldilocks.F)
      (ram : MutRam Aiur.Library.U32.Goldilocks.F),
      compile nonvacuityProgram = .ok system ∧
      checkEntry nonvacuityProgram "bump" = .ok () ∧
      trace.mutRows.length ≤ 2 ^ 39 ∧
      (∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32) ∧
      trace.totalSliceInitRows ≤ 2 ^ 39 ∧
      EvalFn nonvacuityProgram "bump" [.field 41] ([], []) (.field 42) (heap, ram) := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let opAlloc : RamOp GF := {
    kind := .alloc, width := 1, address := .var 3, prevTs := .const 0,
    curTs := .add (.var 2) (.const 1),
    oldValue := ⟨.field, []⟩, newValue := ⟨.field, [.var 0]⟩, enable := .const 1 }
  let opWrite : RamOp GF := {
    kind := .write, width := 1, address := .var 3, prevTs := .var 5,
    curTs := .add (.add (.var 2) (.const 1)) (.const 1),
    oldValue := ⟨.field, [.var 4]⟩,
    newValue := ⟨.field, [.add (.var 0) (.const 1)]⟩, enable := .const 1 }
  let opRead : RamOp GF := {
    kind := .read, width := 1, address := .var 3, prevTs := .var 10,
    curTs := .add (.add (.add (.var 2) (.const 1)) (.const 1)) (.const 1),
    oldValue := ⟨.field, [.var 9]⟩, newValue := ⟨.field, [.var 9]⟩, enable := .const 1 }
  let chkWrite : TsRangeCheck GF :=
    ⟨.add (.add (.var 2) (.const 1)) (.const 1), .var 5, [6, 7, 8], .const 1⟩
  let chkRead : TsRangeCheck GF :=
    ⟨.add (.add (.add (.var 2) (.const 1)) (.const 1)) (.const 1), .var 10, [11, 12, 13], .const 1⟩
  let bumpChip : MutChip GF := {
    name := "bump"
    isMutable := true
    inputs := [⟨.field, [0]⟩]
    output := ⟨.field, [.var 1]⟩
    tIn := some 2
    tOut := some (.add (.add (.add (.add (.var 2) (.const 1)) (.const 1)) (.const 1)) (.const 1))
    numVars := 14
    constraints := [
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly (.add (.add (.var 2) (.const 1)) (.const 1)) (.var 5) 6 7 8),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly (.add (.add (.add (.var 2) (.const 1)) (.const 1)) (.const 1)) (.var 10) 11 12 13),
      .mul (.const 1) (.sub (.var 1) (.var 9))
    ]
    sends := []
    memory := []
    ramOps := [opAlloc, opWrite, opRead]
    tsChecks := [chkWrite, chkRead]
    rangeChecks := []
    sliceInits := []
    events := [.ram opAlloc, .ram opWrite, .ram opRead]
  }
  let system : MutSystem GF := ⟨[bumpChip], [], [], [], false⟩
  have htc : typecheck nonvacuityProgram = .ok () := by
    have hdecls : checkMutDeclarations ([] : MutDeclarations) = .ok () := rfl
    simp [typecheck, nonvacuityProgram, hdecls, checkTables, findDuplicate, checkFunction,
      MutTy.checkNames, inferType, checkPattern, patternTypes, requireType,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  have hlayF : MutDeclarations.layout [] .field = .ok .field := by
    simp [MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames, MutTy.layoutWith,
      bind, Except.bind, pure, Except.pure]
  have hwfBump : bumpChip.wellFormed = true := by
    simp [bumpChip, opAlloc, opWrite, opRead, chkWrite, chkRead, Compiler.tsDiffPoly,
      MutChip.wellFormed, MutEvent.inBounds, RamOp.inBounds,
      TsRangeCheck.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds]
  have hlow : Compiler.lowerFunction nonvacuityProgram
      { name := "bump", isMutable := true, params := [("x", .field)], result := .field,
        body := .letValue (.bind "p") (.alloc (.var "x"))
                  (.letValue .wildcard (.write (.var "p") (.binary .add (.var "x") (.literal 1)))
                    (.read (.var "p"))) } = .ok bumpChip := by
    have hpx : ("p" == "x") = false := rfl
    unfold Compiler.lowerFunction
    simp only [↓reduceIte, StateT.run, bind, Except.bind, StateT.bind, StateT.pure, pure,
      Except.pure, Compiler.freshValues, Compiler.freshValue, Compiler.freshWords,
      Compiler.fresh, Compiler.getLayout, Compiler.validateValues, Compiler.validateValue,
      Compiler.validate, Compiler.lowerExpr, Compiler.lowerPattern, Compiler.asField,
      Compiler.constrainValue, Compiler.constrainWords, Compiler.constrain, Compiler.guarded,
      Compiler.boolean, Compiler.emitRamOp, Compiler.emitTsCheck,
      nonvacuityProgram, hlayF, hpx, MutLayout.width, Except.mapError, liftM, monadLift,
      MonadLift.monadLift, StateT.lift, get, getThe, MonadStateOf.get, StateT.get,
      set, MonadStateOf.set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
      List.range', List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      beq_self_eq_true, eq_self, Bool.false_eq_true, Bool.not_true, ne_eq, not_true_eq_false,
      MutWireValue.map, MutWireValue.field, MutWireValue.mutPtr, MutWireValue.tuple,
      Array.toList_push,
      bumpChip, opAlloc, opWrite, opRead, chkWrite, chkRead]
  have hcompiled : compile nonvacuityProgram = .ok system := by
    unfold compile
    rw [htc]
    have henums : nonvacuityProgram.enums = [] := rfl
    have hfuns : nonvacuityProgram.functions =
        [{ name := "bump", isMutable := true, params := [("x", .field)], result := .field,
           body := .letValue (.bind "p") (.alloc (.var "x"))
                     (.letValue .wildcard (.write (.var "p") (.binary .add (.var "x") (.literal 1)))
                       (.read (.var "p"))) }] := rfl
    rw [henums, hfuns]
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
      List.forIn_nil, List.mapM_cons, List.mapM_nil, hlow, checkMutChips, List.not_mem_nil,
      ↓reduceIte, hwfBump, Bool.not_true, Bool.false_eq_true]
    rfl
  have hentry : checkEntry nonvacuityProgram "bump" = .ok () := by
    rw [checkEntry_ok]
    refine ⟨⟨[("x", .field)], .field, true⟩,
      by simp [nonvacuityProgram, MutProgram.findSignature?, MutProgram.findFunction?], ?_⟩
    intro ty hty
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hty
    subst hty
    simp [MutTy.pointerFree, nonvacuityProgram, hlayF, MutLayout.pointerFree]
  let row : Row GF := ⟨"bump", [41, 42, 0, 0, 41, 1, 0, 0, 0, 42, 2, 0, 0, 0]⟩
  have hrowValid : bumpChip.ValidRow {} row := by
    refine ⟨hwfBump, rfl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [bumpChip, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [row, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote,
          Compiler.tsDiffPoly]; try norm_num)
    · intro _ h; cases h
    · intro chk hchk
      simp only [bumpChip, List.mem_cons, List.not_mem_nil, or_false] at hchk
      rcases hchk with rfl | rfl
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [chkWrite, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [chkWrite, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [chkRead, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [chkRead, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
          norm_num
    · intro _ h; cases h
  let rootMsg : MutMessage GF := ⟨"bump", [⟨.field, [41]⟩], ⟨.field, [42]⟩, some (0, 4)⟩
  let rootClaim : Telescoping.CallClaim (MutCallPayload GF) GF :=
    ⟨("bump", [⟨.field, [41]⟩], ⟨.field, [42]⟩), 0, 4⟩
  have hrowClaim : (bumpChip.toActiveMutRow row).claim = rootClaim := by
    simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, bumpChip, row, rootClaim,
      List.map_cons, List.map_nil, MutWireValue.map, Scalar.Circuit.Row.assignment,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    norm_num
  have hrowFnCalls : bumpChip.activeFnMutCalls row = [] := by
    simp [MutChip.activeFnMutCalls, MutEvent.activeEventsOf,
      bumpChip, opAlloc, opWrite, opRead]
  have hrowSliceCalls : bumpChip.activeSliceInitCalls row = [] := by
    simp [MutChip.activeSliceInitCalls, MutChip.activeSliceInits,
      MutEvent.activeSliceInitsOf, bumpChip, opAlloc, opWrite, opRead]
  have hmutCallField :
      fnMutProvideFieldLedger [(bumpChip, row)] -
        fnMutDemandFieldLedger [(bumpChip, row)] rootClaim = 0 := by
    rw [sub_eq_zero]
    simp [fnMutProvideFieldLedger, fnMutDemandFieldLedger, Telescoping.listLedger,
      hrowClaim, hrowFnCalls]
  let allocs : List (OfflineRam.AllocEntry GF) := [⟨1, 0⟩]
  let finals : List (OfflineRam.FinalEntry GF) := [⟨1, 0, 3, [42]⟩]
  have hactiveOps : activeRamOpsEval [(bumpChip, row)] = [
      ⟨.alloc, 1, 0, 0, 1, ⟨.field, []⟩, ⟨.field, [41]⟩⟩,
      ⟨.write, 1, 0, 1, 2, ⟨.field, [41]⟩, ⟨.field, [42]⟩⟩,
      ⟨.read,  1, 0, 2, 3, ⟨.field, [42]⟩, ⟨.field, [42]⟩⟩] := by
    simp only [activeRamOpsEval, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      MutChip.activeRamOps, bumpChip, MutEvent.activeRamOps, MutEvent.activeRamOpsOf,
      opAlloc, opWrite, opRead, RamOp.eval, MutWireValue.map, row,
      Scalar.Circuit.Row.assignment, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
      List.map_cons, List.map_nil, ↓reduceIte, List.cons_append, List.nil_append]
    norm_num
  have hallocField : rawAllocFieldLedgerWithSlices [(bumpChip, row)] [] allocs = 0 := by
    simp [rawAllocFieldLedger, hactiveOps, allocs]
  have hramField : rawRamFieldLedgerWithSlices [(bumpChip, row)] [] finals = 0 := by
    simp only [rawRamFieldLedgerWithSlices_nil, rawRamFieldLedger, hactiveOps, finals,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ne_eq,
      not_true_eq_false, ↓reduceIte, zero_add, reduceCtorEq, not_false_eq_true]
    abel
  let trace : AcceptedMutTrace system rootMsg :=
    AcceptedMutTrace.ofFieldLedgers {} (by intro _ h; cases h) [(bumpChip, row)]
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
          exact ⟨by simp [system], rfl, hrowValid⟩)
      (by intro p hp msg hm; simp only [List.mem_singleton] at hp; subst hp
          simp [MutChip.premises, bumpChip] at hm)
      rootClaim rfl rfl allocs (List.nodup_singleton _) finals
      (OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (le_refl _))
      (by simp [hrowFnCalls, Aiur.Library.U32.Goldilocks.modulus])
      (by simp [allocs, Aiur.Library.U32.Goldilocks.modulus])
      (by simp [hactiveOps, finals, Aiur.Library.U32.Goldilocks.modulus])
      hmutCallField
      (sliceInitTables := [])
      (hSliceCallBound := by
        simp [allSliceInitProvidedCalls, allSliceInitDemandedCalls, hrowSliceCalls,
          Aiur.Library.U32.Goldilocks.modulus])
      (hSliceRamBound := by
        simp [allSliceInitRamEvents, hactiveOps, Aiur.Library.U32.Goldilocks.modulus])
      (hSliceCallField := by
        simp [sliceInitCallFieldLedger, allSliceInitProvidedCalls, allSliceInitDemandedCalls,
          hrowSliceCalls])
      (hAllocField := hallocField)
      (hRamField := hramField)
  have hlen : trace.mutRows.length ≤ 2 ^ 39 := by
    simp [trace, AcceptedMutTrace.ofFieldLedgers]
  have hramBound : ∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32 := by
    intro p hp; simp only [trace, AcceptedMutTrace.ofFieldLedgers, List.mem_singleton] at hp
    subst hp; simp [bumpChip]
  have hsliceRows : trace.totalSliceInitRows ≤ 2 ^ 39 := by
    simp [trace, AcceptedMutTrace.ofFieldLedgers, AcceptedMutTrace.totalSliceInitRows]
  have hargs : Compiler.DecodesValues nonvacuityProgram.enums [⟨.field, [41]⟩]
      (entryValues ([.field 41] : List (MutSourceValue GF))) := by
    simp only [entryValues, List.map_cons, List.map_nil, MutValue.mapAddress]
    exact .cons (Compiler.decode_field nonvacuityProgram.enums 41) .nil
  have hres : (⟨.field, [42]⟩ : MutWireValue GF).decode nonvacuityProgram.enums = some (.field 42) :=
    Compiler.decode_field nonvacuityProgram.enums 42
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    mutable_circuit_sound_goldilocks hcompiled hentry trace hlen hramBound hsliceRows hargs hres
  cases hrep
  exact ⟨system, trace, heap, ram, hcompiled, hentry, hlen, hramBound, hsliceRows, heval⟩

/-- Concrete recursive pure Goldilocks program with global `noMemoize := true`:
`sum_to(n) = match n { 0 => 0, _ => n + sum_to(n - 1) }`. -/
def nonvacuityRecursivePureProgram : MutProgram Aiur.Library.U32.Goldilocks.F :=
  { functions := [{
      name := "sum_to"
      isMutable := false
      params := [("n", .field)]
      result := .field
      body := .matchValue (.var "n")
        [(.literal 0, .literal 0),
         (.wildcard, .binary .add (.var "n")
           (.call "sum_to" [.binary .sub (.var "n") (.literal 1)]))]
    }]
    noMemoize := true }

/-- Concrete non-vacuity witness for `noMemoize_pure_circuit_sound_goldilocks` (and
`noMemoize_pureDerives_of_fieldLedger`): compiles recursive `sum_to` with `noMemoize := true`,
builds a 3-row unit-multiplicity Goldilocks trace (`sum_to(2) → sum_to(1) → sum_to(0) = 0`),
instantiates `noMemoize_pure_circuit_sound_goldilocks` with ZERO `Depth` pass and ZERO timestamps,
and concludes big-step `EvalFn nonvacuityRecursivePureProgram "sum_to" [.field 2] ([], []) (.field 3) (heap, [])`. -/
theorem noMemoize_pure_circuit_sound_goldilocks_nonvacuity :
    ∃ (system : MutSystem Aiur.Library.U32.Goldilocks.F)
      (pureRows : List (MutChip Aiur.Library.U32.Goldilocks.F × Row Aiur.Library.U32.Goldilocks.F))
      (heap : MutHeap Aiur.Library.U32.Goldilocks.F),
      compile nonvacuityRecursivePureProgram = .ok system ∧
      system.noMemoize = true ∧
      checkEntry nonvacuityRecursivePureProgram "sum_to" = .ok () ∧
      (∀ p ∈ pureRows, p.1 ∈ system.chips ∧ p.1.isMutable = false ∧ p.1.ValidRow {} p.2) ∧
      pureRows.length ≤ 2 ^ 39 ∧
      (∀ p ∈ pureRows, p.1.sends.length ≤ 2 ^ 16) ∧
      NoMemoize.provideLedger (F := Aiur.Library.U32.Goldilocks.F) (toNoMemoizePureRows pureRows) -
        NoMemoize.demandLedger (F := Aiur.Library.U32.Goldilocks.F) (toNoMemoizePureRows pureRows)
          [⟨"sum_to", [⟨.field, [2]⟩], ⟨.field, [3]⟩, none⟩] (fun _ => false) = 0 ∧
      EvalFn nonvacuityRecursivePureProgram "sum_to" [.field 2] ([], []) (.field 3) (heap, []) := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let recSend : MutSend GF :=
    ⟨"sum_to", [⟨.field, [.sub (.var 0) (.const 1)]⟩], ⟨.field, [7]⟩, none, .var 6⟩
  let sumChip : MutChip GF := {
    name := "sum_to"
    isMutable := false
    inputs := [⟨.field, [0]⟩]
    output := ⟨.field, [.var 1]⟩
    tIn := none
    tOut := none
    numVars := 8
    constraints := [
      .mul (.var 3) (.sub (.var 3) (.const 1)),
      .mul (.sub (.var 0) (.const 0)) (.var 3),
      .sub (.mul (.sub (.var 0) (.const 0)) (.var 4)) (.sub (.const 1) (.var 3)),
      .mul (.var 5) (.sub (.var 5) (.const 1)),
      .sub (.var 5) (.mul (.const 1) (.var 3)),
      .mul (.var 5) (.sub (.var 2) (.const 0)),
      .mul (.var 6) (.sub (.var 6) (.const 1)),
      .sub (.var 6) (.mul (.mul (.const 1) (.sub (.const 1) (.var 3))) (.const 1)),
      .mul (.var 6) (.sub (.var 6) (.const 1)),
      .mul (.var 6) (.sub (.var 2) (.add (.var 0) (.var 7))),
      .mul (.var 5) (.var 6),
      .sub (.add (.add (.const 0) (.var 5)) (.var 6)) (.const 1),
      .mul (.const 1) (.sub (.var 1) (.var 2))
    ]
    sends := [recSend]
    memory := []
    ramOps := []
    tsChecks := []
    rangeChecks := []
    sliceInits := []
    events := []
  }
  let system : MutSystem GF := ⟨[sumChip], [], [], [], true⟩
  have htc : typecheck nonvacuityRecursivePureProgram = .ok () := by
    have hdecls : checkMutDeclarations ([] : MutDeclarations) = .ok () := rfl
    simp [typecheck, nonvacuityRecursivePureProgram, hdecls, checkTables, findDuplicate,
      checkFunction, MutTy.checkNames, inferType, inferTypes, checkArms, checkPattern, patternTypes,
      requireType, MutProgram.findSignature?, MutProgram.findFunction?,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  have hlayF : MutDeclarations.layout [] .field = .ok .field := by
    simp [MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames, MutTy.layoutWith,
      bind, Except.bind, pure, Except.pure]
  have hwfSum : sumChip.wellFormed = true := by
    simp [sumChip, recSend, MutChip.wellFormed, MutSend.inBounds,
      ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds]
  have hlow : Compiler.lowerFunction nonvacuityRecursivePureProgram
      { name := "sum_to", isMutable := false, params := [("n", .field)], result := .field,
        body := .matchValue (.var "n")
          [(.literal 0, .literal 0),
           (.wildcard, .binary .add (.var "n")
             (.call "sum_to" [.binary .sub (.var "n") (.literal 1)]))] } = .ok sumChip := by
    unfold Compiler.lowerFunction
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, bind, Except.bind, StateT.bind,
      StateT.pure, pure, Except.pure, Compiler.freshValues, Compiler.freshValue,
      Compiler.freshWords, Compiler.fresh, Compiler.getLayout, Compiler.validateValues,
      Compiler.validateValue, Compiler.validate, Compiler.lowerExpr, Compiler.lowerArgs,
      Compiler.lowerArms, Compiler.lowerPattern, Compiler.equalIndicator, Compiler.asField,
      Compiler.excludePairs, Compiler.checkPatterns, Compiler.constrainValue,
      Compiler.constrainWords, Compiler.constrain, Compiler.guarded, Compiler.boolean,
      Compiler.emitSend, MutPattern.irrefutable, MutPattern.condition,
      inferType, inferTypes, checkArms, checkPattern, patternTypes, requireType, findDuplicate,
      MutProgram.findSignature?, MutProgram.findFunction?,
      nonvacuityRecursivePureProgram, hlayF, MutLayout.width, Except.mapError, liftM, monadLift,
      MonadLift.monadLift, StateT.lift, get, getThe, MonadStateOf.get, StateT.get,
      set, MonadStateOf.set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil,
      List.range', List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.any_nil,
      List.any_cons, beq_self_eq_true, bne_self_eq_false, eq_self, Bool.not_false,
      Bool.false_and, Bool.or_false, ne_eq, not_true_eq_false, reduceCtorEq,
      decide_false,
      MutWireValue.map, MutWireValue.field, Array.toList_push,
      sumChip, recSend]
  have hcompiled : compile nonvacuityRecursivePureProgram = .ok system := by
    unfold compile
    rw [htc]
    have henums : nonvacuityRecursivePureProgram.enums = [] := rfl
    have hfuns : nonvacuityRecursivePureProgram.functions =
        [{ name := "sum_to", isMutable := false, params := [("n", .field)], result := .field,
           body := .matchValue (.var "n")
             [(.literal 0, .literal 0),
              (.wildcard, .binary .add (.var "n")
                (.call "sum_to" [.binary .sub (.var "n") (.literal 1)]))] }] := rfl
    rw [henums, hfuns]
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
      List.forIn_nil, List.mapM_cons, List.mapM_nil, hlow, checkMutChips, List.not_mem_nil,
      ↓reduceIte, hwfSum, Bool.not_true, Bool.false_eq_true]
    rfl
  have hentry : checkEntry nonvacuityRecursivePureProgram "sum_to" = .ok () := by
    rw [checkEntry_ok]
    refine ⟨⟨[("n", .field)], .field, false⟩,
      by simp [nonvacuityRecursivePureProgram, MutProgram.findSignature?, MutProgram.findFunction?], ?_⟩
    intro ty hty
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hty
    subst hty
    simp [MutTy.pointerFree, nonvacuityRecursivePureProgram, hlayF, MutLayout.pointerFree]
  have h2ne : (2 : GF) ≠ 0 := by decide
  let r2 : Row GF := ⟨"sum_to", [2, 3, 3, 0, (2 : GF)⁻¹, 0, 1, 1]⟩
  let r1 : Row GF := ⟨"sum_to", [1, 1, 1, 0, 1, 0, 1, 0]⟩
  let r0 : Row GF := ⟨"sum_to", [0, 0, 0, 1, 0, 1, 0, 0]⟩
  have hValid2 : sumChip.ValidRow {} r2 := by
    refine ⟨hwfSum, rfl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [sumChip, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [r2, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote,
        mul_inv_cancel₀ h2ne]
      all_goals ring
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
  have hValid1 : sumChip.ValidRow {} r1 := by
    refine ⟨hwfSum, rfl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [sumChip, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [r1, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]; try ring)
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
  have hValid0 : sumChip.ValidRow {} r0 := by
    refine ⟨hwfSum, rfl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [sumChip, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [r0, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]; try ring)
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
  let pureRows : List (MutChip GF × Row GF) := [(sumChip, r2), (sumChip, r1), (sumChip, r0)]
  have hPureValid : ∀ p ∈ pureRows, p.1 ∈ system.chips ∧ p.1.isMutable = false ∧ p.1.ValidRow {} p.2 := by
    intro p hp
    simp only [pureRows, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp [system], rfl, hValid2⟩
    · exact ⟨by simp [system], rfl, hValid1⟩
    · exact ⟨by simp [system], rfl, hValid0⟩
  have hRowsBound : pureRows.length ≤ 2 ^ 39 := by simp [pureRows]
  have hSendsBound : ∀ p ∈ pureRows, p.1.sends.length ≤ 2 ^ 16 := by
    intro p hp
    simp only [pureRows, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [sumChip]
  let m2 : MutMessage GF := ⟨"sum_to", [⟨.field, [2]⟩], ⟨.field, [3]⟩, none⟩
  let m1 : MutMessage GF := ⟨"sum_to", [⟨.field, [1]⟩], ⟨.field, [1]⟩, none⟩
  let m0 : MutMessage GF := ⟨"sum_to", [⟨.field, [0]⟩], ⟨.field, [0]⟩, none⟩
  have h0ne1 : (0 : GF) ≠ 1 := zero_ne_one
  have hPureRowsProj : toNoMemoizePureRows pureRows = [⟨m2, [m1]⟩, ⟨m1, [m0]⟩, ⟨m0, []⟩] := by
    have h2sub1 : (2 : GF) - 1 = 1 := by ring
    simp [toNoMemoizePureRows, toNoMemoizePureRow, pureRowClaim, pureRowSubcalls,
      pureRows, MutChip.receive, MutChip.premises, MutSend.message,
      sumChip, recSend, r2, r1, r0, m2, m1, m0,
      MutWireValue.map, Scalar.Circuit.Row.assignment, ArithExpr.denote,
      Scalar.Circuit.ArithExpr.denote, h0ne1, h2sub1]
  have hField :
      NoMemoize.provideLedger (F := GF) (toNoMemoizePureRows pureRows) -
        NoMemoize.demandLedger (F := GF) (toNoMemoizePureRows pureRows) [m2] (fun _ => false) = 0 := by
    rw [hPureRowsProj, sub_eq_zero]
    ext m
    rw [NoMemoize.provideLedger_apply, NoMemoize.demandLedger_apply]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.countP_cons, List.countP_nil, Bool.not_false, Bool.true_and]
  have hargs : Compiler.DecodesValues nonvacuityRecursivePureProgram.enums [⟨.field, [2]⟩]
      (entryValues ([.field 2] : List (MutSourceValue GF))) := by
    simp only [entryValues, List.map_cons, List.map_nil, MutValue.mapAddress]
    exact .cons (Compiler.decode_field nonvacuityRecursivePureProgram.enums 2) .nil
  have hres : (⟨.field, [3]⟩ : MutWireValue GF).decode nonvacuityRecursivePureProgram.enums =
      some (.field 3) :=
    Compiler.decode_field nonvacuityRecursivePureProgram.enums 3
  obtain ⟨source, heap, heval, hrep⟩ :=
    noMemoize_pure_circuit_sound_goldilocks hcompiled hentry (by intro _ h; cases h)
      hPureValid hRowsBound hSendsBound (fun _ h => by cases h) hField hargs hres
  cases hrep
  exact ⟨system, pureRows, heap, hcompiled, rfl, hentry, hPureValid, hRowsBound, hSendsBound,
    hField, heval⟩

/-- Concrete Goldilocks mutable slice program exercising `allocSlice`, `sliceWrite`,
`sliceRead`, and `sliceLen` in sequence:
`slice_bump(x) = let s = alloc_slice(x, 2); let _ = slice_write(s, 1, x + 1); slice_read(s, 1) + slice_len(s)`. -/
def nonvacuitySliceProgram : MutProgram Aiur.Library.U32.Goldilocks.F :=
  { functions := [{
      name := "slice_bump"
      isMutable := true
      params := [("x", .field)]
      result := .field
      body :=
        .letValue (.bind "s") (.allocSlice (.var "x") (.literal 2))
          (.letValue .wildcard (.sliceWrite (.var "s") (.literal 1) (.binary .add (.var "x") (.literal 1)))
            (.binary .add (.sliceRead (.var "s") (.literal 1)) (.sliceLen (.var "s"))))
    }] }

/-- Concrete Goldilocks non-vacuity witness for safe `MutSlice<T>` end-to-end soundness
(`mutable_circuit_sound_goldilocks` with non-empty `<SLICE_INIT:1>` table): compiles
`nonvacuitySliceProgram`, builds a 2-row `<SLICE_INIT:1>` table and field-balanced
`AcceptedMutTrace`, instantiates `mutable_circuit_sound_goldilocks`, and derives big-step
`EvalFn nonvacuitySliceProgram "slice_bump" [.field 40] ([], []) (.field 43) (heap, ram)`. -/
theorem mutable_slice_circuit_sound_goldilocks_nonvacuity :
    ∃ (system : MutSystem Aiur.Library.U32.Goldilocks.F)
      (trace : AcceptedMutTrace system
        ⟨"slice_bump", [⟨.field, [40]⟩], ⟨.field, [43]⟩, some (0, 5)⟩)
      (heap : MutHeap Aiur.Library.U32.Goldilocks.F)
      (ram : MutRam Aiur.Library.U32.Goldilocks.F),
      compile nonvacuitySliceProgram = .ok system ∧
      checkEntry nonvacuitySliceProgram "slice_bump" = .ok () ∧
      trace.sliceInitTables ≠ [] ∧
      trace.mutRows.length ≤ 2 ^ 39 ∧
      (∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32) ∧
      trace.totalSliceInitRows ≤ 2 ^ 39 ∧
      EvalFn nonvacuitySliceProgram "slice_bump" [.field 40] ([], []) (.field 43) (heap, ram) := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let t1 : ArithExpr GF := .add (.var 2) (.const 1)
  let t4 : ArithExpr GF := .add (.var 7) (.const 1)
  let opSlice : SliceInitOp GF := {
    width := 1, tIn := t1, len := .const 2,
    init := ⟨.field, [.var 0]⟩, base := .var 6, tOut := .var 7, enable := .var 4 }
  let opWrite : RamOp GF := {
    kind := .write, width := 1, address := .add (.var 6) (.const 1), prevTs := .var 15,
    curTs := .var 7, oldValue := ⟨.field, [.var 14]⟩,
    newValue := ⟨.field, [.add (.var 0) (.const 1)]⟩, enable := .const 1 }
  let opRead : RamOp GF := {
    kind := .read, width := 1, address := .add (.var 6) (.const 1), prevTs := .var 26,
    curTs := t4, oldValue := ⟨.field, [.var 25]⟩,
    newValue := ⟨.field, [.var 25]⟩, enable := .const 1 }
  let rcW1 : Range48Check GF := ⟨.const 1, [8, 9, 10], .const 1⟩
  let rcW2 : Range48Check GF := ⟨.sub (.sub (.const 2) (.const 1)) (.const 1), [11, 12, 13], .const 1⟩
  let rcR1 : Range48Check GF := ⟨.const 1, [19, 20, 21], .const 1⟩
  let rcR2 : Range48Check GF := ⟨.sub (.sub (.const 2) (.const 1)) (.const 1), [22, 23, 24], .const 1⟩
  let chkWrite : TsRangeCheck GF := ⟨.var 7, .var 15, [16, 17, 18], .const 1⟩
  let chkRead : TsRangeCheck GF := ⟨t4, .var 26, [27, 28, 29], .const 1⟩
  let sliceChip : MutChip GF := {
    name := "slice_bump"
    isMutable := true
    inputs := [⟨.field, [0]⟩]
    output := ⟨.field, [.var 1]⟩
    tIn := some 2
    tOut := some (.add t4 (.const 1))
    numVars := 30
    constraints := [
      -- allocSlice
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.var 3) (.sub (.var 3) (.const 1)),
      .mul (.const 1) (.mul (.var 3) (.const 2)),
      .sub (.var 4) (.mul (.const 1) (.sub (.const 1) (.var 3))),
      .mul (.var 4) (.sub (.var 4) (.const 1)),
      .mul (.var 4) (.sub (.const 1) (.mul (.const 2) (.var 5))),
      .mul (.sub (.const 1) (.var 4)) (.var 6),
      .mul (.sub (.const 1) (.var 4)) (.sub (.var 7) t1),
      .mul (.var 4) (.sub (.sub (.var 7) t1) (.const 2)),
      -- letValue (.bind "s")
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- sliceWrite bounds + tsDiff
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.const 1) 8 9 10),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.sub (.sub (.const 2) (.const 1)) (.const 1)) 11 12 13),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly (.var 7) (.var 15) 16 17 18),
      -- letValue .wildcard
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- sliceRead bounds + tsDiff
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.const 1) 19 20 21),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.sub (.sub (.const 2) (.const 1)) (.const 1)) 22 23 24),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly t4 (.var 26) 27 28 29),
      -- output = slice_read + slice_len
      .mul (.const 1) (.sub (.var 1) (.add (.var 25) (.const 2)))
    ]
    sends := []
    memory := []
    ramOps := [opWrite, opRead]
    tsChecks := [chkWrite, chkRead]
    rangeChecks := [rcW1, rcW2, rcR1, rcR2]
    sliceInits := [opSlice]
    events := [.sliceInit opSlice, .ram opWrite, .ram opRead]
  }
  let system : MutSystem GF := ⟨[sliceChip], [], [], [], false⟩
  have htc : typecheck nonvacuitySliceProgram = .ok () := by
    have hdecls : checkMutDeclarations ([] : MutDeclarations) = .ok () := rfl
    simp [typecheck, nonvacuitySliceProgram, hdecls, checkTables, findDuplicate, checkFunction,
      MutTy.checkNames, inferType, checkPattern, patternTypes, requireType,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  have hlayF : MutDeclarations.layout [] .field = .ok .field := by
    simp [MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames, MutTy.layoutWith,
      bind, Except.bind, pure, Except.pure]
  have hwfSlice : sliceChip.wellFormed = true := by
    simp [sliceChip, opSlice, opWrite, opRead, chkWrite, chkRead, rcW1, rcW2, rcR1, rcR2, t1, t4,
      Compiler.tsDiffPoly, Compiler.range48Poly, MutChip.wellFormed, MutEvent.inBounds,
      RamOp.inBounds, SliceInitOp.inBounds, TsRangeCheck.inBounds, Range48Check.inBounds,
      ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds]
  have hlow : Compiler.lowerFunction nonvacuitySliceProgram
      { name := "slice_bump", isMutable := true, params := [("x", .field)], result := .field,
        body :=
          .letValue (.bind "s") (.allocSlice (.var "x") (.literal 2))
            (.letValue .wildcard (.sliceWrite (.var "s") (.literal 1) (.binary .add (.var "x") (.literal 1)))
              (.binary .add (.sliceRead (.var "s") (.literal 1)) (.sliceLen (.var "s")))) } =
      .ok sliceChip := by
    have hsx : ("s" == "x") = false := rfl
    unfold Compiler.lowerFunction
    simp only [↓reduceIte, StateT.run, bind, Except.bind, StateT.bind, StateT.pure, pure,
      Except.pure, Compiler.freshValues, Compiler.freshValue, Compiler.freshWords,
      Compiler.fresh, Compiler.getLayout, Compiler.validateValues, Compiler.validateValue,
      Compiler.validate, Compiler.lowerExpr, Compiler.lowerPattern, Compiler.asField,
      Compiler.constrainValue, Compiler.constrainWords, Compiler.constrain, Compiler.guarded,
      Compiler.boolean, Compiler.emitRamOp, Compiler.emitTsCheck, Compiler.emitRange48,
      Compiler.emitRangeCheck, Compiler.emitSliceInit,
      nonvacuitySliceProgram, hlayF, hsx, MutLayout.width, Except.mapError, liftM, monadLift,
      MonadLift.monadLift, StateT.lift, get, getThe, MonadStateOf.get, StateT.get,
      set, MonadStateOf.set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
      List.range', List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      beq_self_eq_true, eq_self, Bool.false_eq_true, Bool.not_true, ne_eq, not_true_eq_false,
      MutWireValue.map, MutWireValue.field, MutWireValue.mutSlice, MutWireValue.tuple,
      Array.toList_push,
      sliceChip, opSlice, opWrite, opRead, chkWrite, chkRead, rcW1, rcW2, rcR1, rcR2, t1, t4]
  have hcompiled : compile nonvacuitySliceProgram = .ok system := by
    unfold compile
    rw [htc]
    have henums : nonvacuitySliceProgram.enums = [] := rfl
    have hfuns : nonvacuitySliceProgram.functions =
        [{ name := "slice_bump", isMutable := true, params := [("x", .field)], result := .field,
           body :=
             .letValue (.bind "s") (.allocSlice (.var "x") (.literal 2))
               (.letValue .wildcard (.sliceWrite (.var "s") (.literal 1) (.binary .add (.var "x") (.literal 1)))
                 (.binary .add (.sliceRead (.var "s") (.literal 1)) (.sliceLen (.var "s")))) }] := rfl
    rw [henums, hfuns]
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
      List.forIn_nil, List.mapM_cons, List.mapM_nil, hlow, checkMutChips, List.not_mem_nil,
      ↓reduceIte, hwfSlice, Bool.not_true, Bool.false_eq_true]
    rfl
  have hentry : checkEntry nonvacuitySliceProgram "slice_bump" = .ok () := by
    rw [checkEntry_ok]
    refine ⟨⟨[("x", .field)], .field, true⟩,
      by simp [nonvacuitySliceProgram, MutProgram.findSignature?, MutProgram.findFunction?], ?_⟩
    intro ty hty
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hty
    subst hty
    simp [MutTy.pointerFree, nonvacuitySliceProgram, hlayF, MutLayout.pointerFree]
  have h2ne : (2 : GF) ≠ 0 := by decide
  let row : Row GF := ⟨"slice_bump", [
    40, 43, 0,
    0, 1, (2 : GF)⁻¹, 0, 3,
    1, 0, 0,
    0, 0, 0,
    40, 2, 0, 0, 0,
    1, 0, 0,
    0, 0, 0,
    41, 3, 0, 0, 0
  ]⟩
  have hrowValid : sliceChip.ValidRow {} row := by
    refine ⟨hwfSlice, rfl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [sliceChip, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [t1, t4, Compiler.tsDiffPoly, Compiler.range48Poly, row,
        Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote, mul_inv_cancel₀ h2ne]
      all_goals ring
    · intro _ h; cases h
    · intro chk hchk
      simp only [sliceChip, List.mem_cons, List.not_mem_nil, or_false] at hchk
      rcases hchk with rfl | rfl
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [chkWrite, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [chkWrite, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
          norm_num
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [chkRead, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [chkRead, t4, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
    · intro rc hrc
      simp only [sliceChip, List.mem_cons, List.not_mem_nil, or_false] at hrc
      rcases hrc with rfl | rfl | rfl | rfl
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [rcW1, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨1, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
          · exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
          · exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [rcW1, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [rcW2, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [rcW2, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
          ring
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [rcR1, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨1, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
          · exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
          · exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [rcR1, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
      · intro _
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [rcR2, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact ⟨0, by omega, by simp [row, Scalar.Circuit.Row.assignment]⟩
        · simp [rcR2, row, Scalar.Circuit.Row.assignment, ArithExpr.denote,
            Scalar.Circuit.ArithExpr.denote]
          ring
  let sRow0 : Slice.SliceInitRow GF :=
    { active := 1, isStart := 1, isEnd := 0, curAddr := 0, rem := 2, curTs := 1,
      invRemM1 := 1, init := [40] }
  let sRow1 : Slice.SliceInitRow GF :=
    { active := 1, isStart := 0, isEnd := 1, curAddr := 1, rem := 1, curTs := 2,
      invRemM1 := 0, init := [40] }
  let sRows : List (Slice.SliceInitRow GF) := [sRow0, sRow1]
  have hSTableValid : Slice.ValidSliceInitTable 1 sRows := {
    row_init_len := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    row_active_bool := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [sRow0, sRow1]
    row_isStart_bool := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [sRow0, sRow1]
    row_isEnd_bool := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [sRow0, sRow1]
    row_inactive_start := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [sRow0, sRow1]
    row_inactive_end := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [sRow0, sRow1]
    row_end_rem := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [sRow0, sRow1]
    row_cont_rem_ne_one := by
      intro r hr; simp only [sRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change (1 - 0 : GF) * (1 - (2 - 1) * 1) = 0; ring
      · change (1 - 1 : GF) * (1 - (1 - 1) * 0) = 0; ring
    first_row := by intro _; simp [sRows, sRow0]
    last_row := by intro _; simp [sRows, sRow1]
    adj_cont_start := by
      intro i hi; simp only [sRows, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => simp [sRows, sRow0, sRow1]
      | n + 1 => omega
    adj_curAddr := by
      intro i hi; simp only [sRows, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => change (1 * (1 - 0) : GF) * (1 - 0 - 1) = 0; ring
      | n + 1 => omega
    adj_curTs := by
      intro i hi; simp only [sRows, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => change (1 * (1 - 0) : GF) * (2 - 1 - 1) = 0; ring
      | n + 1 => omega
    adj_rem := by
      intro i hi; simp only [sRows, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => change (1 * (1 - 0) : GF) * (1 - 2 + 1) = 0; ring
      | n + 1 => omega
    adj_init := by
      intro i hi j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [sRows, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => change (1 * (1 - 0) : GF) * (40 - 40) = 0; ring
      | n + 1 => omega
  }
  let sliceTables : List (Nat × List (Slice.SliceInitRow GF)) := [(1, sRows)]
  let rootMsg : MutMessage GF := ⟨"slice_bump", [⟨.field, [40]⟩], ⟨.field, [43]⟩, some (0, 5)⟩
  let rootClaim : Telescoping.CallClaim (MutCallPayload GF) GF :=
    ⟨("slice_bump", [⟨.field, [40]⟩], ⟨.field, [43]⟩), 0, 5⟩
  have hrowClaim : (sliceChip.toActiveMutRow row).claim = rootClaim := by
    simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, sliceChip, t4, row, rootClaim,
      List.map_cons, List.map_nil, MutWireValue.map, Scalar.Circuit.Row.assignment,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    norm_num
  have hrowFnCalls : sliceChip.activeFnMutCalls row = [] := by
    simp [MutChip.activeFnMutCalls, MutEvent.activeEventsOf,
      sliceChip, opSlice, opWrite, opRead]
  have hmutCallField :
      fnMutProvideFieldLedger [(sliceChip, row)] -
        fnMutDemandFieldLedger [(sliceChip, row)] rootClaim = 0 := by
    rw [sub_eq_zero]
    simp [fnMutProvideFieldLedger, fnMutDemandFieldLedger, Telescoping.listLedger,
      hrowClaim, hrowFnCalls]
  have h0ne1 : (0 : GF) ≠ 1 := zero_ne_one
  have hProvCalls : allSliceInitProvidedCalls sliceTables =
      [⟨1, 1, 2, [40], 0, 3⟩] := by
    have h12 : (1 : GF) + 2 = 3 := by ring
    simp [allSliceInitProvidedCalls, sliceTables, Slice.sliceInitCalls, sRows, sRow0, sRow1,
      h0ne1, h12]
  have hDemCalls : allSliceInitDemandedCalls [(sliceChip, row)] =
      [⟨1, 1, 2, [40], 0, 3⟩] := by
    simp only [allSliceInitDemandedCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      MutChip.activeSliceInitCalls, MutChip.activeSliceInits, MutEvent.activeSliceInits,
      MutEvent.activeSliceInitsOf, sliceChip,
      opSlice, opWrite, opRead, t1, SliceInitOp.toSliceInitCall, MutWireValue.map, row,
      Scalar.Circuit.Row.assignment, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, ↓reduceIte,
      ne_eq, one_ne_zero, not_false_eq_true]
    norm_num
  have hSliceCallField : sliceInitCallFieldLedger [(sliceChip, row)] sliceTables = 0 := by
    simp [sliceInitCallFieldLedger, hProvCalls, hDemCalls]
  let allocs : List (OfflineRam.AllocEntry GF) := [⟨1, 0⟩, ⟨1, 1⟩]
  have hAllocsValid : OfflineRam.AllocTableValid allocs := by
    simp [OfflineRam.AllocTableValid, allocs, h0ne1]
  let finals : List (OfflineRam.FinalEntry GF) := [⟨1, 0, 1, [40]⟩, ⟨1, 1, 4, [41]⟩]
  have hactiveOps : activeRamOpsEval [(sliceChip, row)] = [
      ⟨.write, 1, 1, 2, 3, ⟨.field, [40]⟩, ⟨.field, [41]⟩⟩,
      ⟨.read,  1, 1, 3, 4, ⟨.field, [41]⟩, ⟨.field, [41]⟩⟩] := by
    simp only [activeRamOpsEval, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      MutChip.activeRamOps, sliceChip, MutEvent.activeRamOps, MutEvent.activeRamOpsOf,
      opSlice, opWrite, opRead, t4, RamOp.eval, MutWireValue.map, row,
      Scalar.Circuit.Row.assignment, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil, ↓reduceIte, List.cons_append, List.nil_append]
    norm_num
  have hSliceAllocs : allSliceInitAllocs sliceTables = [⟨1, 0⟩, ⟨1, 1⟩] := by
    simp [allSliceInitAllocs, sliceTables, Slice.sliceInitAllocs, sRows, sRow0, sRow1]
  have hSliceRam : allSliceInitRamEvents sliceTables =
      [(1, 0, 1, [40]), (1, 1, 2, [40])] := by
    simp [allSliceInitRamEvents, sliceTables, Slice.sliceInitRamEvents, sRows, sRow0, sRow1]
  have hallocField : rawAllocFieldLedgerWithSlices [(sliceChip, row)] sliceTables allocs = 0 := by
    simp [rawAllocFieldLedgerWithSlices, rawAllocFieldLedger, hactiveOps, hSliceAllocs, allocs]
  have hramField : rawRamFieldLedgerWithSlices [(sliceChip, row)] sliceTables finals = 0 := by
    simp only [rawRamFieldLedgerWithSlices, rawRamFieldLedger, hactiveOps, hSliceRam, finals,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ne_eq,
      reduceCtorEq, not_false_eq_true, ↓reduceIte]
    abel
  let trace : AcceptedMutTrace system rootMsg :=
    AcceptedMutTrace.ofFieldLedgers {} (by intro _ h; cases h) [(sliceChip, row)]
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
          exact ⟨by simp [system], rfl, hrowValid⟩)
      (by intro p hp msg hm; simp only [List.mem_singleton] at hp; subst hp
          simp [MutChip.premises, sliceChip] at hm)
      rootClaim rfl rfl allocs hAllocsValid finals
      (OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (le_refl _))
      (by simp [hrowFnCalls, Aiur.Library.U32.Goldilocks.modulus])
      (by simp [allocs, Aiur.Library.U32.Goldilocks.modulus])
      (by simp [hactiveOps, finals, Aiur.Library.U32.Goldilocks.modulus])
      hmutCallField
      (sliceInitTables := sliceTables)
      (sliceInitTablesValid := by
        intro t ht; simp only [sliceTables, List.mem_singleton] at ht; subst ht
        exact hSTableValid)
      (sliceInitTablesBound := by
        intro t ht; simp only [sliceTables, List.mem_singleton] at ht; subst ht
        simp [sRows, sliceBound])
      (hSliceCallBound := by
        simp [hProvCalls, hDemCalls, Aiur.Library.U32.Goldilocks.modulus])
      (hSliceRamBound := by
        simp [hactiveOps, hSliceRam, Aiur.Library.U32.Goldilocks.modulus])
      (hSliceCallField := hSliceCallField)
      (hAllocField := hallocField)
      (hRamField := hramField)
  have hlen : trace.mutRows.length ≤ 2 ^ 39 := by
    simp [trace, AcceptedMutTrace.ofFieldLedgers]
  have hramBound : ∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32 := by
    intro p hp; simp only [trace, AcceptedMutTrace.ofFieldLedgers, List.mem_singleton] at hp
    subst hp; simp [sliceChip]
  have hsliceRows : trace.totalSliceInitRows ≤ 2 ^ 39 := by
    simp [trace, AcceptedMutTrace.ofFieldLedgers, AcceptedMutTrace.totalSliceInitRows,
      sliceTables, sRows]
  have hargs : Compiler.DecodesValues nonvacuitySliceProgram.enums [⟨.field, [40]⟩]
      (entryValues ([.field 40] : List (MutSourceValue GF))) := by
    simp only [entryValues, List.map_cons, List.map_nil, MutValue.mapAddress]
    exact .cons (Compiler.decode_field nonvacuitySliceProgram.enums 40) .nil
  have hres : (⟨.field, [43]⟩ : MutWireValue GF).decode nonvacuitySliceProgram.enums =
      some (.field 43) :=
    Compiler.decode_field nonvacuitySliceProgram.enums 43
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    mutable_circuit_sound_goldilocks hcompiled hentry trace hlen hramBound hsliceRows hargs hres
  cases hrep
  exact ⟨system, trace, heap, ram, hcompiled, hentry,
    by simp [trace, AcceptedMutTrace.ofFieldLedgers, sliceTables],
    hlen, hramBound, hsliceRows, heval⟩

end Aiur.Mutable.Circuit
