import Aiur.Mutable.Circuit.CompileFacts
import Aiur.Mutable.Circuit.OfflineRam

set_option backward.do.legacy false

/-! # End-to-End Mutable Aiur Circuit Soundness (`Aiur.Mutable.Circuit.Soundness`)

Composes:
- Single-row compiler correctness and timing invariants (`Aiur.Mutable.Circuit.CompileFacts`),
- Telescoping timestamp acyclicity and unique execution tree (`Aiur.Mutable.Circuit.Telescoping`),
- Width-partitioned offline RAM checking (`Aiur.Mutable.Circuit.OfflineRam`),

into end-to-end soundness theorems for compiled Mutable Aiur systems (`MutSystem F`):
1. `PureDerives` and `pureDerives_sound`: finite pure derivation over pure chips
   (both memoized and `noMemoize`) and precommitted `MapClaim`s implies big-step `EvalFn`
   leaving `ram` unchanged.
2. `AcceptedMutTrace` (with tree-free unordered RAM bus ledgers and field-ledger constructor
   `AcceptedMutTrace.ofFieldLedgers`) and `acceptedMutTrace_tree_and_ram`: proves existence
   and uniqueness of the complete finite execution tree `MutTree` visiting every active
   mutable row exactly once and proves that pre-order `OfflineRam.replay` succeeds cleanly.
3. `mutTree_evalFn_sound`: structural induction on `MutTree` interleaving expression
   soundness with width-partitioned `OfflineRam.replay`, threading `(heap, ram, wr, rmap)`
   through all `alloc`/`read`/`write` operations and mutable/pure subcalls.
4. Headline capstones:
   - `mutable_circuit_sound` (arbitrary field under `SmallCast`),
   - `mutable_circuit_sound_goldilocks` (Goldilocks field with zero characteristic hypothesis),
   - `mutable_circuit_sound_pure_entry` (pure entry points, both memoized and `noMemoize`),
   - `mutable_circuit_sound_goldilocks_nonvacuity` (concrete Goldilocks witness).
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
structure WidthRamSync (decls : MutDeclarations) (rom : MutROM F) (heap : MutHeap F)
    (ram : MutRam F) (wr : List (F × MutValue F)) : Prop where
  widthNodup : (wr.map fun p => (tyWidth decls p.2.type, p.1)).Nodup
  rel : List.Forall₂ (fun s p => Represents rom heap (ramSchema wr) s p.2) ram wr

theorem WidthRamSync.nil (decls : MutDeclarations) (rom : MutROM F) (heap : MutHeap F) :
    WidthRamSync decls rom heap [] [] :=
  ⟨List.nodup_nil, .nil⟩

theorem WidthRamSync.mono_heap {decls : MutDeclarations} {rom : MutROM F} {heap heap' : MutHeap F}
    {ram : MutRam F} {wr : List (F × MutValue F)}
    (hHeap : heap <+: heap') (h : WidthRamSync decls rom heap ram wr) :
    WidthRamSync decls rom heap' ram wr :=
  ⟨h.widthNodup, h.rel.imp fun _ _ hr => hr.mono hHeap (List.prefix_refl _)⟩

theorem RamSync.toWidthRamSync {decls : MutDeclarations} {rom : MutROM F} {heap : MutHeap F}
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

theorem WidthRamSync.schema_index_unique {decls : MutDeclarations} {rom : MutROM F}
    {heap : MutHeap F} {ram : MutRam F} {wr : List (F × MutValue F)}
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

theorem Represents.heapValueEq_of_widthNodup {decls : MutDeclarations}
    {rom : MutROM F} {heap : MutHeap F} {wr : List (F × MutValue F)}
    (hrom : rom.Valid)
    (hnodup : (wr.map fun p => (tyWidth decls p.2.type, p.1)).Nodup)
    {s₁ s₂ : MutSourceValue F} {w : MutValue F}
    (h₁ : Represents rom heap (ramSchema wr) s₁ w)
    (h₂ : Represents rom heap (ramSchema wr) s₂ w) :
    HeapValueEq heap s₁ s₂ := by
  have main : ∀ s₂, Represents rom heap (ramSchema wr) s₂ w → HeapValueEq heap s₁ s₂ := by
    refine Represents.rec
      (motive_1 := fun s₁ w _ => ∀ s₂, Represents rom heap (ramSchema wr) s₂ w → HeapValueEq heap s₁ s₂)
      (motive_2 := fun xs₁ ys _ => ∀ xs₂, List.Forall₂ (Represents rom heap (ramSchema wr)) xs₂ ys →
        List.Forall₂ (HeapValueEq heap) xs₁ xs₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁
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
        | field | ptr _ | mutPtr _ | «enum» _ => simp at r1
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
        | field | tuple _ | mutPtr _ | «enum» _ => simp at r1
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
          | field | tuple _ | ptr _ | «enum» _ => simp at r1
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
          | field | tuple _ | ptr _ | «enum» _ => simp at r1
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
        | field | tuple _ | mutPtr _ | «enum» _ => simp at r1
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
                  | field | tuple _ | mutPtr _ | «enum» _ => simp at r2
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
        | field | tuple _ | ptr _ | «enum» _ => simp at r1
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
                  | field | tuple _ | ptr _ | «enum» _ => simp at r2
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

/-- Project one `ActiveEvent` into its corresponding `Telescoping.MutStep`. -/
def activeEventToStep [Field F] (a : Var → F) :
    ActiveEvent F → Telescoping.MutStep (MutCallPayload F) F
  | .ram op => .ramTick (op.curTs.denote a)
  | .call send =>
      match send.callClaim? a with
      | some c => .mutCall c
      | none => .ramTick 0

/- Every `.call` event in a well-formed `MutEvent` list has `timing.isSome = true`, so
`MutEvent.activeSteps` equals `(MutEvent.activeEvents).map (activeEventToStep a)`. -/
mutual
  theorem activeEventsOf_spec [Field F] [DecidableEq F] {numVars : Nat} {a : Var → F}
      {e : MutEvent F} (hb : e.inBounds numVars = true) :
      e.activeStepsOf a = (e.activeEventsOf a).map (activeEventToStep a) ∧
      (∀ s, ActiveEvent.call s ∈ e.activeEventsOf a → s.timing.isSome = true ∧ s.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.ram op ∈ e.activeEventsOf a → op.enable.denote a = 1) ∧
      (e.activeEventsOf a).filterMap (fun | .ram op => some op | .call _ => none) =
        e.activeRamOpsOf a := by
    cases e with
    | ram op =>
        simp only [MutEvent.activeStepsOf, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf]
        split
        · rename_i h1
          refine ⟨by simp [activeEventToStep], ?_, ?_, by simp⟩
          · intro s hs; simp at hs
          · intro op' hop'; simp only [List.mem_singleton, ActiveEvent.ram.injEq] at hop'
            subst hop'; exact h1
        · simp
    | call send =>
        simp only [MutEvent.inBounds, Bool.and_eq_true] at hb
        simp only [MutEvent.activeStepsOf, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf]
        split
        · rename_i h1
          cases htim : send.timing with
          | none => simp [htim] at hb
          | some pair =>
              have hcc : send.callClaim? a =
                  some ⟨(send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.callClaim?, MutMessage.callClaim?, MutSend.message, htim]
              refine ⟨by simp [activeEventToStep, hcc], ?_, ?_, by simp⟩
              · intro s hs
                simp only [List.mem_singleton, ActiveEvent.call.injEq] at hs
                subst hs; exact ⟨hb.2, h1⟩
              · intro op hop; simp at hop
        · simp
    | choice arms =>
        simp only [MutEvent.inBounds] at hb
        simpa only [MutEvent.activeStepsOf, MutEvent.activeEventsOf, MutEvent.activeRamOpsOf] using
          activeEventsArms_spec (a := a) hb
  termination_by sizeOf e

  theorem activeEvents_spec [Field F] [DecidableEq F] {numVars : Nat} {a : Var → F}
      {es : List (MutEvent F)} (hb : MutEvent.listInBounds numVars es = true) :
      MutEvent.activeSteps a es = (MutEvent.activeEvents a es).map (activeEventToStep a) ∧
      (∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents a es →
        s.timing.isSome = true ∧ s.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.ram op ∈ MutEvent.activeEvents a es → op.enable.denote a = 1) ∧
      (MutEvent.activeEvents a es).filterMap (fun | .ram op => some op | .call _ => none) =
        MutEvent.activeRamOps a es := by
    cases es with
    | nil => simp
    | cons e es =>
        simp only [MutEvent.listInBounds_cons, Bool.and_eq_true] at hb
        obtain ⟨hs1, hc1, hr1, hf1⟩ := activeEventsOf_spec (a := a) hb.1
        obtain ⟨hs2, hc2, hr2, hf2⟩ := activeEvents_spec (a := a) hb.2
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [MutEvent.activeSteps_cons, MutEvent.activeEvents_cons, hs1, hs2]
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
        · simp [MutEvent.activeEvents_cons, MutEvent.activeRamOps_cons, List.filterMap_append,
            hf1, hf2]
  termination_by sizeOf es

  theorem activeEventsArms_spec [Field F] [DecidableEq F] {numVars : Nat} {a : Var → F}
      {arms : List (ArithExpr F × List (MutEvent F))}
      (hb : MutEvent.armsInBounds numVars arms = true) :
      MutEvent.activeStepsArms a arms = (MutEvent.activeEventsArms a arms).map (activeEventToStep a) ∧
      (∀ s, ActiveEvent.call s ∈ MutEvent.activeEventsArms a arms →
        s.timing.isSome = true ∧ s.enable.denote a = 1) ∧
      (∀ op, ActiveEvent.ram op ∈ MutEvent.activeEventsArms a arms → op.enable.denote a = 1) ∧
      (MutEvent.activeEventsArms a arms).filterMap (fun | .ram op => some op | .call _ => none) =
        MutEvent.activeRamOpsArms a arms := by
    match arms with
    | [] => simp [MutEvent.activeStepsArms, MutEvent.activeEventsArms, MutEvent.activeRamOpsArms]
    | (sel, evs) :: rest =>
        simp only [MutEvent.armsInBounds, Bool.and_eq_true] at hb
        obtain ⟨hs1, hc1, hr1, hf1⟩ := activeEvents_spec (a := a) hb.1.2
        obtain ⟨hs2, hc2, hr2, hf2⟩ := activeEventsArms_spec (a := a) hb.2
        simp only [MutEvent.activeStepsArms, MutEvent.activeEventsArms, MutEvent.activeRamOpsArms]
        split
        · refine ⟨by simp [hs1, hs2], ?_, ?_, by simp [List.filterMap_append, hf1, hf2]⟩
          · intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · exact hc1 s hs
            · exact hc2 s hs
          · intro op hop
            rcases List.mem_append.mp hop with hop | hop
            · exact hr1 op hop
            · exact hr2 op hop
        · simpa using ⟨hs2, hc2, hr2, hf2⟩
  termination_by sizeOf arms
end

/-- Extract the ordered list of mutable call claims directly from `ActiveEvent`s. -/
def activeEventCallClaims [Field F] (a : Var → F) (evs : List (ActiveEvent F)) :
    List (Telescoping.CallClaim (MutCallPayload F) F) :=
  evs.filterMap fun
    | .ram _ => none
    | .call send => send.callClaim? a

theorem activeEventCallClaims_append [Field F] (a : Var → F)
    (e₁ e₂ : List (ActiveEvent F)) :
    activeEventCallClaims a (e₁ ++ e₂) =
      activeEventCallClaims a e₁ ++ activeEventCallClaims a e₂ :=
  List.filterMap_append

theorem activeEventCallClaims_eq_steps [Field F] (a : Var → F) (evs : List (ActiveEvent F))
    (htim : ∀ s, ActiveEvent.call s ∈ evs → s.timing.isSome = true) :
    activeEventCallClaims a evs =
      (evs.map (activeEventToStep a)).filterMap Telescoping.MutStep.mutCall? := by
  induction evs with
  | nil => simp [activeEventCallClaims]
  | cons ev rest ih =>
      have hrest := ih (fun s hs => htim s (List.mem_cons_of_mem _ hs))
      cases ev with
      | ram op =>
          simpa only [activeEventCallClaims, List.filterMap_cons, List.map_cons,
            activeEventToStep, Telescoping.MutStep.mutCall?] using hrest
      | call send =>
          have hsome := htim send List.mem_cons_self
          cases ht : send.timing with
          | none => simp [ht] at hsome
          | some pair =>
              have hcc : send.callClaim? a =
                  some ⟨(send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.callClaim?, MutMessage.callClaim?, MutSend.message, ht]
              simpa only [activeEventCallClaims, List.filterMap_cons, List.map_cons,
                activeEventToStep, Telescoping.MutStep.mutCall?, hcc] using
                congrArg (List.cons _) hrest

/-- Active mutable rows projected for `Telescoping`. -/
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

/-- Chronological walk of active events collecting `(OfflineRam.RamEvent F, fieldCurTs)` pairs
so both natural-number timestamps and original field `curTs` expressions are tracked in lockstep. -/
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

/-- Pre-order walk of a `MutTree` producing `(endNat, List (RamEvent × fieldCurTs))`. -/
def walkTreeRamEventPairs [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) :
    Telescoping.MutTree (activeMutRows mutRows) →
    Nat → Nat × List (OfflineRam.RamEvent F × F)
  | .node idx children, start =>
      let p := mutRows[idx.val]'(by simpa using idx.isLt)
      walkActiveEventPairsWith p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events)
        (children.attach.map fun ⟨c, _⟩ => walkTreeRamEventPairs mutRows c) (start + 1)

@[simp] theorem walkTreeRamEventPairs_node [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (idx : Fin (activeMutRows mutRows).length)
    (children : List (Telescoping.MutTree (activeMutRows mutRows))) (start : Nat) :
    walkTreeRamEventPairs mutRows (.node idx children) start =
      let p := mutRows[idx.val]'(by simpa using idx.isLt)
      walkActiveEventPairsWith p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events)
        (children.map (walkTreeRamEventPairs mutRows)) (start + 1) := by
  simp [walkTreeRamEventPairs]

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

/-- Pre-order walk of a `MutTree` producing `(endNat, List (OfflineRam.RamEvent F))`. -/
def walkTreeRamEvents [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) :
    Telescoping.MutTree (activeMutRows mutRows) →
    Nat → Nat × List (OfflineRam.RamEvent F)
  | .node idx children, start =>
      let p := mutRows[idx.val]'(by simpa using idx.isLt)
      walkActiveEventsWith p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events)
        (children.attach.map fun ⟨c, _⟩ => walkTreeRamEvents mutRows c) (start + 1)

@[simp] theorem walkTreeRamEvents_node [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (idx : Fin (activeMutRows mutRows).length)
    (children : List (Telescoping.MutTree (activeMutRows mutRows))) (start : Nat) :
    walkTreeRamEvents mutRows (.node idx children) start =
      let p := mutRows[idx.val]'(by simpa using idx.isLt)
      walkActiveEventsWith p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events)
        (children.map (walkTreeRamEvents mutRows)) (start + 1) := by
  simp [walkTreeRamEvents]

/-- Pre-order chronological `OfflineRam.RamEvent F` stream of a `MutTree` starting at `0`. -/
def treeRamEvents [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (t : Telescoping.MutTree (activeMutRows mutRows)) :
    List (OfflineRam.RamEvent F) :=
  (walkTreeRamEvents mutRows t 0).2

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
      | call _ =>
          cases hrel with
          | nil => exact ih .nil cur
          | @cons f g fs gs hd tl =>
              obtain ⟨hc1, hc2⟩ := hd cur
              obtain ⟨hr1, hr2⟩ := ih tl (g cur).1
              simp only [walkActiveEventPairsWith, walkActiveEventsWith, hc1, List.map_append,
                hc2, hr1, hr2, and_self]

theorem walkTreeRamEventPairs_fst [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F))
    (t : Telescoping.MutTree (activeMutRows mutRows)) (start : Nat) :
    (walkTreeRamEventPairs mutRows t start).1 = (walkTreeRamEvents mutRows t start).1 ∧
    (walkTreeRamEventPairs mutRows t start).2.map Prod.fst =
      (walkTreeRamEvents mutRows t start).2 := by
  match t with
  | .node idx children =>
      simp only [walkTreeRamEventPairs_node, walkTreeRamEvents_node]
      have hrel : List.Forall₂
          (fun f g => ∀ k, (f k).1 = (g k).1 ∧ (f k).2.map Prod.fst = (g k).2)
          (children.map (walkTreeRamEventPairs mutRows))
          (children.map (walkTreeRamEvents mutRows)) := by
        have go : ∀ cs : List (Telescoping.MutTree (activeMutRows mutRows)),
            (∀ c ∈ cs, ∀ k,
              (walkTreeRamEventPairs mutRows c k).1 = (walkTreeRamEvents mutRows c k).1 ∧
              (walkTreeRamEventPairs mutRows c k).2.map Prod.fst =
                (walkTreeRamEvents mutRows c k).2) →
            List.Forall₂
              (fun f g => ∀ k, (f k).1 = (g k).1 ∧ (f k).2.map Prod.fst = (g k).2)
              (cs.map (walkTreeRamEventPairs mutRows))
              (cs.map (walkTreeRamEvents mutRows)) := by
          intro cs hcs
          induction cs with
          | nil => exact .nil
          | cons c rest ih =>
              exact .cons (hcs c List.mem_cons_self)
                (ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)))
        exact go children (fun c _ k => walkTreeRamEventPairs_fst mutRows c k)
      exact walkActiveEventPairsWith_fst _ _ hrel _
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

theorem walkActiveEventPairsWith_lockstep [Field F] (a : Var → F)
    (evs : List (ActiveEvent F))
    (htim : ∀ s, ActiveEvent.call s ∈ evs → s.timing.isSome = true)
    {childPairs : List (Nat → Nat × List (OfflineRam.RamEvent F × F))}
    {childSteps : List (Nat → Nat × List (Nat × F))}
    (hrel : List.Forall₂
      (fun f g => ∀ k, (f k).1 = (g k).1 ∧
        (f k).2.map (fun p => (p.1.curTs, p.2)) = (g k).2)
      childPairs childSteps)
    (cur : Nat) :
    (walkActiveEventPairsWith a evs childPairs cur).1 =
      (Telescoping.walkStepsWith (evs.map (activeEventToStep a)) childSteps cur).1 ∧
    (walkActiveEventPairsWith a evs childPairs cur).2.map (fun p => (p.1.curTs, p.2)) =
      (Telescoping.walkStepsWith (evs.map (activeEventToStep a)) childSteps cur).2 := by
  induction evs generalizing childPairs childSteps cur with
  | nil => simp [walkActiveEventPairsWith, Telescoping.walkStepsWith]
  | cons ev rest ih =>
      have htimRest : ∀ s, ActiveEvent.call s ∈ rest → s.timing.isSome = true :=
        fun s hs => htim s (List.mem_cons_of_mem _ hs)
      cases ev with
      | ram op =>
          obtain ⟨h1, h2⟩ := ih htimRest hrel (cur + 1)
          simp [walkActiveEventPairsWith, Telescoping.walkStepsWith, activeEventToStep,
            RamOp.toOfflineEvent, h1, h2]
      | call send =>
          have hsome := htim send List.mem_cons_self
          cases ht : send.timing with
          | none => simp [ht] at hsome
          | some pair =>
              have hcc : send.callClaim? a =
                  some ⟨(send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.callClaim?, MutMessage.callClaim?, MutSend.message, ht]
              cases hrel with
              | nil =>
                  simpa [walkActiveEventPairsWith, Telescoping.walkStepsWith,
                    activeEventToStep, hcc] using ih htimRest .nil cur
              | @cons f g fs gs hd tl =>
                  obtain ⟨hc1, hc2⟩ := hd cur
                  obtain ⟨hr1, hr2⟩ := ih htimRest tl (g cur).1
                  simp only [List.map_cons, activeEventToStep, hcc,
                    walkActiveEventPairsWith, Telescoping.walkStepsWith, hc1,
                    List.map_append, hc2, hr1, hr2, and_self]

theorem walkActiveEventPairsWith_perm [Field F] [DecidableEq F] (a : Var → F)
    (evs : List (ActiveEvent F))
    {mutRows : List (MutChip F × Row F)}
    {children : List (Telescoping.MutTree (activeMutRows mutRows))}
    (hlen : children.length = (evs.filter fun | .call _ => true | .ram _ => false).length)
    (hchildPerm : ∀ c ∈ children, ∀ k,
      ((walkTreeRamEventPairs mutRows c k).2.map RamEventPair.toRawTuple).Perm
        (c.indices.flatMap fun i =>
          let p := mutRows[i.val]'(by simpa using i.isLt)
          (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple))
    (cur : Nat) :
    ((walkActiveEventPairsWith a evs (children.map (walkTreeRamEventPairs mutRows)) cur).2.map
      RamEventPair.toRawTuple).Perm
      ((evs.filterMap fun | .ram op => some ((op.eval a).toFieldTuple) | .call _ => none) ++
        children.flatMap fun c => c.indices.flatMap fun i =>
          let p := mutRows[i.val]'(by simpa using i.isLt)
          (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple) := by
  induction evs generalizing children cur with
  | nil =>
      simp only [List.filter_nil, List.length_nil] at hlen
      have hnil : children = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [walkActiveEventPairsWith]
  | cons ev rest ih =>
      cases ev with
      | ram op =>
          simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte] at hlen
          have hrest := ih hlen hchildPerm (cur + 1)
          simp only [walkActiveEventPairsWith, List.map_cons, List.filterMap_cons,
            List.cons_append]
          have hhead : RamEventPair.toRawTuple (op.toOfflineEvent a cur, op.curTs.denote a) =
              (op.eval a).toFieldTuple := rfl
          rw [hhead]
          exact hrest.cons _
      | call send =>
          cases children with
          | nil => simp at hlen
          | cons c cs =>
              simp only [List.length_cons, List.filter_cons, ↓reduceIte, Nat.succ.injEq] at hlen
              have hc := hchildPerm c List.mem_cons_self cur
              have hrest := ih hlen (fun d hd => hchildPerm d (List.mem_cons_of_mem _ hd))
                (walkTreeRamEventPairs mutRows c cur).1
              simp only [walkActiveEventPairsWith, List.map_cons, List.map_append,
                List.filterMap_cons, List.flatMap_cons]
              have h1 := hc.append hrest
              have h2 :
                  List.Perm
                    ((c.indices.flatMap fun i =>
                        let p := mutRows[i.val]'(by simpa using i.isLt)
                        (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple) ++
                      ((rest.filterMap fun | .ram op => some ((op.eval a).toFieldTuple) | .call _ => none) ++
                        cs.flatMap fun d => d.indices.flatMap fun i =>
                          let p := mutRows[i.val]'(by simpa using i.isLt)
                          (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple))
                    ((rest.filterMap fun | .ram op => some ((op.eval a).toFieldTuple) | .call _ => none) ++
                      ((c.indices.flatMap fun i =>
                        let p := mutRows[i.val]'(by simpa using i.isLt)
                        (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple) ++
                        cs.flatMap fun d => d.indices.flatMap fun i =>
                          let p := mutRows[i.val]'(by simpa using i.isLt)
                          (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple)) := by
                rw [← List.append_assoc, ← List.append_assoc]
                exact List.perm_append_comm.append_right _
              exact h1.trans h2

private theorem activeEventCallClaims_length_eq_filter [Field F] (a : Var → F)
    (evs : List (ActiveEvent F))
    (htim : ∀ s, ActiveEvent.call s ∈ evs → s.timing.isSome = true) :
    (activeEventCallClaims a evs).length =
      (evs.filter fun | .call _ => true | .ram _ => false).length := by
  induction evs with
  | nil => simp [activeEventCallClaims]
  | cons ev rest ih =>
      have hrest := ih (fun s hs => htim s (List.mem_cons_of_mem _ hs))
      cases ev with
      | ram _ =>
          simpa only [activeEventCallClaims, List.filterMap_cons, List.filter_cons,
            Bool.false_eq_true, ↓reduceIte] using hrest
      | call send =>
          have hsome := htim send List.mem_cons_self
          cases ht : send.timing with
          | none => simp [ht] at hsome
          | some pair =>
              have hcc : send.callClaim? a =
                  some ⟨(send.message a).payload, pair.1.denote a, a pair.2⟩ := by
                simp [MutSend.callClaim?, MutMessage.callClaim?, MutSend.message, ht]
              simpa only [activeEventCallClaims, List.filterMap_cons, List.filter_cons,
                ↓reduceIte, hcc, List.length_cons] using congrArg Nat.succ hrest

theorem walkActiveEventPairsWith_mem_origin [Field F] [DecidableEq F] (a : Var → F)
    (evs : List (ActiveEvent F))
    {mutRows : List (MutChip F × Row F)}
    {p : MutChip F × Row F}
    (hpMem : p ∈ mutRows) (ha : a = p.2.assignment)
    (hsub : ∀ op, ActiveEvent.ram op ∈ evs → op ∈ p.1.activeRamOps p.2)
    {children : List (Telescoping.MutTree (activeMutRows mutRows))}
    (hchildOrig : ∀ c ∈ children, ∀ k pair, pair ∈ (walkTreeRamEventPairs mutRows c k).2 →
      ∃ q ∈ mutRows, ∃ op ∈ q.1.activeRamOps q.2,
        pair = (op.toOfflineEvent q.2.assignment pair.1.curTs, op.curTs.denote q.2.assignment))
    (cur : Nat) :
    ∀ pair ∈ (walkActiveEventPairsWith a evs (children.map (walkTreeRamEventPairs mutRows)) cur).2,
      ∃ q ∈ mutRows, ∃ op ∈ q.1.activeRamOps q.2,
        pair = (op.toOfflineEvent q.2.assignment pair.1.curTs, op.curTs.denote q.2.assignment) := by
  induction evs generalizing children cur with
  | nil => intro _ h; simp [walkActiveEventPairsWith] at h
  | cons ev rest ih =>
      cases ev with
      | ram op =>
          intro pair hpair
          simp only [walkActiveEventPairsWith, List.mem_cons] at hpair
          rcases hpair with rfl | hpair
          · subst ha
            exact ⟨p, hpMem, op, hsub op List.mem_cons_self, rfl⟩
          · exact ih (fun o ho => hsub o (List.mem_cons_of_mem _ ho)) hchildOrig (cur + 1) pair hpair
      | call _ =>
          cases children with
          | nil =>
              exact ih (children := []) (fun o ho => hsub o (List.mem_cons_of_mem _ ho))
                (fun _ h => nomatch h) cur
          | cons c cs =>
              intro pair hpair
              simp only [walkActiveEventPairsWith, List.map_cons, List.mem_append] at hpair
              rcases hpair with hpair | hpair
              · exact hchildOrig c List.mem_cons_self cur pair hpair
              · exact ih (fun o ho => hsub o (List.mem_cons_of_mem _ ho))
                  (fun d hd => hchildOrig d (List.mem_cons_of_mem _ hd))
                  (walkTreeRamEventPairs mutRows c cur).1 pair hpair

theorem walkTreeRamEventPairs_spec [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    (hwfRows : ∀ p ∈ mutRows, p.1.wellFormed = true)
    (t : Telescoping.MutTree (activeMutRows mutRows))
    (htWf : t.WellFormed) (start : Nat) :
    (walkTreeRamEventPairs mutRows t start).1 = (t.walkTree start).1 ∧
    (walkTreeRamEventPairs mutRows t start).2.map (fun p => (p.1.curTs, p.2)) =
      (t.walkTree start).2 ∧
    ((walkTreeRamEventPairs mutRows t start).2.map RamEventPair.toRawTuple).Perm
      (t.indices.flatMap fun i =>
        let p := mutRows[i.val]'(by simpa using i.isLt)
        (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple) ∧
    (∀ pair ∈ (walkTreeRamEventPairs mutRows t start).2,
      ∃ q ∈ mutRows, ∃ op ∈ q.1.activeRamOps q.2,
        pair = (op.toOfflineEvent q.2.assignment pair.1.curTs, op.curTs.denote q.2.assignment)) := by
  match t with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at htWf
      rcases htWf with ⟨hmatch, hchildrenWf⟩
      let p := mutRows[idx.val]'(by simpa using idx.isLt)
      have hpMem : p ∈ mutRows := List.getElem_mem (by simpa using idx.isLt)
      have hpWf : p.1.wellFormed = true := hwfRows p hpMem
      have hevInBounds : MutEvent.listInBounds p.1.numVars p.1.events = true := by
        simp only [MutChip.wellFormed, Bool.and_eq_true] at hpWf
        exact hpWf.2
      obtain ⟨hstepsEq, hcallTim, _, hramFilter⟩ :=
        activeEvents_spec (a := p.2.assignment) hevInBounds
      have hchildRec : ∀ c ∈ children, ∀ k,
          (walkTreeRamEventPairs mutRows c k).1 = (c.walkTree k).1 ∧
          (walkTreeRamEventPairs mutRows c k).2.map (fun q => (q.1.curTs, q.2)) = (c.walkTree k).2 ∧
          ((walkTreeRamEventPairs mutRows c k).2.map RamEventPair.toRawTuple).Perm
            (c.indices.flatMap fun i =>
              let q := mutRows[i.val]'(by simpa using i.isLt)
              (q.1.activeRamOps q.2).map fun op => (op.eval q.2.assignment).toFieldTuple) ∧
          (∀ pair ∈ (walkTreeRamEventPairs mutRows c k).2,
            ∃ q ∈ mutRows, ∃ op ∈ q.1.activeRamOps q.2,
              pair = (op.toOfflineEvent q.2.assignment pair.1.curTs, op.curTs.denote q.2.assignment)) :=
        fun c hc k => walkTreeRamEventPairs_spec hwfRows c (hchildrenWf c hc) k
      have hrelSteps : List.Forall₂
          (fun f g => ∀ k, (f k).1 = (g k).1 ∧ (f k).2.map (fun q => (q.1.curTs, q.2)) = (g k).2)
          (children.map (walkTreeRamEventPairs mutRows))
          (children.map Telescoping.MutTree.walkTree) := by
        have go : ∀ cs : List (Telescoping.MutTree (activeMutRows mutRows)),
            (∀ c ∈ cs, ∀ k, (walkTreeRamEventPairs mutRows c k).1 = (c.walkTree k).1 ∧
              (walkTreeRamEventPairs mutRows c k).2.map (fun q => (q.1.curTs, q.2)) = (c.walkTree k).2) →
            List.Forall₂
              (fun f g => ∀ k, (f k).1 = (g k).1 ∧ (f k).2.map (fun q => (q.1.curTs, q.2)) = (g k).2)
              (cs.map (walkTreeRamEventPairs mutRows))
              (cs.map Telescoping.MutTree.walkTree) := by
          intro cs hcs
          induction cs with
          | nil => exact .nil
          | cons c rest ih =>
              exact .cons (hcs c List.mem_cons_self)
                (ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)))
        exact go children (fun c hc k => ⟨(hchildRec c hc k).1, (hchildRec c hc k).2.1⟩)
      have hlock := walkActiveEventPairsWith_lockstep p.2.assignment
        (MutEvent.activeEvents p.2.assignment p.1.events)
        (fun s hs => (hcallTim s hs).1) hrelSteps (start + 1)
      have hrowSteps : ((activeMutRows mutRows)[idx]).steps =
          (MutEvent.activeEvents p.2.assignment p.1.events).map (activeEventToStep p.2.assignment) := by
        simpa [p, MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign] using hstepsEq
      have hlenCalls : children.length =
          ((MutEvent.activeEvents p.2.assignment p.1.events).filter
            fun | .call _ => true | .ram _ => false).length := by
        have h1 : children.length = ((activeMutRows mutRows)[idx]).mutCalls.length := by
          simpa using congrArg List.length hmatch
        have h2 : ((activeMutRows mutRows)[idx]).mutCalls =
            activeEventCallClaims p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events) := by
          rw [Telescoping.ActiveMutRow.mutCalls, hrowSteps,
            activeEventCallClaims_eq_steps _ _ (fun s hs => (hcallTim s hs).1)]
        rw [h1, h2, activeEventCallClaims_length_eq_filter _ _ (fun s hs => (hcallTim s hs).1)]
      have hperm := walkActiveEventPairsWith_perm p.2.assignment
        (MutEvent.activeEvents p.2.assignment p.1.events)
        hlenCalls (fun c hc k => (hchildRec c hc k).2.2.1) (start + 1)
      have hheadMap :
          ((MutEvent.activeEvents p.2.assignment p.1.events).filterMap
            fun | .ram op => some ((op.eval p.2.assignment).toFieldTuple) | .call _ => none) =
          (p.1.activeRamOps p.2).map (fun op => (op.eval p.2.assignment).toFieldTuple) := by
        have hcomp :
            (MutEvent.activeEvents p.2.assignment p.1.events).filterMap
              (fun | .ram op => some ((op.eval p.2.assignment).toFieldTuple) | .call _ => none) =
            ((MutEvent.activeEvents p.2.assignment p.1.events).filterMap
              (fun | .ram op => some op | .call _ => none)).map
              (fun op => (op.eval p.2.assignment).toFieldTuple) := by
          induction (MutEvent.activeEvents p.2.assignment p.1.events) with
          | nil => rfl
          | cons ev rest ih => cases ev <;> simp [ih]
        rw [hcomp, hramFilter]
        rfl
      have horig := walkActiveEventPairsWith_mem_origin p.2.assignment
        (MutEvent.activeEvents p.2.assignment p.1.events)
        hpMem rfl (fun op hop => by
          change op ∈ MutEvent.activeRamOps p.2.assignment p.1.events
          rw [← hramFilter]
          exact List.mem_filterMap.mpr ⟨.ram op, hop, rfl⟩)
        (fun c hc k pair hp => (hchildRec c hc k).2.2.2 pair hp) (start + 1)
      simp only [walkTreeRamEventPairs_node, Telescoping.MutTree.walkTree_node,
        Telescoping.MutTree.indices_node, List.flatMap_cons, List.flatMap_assoc]
      refine ⟨?_, ?_, ?_, horig⟩
      · rw [hrowSteps]; exact hlock.1
      · rw [hrowSteps]; exact hlock.2
      · simpa [p, hheadMap] using hperm
termination_by t

/-- Count of `.call` entries in a list of `ActiveEvent`s. -/
def countActiveCalls (evs : List (ActiveEvent F)) : Nat :=
  (evs.filter fun | .call _ => true | .ram _ => false).length

@[simp] theorem countActiveCalls_nil : countActiveCalls ([] : List (ActiveEvent F)) = 0 := rfl

theorem countActiveCalls_append (e₁ e₂ : List (ActiveEvent F)) :
    countActiveCalls (e₁ ++ e₂) = countActiveCalls e₁ + countActiveCalls e₂ := by
  simp [countActiveCalls, List.filter_append]

/-- Splitting `walkActiveEventsWith` across appended active event lists `e₁ ++ e₂`. -/
theorem walkActiveEventsWith_append [Field F] (a : Var → F)
    (e₁ e₂ : List (ActiveEvent F))
    (children : List (Nat → Nat × List (OfflineRam.RamEvent F)))
    (hlen : countActiveCalls e₁ ≤ children.length) (cur : Nat) :
    let k := countActiveCalls e₁
    let r₁ := walkActiveEventsWith a e₁ (children.take k) cur
    let r₂ := walkActiveEventsWith a e₂ (children.drop k) r₁.1
    walkActiveEventsWith a (e₁ ++ e₂) children cur = (r₂.1, r₁.2 ++ r₂.2) := by
  induction e₁ generalizing children cur with
  | nil => simp [walkActiveEventsWith]
  | cons ev rest ih =>
      cases ev with
      | ram op =>
          have hle : countActiveCalls rest ≤ children.length := by
            simpa [countActiveCalls] using hlen
          have hsub := ih children hle (cur + 1)
          simp only [List.cons_append, walkActiveEventsWith, countActiveCalls,
            List.filter_cons, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
          rw [hsub]
      | call send =>
          cases children with
          | nil =>
              simp [countActiveCalls] at hlen
          | cons f fs =>
              have hle : countActiveCalls rest ≤ fs.length := by
                simp only [countActiveCalls, List.filter_cons, ↓reduceIte,
                  List.length_cons] at hlen ⊢
                omega
              have hsub := ih fs hle (f cur).1
              have hk : countActiveCalls (ActiveEvent.call send :: rest) =
                  countActiveCalls rest + 1 := by
                simp [countActiveCalls]
              simp only [List.cons_append, walkActiveEventsWith, hk,
                List.take_succ_cons, List.drop_succ_cons]
              rw [hsub]
              simp [List.append_assoc]

/-! ## 3. Tree-Free Unordered RAM Bus Ledgers and Permutation Bridge -/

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
  have heq := (compile_mutable_validTiming compiled hmem hmut hsat).2.2.2
  simp [MutChip.activeRamOps, heq]

/-- Net integer allocation-bus ledger on unordered `mutRows`. -/
noncomputable def rawAllocLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) :
    OfflineRam.AllocTuple F →₀ ℤ :=
  OfflineRam.allocPushLedger allocs -
  ((activeRamOpsEval mutRows).map fun ev =>
    if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum

/-- Exact integer allocation-bus balance on unordered `mutRows`. -/
def rawAllocBalance [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) : Prop :=
  rawAllocLedger mutRows allocs = 0

/-- Field-valued allocation-bus ledger on unordered `mutRows`. -/
noncomputable def rawAllocFieldLedger [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (allocs : List (OfflineRam.AllocEntry F)) :
    OfflineRam.AllocTuple F →₀ F :=
  (allocs.map fun a => Finsupp.single (a.width, a.addr) (1 : F)).sum -
  ((activeRamOpsEval mutRows).map fun ev =>
    if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : F) else 0).sum

/-- Net integer RAM-bus ledger on unordered `mutRows` using each op's field `curTs`. -/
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

/-- Exact integer RAM-bus balance on unordered `mutRows`. -/
def rawRamBalance [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) (finals : List (OfflineRam.FinalEntry F)) : Prop :=
  rawRamLedger mutRows finals = 0

/-- Field-valued RAM-bus ledger on unordered `mutRows`. -/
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

/-- Lift a zero field-valued unordered allocation ledger to exact integer balance under `SmallCast`. -/
theorem rawAllocBalance_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)} {allocs : List (OfflineRam.AllocEntry F)}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hAllocs : allocs.length < bound)
    (hOps : (activeRamOpsEval mutRows).length < bound)
    (hField : rawAllocFieldLedger mutRows allocs = 0) :
    rawAllocBalance mutRows allocs := by
  ext t
  have hcast : ((rawAllocLedger mutRows allocs t : ℤ) : F) = 0 := by
    have h1 : rawAllocFieldLedger mutRows allocs t = ((rawAllocLedger mutRows allocs t : ℤ) : F) := by
      simp only [rawAllocFieldLedger, rawAllocLedger, OfflineRam.allocPushLedger,
        Finsupp.sub_apply, Int.cast_sub]
      rw [single_field_sum_apply allocs, single_ite_field_sum_apply (activeRamOpsEval mutRows)]
    rw [← h1, hField]; rfl
  have hpush : OfflineRam.allocPushLedger allocs t ≤ allocs.length := by
    rw [OfflineRam.allocPushLedger_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpush_nn : 0 ≤ OfflineRam.allocPushLedger allocs t := by
    rw [OfflineRam.allocPushLedger_apply]; exact Int.natCast_nonneg _
  have hpull : ((activeRamOpsEval mutRows).map fun ev =>
      if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum t ≤
      (activeRamOpsEval mutRows).length := by
    rw [single_ite_int_sum_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpull_nn : 0 ≤ ((activeRamOpsEval mutRows).map fun ev =>
      if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum t := by
    rw [single_ite_int_sum_apply]; exact Int.natCast_nonneg _
  have habs : (rawAllocLedger mutRows allocs t).natAbs < bound := by
    have hdef : rawAllocLedger mutRows allocs t =
        OfflineRam.allocPushLedger allocs t -
        ((activeRamOpsEval mutRows).map fun ev =>
          if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum t := rfl
    omega
  exact OfflineRam.smallCast_int_eq_zero small habs hcast

/-- Lift a zero field-valued unordered RAM ledger to exact integer balance under `SmallCast`. -/
theorem rawRamBalance_of_field_ledger [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)} {finals : List (OfflineRam.FinalEntry F)}
    {bound : Nat} (small : OfflineRam.SmallCast F bound)
    (hLen : (activeRamOpsEval mutRows).length + finals.length < bound)
    (hField : rawRamFieldLedger mutRows finals = 0) :
    rawRamBalance mutRows finals := by
  ext t
  have hcast : ((rawRamLedger mutRows finals t : ℤ) : F) = 0 := by
    have h1 : rawRamFieldLedger mutRows finals t = ((rawRamLedger mutRows finals t : ℤ) : F) := by
      simp only [rawRamFieldLedger, rawRamLedger, OfflineRam.ramFinalPullLedger,
        Finsupp.sub_apply, Int.cast_sub]
      rw [single_field_sum_apply (activeRamOpsEval mutRows),
        single_ite_field_sum_apply (activeRamOpsEval mutRows),
        single_field_sum_apply finals]
    rw [← h1, hField]; rfl
  have hpush : ((activeRamOpsEval mutRows).map fun ev =>
      Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum t ≤
      (activeRamOpsEval mutRows).length := by
    rw [single_int_sum_apply]; exact Int.ofNat_le.mpr List.countP_le_length
  have hpush_nn : 0 ≤ ((activeRamOpsEval mutRows).map fun ev =>
      Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum t := by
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
  have habs : (rawRamLedger mutRows finals t).natAbs < bound := by
    have hdef : rawRamLedger mutRows finals t =
        ((activeRamOpsEval mutRows).map fun ev =>
          Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum t -
        ((activeRamOpsEval mutRows).map fun ev =>
          if ev.kind ≠ .alloc then
            Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : ℤ)
          else 0).sum t -
        OfflineRam.ramFinalPullLedger finals t := rfl
    omega
  exact OfflineRam.smallCast_int_eq_zero small habs hcast

private theorem perm_flatMap_fin {α β : Type*} (f : α → List β) {xs ys : List α}
    (h : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem finRange_flatMap_mutRows [Field F] [DecidableEq F]
    (mutRows : List (MutChip F × Row F)) :
    ((List.finRange (activeMutRows mutRows).length).flatMap fun i =>
      let p := mutRows[i.val]'(by simpa using i.isLt)
      (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple) =
    (activeRamOpsEval mutRows).map RamOpEval.toFieldTuple := by
  have hmapFin :
      (List.finRange (activeMutRows mutRows).length).map
        (fun i => mutRows[i.val]'(by simpa using i.isLt)) = mutRows := by
    apply List.ext_getElem (by simp)
    intro k hk _
    simp
  have h1 :
      ((List.finRange (activeMutRows mutRows).length).flatMap fun i =>
        let p := mutRows[i.val]'(by simpa using i.isLt)
        (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple) =
      ((List.finRange (activeMutRows mutRows).length).map
        (fun i => mutRows[i.val]'(by simpa using i.isLt))).flatMap fun p =>
        (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple := by
    rw [List.flatMap_map]
  rw [h1, hmapFin, activeRamOpsEval, List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  simp [List.map_map, Function.comp_def]

/-- Permutation bridge between chronological `treeRamEvents` (with natural timestamps cast to `F`)
and unordered `activeRamOpsEval mutRows`. -/
theorem treeRamEvents_perm_raw [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)}
    {root : Telescoping.CallClaim (MutCallPayload F) F}
    {t : Telescoping.MutTree (activeMutRows mutRows)}
    (hwfRows : ∀ p ∈ mutRows, p.1.wellFormed = true)
    (htWf : t.WellFormed)
    (hrootClaim : ((activeMutRows mutRows)[t.rootIdx]).claim = root)
    (hpermIdx : t.indices.Perm (List.finRange (activeMutRows mutRows).length))
    (htiming : ∀ r ∈ activeMutRows mutRows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ ((activeMutRows mutRows).map (·.ownTicks)).sum → (k : F) ≠ 0)
    (hrootZero : root.tIn = 0) :
    ((treeRamEvents mutRows t).map offlineEventToFieldTuple).Perm
      ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple) := by
  obtain ⟨_, hticksEq, hpermPairs, _⟩ := walkTreeRamEventPairs_spec hwfRows t htWf 0
  have hfst := (walkTreeRamEventPairs_fst mutRows t 0).2
  have hnat := Telescoping.tree_nat_timestamps htWf hrootClaim hpermIdx htiming hchar hrootZero
  have hticksSpec : ∀ p ∈ Telescoping.treeRamTimestamps t 0, p.2 = (p.1 : F) :=
    fun p hp => (hnat.2.1 p hp).1
  have hmapEq : (treeRamEvents mutRows t).map offlineEventToFieldTuple =
      (walkTreeRamEventPairs mutRows t 0).2.map RamEventPair.toRawTuple := by
    unfold treeRamEvents
    rw [← hfst, List.map_map]
    apply List.map_congr_left
    intro pair hpair
    have hmemTick : (pair.1.curTs, pair.2) ∈ Telescoping.treeRamTimestamps t 0 := by
      unfold Telescoping.treeRamTimestamps
      rw [← hticksEq]
      exact List.mem_map.mpr ⟨pair, hpair, rfl⟩
    have htsEq : pair.2 = (pair.1.curTs : F) := hticksSpec _ hmemTick
    simp [offlineEventToFieldTuple, RamEventPair.toRawTuple, htsEq]
  rw [hmapEq]
  have hflatPerm := perm_flatMap_fin
    (fun i : Fin (activeMutRows mutRows).length =>
      let p := mutRows[i.val]'(by simpa using i.isLt)
      (p.1.activeRamOps p.2).map fun op => (op.eval p.2.assignment).toFieldTuple) hpermIdx
  exact hpermPairs.trans (finRange_flatMap_mutRows mutRows ▸ hflatPerm)

/-- Under `treeRamEvents_perm_raw`, unordered `rawAllocBalance` and chronological
`OfflineRam.allocBalance` are equivalent. -/
theorem allocBalance_tree_iff_raw [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)} {allocs : List (OfflineRam.AllocEntry F)}
    {t : Telescoping.MutTree (activeMutRows mutRows)}
    (hperm : ((treeRamEvents mutRows t).map offlineEventToFieldTuple).Perm
      ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple)) :
    OfflineRam.allocBalance (treeRamEvents mutRows t) allocs ↔ rawAllocBalance mutRows allocs := by
  have hpull : OfflineRam.allocPullLedger (treeRamEvents mutRows t) =
      ((activeRamOpsEval mutRows).map fun ev =>
        if ev.kind = .alloc then Finsupp.single (ev.width, ev.address) (1 : ℤ) else 0).sum := by
    ext x
    rw [OfflineRam.allocPullLedger_apply, single_ite_int_sum_apply]
    have hc1 : (treeRamEvents mutRows t).countP (fun e => decide (e.kind = .alloc ∧ (e.width, e.addr) = x)) =
        ((treeRamEvents mutRows t).map offlineEventToFieldTuple).countP
          (fun u => decide (u.2.2.1 = .alloc ∧ (u.1, u.2.1) = x)) := by
      rw [List.countP_map]; rfl
    have hc2 : (activeRamOpsEval mutRows).countP (fun ev => decide (ev.kind = .alloc ∧ (ev.width, ev.address) = x)) =
        ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple).countP
          (fun u => decide (u.2.2.1 = .alloc ∧ (u.1, u.2.1) = x)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro ev _
      simp only [Function.comp_def, RamOpEval.toFieldTuple, RamOpKind.toOffline_eq_alloc]
    rw [hc1, hc2, hperm.countP_eq]
  simp [OfflineRam.allocBalance, OfflineRam.allocLedger, rawAllocBalance, rawAllocLedger, hpull]

/-- Under `treeRamEvents_perm_raw`, unordered `rawRamBalance` and chronological
`OfflineRam.ramBalance` are equivalent. -/
theorem ramBalance_tree_iff_raw [Field F] [DecidableEq F]
    {mutRows : List (MutChip F × Row F)} {finals : List (OfflineRam.FinalEntry F)}
    {t : Telescoping.MutTree (activeMutRows mutRows)}
    (hperm : ((treeRamEvents mutRows t).map offlineEventToFieldTuple).Perm
      ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple)) :
    OfflineRam.ramBalance (treeRamEvents mutRows t) finals ↔ rawRamBalance mutRows finals := by
  have hpush : OfflineRam.ramPushLedger (treeRamEvents mutRows t) =
      ((activeRamOpsEval mutRows).map fun ev =>
        Finsupp.single (ev.width, ev.address, ev.curTs, ev.newValue.words) (1 : ℤ)).sum := by
    ext x
    rw [OfflineRam.ramPushLedger_apply, single_int_sum_apply]
    have hc1 : (treeRamEvents mutRows t).countP
        (fun e => decide ((e.width, e.addr, (e.curTs : F), e.newVal) = x)) =
        ((treeRamEvents mutRows t).map offlineEventToFieldTuple).countP
          (fun u => decide ((u.1, u.2.1, u.2.2.2.2.1, u.2.2.2.2.2.2) = x)) := by
      rw [List.countP_map]; rfl
    have hc2 : (activeRamOpsEval mutRows).countP
        (fun ev => decide ((ev.width, ev.address, ev.curTs, ev.newValue.words) = x)) =
        ((activeRamOpsEval mutRows).map RamOpEval.toFieldTuple).countP
          (fun u => decide ((u.1, u.2.1, u.2.2.2.2.1, u.2.2.2.2.2.2) = x)) := by
      rw [List.countP_map]; rfl
    rw [hc1, hc2, hperm.countP_eq]
  have hepull : OfflineRam.ramEventPullLedger (treeRamEvents mutRows t) =
      ((activeRamOpsEval mutRows).map fun ev =>
        if ev.kind ≠ .alloc then
          Finsupp.single (ev.width, ev.address, ev.prevTs, ev.oldValue.words) (1 : ℤ)
        else 0).sum := by
    ext x
    rw [OfflineRam.ramEventPullLedger_apply, single_ite_int_sum_apply]
    have hc1 : (treeRamEvents mutRows t).countP
        (fun e => decide (e.kind ≠ .alloc ∧ (e.width, e.addr, e.prevTs, e.oldVal) = x)) =
        ((treeRamEvents mutRows t).map offlineEventToFieldTuple).countP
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
    rw [hc1, hc2, hperm.countP_eq]
  simp [OfflineRam.ramBalance, OfflineRam.ramLedger, rawRamBalance, rawRamLedger, hpush, hepull]

/-! ## 4. Pure Derivation (`PureDerives`), `AcceptedMutTrace`, and `acceptedMutTrace_tree_and_ram` -/

/-- Finite closed derivation of a pure call claim over pure chips (`isMutable = false`,
covering both memoized and `noMemoize` chips) and precommitted `MapClaim`s. -/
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

/-- Complete accepted trace of a compiled `MutSystem` for a mutable root claim `root`. -/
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
  mutCallBal : Telescoping.MutCallBalanced (activeMutRows mutRows) rootClaim
  allocs : List (OfflineRam.AllocEntry F)
  allocsValid : OfflineRam.AllocTableValid allocs
  finals : List (OfflineRam.FinalEntry F)
  allocBal : rawAllocBalance mutRows allocs
  ramBal : rawRamBalance mutRows finals

/-- Active mutable rows of an `AcceptedMutTrace` projected for `Telescoping`. -/
abbrev AcceptedMutTrace.activeRows [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) :
    List (Telescoping.ActiveMutRow (MutCallPayload F) F) :=
  activeMutRows trace.mutRows

/-- Total own ticks across all active mutable rows in `trace`. -/
def AcceptedMutTrace.totalOwnTicks [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) : Nat :=
  (trace.activeRows.map (·.ownTicks)).sum

/-- Every timestamp range check in every active mutable row of `trace` is valid. -/
theorem AcceptedMutTrace.tsChecksValid [Field F] [DecidableEq F]
    {system : MutSystem F} {root : MutMessage F}
    (trace : AcceptedMutTrace system root) :
    ∀ p ∈ trace.mutRows, ∀ chk ∈ p.1.tsChecks, chk.Valid p.2.assignment :=
  fun p hp => (trace.mutRowsValid p hp).2.2.2.2.2.2

/-- Construct an `AcceptedMutTrace` directly from zero field-valued bus ledgers
(mutable call ledger, unordered allocation ledger, and unordered RAM ledger)
under a `SmallCast` characteristic bound. -/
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
    (hCallBound : max (activeMutRows mutRows).length
      (1 + ((activeMutRows mutRows).flatMap (·.mutCalls)).length) < bound)
    (hAllocBound : allocs.length < bound)
    (hRamBound : (activeRamOpsEval mutRows).length + finals.length < bound)
    (hMutCallField :
      Telescoping.provideLedger (activeMutRows mutRows) -
        Telescoping.demandLedger (activeMutRows mutRows) rootClaim = 0)
    (hAllocField : rawAllocFieldLedger mutRows allocs = 0)
    (hRamField : rawRamFieldLedger mutRows finals = 0) :
    AcceptedMutTrace system root :=
  { rom, romValid, mutRows, mutRowsValid, pureValid, rootClaim, rootClaimEq, rootTInZero
    mutCallBal := Telescoping.mutCallBalanced_of_field_ledger_of_smallCast hMutCallField
      (fun k hkpos hkle hzero => by
        have hk : k < bound := Nat.lt_of_le_of_lt hkle hCallBound
        have := small k hk hzero
        omega)
    allocs, allocsValid, finals
    allocBal := rawAllocBalance_of_field_ledger small hAllocBound (by omega) hAllocField
    ramBal := rawRamBalance_of_field_ledger small hRamBound hRamField }

/-- Core bridge lemma (`acceptedMutTrace_tree_and_ram`):
Composes `compile_mutable_validTiming` + `Telescoping.rooted_tree_unique` +
`Telescoping.tree_nat_timestamps` + `TsRangeCheck.valid_implies_diff_bound` +
`OfflineRam.ram_replay_sound` to show that every `AcceptedMutTrace` meeting
`SmallCast F (trace.totalOwnTicks + 2 ^ 48)` determines a unique complete finite
`MutTree` visiting every active mutable row exactly once, whose chronological
`treeRamEvents` have strictly increasing timestamps in `[1, trace.totalOwnTicks)`
and replay cleanly from the empty store. -/
theorem acceptedMutTrace_tree_and_ram [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {root : MutMessage F} (trace : AcceptedMutTrace system root)
    (hSmall : OfflineRam.SmallCast F (trace.totalOwnTicks + 2 ^ 48)) :
    ∃! t : Telescoping.MutTree trace.activeRows,
      t.WellFormed ∧
      (trace.activeRows[t.rootIdx]).claim = trace.rootClaim ∧
      t.indices.Perm (List.finRange trace.activeRows.length) ∧
      (treeRamEvents trace.mutRows t).Pairwise (fun a b => a.curTs < b.curTs) ∧
      (∀ e ∈ treeRamEvents trace.mutRows t, 1 ≤ e.curTs ∧ e.curTs < trace.totalOwnTicks) ∧
      (∃ finalState, OfflineRam.replay (fun _ => none) (treeRamEvents trace.mutRows t) =
        some finalState) := by
  have hwfRows : ∀ p ∈ trace.mutRows, p.1.wellFormed = true :=
    fun p hp => (trace.mutRowsValid p hp).2.2.1
  have htiming : ∀ r ∈ trace.activeRows, r.ValidTiming := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hmem, hmut, hval⟩ := trace.mutRowsValid p hp
    exact (compile_mutable_validTiming compiled hmem hmut hval.2.2.1).1
  have hchar : ∀ k : Nat, 0 < k → k ≤ trace.totalOwnTicks → (k : F) ≠ 0 := by
    intro k hkpos hkle hzero
    have hklt : k < trace.totalOwnTicks + 2 ^ 48 := by omega
    have := hSmall k hklt hzero
    omega
  obtain ⟨t, ⟨htWf, hrootClaim, hpermIdx⟩, huniq⟩ :=
    Telescoping.rooted_tree_unique trace.mutCallBal htiming hchar
  have hnat := Telescoping.tree_nat_timestamps htWf hrootClaim hpermIdx htiming hchar
    trace.rootTInZero
  obtain ⟨_, hticksEq, _, horig⟩ := walkTreeRamEventPairs_spec hwfRows t htWf 0
  have hfst := (walkTreeRamEventPairs_fst trace.mutRows t 0).2
  have hcurTsMap : (treeRamEvents trace.mutRows t).map (·.curTs) =
      (Telescoping.treeRamTimestamps t 0).map Prod.fst := by
    unfold treeRamEvents Telescoping.treeRamTimestamps
    rw [← hfst, ← hticksEq, List.map_map, List.map_map]
    rfl
  have hSorted : (treeRamEvents trace.mutRows t).Pairwise (fun a b => a.curTs < b.curTs) := by
    have hpw : ((treeRamEvents trace.mutRows t).map (·.curTs)).Pairwise (· < ·) := by
      rw [hcurTsMap]; exact hnat.2.2.2.1
    exact List.pairwise_map.mp hpw
  have hEventBounds : ∀ e ∈ treeRamEvents trace.mutRows t,
      1 ≤ e.curTs ∧ e.curTs < trace.totalOwnTicks := by
    intro e he
    unfold treeRamEvents at he
    rw [← hfst] at he
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp he
    have hmemTick : (pair.1.curTs, pair.2) ∈ Telescoping.treeRamTimestamps t 0 := by
      unfold Telescoping.treeRamTimestamps
      rw [← hticksEq]
      exact List.mem_map.mpr ⟨pair, hpair, rfl⟩
    have hspec := hnat.2.1 _ hmemTick
    exact ⟨hspec.2.1, hspec.2.2⟩
  have hEvMeta : ∀ e ∈ treeRamEvents trace.mutRows t,
      (e.kind = .read → e.newVal = e.oldVal) ∧
      e.newVal.length = e.width ∧
      OfflineRam.TsRangeBound F 48 e := by
    intro e he
    unfold treeRamEvents at he
    rw [← hfst] at he
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp he
    obtain ⟨q, hqMem, op, hopActive, hpairEq⟩ := horig pair hpair
    obtain ⟨hmemChip, hmutChip, hvalChip⟩ := trace.mutRowsValid q hqMem
    have hramFilter := (compile_mutable_validTiming compiled hmemChip hmutChip hvalChip.2.2.1).2.2.2
    have hopInFilter : op ∈ q.1.ramOps.filter (fun o => decide (o.enable.denote q.2.assignment = 1)) := by
      simpa [MutChip.activeRamOps, ← hramFilter] using hopActive
    obtain ⟨hopInChip, hopEn⟩ := List.mem_filter.mp hopInFilter
    have hopEn1 : op.enable.denote q.2.assignment = 1 := of_decide_eq_true hopEn
    obtain ⟨hwidOp, hreadOp, htsOp⟩ := compile_ramOps_props compiled hmemChip op hopInChip
    have hmemTick : (pair.1.curTs, pair.2) ∈ Telescoping.treeRamTimestamps t 0 := by
      unfold Telescoping.treeRamTimestamps
      rw [← hticksEq]
      exact List.mem_map.mpr ⟨pair, hpair, rfl⟩
    have htsCast : pair.2 = (pair.1.curTs : F) := (hnat.2.1 _ hmemTick).1
    have hpair1 : pair.1 = op.toOfflineEvent q.2.assignment pair.1.curTs :=
      congrArg Prod.fst hpairEq
    have hpair2 : pair.2 = op.curTs.denote q.2.assignment :=
      congrArg Prod.snd hpairEq
    have hcurCast : op.curTs.denote q.2.assignment = (pair.1.curTs : F) :=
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
      have hchkValid := hvalChip.2.2.2.2 chk hchkMem
      have hchkEn1 : chk.enable.denote q.2.assignment = 1 := by rwa [hchkEn]
      obtain ⟨d, hd, hdiff⟩ := TsRangeCheck.valid_implies_diff_bound hchkValid hchkEn1 hchkLen
      rw [hchkCur, hchkPrev, hcurCast] at hdiff
      exact ⟨d, hd, hdiff⟩
  have hpermRaw := treeRamEvents_perm_raw hwfRows htWf hrootClaim hpermIdx htiming hchar
    trace.rootTInZero
  have hAllocBal : OfflineRam.allocBalance (treeRamEvents trace.mutRows t) trace.allocs :=
    (allocBalance_tree_iff_raw hpermRaw).mpr trace.allocBal
  have hRamBal : OfflineRam.ramBalance (treeRamEvents trace.mutRows t) trace.finals :=
    (ramBalance_tree_iff_raw hpermRaw).mpr trace.ramBal
  have hReplay := OfflineRam.ram_replay_sound (T_max := trace.totalOwnTicks) (K := 48)
    hSorted (fun e he => (hEventBounds e he).2)
    (fun e he => (hEvMeta e he).1) (fun e he => (hEvMeta e he).2.1)
    trace.allocsValid hAllocBal hRamBal
    (fun e he => (hEvMeta e he).2.2) hSmall
  refine ⟨t, ⟨htWf, hrootClaim, hpermIdx, hSorted, hEventBounds, hReplay⟩, ?_⟩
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

/-- Semantic oracle for a single mutable child subtree matched to a call site. -/
structure ChildCallEntry [Field F] [DecidableEq F] (program : MutProgram F) (rom : MutROM F) where
  claim : Telescoping.CallClaim (MutCallPayload F) F
  walk : Nat → Nat × List (OfflineRam.RamEvent F)
  sound : ∀ (start : Nat) (rmap rmap' : OfflineRam.RamMap F)
      (heap : MutHeap F) (ram : MutRam F) (wr : List (F × MutValue F))
      (wArgs : List (MutValue F)) (wRes : MutValue F) (sArgs : List (MutSourceValue F)),
      OfflineRam.replay rmap (walk start).2 = some rmap' →
      WidthRamSync program.enums rom heap ram wr →
      RamMapSync program.enums rmap wr →
      Compiler.DecodesValues program.enums claim.msg.2.1 wArgs →
      claim.msg.2.2.decode program.enums = some wRes →
      List.Forall₂ (Represents rom heap (ramSchema wr)) sArgs wArgs →
      ∃ sRes heap' ram' wr',
        EvalFn program claim.msg.1 sArgs (heap, ram) sRes (heap', ram') ∧
        heap <+: heap' ∧
        ramSchema wr <+: ramSchema wr' ∧
        WidthRamSync program.enums rom heap' ram' wr' ∧
        RamMapSync program.enums rmap' wr' ∧
        Represents rom heap' (ramSchema wr') sRes wRes

/-- Single-row soundness bundle on a compiler `BuildState` using width-partitioned `PureSendSoundWidth`. -/
structure WidthBuildSound [Field F] [DecidableEq F] (program : MutProgram F)
    (rom : MutWireROM F) (a : Var → F) (state : Compiler.BuildState F) : Prop where
  constraints : Satisfies state.constraints.toList a
  memory : ∀ m ∈ state.memory.toList, m.Valid rom a
  pureCalls : ∀ s ∈ state.sends.toList, PureSendSoundWidth program (rom.decode program.enums) a s

theorem WidthBuildSound.of_mono [Field F] [DecidableEq F] {program : MutProgram F}
    {rom : MutWireROM F} {a : Var → F} {s₁ s₂ : Compiler.BuildState F}
    (hm : Compiler.StateMono s₁ s₂) (h : WidthBuildSound program rom a s₂) :
    WidthBuildSound program rom a s₁ :=
  ⟨hm.satisfies h.constraints,
   fun m hmem => h.memory m (hm.memory.subset hmem),
   fun s hs => h.pureCalls s (hm.sends.subset hs)⟩

/-- Split child call entries and `OfflineRam.replay` cleanly across `e₁ ++ e₂`. -/
private theorem split_activeEvents_replay [Field F] [DecidableEq F]
    {program : MutProgram F} {rom : MutROM F} {a : Var → F}
    {e₁ e₂ : List (ActiveEvent F)}
    {childSpecs : List (ChildCallEntry program rom)}
    {cur : Nat} {rmap rmap' : OfflineRam.RamMap F}
    (hclaims : childSpecs.map (·.claim) = activeEventCallClaims a (e₁ ++ e₂))
    (htim : ∀ s, ActiveEvent.call s ∈ e₁ ++ e₂ → s.timing.isSome = true)
    (hrep : OfflineRam.replay rmap
      (walkActiveEventsWith a (e₁ ++ e₂) (childSpecs.map (·.walk)) cur).2 = some rmap') :
    let k := countActiveCalls e₁
    let c₁ := childSpecs.take k
    let c₂ := childSpecs.drop k
    let midCur := (walkActiveEventsWith a e₁ (c₁.map (·.walk)) cur).1
    c₁.map (·.claim) = activeEventCallClaims a e₁ ∧
    c₂.map (·.claim) = activeEventCallClaims a e₂ ∧
    (∀ s, ActiveEvent.call s ∈ e₁ → s.timing.isSome = true) ∧
    (∀ s, ActiveEvent.call s ∈ e₂ → s.timing.isSome = true) ∧
    ∃ rmapMid,
      OfflineRam.replay rmap (walkActiveEventsWith a e₁ (c₁.map (·.walk)) cur).2 = some rmapMid ∧
      OfflineRam.replay rmapMid (walkActiveEventsWith a e₂ (c₂.map (·.walk)) midCur).2 = some rmap' := by
  have htim₁ : ∀ s, ActiveEvent.call s ∈ e₁ → s.timing.isSome = true :=
    fun s hs => htim s (List.mem_append_left _ hs)
  have htim₂ : ∀ s, ActiveEvent.call s ∈ e₂ → s.timing.isSome = true :=
    fun s hs => htim s (List.mem_append_right _ hs)
  have hkEq : countActiveCalls e₁ = (activeEventCallClaims a e₁).length :=
    (activeEventCallClaims_length_eq_filter a e₁ htim₁).symm
  rw [activeEventCallClaims_append] at hclaims
  have htake : (childSpecs.take (countActiveCalls e₁)).map (·.claim) =
      activeEventCallClaims a e₁ := by
    rw [List.map_take, hclaims, hkEq, List.take_left]
  have hdrop : (childSpecs.drop (countActiveCalls e₁)).map (·.claim) =
      activeEventCallClaims a e₂ := by
    rw [List.map_drop, hclaims, hkEq, List.drop_left]
  have hle : countActiveCalls e₁ ≤ (childSpecs.map (·.walk)).length := by
    have hlenAll : childSpecs.length =
        (activeEventCallClaims a e₁).length + (activeEventCallClaims a e₂).length := by
      simpa using congrArg List.length hclaims
    rw [List.length_map, hlenAll, hkEq]
    omega
  have hwalk := walkActiveEventsWith_append a e₁ e₂ (childSpecs.map (·.walk)) hle cur
  rw [hwalk] at hrep
  have hmapTake : (childSpecs.map (·.walk)).take (countActiveCalls e₁) =
      (childSpecs.take (countActiveCalls e₁)).map (·.walk) := List.map_take.symm
  have hmapDrop : (childSpecs.map (·.walk)).drop (countActiveCalls e₁) =
      (childSpecs.drop (countActiveCalls e₁)).map (·.walk) := List.map_drop.symm
  simp only [hmapTake, hmapDrop] at hrep
  obtain ⟨rmapMid, hr1, hr2⟩ := offlineReplay_append hrep
  exact ⟨htake, hdrop, htim₁, htim₂, rmapMid, hr1, hr2⟩

private theorem split_activeEvents_pure_or_mut [Field F] [DecidableEq F]
    {program : MutProgram F} {rom : MutROM F} {a : Var → F}
    {isMutable : Bool} {e₁ e₂ : List (ActiveEvent F)}
    {childSpecs : List (ChildCallEntry program rom)}
    {cur : Nat} {rmap rmap' : OfflineRam.RamMap F}
    (hclaims : childSpecs.map (·.claim) = activeEventCallClaims a (e₁ ++ e₂))
    (htim : ∀ s, ActiveEvent.call s ∈ e₁ ++ e₂ → s.timing.isSome = true)
    (hrep : isMutable = true → OfflineRam.replay rmap
      (walkActiveEventsWith a (e₁ ++ e₂) (childSpecs.map (·.walk)) cur).2 = some rmap') :
    let k := countActiveCalls e₁
    let c₁ := childSpecs.take k
    let c₂ := childSpecs.drop k
    let midCur := (walkActiveEventsWith a e₁ (c₁.map (·.walk)) cur).1
    c₁.map (·.claim) = activeEventCallClaims a e₁ ∧
    c₂.map (·.claim) = activeEventCallClaims a e₂ ∧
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
      have hkEq : countActiveCalls e₁ = (activeEventCallClaims a e₁).length :=
        (activeEventCallClaims_length_eq_filter a e₁ htim₁).symm
      rw [activeEventCallClaims_append] at hclaims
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
      {childSpecs : List (ChildCallEntry program (rom.decode program.enums))},
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    WidthRamSync program.enums (rom.decode program.enums) heap ram wr →
    (isMutable = true → RamMapSync program.enums rmap wr) →
    childSpecs.map (·.claim) = activeEventCallClaims a (MutEvent.activeEvents a res.events) →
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
      {childSpecs : List (ChildCallEntry program (rom.decode program.enums))},
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    WidthRamSync program.enums (rom.decode program.enums) heap ram wr →
    (isMutable = true → RamMapSync program.enums rmap wr) →
    childSpecs.map (·.claim) = activeEventCallClaims a (MutEvent.activeEvents a evs) →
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
      {childSpecs : List (ChildCallEntry program (rom.decode program.enums))},
    Represents (rom.decode program.enums) heap (ramSchema wr) sScrut wScrut →
    ∀ {sLocals : MutEnvironment F Nat} {wLocals : MutEnvironment F},
    Compiler.DecodesEnvironment program.enums (Compiler.localsEnvironment locals a) wLocals →
    RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals →
    WidthRamSync program.enums (rom.decode program.enums) heap ram wr →
    (isMutable = true → RamMapSync program.enums rmap wr) →
    childSpecs.map (·.claim) = activeEventCallClaims a (MutEvent.activeEventsArms a armInfo) →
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
      | field | ptr _ | mutPtr _ | «enum» _ => simp at r1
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
          ⟨[⟨.var addr, vRes.value, enable⟩], by simp⟩, List.prefix_refl _, List.prefix_refl _⟩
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
      | field | tuple _ | mutPtr _ | «enum» _ => simp at r1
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
            Compiler.prefix_push _ _, List.prefix_refl _⟩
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
                ((childSpecs.take (countActiveCalls (MutEvent.activeEvents a vRes.events))).map (·.walk))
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
        | field | tuple _ | ptr _ | «enum» _ => simp at r1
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
                      Compiler.prefix_push _ _, Compiler.prefix_push _ _⟩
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
                          ((childSpecs.take (countActiveCalls (MutEvent.activeEvents a evs))).map (·.walk))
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
        | field | tuple _ | ptr _ | «enum» _ => simp at r1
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
                        Compiler.prefix_push _ _, Compiler.prefix_push _ _⟩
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
                            ((childSpecs.take (countActiveCalls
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
                      | ptr _ e | mutPtr _ e => exact Empty.elim e
                      | tuple _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                  | ptr _ e | mutPtr _ e => exact Empty.elim e
                  | tuple xs =>
                      cases y with
                      | ptr _ e | mutPtr _ e => exact Empty.elim e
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
                      | ptr _ e | mutPtr _ e => exact Empty.elim e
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
                | ptr _ e | mutPtr _ e => exact Empty.elim e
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
      | field | tuple _ | mutPtr _ | «enum» _ => simp at r1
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
                | field | tuple _ | mutPtr _ | «enum» _ => simp at r2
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
                                      (.ptr hH1 hR1' ht1' hwt1 hC1) (.ptr hH2 hR2 ht2' hwt2 hC2)
  | mutPtrEq left right =>
      simp only [Compiler.lowerExpr] at compiled
      obtain ⟨lRes, s1, h1, r1⟩ := Compiler.bind_ok.mp compiled
      rcases lRes with ⟨⟨t1, ws1⟩, ts1, evs1⟩
      cases t1 with
      | field | tuple _ | ptr _ | «enum» _ => simp at r1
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
                | field | tuple _ | ptr _ | «enum» _ => simp at r2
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
                      List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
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
                  have hcc : send.callClaim? a =
                      some ⟨(name, argVals.map (MutWireValue.map (ArithExpr.denote a)), result.map a),
                        tArgs.denote a, a tAfter⟩ := rfl
                  simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                    List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte,
                    activeEventCallClaims, List.filterMap_cons, List.filterMap_nil] at hcCall
                  cases hdrop : childSpecs.drop (countActiveCalls (MutEvent.activeEvents a evsArgs)) with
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
                          (match send.callClaim? a with | none => [] | some b => [b]).length at hlen
                        rw [hcc] at hlen
                        exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
                      subst hrestNil
                      have hentryClaim : entry.claim =
                          ⟨(name, argVals.map (MutWireValue.map (ArithExpr.denote a)), result.map a),
                            tArgs.denote a, a tAfter⟩ := by
                        have h1' : [entry.claim] = Option.toList (send.callClaim? a) := hcCall
                        rw [hcc] at h1'
                        exact (List.cons.inj h1').1
                      simp only [MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
                        List.append_nil, MutEvent.activeEventsOf, hact, ↓reduceIte,
                        hdrop, List.map_cons, List.map_nil, walkActiveEventsWith,
                        List.append_nil] at hrCall
                      have hwRes' : (result.map a).decode program.enums = some wRes := by
                        simpa [Compiler.MutWireValue.map_map, Function.comp_def,
                          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using hwRes
                      have hdecArgs' : Compiler.DecodesValues program.enums entry.claim.msg.2.1 wArgs := by
                        rw [hentryClaim]; exact hdecArgs
                      have hwResEntry : entry.claim.msg.2.2.decode program.enums = some wRes := by
                        rw [hentryClaim]; exact hwRes'
                      obtain ⟨sRes, hOut, rOut, wrOut, hevalFn, hHp2, hSp2, hSy2, hMp2, hRepRes⟩ :=
                        entry.sound _ rmapMid rmap' hMid rMid wrMid wArgs wRes sArgs
                          hrCall hSy1 (hMp1 rfl) hdecArgs' hwResEntry hRepArgs
                      have hnameEq : entry.claim.msg.1 = name := by rw [hentryClaim]
                      rw [hnameEq] at hevalFn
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
                      List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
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
              (by simp [hScrutNil, activeEventCallClaims])
              (by simp [hScrutNil]) (fun h => by cases h)
          obtain ⟨binds, body, wOut, sOut, hOut, rOut, wrOut,
            hsel, hdecOut, hevalB, hHp2, hSp2, hSy2, _, hPu2, hRepOut⟩ :=
            ihArms (by simp at hsz; omega) h5 hs5Sound hact hsumEq hdecS hRepS hdecLoc
              (hrepLoc.mono hHp1 hSp1) hSy1
              (fun h => by cases h) (childSpecs := []) (rmap := rmap) (rmap' := rmap) (cur := 0)
              (by simp [hArmsNil, activeEventCallClaims])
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
    {rom : MutWireROM F} (hrom : rom.Valid) :
    ∀ n : Nat, LowerExprWidthP program rom n ∧ LowerArgsWidthP program rom n ∧
      LowerArmsWidthP program rom n
  | 0 => by
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ _ _ expr _ _ _ hsz; cases expr <;> simp at hsz
      · intro _ _ _ _ _ args _ _ _ _ _ hsz; cases args <;> simp at hsz
      · intro _ _ _ _ _ _ _ _ arms _ _ _ hsz; cases arms <;> simp at hsz
  | n + 1 =>
      let ⟨ihE, ihA, ihM⟩ := lowerWidth_aux hcheck htags hrom n
      ⟨lowerExpr_width_step hcheck htags hrom ihE ihA ihM,
       lowerArgs_width_step ihE ihA,
       lowerArms_width_step hcheck htags ihE ihM⟩

/-- Unified expression soundness interleaving `EvalExpr` with width-partitioned `WidthRamSync`,
`RamMapSync`, and chronological `OfflineRam.replay`. -/
theorem lowerExpr_width_sound [Field F] [DecidableEq F] {program : MutProgram F}
    (hcheck : typecheck program = .ok ()) (htags : program.enums.tagsValid F = true)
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
    {childSpecs : List (ChildCallEntry program (rom.decode program.enums))}
    (hrepLoc : RepresentsEnv (rom.decode program.enums) heap (ramSchema wr) sLocals wLocals)
    (hsync : WidthRamSync program.enums (rom.decode program.enums) heap ram wr)
    (hmap : isMutable = true → RamMapSync program.enums rmap wr)
    (hclaims : childSpecs.map (·.claim) = activeEventCallClaims a (MutEvent.activeEvents a res.events))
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
  (lowerWidth_aux hcheck htags hrom (sizeOf expr)).1 le_rfl compiled hsound hact hdecLoc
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
        | ptr _ e | mutPtr _ e => exact Empty.elim e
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
        | ptr _ e | mutPtr _ e => exact Empty.elim e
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
  obtain ⟨hcheck, htags, _, _, henums, htables, hmaps⟩ := compile_stages compiled
  unfold MutSystem.MapClaim MutSystem.mapClaims at hmap
  rw [List.mem_flatMap] at hmap
  obtain ⟨map, hmapMem, hmsgMem⟩ := hmap
  rw [hmaps] at hmapMem
  rw [List.mem_filterMap] at hmsgMem
  obtain ⟨entry, hentryMem, hencEntry⟩ := hmsgMem
  -- Tie `data.mapRows map` to `program.mapRows map`
  have hrowsEq : (MutProgram.mk [] system.enums system.tables system.maps).mapRows map =
      program.mapRows map := by
    simp [MutProgram.mapRows, MutProgram.findTable?, htables]
  have hentryInProg : entry ∈ program.mapEntries map := by
    simpa [MutProgram.mapEntries, hrowsEq] using hentryMem
  rw [MutProgram.mapEntries, List.mem_filterMap] at hentryInProg
  obtain ⟨⟨inRow, outRow⟩, hrowMem, hrowSome⟩ := hentryInProg
  cases inRow with
  | field _ | ptr _ _ | mutPtr _ _ | construct _ _ _ => simp at hrowSome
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
                          | ptr _ e | mutPtr _ e => exact Empty.elim e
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
                              | ptr _ e | mutPtr _ e => exact Empty.elim e
                              | tuple _ | construct _ _ _ => simp [MutConstant.toValue, MutValue.mapAddress] at hxy
                          | ptr _ e | mutPtr _ e => exact Empty.elim e
                          | tuple xs =>
                              cases y with
                              | ptr _ e | mutPtr _ e => exact Empty.elim e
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
                              | ptr _ e | mutPtr _ e => exact Empty.elim e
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
  obtain ⟨hcheck, htags, _, _, _, _, _⟩ := compile_stages compiled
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
              { name := func.name, isMutable := false, noMemoize := func.noMemoize,
                inputs := inputs, output := output.map ArithExpr.var,
                tIn := none, tOut := none, numVars := s₆.nextVar,
                constraints := s₆.constraints.toList, sends := s₆.sends.toList,
                memory := s₆.memory.toList, ramOps := s₆.ramOps.toList,
                tsChecks := s₆.tsChecks.toList, events := lowered.events } row := by
          simp only [MutChip.premises, List.mem_filterMap]
          exact ⟨s, hs, by simp [hen]⟩
        exact ih (s.message row.assignment) hprem hsy hda hdr hra
      have hs6Sound : WidthBuildSound program rom row.assignment s₆ :=
        ⟨hvalid.2.2.1, hvalid.2.2.2.1, hpureSends⟩
      have hs5Sound := hs6Sound.of_mono (Compiler.constrainValue_pure h6).toMono
      have hevNil : MutEvent.activeEvents row.assignment lowered.events = [] := by
        rw [Compiler.lowerExpr_pure_events h5]; simp
      obtain ⟨wRes', sRes, h', r', wr', hdecLow, hevalBody, hHp, _, _, _, hPu, hRepRes⟩ :=
        lowerExpr_width_sound hcheck htags hrom h5 hs5Sound rfl hdecLoc
          (RepresentsEnv.zip hrepArgs) hsync (fun h => by cases h)
          (childSpecs := []) (rmap := fun _ => none) (rmap' := fun _ => none) (cur := 0)
          (by simp [hevNil, activeEventCallClaims]) (by simp [hevNil]) (fun h => by cases h)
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
  pureDerives_sound compiled hrom hderiv hsync.toWidthRamSync hdecArgs hdecRes hrepArgs

/-- Structural induction on `t : MutTree trace.activeRows` (`mutTree_evalFn_sound`):
threading `(heap, ram, wr, rmap)` through all `alloc`/`read`/`write` ops, pure subcalls,
and mutable subcalls to produce a big-step `EvalFn` derivation at every node of `t`. -/
theorem mutTree_evalFn_sound [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {root : MutMessage F} (trace : AcceptedMutTrace system root)
    (t : Telescoping.MutTree trace.activeRows)
    (htWf : t.WellFormed)
    (start : Nat) (rmap rmap' : OfflineRam.RamMap F)
    (heap : MutHeap F) (ram : MutRam F) (wr : List (F × MutValue F))
    (wArgs : List (MutValue F)) (wRes : MutValue F) (sArgs : List (MutSourceValue F))
    (hreplay : OfflineRam.replay rmap (walkTreeRamEvents trace.mutRows t start).2 = some rmap')
    (hsync : WidthRamSync program.enums (trace.rom.decode program.enums) heap ram wr)
    (hmap : RamMapSync program.enums rmap wr)
    (hdecArgs : Compiler.DecodesValues program.enums (trace.activeRows[t.rootIdx]).claim.msg.2.1 wArgs)
    (hdecRes : (trace.activeRows[t.rootIdx]).claim.msg.2.2.decode program.enums = some wRes)
    (hrepArgs : List.Forall₂ (Represents (trace.rom.decode program.enums) heap (ramSchema wr)) sArgs wArgs) :
    ∃ sRes heap' ram' wr',
      EvalFn program
        (trace.mutRows[t.rootIdx.val]'(by simpa [AcceptedMutTrace.activeRows] using t.rootIdx.isLt)).1.name
        sArgs (heap, ram) sRes (heap', ram') ∧
      heap <+: heap' ∧
      ramSchema wr <+: ramSchema wr' ∧
      WidthRamSync program.enums (trace.rom.decode program.enums) heap' ram' wr' ∧
      RamMapSync program.enums rmap' wr' ∧
      Represents (trace.rom.decode program.enums) heap' (ramSchema wr') sRes wRes := by
  obtain ⟨hcheck, htags, _, _, _, _, _⟩ := compile_stages compiled
  match t with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at htWf
      rcases htWf with ⟨hmatch, hchildrenWf⟩
      simp only [Telescoping.MutTree.rootIdx] at hdecArgs hdecRes ⊢
      let p := trace.mutRows[idx.val]'(by simpa [AcceptedMutTrace.activeRows] using idx.isLt)
      have hpMem : p ∈ trace.mutRows := List.getElem_mem (by simpa [AcceptedMutTrace.activeRows] using idx.isLt)
      obtain ⟨hchipMem, hchipMut, hchipValid⟩ := trace.mutRowsValid p hpMem
      obtain ⟨func, hfnMem, hlow⟩ := compile_chip_lowered compiled hchipMem
      have hnameEq : p.1.name = func.name := (Compiler.lowerFunction_interface hlow).1
      have hfnMut : func.isMutable = true := by
        rw [← (Compiler.lowerFunction_interface hlow).2.1, hchipMut]
      have hwfChip : p.1.wellFormed = true := hchipValid.1
      have hevInBounds : MutEvent.listInBounds p.1.numVars p.1.events = true := by
        simp only [MutChip.wellFormed, Bool.and_eq_true] at hwfChip
        exact hwfChip.2
      obtain ⟨hstepsEq, hcallTim, _, _⟩ := activeEvents_spec (a := p.2.assignment) hevInBounds
      -- Build ChildCallEntry list from `children` using the structural IH
      let mkChildEntry : (c : { c // c ∈ children }) →
          ChildCallEntry program (trace.rom.decode program.enums) := fun ⟨c, hc⟩ =>
        { claim := (trace.activeRows[c.rootIdx]).claim
          walk := walkTreeRamEvents trace.mutRows c
          sound := fun st rm rm' hp r wr0 wA wR sA hrep0 hsy0 hmp0 hda hdr hra => by
            have hih := mutTree_evalFn_sound compiled trace c (hchildrenWf c hc)
              st rm rm' hp r wr0 wA wR sA hrep0 hsy0 hmp0 hda hdr hra
            have hcName : (trace.activeRows[c.rootIdx]).claim.msg.1 =
                (trace.mutRows[c.rootIdx.val]'(by simpa [AcceptedMutTrace.activeRows] using c.rootIdx.isLt)).1.name := by
              simp [AcceptedMutTrace.activeRows, MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign]
            rw [hcName]
            exact hih }
      let childSpecs : List (ChildCallEntry program (trace.rom.decode program.enums)) :=
        children.attach.map mkChildEntry
      have hspecsClaim : childSpecs.map (·.claim) =
          activeEventCallClaims p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events) := by
        have h1 : childSpecs.map (·.claim) =
            children.map (fun c => (trace.activeRows[c.rootIdx]).claim) := by
          dsimp only [childSpecs]
          rw [List.map_map]
          have hfn : ((fun x : ChildCallEntry program (trace.rom.decode program.enums) => x.claim) ∘
              mkChildEntry) = (fun x : { c // c ∈ children } => (trace.activeRows[x.1.rootIdx]).claim) := by
            funext ⟨c, hc⟩; rfl
          rw [hfn]
          apply List.ext_getElem (by simp)
          intro k hk _
          simp
        rw [h1, hmatch]
        have hrowSteps : (trace.activeRows[idx]).steps =
            (MutEvent.activeEvents p.2.assignment p.1.events).map (activeEventToStep p.2.assignment) := by
          simpa [AcceptedMutTrace.activeRows, p, MutChip.toActiveMutRow,
            MutChip.toActiveMutRowAssign] using hstepsEq
        rw [Telescoping.ActiveMutRow.mutCalls, hrowSteps,
          activeEventCallClaims_eq_steps _ _ (fun s hs => (hcallTim s hs).1)]
      have hspecsWalk : childSpecs.map (·.walk) = children.map (walkTreeRamEvents trace.mutRows) := by
        dsimp only [childSpecs]
        rw [List.map_map]
        have hfn : ((fun x : ChildCallEntry program (trace.rom.decode program.enums) => x.walk) ∘
            mkChildEntry) = (fun x : { c // c ∈ children } => walkTreeRamEvents trace.mutRows x.1) := by
          funext ⟨c, hc⟩; rfl
        rw [hfn]
        exact List.map_attach_eq_pmap.trans (by simp)
      have hreplayNode : OfflineRam.replay rmap
          (walkActiveEventsWith p.2.assignment (MutEvent.activeEvents p.2.assignment p.1.events)
            (childSpecs.map (·.walk)) (start + 1)).2 = some rmap' := by
        rw [hspecsWalk]
        rw [walkTreeRamEvents_node] at hreplay
        exact hreplay
      have hdecArgsP : Compiler.DecodesValues program.enums
          (p.1.inputs.map (MutWireValue.map p.2.assignment)) wArgs := by
        simpa [AcceptedMutTrace.activeRows, p, MutChip.toActiveMutRow,
          MutChip.toActiveMutRowAssign] using hdecArgs
      have hdecResP : (p.1.output.map (ArithExpr.denote p.2.assignment)).decode program.enums =
          some wRes := by
        simpa [AcceptedMutTrace.activeRows, p, MutChip.toActiveMutRow,
          MutChip.toActiveMutRowAssign] using hdecRes
      -- Unpack `lowerFunction` stages for the mutable chip `p.1`
      obtain ⟨inputs, output, tInVar, s₁, s₂, s₃, s₄, s₅, lowered, s₆, s₇,
        h1, h2, h3, h4, h5, h6, h7, hchipEq⟩ := Compiler.lowerFunction_stages_mut hfnMut hlow
      have hfind := typecheck_findFunction_mem hcheck hfnMem
      have hpureSends : ∀ s ∈ p.1.sends,
          PureSendSoundWidth program (trace.rom.decode program.enums) p.2.assignment s := by
        intro s hs htimNone hen heap0 ram0 wr0 wA wR sA hsy0 hda hdr hra
        have hprem : s.message p.2.assignment ∈ p.1.premises p.2 := by
          simp only [MutChip.premises, List.mem_filterMap]
          exact ⟨s, hs, by simp [hen]⟩
        have hmsgTim : (s.message p.2.assignment).timing = none := by
          simp [MutSend.message, htimNone]
        exact pureDerives_sound compiled trace.romValid
          (trace.pureValid p hpMem _ hprem hmsgTim) hsy0 hda hdr hra
      have hs7Sound : WidthBuildSound program trace.rom p.2.assignment s₇ := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [hchipEq] using hchipValid.2.2.1
        · simpa [hchipEq] using hchipValid.2.2.2.1
        · simpa [hchipEq] using hpureSends
      have hs6Sound := hs7Sound.of_mono (Compiler.constrainValue_pure h7).toMono
      have hdecArgsIn : Compiler.DecodesValues program.enums
          (inputs.map (MutWireValue.map p.2.assignment)) wArgs := by
        simpa [hchipEq] using hdecArgsP
      obtain ⟨hprep, hdecLoc⟩ := args_prep_of_represents hfind
        (Compiler.freshValues_spec h1).2.2.1 hdecArgsIn hrepArgs
      have hclaimsLow : childSpecs.map (·.claim) =
          activeEventCallClaims p.2.assignment (MutEvent.activeEvents p.2.assignment lowered.events) := by
        simpa [hchipEq] using hspecsClaim
      have htimLow : ∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents p.2.assignment lowered.events →
          s.timing.isSome = true := by
        simpa [hchipEq] using fun s hs => (hcallTim s hs).1
      have hrepLow : OfflineRam.replay rmap
          (walkActiveEventsWith p.2.assignment (MutEvent.activeEvents p.2.assignment lowered.events)
            (childSpecs.map (·.walk)) (start + 1)).2 = some rmap' := by
        simpa [hchipEq] using hreplayNode
      obtain ⟨wRes', sRes, hOut, rOut, wrOut, hdecLow, hevalBody, hHp, hSp, hSy, hMp, _, hRepRes⟩ :=
        lowerExpr_width_sound hcheck htags trace.romValid h6 hs6Sound rfl hdecLoc
          (RepresentsEnv.zip hrepArgs) hsync (fun _ => hmap) hclaimsLow htimLow (fun _ => hrepLow)
      have houtEq := Compiler.constrainValue_sound h7 hs7Sound.constraints rfl
      have hwResEq : wRes' = wRes := by
        rw [← houtEq] at hdecLow
        have hdecResOut : ((output.map ArithExpr.var).map (ArithExpr.denote p.2.assignment)).decode
            program.enums = some wRes := by
          simpa [hchipEq] using hdecResP
        exact Option.some.inj (hdecLow.symm.trans hdecResOut)
      subst hwResEq
      change ∃ sRes heap' ram' wr', EvalFn program p.1.name sArgs (heap, ram) sRes (heap', ram') ∧ _
      rw [hnameEq]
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
          | ptr _ e | mutPtr _ e => exact Empty.elim e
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
For any field `F` satisfying `SmallCast F (trace.totalOwnTicks + 2 ^ 48)`, any compiled
`MutSystem F`, public pointer-free entry `name`, and `AcceptedMutTrace` for root claim
`⟨name, wires, output, some (0, tOut)⟩` whose wires decode `entryValues args` and `output`
decodes `result`, there exist `(source, heap, ram, wr)` with big-step `EvalFn` starting from
empty heap and empty RAM `([], [])`, synchronized via `WidthRamSync` and `Represents`. -/
theorem mutable_circuit_sound [Field F] [DecidableEq F]
    {program : MutProgram F} {system : MutSystem F}
    (compiled : compile program = .ok system)
    {name : String} (hentry : checkEntry program name = .ok ())
    {wires : List (MutWireValue F)} {output : MutWireValue F} {tOut : F}
    (trace : AcceptedMutTrace system ⟨name, wires, output, some (0, tOut)⟩)
    (hSmall : OfflineRam.SmallCast F (trace.totalOwnTicks + 2 ^ 48))
    {args : List (MutSourceValue F)} {result : MutValue F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue F) (heap : MutHeap F) (ram : MutRam F)
      (wr : List (F × MutValue F)),
      EvalFn program name args ([], []) source (heap, ram) ∧
      WidthRamSync program.enums (trace.rom.decode program.enums) heap ram wr ∧
      Represents (trace.rom.decode program.enums) heap (ramSchema wr) source result := by
  obtain ⟨hcheck, _, _, _, _, _, _⟩ := compile_stages compiled
  obtain ⟨t, ⟨htWf, hrootClaim, _, _, _, ⟨finalState, hreplay⟩⟩, _⟩ :=
    acceptedMutTrace_tree_and_ram compiled trace hSmall
  have hrcEq : trace.rootClaim = ⟨(name, wires, output), 0, tOut⟩ := by
    have h := trace.rootClaimEq
    simp [MutMessage.callClaim?, MutMessage.payload] at h
    exact h.symm
  let p := trace.mutRows[t.rootIdx.val]'(by simpa [AcceptedMutTrace.activeRows] using t.rootIdx.isLt)
  have hpMem : p ∈ trace.mutRows :=
    List.getElem_mem (by simpa [AcceptedMutTrace.activeRows] using t.rootIdx.isLt)
  obtain ⟨hchipMem, _, _⟩ := trace.mutRowsValid p hpMem
  obtain ⟨func, hfnMem, hlow⟩ := compile_chip_lowered compiled hchipMem
  have hrootName : p.1.name = name := by
    have h1 : (trace.activeRows[t.rootIdx]).claim.msg.1 = trace.rootClaim.msg.1 :=
      congrArg (fun c => c.msg.1) hrootClaim
    rw [hrcEq] at h1
    simpa [AcceptedMutTrace.activeRows, p, MutChip.toActiveMutRow,
      MutChip.toActiveMutRowAssign] using h1
  have hrootArgsEq : p.1.inputs.map (MutWireValue.map p.2.assignment) = wires := by
    have h1 : (trace.activeRows[t.rootIdx]).claim.msg.2.1 = trace.rootClaim.msg.2.1 :=
      congrArg (fun c => c.msg.2.1) hrootClaim
    rw [hrcEq] at h1
    simpa [AcceptedMutTrace.activeRows, p, MutChip.toActiveMutRow,
      MutChip.toActiveMutRowAssign] using h1
  have hfuncName : func.name = name := (Compiler.lowerFunction_interface hlow).1.symm.trans hrootName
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
  have hdecArgsClaim : Compiler.DecodesValues program.enums
      (trace.activeRows[t.rootIdx]).claim.msg.2.1 (entryValues args) := by
    rw [hrootClaim, hrcEq]; exact hargs
  have hdecResClaim : (trace.activeRows[t.rootIdx]).claim.msg.2.2.decode program.enums =
      some result := by
    rw [hrootClaim, hrcEq]; exact hres
  obtain ⟨source, heap, ram, wr, heval, _, _, hsync, _, hrepRes⟩ :=
    mutTree_evalFn_sound compiled trace t htWf 0 (fun _ => none) finalState [] [] []
      (entryValues args) result args hreplay
      (WidthRamSync.nil program.enums (trace.rom.decode program.enums) [])
      (RamMapSync.nil program.enums)
      hdecArgsClaim hdecResClaim hrepArgs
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
    (hSmall : OfflineRam.SmallCast F (trace.totalOwnTicks + 2 ^ 48))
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
Concrete capstone over `F := Aiur.Library.U32.Goldilocks.F` with `trace.mutRows.length ≤ 2 ^ 39`
and `∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32`. Discharges BOTH `Telescoping` and
`OfflineRam` characteristic bounds automatically — ZERO characteristic hypothesis left for the caller. -/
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
  have htot44 : trace.totalOwnTicks ≤ 2 ^ 44 :=
    Telescoping.sum_ownTicks_le_of_bound hlenAct hownBound
  have hSmall : OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F (trace.totalOwnTicks + 2 ^ 48) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have := OfflineRam.goldilocks_ts_bound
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
    {wires : List (MutWireValue F)} {output : MutWireValue F}
    (hderiv : PureDerives system rom ⟨name, wires, output, none⟩)
    {args : List (MutSourceValue F)} {result : MutValue F}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue F) (heap : MutHeap F),
      EvalFn program name args ([], []) source (heap, []) ∧
      Represents (rom.decode program.enums) heap [] source result := by
  obtain ⟨hcheck, htags, _, _, henums, htables, hmaps⟩ := compile_stages compiled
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
        have hrowsEq : (MutProgram.mk [] system.enums system.tables system.maps).mapRows map =
            program.mapRows map := by
          simp [MutProgram.mapRows, MutProgram.findTable?, htables]
        have hentryInProg : entry ∈ program.mapEntries map := by
          simpa [MutProgram.mapEntries, hrowsEq] using hentryMem
        rw [MutProgram.mapEntries, List.mem_filterMap] at hentryInProg
        obtain ⟨⟨inRow, outRow⟩, hrowMem, hrowSome⟩ := hentryInProg
        cases inRow with
        | field _ | ptr _ _ | mutPtr _ _ | construct _ _ _ => simp at hrowSome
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
    pureDerives_sound compiled hrom hderiv
      (WidthRamSync.nil program.enums (rom.decode program.enums) []) hargs hres hrepArgs
  exact ⟨source, heap, heval, hrep⟩

/-! ## 7. Goldilocks Non-Vacuity Witness (`mutable_circuit_sound_goldilocks_nonvacuity`) -/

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
    noMemoize := false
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
    events := [.ram opAlloc, .ram opWrite, .ram opRead]
  }
  let system : MutSystem GF := ⟨[bumpChip], [], [], []⟩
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
    refine ⟨hwfBump, rfl, ?_, ?_, ?_⟩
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
  let rootMsg : MutMessage GF := ⟨"bump", [⟨.field, [41]⟩], ⟨.field, [42]⟩, some (0, 4)⟩
  let rootClaim : Telescoping.CallClaim (MutCallPayload GF) GF :=
    ⟨("bump", [⟨.field, [41]⟩], ⟨.field, [42]⟩), 0, 4⟩
  have hrowClaim : (bumpChip.toActiveMutRow row).claim = rootClaim := by
    simp only [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, bumpChip, row, rootClaim,
      List.map_cons, List.map_nil, MutWireValue.map, Scalar.Circuit.Row.assignment,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    norm_num
  have hrowMutCalls : (bumpChip.toActiveMutRow row).mutCalls = [] := by
    simp [MutChip.toActiveMutRow, MutChip.toActiveMutRowAssign, Telescoping.ActiveMutRow.mutCalls,
      bumpChip, opAlloc, opWrite, opRead, MutEvent.activeStepsOf,
      ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, Telescoping.MutStep.mutCall?]
  have hmutCallField :
      Telescoping.provideLedger (activeMutRows [(bumpChip, row)]) -
        Telescoping.demandLedger (activeMutRows [(bumpChip, row)]) rootClaim = 0 := by
    rw [sub_eq_zero]
    simp [Telescoping.provideLedger, Telescoping.demandLedger, Telescoping.listLedger,
      activeMutRows, hrowClaim, hrowMutCalls]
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
  have hallocField : rawAllocFieldLedger [(bumpChip, row)] allocs = 0 := by
    simp [rawAllocFieldLedger, hactiveOps, allocs]
  have hramField : rawRamFieldLedger [(bumpChip, row)] finals = 0 := by
    simp only [rawRamFieldLedger, hactiveOps, finals, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ne_eq, not_true_eq_false, ↓reduceIte,
      zero_add, reduceCtorEq, not_false_eq_true]
    abel
  let trace : AcceptedMutTrace system rootMsg :=
    AcceptedMutTrace.ofFieldLedgers {} (by intro _ h; cases h) [(bumpChip, row)]
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
          exact ⟨by simp [system], rfl, hrowValid⟩)
      (by intro p hp msg hm; simp only [List.mem_singleton] at hp; subst hp
          simp [MutChip.premises, bumpChip] at hm)
      rootClaim rfl rfl allocs (List.nodup_singleton _) finals
      (OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (le_refl _))
      (by simp [activeMutRows, hrowMutCalls, Aiur.Library.U32.Goldilocks.modulus])
      (by simp [allocs, Aiur.Library.U32.Goldilocks.modulus])
      (by simp [hactiveOps, finals, Aiur.Library.U32.Goldilocks.modulus])
      hmutCallField hallocField hramField
  have hlen : trace.mutRows.length ≤ 2 ^ 39 := by
    simp [trace, AcceptedMutTrace.ofFieldLedgers]
  have hramBound : ∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32 := by
    intro p hp; simp only [trace, AcceptedMutTrace.ofFieldLedgers, List.mem_singleton] at hp
    subst hp; simp [bumpChip]
  have hargs : Compiler.DecodesValues nonvacuityProgram.enums [⟨.field, [41]⟩]
      (entryValues ([.field 41] : List (MutSourceValue GF))) := by
    simp only [entryValues, List.map_cons, List.map_nil, MutValue.mapAddress]
    exact .cons (Compiler.decode_field nonvacuityProgram.enums 41) .nil
  have hres : (⟨.field, [42]⟩ : MutWireValue GF).decode nonvacuityProgram.enums = some (.field 42) :=
    Compiler.decode_field nonvacuityProgram.enums 42
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    mutable_circuit_sound_goldilocks hcompiled hentry trace hlen hramBound hargs hres
  cases hrep
  exact ⟨system, trace, heap, ram, hcompiled, hentry, hlen, hramBound, heval⟩

end Aiur.Mutable.Circuit
