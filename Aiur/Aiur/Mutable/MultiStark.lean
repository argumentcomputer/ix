import Aiur.MultiStarkSpec
import Aiur.MultiStarkBridge
import Aiur.Mutable.Circuit.Basic
import Aiur.Mutable.Circuit.Telescoping
import Aiur.Mutable.Circuit.OfflineRam
import Aiur.Mutable.Circuit.Slice

set_option backward.do.legacy false

/-!
# Formal Multi-STARK Lowering & Soundness Bridge for Mutable Aiur (`Aiur.Mutable.MultiStark`)

This module defines the executable Multi-STARK AIR lowering for Mutable Aiur
(`Aiur.Mutable.Circuit.MutSystem`) matching the shipped Rust `MutableStarkBackend`
(`crates/aiur/src/trace/stark/ram.rs` and `crates/aiur/src/trace/stark.rs`),
reusing `Aiur.MultiStarkSpec.{AirExpr, AirLookup, CircuitInput, lowerPoly, callTag,
romTag, maxBatchRows}` and `Aiur.MultiStarkBridge.{CircuitTrace, CircuitAirSatisfied,
circuitRowLedger, circuitLedger, compileRetune}`, and proves the Stage-1 AIR to
LogUp-ledger soundness bridge connecting:

1. **Protocol Channel Tags & Bus Partition (`lowerMutSystem_ledgers_partition`):**
   `callTag = 1`, `romTag = 2`, `ramTag = 3`, `allocTag = 4`, `range16Tag = 5`,
   `sliceInitTag = 6`. Under `OfflineRam.SmallCast F 7`, a single global LogUp
   ledger balance splits into 6 independent per-bus field ledger equations
   (`CALL`, `ROM`, `RAM`, `ALLOC`, `RANGE16`, `SLICE_INIT`).
2. **Auxiliary Chip Soundness (`lowerAllocChip_sound`, `lowerRamFinalChip_sound`,
   `lowerRange16Chip_sound`, `lowerSliceInitChip_sound`):**
   - `<ALLOC:w>` forces a contiguous active prefix `0 .. N - 1` with consecutive
     addresses `addr(r) = (r : F)`, satisfying `OfflineRam.AllocTableValid` and
     matching `OfflineRam.allocPushLedger`.
   - `<RAM_FINAL:w>` enforces `active ∈ {0, 1}`, silent padding, and exact RAM
     pull ledger `-OfflineRam.ramFinalPullLedger`.
   - `<RANGE16>` with preprocessed `0 .. 2^16 - 1` and balanced `RANGE16` ledger
     below characteristic certifies `∃ n < 2^16, x = (n : F)` for every pushed limb.
   - `<SLICE_INIT:w>` (`7 + w` columns, all 7 AIR constraints, 3 lookups on
     `SLICE_INIT`, `ALLOC`, and `RAM`) enforces `Slice.ValidSliceInitTable w`
     and exact segment-level `SLICE_INIT` pull + `ALLOC` pull + `RAM` push ledgers.
3. **Function Chip Row Soundness (`lowerMutChip_row_sound`):**
   - Global `noMemoize` (passed from `system.noMemoize`): when `chip.isMutable || noMemoize`,
     receive multiplicity is fixed to `active` (no free `multCol`); otherwise uses `multCol`
     with `(1 - active) * multCol = 0`.
   - Active/padding selector `active ∈ {0, 1}`; padding rows (`active = 0`) silence ALL
     lookups (`CALL`, `ROM`, `RAM`, `ALLOC`, `RANGE16`, `SLICE_INIT`) with zero row ledger.
   - Active rows (`active = 1`) satisfy `chip.constraints`, lift enabled 3-limb
     `TsRangeCheck`s + `<RANGE16>` membership to `TsRangeCheck.Valid` and
     `OfflineRam.TsRangeBound F 48`, lift enabled 3-limb `Range48Check`s + `<RANGE16>`
     membership to `Range48Check.Valid` and `Slice.InRange48`, and emit exact `SLICE_INIT` pushes.
4. **System Soundness & Goldilocks End-to-End Bridge (`lowerMutSystem_sound`,
   `lowerMutSystem_goldilocks_bridge`, `lowerMutSystemCompiled_goldilocks_bridge`):**
   Ties Stage-1 AIR satisfaction + global LogUp ledger balance over all 6 channels
   directly to `Slice.ValidSliceInitTable`, `Range48Check.Valid`,
   `Telescoping.rooted_tree_unique`, `Telescoping.tree_nat_timestamps`, and
   `OfflineRam.goldilocks_ram_replay_sound`, with concrete Goldilocks non-vacuity
   witnesses `lowerSliceInitChip_sound_nonvacuity` and
   `lowerMutSystem_goldilocks_bridge_nonvacuity`.

Zero `sorry`, zero `native_decide`, zero `partial`/`unsafe`, standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/

namespace Aiur.Mutable.MultiStark

open Aiur.MultiStarkSpec
open Aiur.MultiStarkBridge
open Aiur.Mutable
open Aiur.Mutable.Circuit
open Aiur.Tiling (Ledger)

/-! ## 1. Protocol Channel Tags, Bus Projection & Tuple Encodings -/

/-- Mutable RAM bus tag matching `crates/aiur/src/trace/stark.rs` (`RAM = 3`). -/
def ramTag : Nat := 3

/-- Fresh allocation bus tag matching `crates/aiur/src/trace/stark.rs` (`ALLOC = 4`). -/
def allocTag : Nat := 4

/-- 16-bit range-check bus tag matching `crates/aiur/src/trace/stark.rs` (`RANGE16 = 5`). -/
def range16Tag : Nat := 5

/-- Bulk slice initialization bus tag matching `crates/aiur/src/trace/stark.rs` (`SLICE_INIT = 6`). -/
def sliceInitTag : Nat := 6

/-- Height of the fixed `<RANGE16>` preprocessed table (`2 ^ 16 = 65536`),
matching `crates/aiur/src/trace/stark/ram.rs` (`RANGE16_HEIGHT`). -/
def range16Height : Nat := 2 ^ 16

section BusTags

variable {F : Type} [Field F]

theorem tag_cast_ne {a b : Nat} (hsmall : OfflineRam.SmallCast F 7)
    (ha : a < 7) (hb : b < 7) (hne : a ≠ b) : (a : F) ≠ (b : F) :=
  fun heq => hne (OfflineRam.smallCast_inj hsmall ha hb heq)

theorem callTag_ne_romTag (h : OfflineRam.SmallCast F 7) : (callTag : F) ≠ (romTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem callTag_ne_ramTag (h : OfflineRam.SmallCast F 7) : (callTag : F) ≠ (ramTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem callTag_ne_allocTag (h : OfflineRam.SmallCast F 7) : (callTag : F) ≠ (allocTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem callTag_ne_range16Tag (h : OfflineRam.SmallCast F 7) :
    (callTag : F) ≠ (range16Tag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem callTag_ne_sliceInitTag (h : OfflineRam.SmallCast F 7) :
    (callTag : F) ≠ (sliceInitTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem romTag_ne_ramTag (h : OfflineRam.SmallCast F 7) : (romTag : F) ≠ (ramTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem romTag_ne_allocTag (h : OfflineRam.SmallCast F 7) : (romTag : F) ≠ (allocTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem romTag_ne_range16Tag (h : OfflineRam.SmallCast F 7) :
    (romTag : F) ≠ (range16Tag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem romTag_ne_sliceInitTag (h : OfflineRam.SmallCast F 7) :
    (romTag : F) ≠ (sliceInitTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem ramTag_ne_allocTag (h : OfflineRam.SmallCast F 7) : (ramTag : F) ≠ (allocTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem ramTag_ne_range16Tag (h : OfflineRam.SmallCast F 7) :
    (ramTag : F) ≠ (range16Tag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem ramTag_ne_sliceInitTag (h : OfflineRam.SmallCast F 7) :
    (ramTag : F) ≠ (sliceInitTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem allocTag_ne_range16Tag (h : OfflineRam.SmallCast F 7) :
    (allocTag : F) ≠ (range16Tag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem allocTag_ne_sliceInitTag (h : OfflineRam.SmallCast F 7) :
    (allocTag : F) ≠ (sliceInitTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem range16Tag_ne_sliceInitTag (h : OfflineRam.SmallCast F 7) :
    (range16Tag : F) ≠ (sliceInitTag : F) :=
  tag_cast_ne h (by decide) (by decide) (by decide)

theorem smallCast_goldilocks_seven :
    OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F 7 :=
  OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega)

theorem smallCast_goldilocks_six :
    OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F 6 :=
  OfflineRam.smallCast_mono smallCast_goldilocks_seven (by omega)

end BusTags

section TupleEncodings

variable {F : Type} [Field F]

/-- Encode an `OfflineRam.AllocTuple F := (width, addr)` into its `ALLOC`-bus tuple
`[allocTag, width, addr]`. -/
def encodeAllocTuple (t : OfflineRam.AllocTuple F) : List F :=
  [(allocTag : F), (t.1 : F), t.2]

/-- Encode an `OfflineRam.RamTuple F := (width, addr, ts, val)` into its `RAM`-bus tuple
`[ramTag, width, addr, ts] ++ val`. -/
def encodeRamTuple (t : OfflineRam.RamTuple F) : List F :=
  [(ramTag : F), (t.1 : F), t.2.1, t.2.2.1] ++ t.2.2.2

/-- Encode a 16-bit limb value `x` into its `RANGE16`-bus tuple `[range16Tag, x]`. -/
def encodeRange16Tuple (x : F) : List F :=
  [(range16Tag : F), x]

/-- Encode a `Slice.SliceInitCall F` into its `SLICE_INIT`-bus tuple
`[sliceInitTag, width, tStart, len] ++ init ++ [base, tOut]`. -/
def encodeSliceInitCall (c : Slice.SliceInitCall F) : List F :=
  [(sliceInitTag : F), (c.width : F), c.tStart, c.len] ++ c.init ++ [c.base, c.tOut]

/-- Convert an evaluated `SliceInitOpEval F` to its `Slice.SliceInitCall F`. -/
def sliceInitOpEvalToCall (op : SliceInitOpEval F) : Slice.SliceInitCall F :=
  { width := op.width
    tStart := op.tIn
    len := op.len
    init := op.init.words
    base := op.base
    tOut := op.tOut }

/-- Encode a mutable `Telescoping.CallClaim` into its `CALL`-bus tuple
`[callTag, callableId, tIn, args..., tOut, output...]`. -/
def encodeMutCallClaim (callableId : String → Nat)
    (c : Telescoping.CallClaim (MutCallPayload F) F) : List F :=
  [(callTag : F), (callableId c.msg.1 : F), c.tIn] ++
    c.msg.2.1.flatMap MutWireValue.words ++
    [c.tOut] ++
    c.msg.2.2.words

/-- Unified message payload for `Telescoping` over both mutable function calls (`CALL` bus)
and width-bucketed `<SLICE_INIT:w>` bulk slice allocations (`SLICE_INIT` bus). -/
inductive MutBusMsg (F : Type) where
  | fnCall (payload : MutCallPayload F)
  | sliceInit (width : Nat) (len : F) (init : List F) (base : F)
  deriving Repr, BEq, DecidableEq

/-- Erase `MutCallPayload F` into `MutBusMsg F`, canonicalizing `<SLICE_INIT:w>` payloads
by stripping the element `MutTy` (matching the width-bucketed `SLICE_INIT` bus) while
preserving regular mutable function payloads verbatim. -/
def eraseMutCallPayload (p : MutCallPayload F) : MutBusMsg F :=
  match p with
  | (ch, [⟨.field, [len]⟩, init], ⟨.field, [base]⟩) =>
      if ch == sliceInitChannel init.words.length then
        .sliceInit init.words.length len init.words base
      else
        .fnCall p
  | _ => .fnCall p

omit [Field F] in
theorem eraseMutCallPayload_of_ne_sliceInit {p : MutCallPayload F}
    (hne : ∀ w, p.1 ≠ sliceInitChannel w) :
    eraseMutCallPayload p = .fnCall p := by
  rcases p with ⟨ch, args, res⟩
  unfold eraseMutCallPayload
  cases args with
  | nil => rfl
  | cons a₁ rest₁ =>
      cases a₁ with | mk ty₁ ws₁ =>
      cases ty₁ <;> try rfl
      cases ws₁ with
      | nil => rfl
      | cons len ws₁' =>
          cases ws₁' with
          | cons _ _ => rfl
          | nil =>
              cases rest₁ with
              | nil => rfl
              | cons init rest₂ =>
                  cases rest₂ with
                  | cons _ _ => rfl
                  | nil =>
                      cases res with | mk tyR wsR =>
                      cases tyR <;> try rfl
                      cases wsR with
                      | nil => rfl
                      | cons base wsR' =>
                          cases wsR' with
                          | cons _ _ => rfl
                          | nil =>
                              simp only [beq_eq_false_iff_ne.mpr (hne init.words.length),
                                Bool.false_eq_true, ↓reduceIte]

omit [Field F] in
theorem eraseMutCallPayload_mk_of_ne_sliceInit {ch : String} {args : List (MutWireValue F)}
    {res : MutWireValue F} (hne : ∀ w, ch ≠ sliceInitChannel w) :
    eraseMutCallPayload (ch, args, res) = .fnCall (ch, args, res) :=
  eraseMutCallPayload_of_ne_sliceInit hne

theorem eraseMutCallPayload_sliceInitOp (op : SliceInitOp F) (a : Var → F)
    (hw : op.init.words.length = op.width) :
    eraseMutCallPayload (op.callPayload a) =
      .sliceInit op.width (op.len.denote a) (op.init.words.map (ArithExpr.denote a))
        (op.base.denote a) := by
  have hlen : (op.init.map (ArithExpr.denote a)).words.length = op.width := by
    simpa [MutWireValue.map] using hw
  simp only [SliceInitOp.callPayload, eraseMutCallPayload, hlen, beq_self_eq_true, ↓reduceIte]
  rfl

/-- Encode a unified `MutBusMsg` `CallClaim` onto `callTag` (`.fnCall`) or
`sliceInitTag` (`.sliceInit`). -/
def encodeMutBusClaim (callableId : String → Nat)
    (c : Telescoping.CallClaim (MutBusMsg F) F) : List F :=
  match c.msg with
  | .fnCall p => encodeMutCallClaim callableId ⟨p, c.tIn, c.tOut⟩
  | .sliceInit w len init base =>
      encodeSliceInitCall
        { width := w, tStart := c.tIn, len := len, init := init, base := base, tOut := c.tOut }

/-- Map the message payload of a `Telescoping.CallClaim`. -/
def mapClaimMsg {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂)
    (c : Telescoping.CallClaim Msg₁ F) : Telescoping.CallClaim Msg₂ F :=
  ⟨f c.msg, c.tIn, c.tOut⟩

/-- Map the message payload of a `Telescoping.MutStep`. -/
def mapStepMsg {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂) :
    Telescoping.MutStep Msg₁ F → Telescoping.MutStep Msg₂ F
  | .ramTick ts => .ramTick ts
  | .mutCall c => .mutCall (mapClaimMsg f c)

/-- Map the message payload of a `Telescoping.ActiveMutRow`. -/
def mapRowMsg {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂)
    (r : Telescoping.ActiveMutRow Msg₁ F) : Telescoping.ActiveMutRow Msg₂ F :=
  ⟨mapClaimMsg f r.claim, r.steps.map (mapStepMsg f)⟩

theorem mapStepsMsg_validSteps {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂)
    {cur fin : F} {steps : List (Telescoping.MutStep Msg₁ F)}
    (h : Telescoping.ValidSteps cur steps fin) :
    Telescoping.ValidSteps cur (steps.map (mapStepMsg f)) fin := by
  induction steps generalizing cur with
  | nil => exact h
  | cons s rest ih =>
      cases s with
      | ramTick ts => exact ⟨h.1, ih h.2⟩
      | mutCall c => exact ⟨h.1, ih h.2⟩

theorem mapRowMsg_validTiming {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂)
    {r : Telescoping.ActiveMutRow Msg₁ F} (h : r.ValidTiming) :
    (mapRowMsg f r).ValidTiming :=
  mapStepsMsg_validSteps f h

omit [Field F] in
theorem mapRowMsg_mutCalls {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂)
    (r : Telescoping.ActiveMutRow Msg₁ F) :
    (mapRowMsg f r).mutCalls = r.mutCalls.map (mapClaimMsg f) := by
  rcases r with ⟨claim, steps⟩
  simp only [mapRowMsg, Telescoping.ActiveMutRow.mutCalls]
  induction steps with
  | nil => rfl
  | cons s rest ih =>
      cases s <;> simp [mapStepMsg, List.filterMap_cons, Telescoping.MutStep.mutCall?, ih]

omit [Field F] in
theorem mapRowMsg_ramTicks {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂)
    (r : Telescoping.ActiveMutRow Msg₁ F) :
    (mapRowMsg f r).ramTicks = r.ramTicks := by
  rcases r with ⟨claim, steps⟩
  simp only [mapRowMsg, Telescoping.ActiveMutRow.ramTicks]
  induction steps with
  | nil => rfl
  | cons s rest ih =>
      cases s <;> simp [mapStepMsg, List.filterMap_cons, Telescoping.MutStep.ramTimestamp?, ih]

omit [Field F] in
theorem mapRowMsg_ownTicks {Msg₁ Msg₂ : Type} (f : Msg₁ → Msg₂)
    (r : Telescoping.ActiveMutRow Msg₁ F) :
    (mapRowMsg f r).ownTicks = r.ownTicks := by
  simp only [Telescoping.ActiveMutRow.ownTicks]
  rw [← Telescoping.ramTimestamp_length_eq_filter_isRamTick,
    ← Telescoping.ramTimestamp_length_eq_filter_isRamTick]
  exact congrArg (1 + List.length ·) (mapRowMsg_ramTicks f r)

/-- Encode any `MutMessage F` (mutable with timing or pure without timing) into its
`CALL`-bus tuple. -/
def encodeMutMessage (callableId : String → Nat) (msg : MutMessage F) : List F :=
  match msg.timing with
  | some (tIn, tOut) =>
      [(callTag : F), (callableId msg.channel : F), tIn] ++
        msg.args.flatMap MutWireValue.words ++
        [tOut] ++
        msg.result.words
  | none =>
      [(callTag : F), (callableId msg.channel : F)] ++
        msg.args.flatMap MutWireValue.words ++
        msg.result.words

/-- Convert a `Circuit.RamOpKind` to an `OfflineRam.RamOpKind`. -/
def toOfflineKind : Circuit.RamOpKind → OfflineRam.RamOpKind
  | .alloc => .alloc
  | .read => .read
  | .write => .write

theorem toOfflineKind_eq_alloc_iff (k : Circuit.RamOpKind) :
    toOfflineKind k = .alloc ↔ k = .alloc := by
  cases k <;> simp [toOfflineKind]

theorem toOfflineKind_eq_read_iff (k : Circuit.RamOpKind) :
    toOfflineKind k = .read ↔ k = .read := by
  cases k <;> simp [toOfflineKind]

/-- Convert a `RamOpEval F` paired with its natural-number timestamp `curTsNat`
into an `OfflineRam.RamEvent F`. -/
def ramOpEvalToRamEvent (op : RamOpEval F) (curTsNat : Nat) : OfflineRam.RamEvent F :=
  { width := op.width
    addr := op.address
    kind := toOfflineKind op.kind
    prevTs := op.prevTs
    curTs := curTsNat
    oldVal := op.oldValue.words
    newVal := op.newValue.words }

omit [Field F] in
private theorem mutWireValue_words_map {α β : Type} (f : α → β) (w : MutWireValue α) :
    (w.map f).words = w.words.map f := rfl

private theorem mapDomain_neg {α β G : Type*} [AddCommGroup G] (f : α → β) (L : α →₀ G) :
    Finsupp.mapDomain f (-L) = -(Finsupp.mapDomain f L) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Finsupp.mapDomain_add, neg_add_cancel, Finsupp.mapDomain_zero]

/-- Injectivity of `encodeAllocTuple` on widths `< bound` under `SmallCast F bound`. -/
theorem encodeAllocTuple_injOn {bound : Nat} (hsmall : OfflineRam.SmallCast F bound) :
    Set.InjOn (encodeAllocTuple (F := F)) {t : OfflineRam.AllocTuple F | t.1 < bound} := by
  intro t₁ ht₁ t₂ ht₂ heq
  rcases t₁ with ⟨w₁, a₁⟩
  rcases t₂ with ⟨w₂, a₂⟩
  simp only [encodeAllocTuple, List.cons.injEq, and_true] at heq
  have hw : w₁ = w₂ := OfflineRam.smallCast_inj hsmall ht₁ ht₂ heq.2.1
  exact Prod.ext hw heq.2.2

/-- Injectivity of `encodeRamTuple` on widths `< bound` under `SmallCast F bound`. -/
theorem encodeRamTuple_injOn {bound : Nat} (hsmall : OfflineRam.SmallCast F bound) :
    Set.InjOn (encodeRamTuple (F := F)) {t : OfflineRam.RamTuple F | t.1 < bound} := by
  intro t₁ ht₁ t₂ ht₂ heq
  rcases t₁ with ⟨w₁, a₁, ts₁, v₁⟩
  rcases t₂ with ⟨w₂, a₂, ts₂, v₂⟩
  simp only [encodeRamTuple, List.cons_append, List.nil_append, List.cons.injEq] at heq
  have hw : w₁ = w₂ := OfflineRam.smallCast_inj hsmall ht₁ ht₂ heq.2.1
  rcases heq with ⟨_, _, rfl, rfl, rfl⟩
  subst hw
  rfl

/-- Injectivity of `encodeSliceInitCall` on well-sized calls (`width < bound` and
`init.length = width`) under `SmallCast F bound`. -/
theorem encodeSliceInitCall_injOn {bound : Nat} (hsmall : OfflineRam.SmallCast F bound) :
    Set.InjOn (encodeSliceInitCall (F := F))
      {c : Slice.SliceInitCall F | c.width < bound ∧ c.init.length = c.width} := by
  intro c₁ hc₁ c₂ hc₂ heq
  rcases c₁ with ⟨w₁, tS₁, len₁, init₁, base₁, tO₁⟩
  rcases c₂ with ⟨w₂, tS₂, len₂, init₂, base₂, tO₂⟩
  simp only [Set.mem_setOf_eq] at hc₁ hc₂
  simp only [encodeSliceInitCall, List.cons_append, List.nil_append, List.cons.injEq] at heq
  rcases heq with ⟨_, hwEq, rfl, rfl, htail⟩
  have hw : w₁ = w₂ := OfflineRam.smallCast_inj hsmall hc₁.1 hc₂.1 hwEq
  subst hw
  obtain ⟨hinit, hpost⟩ := List.append_inj htail (hc₁.2.trans hc₂.2.symm)
  simp only [List.cons.injEq, and_true] at hpost
  rcases hpost with ⟨rfl, rfl⟩
  subst hinit
  rfl

/-- Signature shape conformance for a `MutCallPayload F`. -/
def PayloadHasShape (inShapes : List (MutTy × Nat)) (outShape : MutTy × Nat)
    (p : MutCallPayload F) : Prop :=
  p.2.1.map (fun v => (v.type, v.words.length)) = inShapes ∧
  (p.2.2.type, p.2.2.words.length) = outShape

omit [Field F] in
private theorem wireValues_eq_of_flatMap_words {xs ys : List (MutWireValue F)}
    {shapes : List (MutTy × Nat)}
    (hx : xs.map (fun v => (v.type, v.words.length)) = shapes)
    (hy : ys.map (fun v => (v.type, v.words.length)) = shapes)
    (hflat : xs.flatMap MutWireValue.words = ys.flatMap MutWireValue.words) :
    xs = ys := by
  induction shapes generalizing xs ys with
  | nil =>
      cases xs with
      | nil =>
          cases ys with
          | nil => rfl
          | cons _ _ => simp at hy
      | cons _ _ => simp at hx
  | cons sh rest ih =>
      cases xs with
      | nil => simp at hx
      | cons x xs' =>
          cases ys with
          | nil => simp at hy
          | cons y ys' =>
              simp only [List.map_cons, List.cons.injEq] at hx hy
              simp only [List.flatMap_cons] at hflat
              have hlen : x.words.length = y.words.length := by
                have h1 := congrArg Prod.snd hx.1
                have h2 := congrArg Prod.snd hy.1
                exact h1.trans h2.symm
              have hty : x.type = y.type := by
                have h1 := congrArg Prod.fst hx.1
                have h2 := congrArg Prod.fst hy.1
                exact h1.trans h2.symm
              obtain ⟨hwords, hrest⟩ := List.append_inj hflat hlen
              have hxy : x = y := by
                cases x; cases y
                simp only [MutWireValue.mk.injEq] at hty hwords ⊢
                exact ⟨hty, hwords⟩
              exact congrArg₂ List.cons hxy (ih hx.2 hy.2 hrest)

/-- Injectivity of `encodeMutCallClaim` on any set of claims whose channels have injective
`(callableId · : F)` and consistent per-channel input/output shapes. -/
theorem encodeMutCallClaim_injOn (callableId : String → Nat)
    (inShapes : String → List (MutTy × Nat)) (outShape : String → MutTy × Nat)
    (S : Set (Telescoping.CallClaim (MutCallPayload F) F))
    (hidInj : ∀ c₁ ∈ S, ∀ c₂ ∈ S,
      (callableId c₁.msg.1 : F) = (callableId c₂.msg.1 : F) → c₁.msg.1 = c₂.msg.1)
    (hshape : ∀ c ∈ S, PayloadHasShape (inShapes c.msg.1) (outShape c.msg.1) c.msg) :
    Set.InjOn (encodeMutCallClaim (F := F) callableId) S := by
  intro c₁ hc₁ c₂ hc₂ heq
  rcases c₁ with ⟨⟨nm₁, args₁, res₁⟩, tIn₁, tOut₁⟩
  rcases c₂ with ⟨⟨nm₂, args₂, res₂⟩, tIn₂, tOut₂⟩
  simp only [encodeMutCallClaim, List.cons_append, List.nil_append, List.cons.injEq] at heq
  rcases heq with ⟨_, hidEq, rfl, htail⟩
  have hnm : nm₁ = nm₂ := hidInj _ hc₁ _ hc₂ hidEq
  subst hnm
  obtain ⟨hIn₁, hOut₁⟩ := hshape _ hc₁
  obtain ⟨hIn₂, hOut₂⟩ := hshape _ hc₂
  have hArgLen : (args₁.flatMap MutWireValue.words).length =
      (args₂.flatMap MutWireValue.words).length := by
    have hsum : ∀ (xs : List (MutWireValue F)),
        (xs.flatMap MutWireValue.words).length =
          ((xs.map fun v => (v.type, v.words.length)).map Prod.snd).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih => simp [ih]
    rw [hsum args₁, hsum args₂, hIn₁, hIn₂]
  have htail' : args₁.flatMap MutWireValue.words ++ (tOut₁ :: res₁.words) =
      args₂.flatMap MutWireValue.words ++ (tOut₂ :: res₂.words) := by
    simpa [List.append_assoc] using htail
  obtain ⟨hflat, hpost⟩ := List.append_inj htail' hArgLen
  simp only [List.cons.injEq] at hpost
  rcases hpost with ⟨rfl, hresWords⟩
  have hargs : args₁ = args₂ := wireValues_eq_of_flatMap_words hIn₁ hIn₂ hflat
  have hres : res₁ = res₂ := by
    cases res₁; cases res₂
    have hty := (congrArg Prod.fst hOut₁).trans (congrArg Prod.fst hOut₂).symm
    exact congrArg₂ MutWireValue.mk hty hresWords
  subst hargs; subst hres
  rfl

/-- Generic Finsupp injectivity-on-support lemma: if `f` is injective on a set `S`
containing `L.support`, then `Finsupp.mapDomain f L = 0` forces `L = 0`. -/
theorem mapDomain_eq_zero_of_injOn {α β M : Type*} [AddCommMonoid M]
    {f : α → β} {L : α →₀ M} {S : Set α}
    (hsupp : ∀ a ∈ L.support, a ∈ S)
    (hinj : Set.InjOn f S)
    (hzero : Finsupp.mapDomain f L = 0) : L = 0 := by
  classical
  ext a
  by_cases ha : a ∈ L.support
  · have hfa : Finsupp.mapDomain f L (f a) = 0 := by rw [hzero]; rfl
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum] at hfa
    rw [Finset.sum_eq_single a] at hfa
    · simpa using hfa
    · intro x hx hne
      rw [Finsupp.single_apply]
      have hfx : f x ≠ f a := fun h => hne (hinj (hsupp x hx) (hsupp a ha) h)
      simp [hfx]
    · intro hnot; exact absurd ha hnot
  · exact Finsupp.notMem_support_iff.mp ha

/-- Lift a `List.map Finsupp.single` sum through `Finsupp.mapDomain`. -/
theorem mapDomain_list_sum {α β M : Type*} [AddCommMonoid M] (f : α → β) :
    ∀ (Ls : List (α →₀ M)),
      Finsupp.mapDomain f Ls.sum = (Ls.map (Finsupp.mapDomain f)).sum
  | [] => by simp
  | L :: Ls => by simp [Finsupp.mapDomain_add, mapDomain_list_sum f Ls]

/-- Lift a `List` sum through `Finsupp.mapRange` for an additive hom. -/
theorem mapRange_list_sum {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (g : M →+ N) :
    ∀ (Ls : List (α →₀ M)),
      Ls.sum.mapRange g g.map_zero = (Ls.map fun L => L.mapRange g g.map_zero).sum
  | [] => by simp
  | L :: Ls => by
      simp only [List.sum_cons, List.map_cons]
      rw [Finsupp.mapRange_add g.map_add, mapRange_list_sum g Ls]

/-- Restrict a `Ledger F` to tuples satisfying predicate `p`. -/
noncomputable def filterLedger [DecidableEq F] (p : List F → Prop) [DecidablePred p]
    (L : Ledger F) : Ledger F :=
  L.filter p

/-- Restrict a `Ledger F` to tuples belonging to protocol bus `tag`. -/
noncomputable def restrictBus [DecidableEq F] (tag : Nat) (L : Ledger F) : Ledger F :=
  L.filter fun t => t.head? = some (tag : F)

theorem restrictBus_apply [DecidableEq F] (tag : Nat) (L : Ledger F) (t : List F) :
    restrictBus tag L t = if t.head? = some (tag : F) then L t else 0 := by
  unfold restrictBus
  exact Finsupp.filter_apply (fun t => t.head? = some (tag : F)) L t

theorem restrictBus_zero [DecidableEq F] (tag : Nat) :
    restrictBus (F := F) tag 0 = 0 := by
  ext t; simp [restrictBus_apply]

theorem restrictBus_add [DecidableEq F] (tag : Nat) (L₁ L₂ : Ledger F) :
    restrictBus tag (L₁ + L₂) = restrictBus tag L₁ + restrictBus tag L₂ := by
  ext t
  simp only [restrictBus_apply, Finsupp.add_apply]
  split_ifs <;> simp

theorem restrictBus_list_sum [DecidableEq F] (tag : Nat) :
    ∀ (Ls : List (Ledger F)),
      restrictBus tag Ls.sum = (Ls.map (restrictBus tag)).sum
  | [] => by simp [restrictBus_zero]
  | L :: Ls => by simp [restrictBus_add, restrictBus_list_sum tag Ls]

theorem restrictBus_single [DecidableEq F] (tag : Nat) (t : List F) (v : F) :
    restrictBus tag (Finsupp.single t v) =
      if t.head? = some (tag : F) then Finsupp.single t v else 0 := by
  ext k
  simp only [restrictBus_apply]
  split_ifs with h1 h2 h3
  · rfl
  · simp [Finsupp.single_apply]
    intro heq
    subst heq
    exact absurd h1 h2
  · simp [Finsupp.single_apply]
    intro heq
    subst heq
    exact absurd h3 h1
  · simp

theorem restrictBus_eq_self_of_support [DecidableEq F] (tag : Nat) {L : Ledger F}
    (h : ∀ t, L t ≠ 0 → t.head? = some (tag : F)) :
    restrictBus tag L = L := by
  ext t
  rw [restrictBus_apply]
  split_ifs with ht
  · rfl
  · by_contra hne
    exact ht (h t (Ne.symm hne))

theorem restrictBus_eq_zero_of_disjoint [DecidableEq F] (tag : Nat) {L : Ledger F}
    (h : ∀ t, L t ≠ 0 → t.head? ≠ some (tag : F)) :
    restrictBus tag L = 0 := by
  ext t
  rw [restrictBus_apply]
  split_ifs with ht
  · by_contra hne
    exact h t hne ht
  · rfl

end TupleEncodings

/-! ## 2. Executable Reference Lowering to `MultiStarkSpec.CircuitInput F` -/

section Lowering

variable {F : Type} [Field F]

/-- Lower a `MutMemoryLookup F` to a Multi-STARK `ROM` push lookup:
`AirLookup.push (lowerPoly m.enable) [romTag, width, addr, words...]`. -/
def lowerMutRomAccess (m : MutMemoryLookup F) : AirLookup F :=
  let width := m.value.words.length
  let args : List (AirExpr F) :=
    [.const (romTag : F), .const (width : F), lowerPoly m.address] ++
      m.value.words.map lowerPoly
  AirLookup.push (lowerPoly m.enable) args

/-- Lower a `MutSend F` to a Multi-STARK `CALL` push lookup:
- mutable (`timing = some (tIn, tOut)`): `[callTag, callableId, tIn, args..., tOut, result...]`;
- pure (`timing = none`): `[callTag, callableId, args..., result...]`. -/
def lowerMutSend (callableId : String → Nat) (s : MutSend F) : AirLookup F :=
  let argExprs := (s.args.flatMap MutWireValue.words).map lowerPoly
  let resExprs := s.result.words.map AirExpr.main
  let args : List (AirExpr F) :=
    match s.timing with
    | some (tIn, tOut) =>
        [.const (callTag : F), .const (callableId s.channel : F), lowerPoly tIn] ++
          argExprs ++ [.main tOut] ++ resExprs
    | none =>
        [.const (callTag : F), .const (callableId s.channel : F)] ++
          argExprs ++ resExprs
  AirLookup.push (lowerPoly s.enable) args

/-- Lower one `RamOp F` to its pair of Multi-STARK lookups (`[pull, push]`):
- `.alloc`: pull `[allocTag, width, addr]` and push `[ramTag, width, addr, curTs, newVal...]`;
- `.read` / `.write`: pull `[ramTag, width, addr, prevTs, oldVal...]` and
  push `[ramTag, width, addr, curTs, newVal...]`. -/
def lowerRamOp (op : RamOp F) : List (AirLookup F) :=
  let pullLookup : AirLookup F :=
    match op.kind with
    | .alloc =>
        AirLookup.pull (lowerPoly op.enable)
          [.const (allocTag : F), .const (op.width : F), lowerPoly op.address]
    | .read | .write =>
        AirLookup.pull (lowerPoly op.enable)
          ([.const (ramTag : F), .const (op.width : F), lowerPoly op.address,
            lowerPoly op.prevTs] ++ op.oldValue.words.map lowerPoly)
  let pushLookup : AirLookup F :=
    AirLookup.push (lowerPoly op.enable)
      ([.const (ramTag : F), .const (op.width : F), lowerPoly op.address,
        lowerPoly op.curTs] ++ op.newValue.words.map lowerPoly)
  [pullLookup, pushLookup]

/-- Lower one `TsRangeCheck F` to its `RANGE16` limb push lookups. -/
def lowerTsCheck (chk : TsRangeCheck F) : List (AirLookup F) :=
  chk.limbs.map fun v =>
    AirLookup.push (lowerPoly chk.enable) [.const (range16Tag : F), .main v]

/-- Lower one `Range48Check F` to its `RANGE16` limb push lookups. -/
def lowerRangeCheck (rc : Range48Check F) : List (AirLookup F) :=
  rc.limbs.map fun v =>
    AirLookup.push (lowerPoly rc.enable) [.const (range16Tag : F), .main v]

/-- Lower one `SliceInitOp F` to its `SLICE_INIT` push lookup:
`AirLookup.push (lowerPoly op.enable) [sliceInitTag, width, tIn, len, init..., base, tOut]`. -/
def lowerSliceInitOp (op : SliceInitOp F) : AirLookup F :=
  let args : List (AirExpr F) :=
    [.const (sliceInitTag : F), .const (op.width : F), lowerPoly op.tIn, lowerPoly op.len] ++
      op.init.words.map lowerPoly ++ [lowerPoly op.base, lowerPoly op.tOut]
  AirLookup.push (lowerPoly op.enable) args

/-- Receive lookup arguments of a `MutChip F`.
For mutable chips (`isMutable = true`, `tIn = some v`, `tOut = some e`):
`[callTag, callableId, .main v, inputs..., lowerPoly e, output...]`.
For pure chips (`isMutable = false`, including global `noMemoize = true`):
`[callTag, callableId, inputs..., output...]`. -/
def mutChipReceiveArgs (callableId : String → Nat) (chip : MutChip F) : List (AirExpr F) :=
  let inExprs := (chip.inputs.flatMap MutWireValue.words).map AirExpr.main
  let outExprs := chip.output.words.map lowerPoly
  match chip.isMutable, chip.tIn, chip.tOut with
  | true, some tInVar, some tOutExpr =>
      [.const (callTag : F), .const (callableId chip.name : F), .main tInVar] ++
        inExprs ++ [lowerPoly tOutExpr] ++ outExprs
  | _, _, _ =>
      [.const (callTag : F), .const (callableId chip.name : F)] ++
        inExprs ++ outExprs

/-- Lower a `MutChip F` (activating it with `activationCol := chip.numVars`) under global
`noMemoize : Bool` (from `system.noMemoize`) to a Multi-STARK `CircuitInput F`, matching
`crates/aiur/src/trace/stark/ram.rs`:
- If `chip.usesFixedActiveReceive noMemoize` (`chip.isMutable || noMemoize`):
  no `multCol` is allocated; `mainWidth := chip.numVars + 1` (original vars + `active`),
  and the receive lookup uses fixed multiplicity `active` (`AirLookup.pull (.main activationCol)`).
- If `!chip.usesFixedActiveReceive noMemoize` (memoized pure chip):
  `multCol := chip.numVars + 1`, `mainWidth := chip.numVars + 2`, the padding constraint
  `(1 - active) * multCol = 0` is appended, and receive uses `AirLookup.pull (.main multCol)`.
Also lowers `chip.rangeChecks` (3×16-bit limbs pushed into `range16Tag = 5`) and
`chip.sliceInits` (pushed into `sliceInitTag = 6`). -/
def lowerMutChip (callableId : String → Nat) (noMemoize : Bool) (chip : MutChip F) :
    CircuitInput F :=
  let act := chip.activate
  let activationCol := chip.numVars
  let receiveArgs := mutChipReceiveArgs callableId act
  let sendLookups := act.sends.map (lowerMutSend callableId)
  let romLookups := act.memory.map lowerMutRomAccess
  let ramLookups := act.ramOps.flatMap lowerRamOp
  let rangeLookups := act.tsChecks.flatMap lowerTsCheck ++ act.rangeChecks.flatMap lowerRangeCheck
  let sliceInitLookups := act.sliceInits.map lowerSliceInitOp
  let baseConstraints := act.constraints.map lowerPoly
  if chip.usesFixedActiveReceive noMemoize then
    let receiveLookup := AirLookup.pull (.main activationCol) receiveArgs
    { name := chip.name
      mainWidth := chip.numVars + 1
      constraints := baseConstraints
      lookups := receiveLookup :: sendLookups ++ romLookups ++ ramLookups ++ rangeLookups ++
        sliceInitLookups
      lookupGroupSize := 1 }
  else
    let multCol := chip.numVars + 1
    let receiveLookup := AirLookup.pull (.main multCol) receiveArgs
    let paddingConstraint : AirExpr F :=
      .mul (.sub (.const (1 : F)) (.main activationCol)) (.main multCol)
    { name := chip.name
      mainWidth := chip.numVars + 2
      constraints := baseConstraints ++ [paddingConstraint]
      lookups := receiveLookup :: sendLookups ++ romLookups ++ ramLookups ++ rangeLookups ++
        sliceInitLookups
      lookupGroupSize := 1 }

/-- Lower `<ALLOC:w>` (`mainWidth = 2`: col 0 = `active`, col 1 = `addr`),
matching `build_alloc_circuit` in `crates/aiur/src/trace/stark/ram.rs`. -/
def lowerAllocChip (w : Nat) : CircuitInput F :=
  let active : AirExpr F := .main 0
  let addr : AirExpr F := .main 1
  let transition : AirExpr F := .mul .isTransition (.mainNext 0)
  { name := s!"<ALLOC:{w}>"
    mainWidth := 2
    constraints := [
      .mul active (.sub active (.const (1 : F))),
      .mul transition (.sub active (.const (1 : F))),
      .mul .isFirstRow addr,
      .mul transition (.sub (.sub (.mainNext 1) addr) (.const (1 : F)))
    ]
    lookups := [
      AirLookup.push active [.const (allocTag : F), .const (w : F), addr]
    ]
    lookupGroupSize := 1 }

/-- Lower `<RAM_FINAL:w>` (`mainWidth = w + 3`: col 0 = `active`, col 1 = `addr`,
col 2 = `lastTs`, cols `3 .. w + 2` = `payload`), matching `build_ram_final_circuit`
in `crates/aiur/src/trace/stark/ram.rs`. -/
def lowerRamFinalChip (w : Nat) : CircuitInput F :=
  let active : AirExpr F := .main 0
  let addr : AirExpr F := .main 1
  let lastTs : AirExpr F := .main 2
  let payloadArgs := (List.range w).map fun k => AirExpr.main (3 + k)
  { name := s!"<RAM_FINAL:{w}>"
    mainWidth := w + 3
    constraints := [
      .mul active (.sub active (.const (1 : F)))
    ]
    lookups := [
      AirLookup.pull active
        ([.const (ramTag : F), .const (w : F), addr, lastTs] ++ payloadArgs)
    ]
    lookupGroupSize := 1 }

/-- Lower `<SLICE_INIT:w>` (`mainWidth = 7 + w`:
`[active, is_start, is_end, cur_addr, rem, cur_ts, inv_rem_m1, init_0..init_{w-1}]`),
matching `build_slice_init_circuit` in `crates/aiur/src/trace/stark/ram.rs` and
`Aiur.Mutable.Circuit.Slice.ValidSliceInitTable` 1-for-1:
- All 7 algebraic AIR constraint groups (`active`, `is_start`, `is_end` boolean;
  `(1 - active) * is_start = 0`, `(1 - active) * is_end = 0`; `is_end * (rem - 1) = 0`,
  `cont * (1 - (rem - 1) * inv_rem_m1) = 0` where `cont := active - is_end`;
  first-row `isFirstRow * (active - is_start) = 0`; last-row `isLastRow * cont = 0`;
  transition continuation handoff and `cur_addr + 1`, `cur_ts + 1`, `rem - 1`, constant `init_j`).
- 3 lookups:
  - `pull` on `is_start`: `[sliceInitTag, w, cur_ts, rem, init..., cur_addr, cur_ts + rem]`,
  - `pull` on `active`: `[allocTag, w, cur_addr]`,
  - `push` on `active`: `[ramTag, w, cur_addr, cur_ts, init...]`. -/
def lowerSliceInitChip (w : Nat) : CircuitInput F :=
  let active : AirExpr F := .main 0
  let isStart : AirExpr F := .main 1
  let isEnd : AirExpr F := .main 2
  let curAddr : AirExpr F := .main 3
  let rem : AirExpr F := .main 4
  let curTs : AirExpr F := .main 5
  let invRemM1 : AirExpr F := .main 6
  let nextActive : AirExpr F := .mainNext 0
  let nextIsStart : AirExpr F := .mainNext 1
  let nextCurAddr : AirExpr F := .mainNext 3
  let nextRem : AirExpr F := .mainNext 4
  let nextCurTs : AirExpr F := .mainNext 5
  let cont : AirExpr F := .sub active isEnd
  let remM1 : AirExpr F := .sub rem (.const (1 : F))
  let initArgs := (List.range w).map fun j => AirExpr.main (7 + j)
  let initConstraints := (List.range w).map fun j =>
    AirExpr.mul (.mul .isTransition cont) (.sub (.mainNext (7 + j)) (.main (7 + j)))
  let baseConstraints : List (AirExpr F) := [
    .mul active (.sub active (.const (1 : F))),
    .mul isStart (.sub isStart (.const (1 : F))),
    .mul isEnd (.sub isEnd (.const (1 : F))),
    .mul (.sub (.const (1 : F)) active) isStart,
    .mul (.sub (.const (1 : F)) active) isEnd,
    .mul isEnd remM1,
    .mul cont (.sub (.const (1 : F)) (.mul remM1 invRemM1)),
    .mul .isFirstRow (.sub active isStart),
    .mul .isLastRow cont,
    .mul .isTransition (.sub (.mul nextActive (.sub (.const (1 : F)) nextIsStart)) cont),
    .mul (.mul .isTransition cont) (.sub (.sub nextCurAddr curAddr) (.const (1 : F))),
    .mul (.mul .isTransition cont) (.sub (.sub nextCurTs curTs) (.const (1 : F))),
    .mul (.mul .isTransition cont) (.add (.sub nextRem rem) (.const (1 : F)))
  ]
  let sliceArgs : List (AirExpr F) :=
    [.const (sliceInitTag : F), .const (w : F), curTs, rem] ++
      initArgs ++ [curAddr, .add curTs rem]
  let allocArgs : List (AirExpr F) :=
    [.const (allocTag : F), .const (w : F), curAddr]
  let ramArgs : List (AirExpr F) :=
    [.const (ramTag : F), .const (w : F), curAddr, curTs] ++ initArgs
  { name := s!"<SLICE_INIT:{w}>"
    mainWidth := 7 + w
    constraints := baseConstraints ++ initConstraints
    lookups := [
      AirLookup.pull isStart sliceArgs,
      AirLookup.pull active allocArgs,
      AirLookup.push active ramArgs
    ]
    lookupGroupSize := 1 }

/-- Lower `<RANGE16>` (`mainWidth = 1`, `preprocessed = ⟨1, 2 ^ 16⟩`),
matching `build_range16_circuit` in `crates/aiur/src/trace/stark/ram.rs`. -/
def lowerRange16Chip : CircuitInput F :=
  { name := "<RANGE16>"
    mainWidth := 1
    preprocessed := ⟨1, range16Height⟩
    constraints := []
    lookups := [
      AirLookup.pull (.main 0) [.const (range16Tag : F), .preprocessed 0]
    ]
    lookupGroupSize := 1 }

/-- Assemble the complete lowered Multi-STARK circuit list for a `MutSystem F`:
function chips (under global `system.noMemoize`) + fixed tables + `<ROM:w>` + `<ALLOC:w>` +
`<RAM_FINAL:w>` + `<SLICE_INIT:w>` + `<RANGE16>`, matching `MutableStarkBackend::build` in
`crates/aiur/src/trace/stark/ram.rs`. -/
def lowerMutSystem (callableId : String → Nat) (system : MutSystem F)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2) : List (CircuitInput F) :=
  system.chips.map (lowerMutChip callableId system.noMemoize) ++
    lowerFixedTables (F := F) fixedMaps logBlowup ++
    lowerRomCircuits (F := F) romWidths false ++
    ramWidths.map (lowerAllocChip (F := F)) ++
    ramWidths.map (lowerRamFinalChip (F := F)) ++
    sliceWidths.map (lowerSliceInitChip (F := F)) ++
    [lowerRange16Chip (F := F)]

/-- Compiled and `lookup_groups::retune`-optimized Multi-STARK system for a `MutSystem F`. -/
def lowerMutSystemCompiled [DecidableEq F] (callableId : String → Nat)
    (system : MutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (extDegree : Nat := goldilocksExtDegree) :
    List (CompiledCircuit F) :=
  (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup).map
    (compileRetune logBlowup extDegree)

/-! ### `CircuitInput` Trace Satisfaction & Equivalence with `compileRetune` -/

/-- Row-wise AIR constraint satisfaction for an uncompiled `CircuitInput F`. -/
def InputRowSatisfied (inp : CircuitInput F) (tr : CircuitTrace F) (r : Nat) : Prop :=
  ∀ e ∈ inp.constraints, tr.evalExpr r e = 0

/-- Trace-wide AIR constraint satisfaction for an uncompiled `CircuitInput F`. -/
def InputAirSatisfied (inp : CircuitInput F) (tr : CircuitTrace F) : Prop :=
  ∀ r < tr.height, InputRowSatisfied inp tr r

/-- Per-row LogUp ledger of a `CircuitInput F`. -/
noncomputable def inputRowLedger (inp : CircuitInput F) (tr : CircuitTrace F)
    (r : Nat) : Ledger F :=
  (inp.lookups.map (airLookupLedger tr r)).sum

/-- Circuit-wide LogUp ledger of a `CircuitInput F` summed over rows `0 .. tr.height - 1`. -/
noncomputable def inputLedger (inp : CircuitInput F) (tr : CircuitTrace F) :
    Ledger F :=
  ((List.range tr.height).map (inputRowLedger inp tr)).sum

theorem compileRetune_rowSatisfied_iff [DecidableEq F] (inp : CircuitInput F)
    (logBlowup extDegree : Nat) (tr : CircuitTrace F) (r : Nat) :
    CircuitRowSatisfied (compileRetune logBlowup extDegree inp) tr r ↔
      InputRowSatisfied inp tr r :=
  circuitRowSatisfied_retune_compile_iff inp logBlowup extDegree tr r

theorem compileRetune_airSatisfied_iff [DecidableEq F] (inp : CircuitInput F)
    (logBlowup extDegree : Nat) (tr : CircuitTrace F) :
    CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr ↔
      InputAirSatisfied inp tr := by
  constructor <;> intro h r hr
  · exact (compileRetune_rowSatisfied_iff inp logBlowup extDegree tr r).mp (h r hr)
  · exact (compileRetune_rowSatisfied_iff inp logBlowup extDegree tr r).mpr (h r hr)

theorem compileRetune_rowLedger_eq [DecidableEq F] (inp : CircuitInput F)
    (logBlowup extDegree : Nat) (tr : CircuitTrace F) (r : Nat) :
    circuitRowLedger (compileRetune logBlowup extDegree inp) tr r = inputRowLedger inp tr r :=
  circuitRowLedger_retune_compile_eq inp logBlowup extDegree tr r

theorem compileRetune_ledger_eq [DecidableEq F] (inp : CircuitInput F)
    (logBlowup extDegree : Nat) (tr : CircuitTrace F) :
    circuitLedger (compileRetune logBlowup extDegree inp) tr = inputLedger inp tr :=
  circuitLedger_retune_compile_eq inp logBlowup extDegree tr

end Lowering

/-! ## 3. `<ALLOC:w>` Soundness (`lowerAllocChip_sound`) -/

section AllocChipSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Number of active rows in an `<ALLOC:w>` trace. -/
def allocActiveCount (tr : CircuitTrace F) : Nat :=
  ((List.range tr.height).filter fun r => decide (tr.mainRow r 0 = 1)).length

/-- Extract `OfflineRam.AllocEntry F`s from all active rows (`active = 1`) of an
`<ALLOC:w>` trace. -/
def extractAllocEntries (w : Nat) (tr : CircuitTrace F) : List (OfflineRam.AllocEntry F) :=
  (List.range tr.height).filterMap fun r =>
    if tr.mainRow r 0 = 1 then some ⟨w, tr.mainRow r 1⟩ else none

/-- Helper: integer-cast hom `ℤ →+ F` used to compare integer ledgers with `Ledger F`. -/
def intCastAddHom : ℤ →+ F := Int.castAddHom F

omit [DecidableEq F] in
private theorem allocPushLedger_to_field (allocs : List (OfflineRam.AllocEntry F)) :
    Finsupp.mapDomain (encodeAllocTuple (F := F))
      ((OfflineRam.allocPushLedger allocs).mapRange intCastAddHom intCastAddHom.map_zero) =
    (allocs.map fun a => Finsupp.single (encodeAllocTuple (a.width, a.addr)) (1 : F)).sum := by
  unfold OfflineRam.allocPushLedger
  rw [mapRange_list_sum, mapDomain_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [Function.comp_def, intCastAddHom]

/-- **`<ALLOC:w>` Soundness (`lowerAllocChip_sound`):**
Given any `CircuitTrace F` of height `H := tr.height` satisfying `(lowerAllocChip w).constraints`
(under `OfflineRam.SmallCast F tr.height`):
1. Active rows form a contiguous prefix `0 .. activeCount - 1` (`activeCount ≤ tr.height`),
   every row `r < activeCount` has `active = 1` and `addr = (r : F)`, and every row
   `activeCount ≤ r < tr.height` has `active = 0`;
2. `extractAllocEntries w tr = OfflineRam.consecutiveAllocsForWidth w (allocActiveCount tr)`;
3. `OfflineRam.AllocTableValid (extractAllocEntries w tr)`;
4. `inputLedger (lowerAllocChip w) tr` equals `OfflineRam.allocPushLedger (extractAllocEntries w tr)`
   mapped to `Ledger F` via `encodeAllocTuple` (and is supported solely on `allocTag`). -/
theorem lowerAllocChip_sound (w : Nat) (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerAllocChip w) tr)
    (hsmall : OfflineRam.SmallCast F tr.height) :
    let N := allocActiveCount tr
    N ≤ tr.height ∧
    (∀ r < N, tr.mainRow r 0 = 1 ∧ tr.mainRow r 1 = (r : F)) ∧
    (∀ r, N ≤ r → r < tr.height → tr.mainRow r 0 = 0) ∧
    extractAllocEntries w tr = OfflineRam.consecutiveAllocsForWidth w N ∧
    OfflineRam.AllocTableValid (extractAllocEntries w tr) ∧
    inputLedger (lowerAllocChip w) tr =
      Finsupp.mapDomain (encodeAllocTuple (F := F))
        ((OfflineRam.allocPushLedger (extractAllocEntries w tr)).mapRange
          intCastAddHom intCastAddHom.map_zero) := by
  -- 1. Extract the 4 algebraic row/transition constraints.
  have h01 : ∀ r < tr.height, tr.mainRow r 0 = 0 ∨ tr.mainRow r 0 = 1 := by
    intro r hr
    have h := hsat r hr
      (.mul (.main 0) (.sub (.main 0) (.const (1 : F)))) (by simp [lowerAllocChip])
    simp only [CircuitTrace.evalExpr, AirExpr.eval] at h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hprev : ∀ r, r + 1 < tr.height → tr.mainRow (r + 1) 0 = 1 → tr.mainRow r 0 = 1 := by
    intro r hr1 hact1
    have h := hsat r (by omega)
      (.mul (.mul .isTransition (.mainNext 0)) (.sub (.main 0) (.const (1 : F))))
      (by simp [lowerAllocChip])
    simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, hr1, ↓reduceIte,
      one_mul, hact1] at h
    exact sub_eq_zero.mp h
  have hfirst : 0 < tr.height → tr.mainRow 0 1 = 0 := by
    intro h0
    have h := hsat 0 h0 (.mul .isFirstRow (.main 1)) (by simp [lowerAllocChip])
    simpa [CircuitTrace.evalExpr, AirExpr.eval] using h
  have hstep : ∀ r, r + 1 < tr.height → tr.mainRow (r + 1) 0 = 1 →
      tr.mainRow (r + 1) 1 = tr.mainRow r 1 + 1 := by
    intro r hr1 hact1
    have h := hsat r (by omega)
      (.mul (.mul .isTransition (.mainNext 0)) (.sub (.sub (.mainNext 1) (.main 1)) (.const (1 : F))))
      (by simp [lowerAllocChip])
    simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, hr1, ↓reduceIte,
      one_mul, hact1] at h
    linear_combination h
  -- 2. Downward closure of active rows.
  have hdown : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < tr.height → tr.mainRow r₂ 0 = 1 → tr.mainRow r₁ 0 = 1 := by
    intro r₁ r₂ hle hr₂ hact₂
    induction r₂ with
    | zero =>
        have h0 : r₁ = 0 := by omega
        subst h0; exact hact₂
    | succ k ih =>
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · exact hact₂
        · exact ih (by omega) (by omega) (hprev k hr₂ hact₂)
  -- 3. Identify the prefix cutoff `M` = first inactive row (or `tr.height`).
  let M : Nat :=
    match (List.range tr.height).find? (fun r => decide (tr.mainRow r 0 ≠ 1)) with
    | some k => k
    | none => tr.height
  have hMle : M ≤ tr.height := by
    dsimp only [M]
    cases hf : (List.range tr.height).find? (fun r => decide (tr.mainRow r 0 ≠ 1)) with
    | none => exact le_rfl
    | some k => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))
  have hMact : ∀ r < M, tr.mainRow r 0 = 1 := by
    intro r hr
    by_contra hne
    dsimp only [M] at hr
    cases hf : (List.range tr.height).find? (fun r => decide (tr.mainRow r 0 ≠ 1)) with
    | none =>
        rw [hf] at hr
        have hnone := List.find?_eq_none.mp hf r (List.mem_range.mpr hr)
        exact hnone (by simp [hne])
    | some k =>
        rw [hf] at hr
        have ⟨_, i, hilt, hik, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
        simp only [List.length_range, List.getElem_range] at hilt hik
        subst hik
        have hfalse := hbefore r hr
        simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, not_not] at hfalse
        exact hne hfalse
  have hMinact : ∀ r, M ≤ r → r < tr.height → tr.mainRow r 0 = 0 := by
    intro r hMr hr
    have hM0 : tr.mainRow M 0 = 0 := by
      have hMlt : M < tr.height := by omega
      dsimp only [M] at hMlt ⊢
      cases hf : (List.range tr.height).find? (fun r => decide (tr.mainRow r 0 ≠ 1)) with
      | none =>
          rw [hf] at hMlt
          exact absurd hMlt (Nat.lt_irrefl _)
      | some k =>
          rw [hf] at hMlt
          have hkNe : tr.mainRow k 0 ≠ 1 :=
            of_decide_eq_true (List.find?_some (p := fun r => decide (tr.mainRow r 0 ≠ 1)) hf)
          rcases h01 k hMlt with h0 | h1
          · exact h0
          · exact absurd h1 hkNe
    rcases h01 r hr with h0 | h1
    · exact h0
    · exfalso
      have hM1 := hdown M r hMr hr h1
      rw [hM0] at hM1
      exact zero_ne_one hM1
  -- 4. Prove `allocActiveCount tr = M`.
  have hsplit : List.range tr.height = List.range M ++ List.range' M (tr.height - M) := by
    have h := (List.range'_append (s := 0) (m := M) (n := tr.height - M) (step := 1)).symm
    simpa [List.range_eq_range', Nat.add_sub_of_le hMle] using h
  have hcountEq : allocActiveCount tr = M := by
    unfold allocActiveCount
    rw [hsplit, List.filter_append, List.length_append]
    have h1 : (List.range M).filter (fun r => decide (tr.mainRow r 0 = 1)) = List.range M := by
      rw [List.filter_eq_self]
      intro r hr
      simp [hMact r (List.mem_range.mp hr)]
    have h2 : (List.range' M (tr.height - M)).filter (fun r => decide (tr.mainRow r 0 = 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      rcases List.mem_range'.mp hr with ⟨i, hi, rfl⟩
      have hz := hMinact (M + i) (by omega) (by omega)
      simp [hz]
    rw [h1, h2]
    simp
  -- 5. Consecutive addresses on active prefix `0 .. M - 1`.
  have haddr : ∀ r < M, tr.mainRow r 1 = (r : F) := by
    intro r
    induction r with
    | zero =>
        intro h0
        simpa using hfirst (by omega)
    | succ k ih =>
        intro hk1
        have hact1 : tr.mainRow (k + 1) 0 = 1 := hMact (k + 1) hk1
        rw [hstep k (by omega) hact1, ih (by omega)]
        push_cast; ring
  -- 6. `extractAllocEntries w tr = consecutiveAllocsForWidth w M`.
  have hextract : extractAllocEntries w tr = OfflineRam.consecutiveAllocsForWidth w M := by
    unfold extractAllocEntries OfflineRam.consecutiveAllocsForWidth
    rw [hsplit, List.filterMap_append]
    have h1 : ∀ k ≤ M, (List.range k).filterMap (fun r =>
        if tr.mainRow r 0 = 1 then some ({ width := w, addr := tr.mainRow r 1 } : OfflineRam.AllocEntry F)
        else none) = (List.range k).map fun (i : Nat) => ({ width := w, addr := (i : F) } : OfflineRam.AllocEntry F) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          rw [List.range_succ, List.filterMap_append, List.map_append, ih (by omega)]
          simp [hMact j (by omega), haddr j (by omega)]
    have h2 : (List.range' M (tr.height - M)).filterMap (fun r =>
        if tr.mainRow r 0 = 1 then some ({ width := w, addr := tr.mainRow r 1 } : OfflineRam.AllocEntry F)
        else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r hr
      rcases List.mem_range'.mp hr with ⟨i, hi, rfl⟩
      have hz := hMinact (M + i) (by omega) (by omega)
      simp [hz]
    rw [h1 M le_rfl, h2, List.append_nil]
  -- 7. Ledger equality.
  have hled : inputLedger (lowerAllocChip w) tr =
      Finsupp.mapDomain (encodeAllocTuple (F := F))
        ((OfflineRam.allocPushLedger (extractAllocEntries w tr)).mapRange
          intCastAddHom intCastAddHom.map_zero) := by
    rw [allocPushLedger_to_field, hextract]
    unfold inputLedger inputRowLedger OfflineRam.consecutiveAllocsForWidth
    rw [hsplit, List.map_append, List.sum_append]
    have h1 : ((List.range M).map fun r =>
        ((lowerAllocChip w).lookups.map (airLookupLedger tr r)).sum) =
      ((List.range M).map fun (i : Nat) =>
        Finsupp.single (encodeAllocTuple (w, (i : F))) (1 : F)) := by
      apply List.map_congr_left
      intro r hr
      have hrM : r < M := List.mem_range.mp hr
      simp [lowerAllocChip, airLookupLedger, AirLookup.push, encodeAllocTuple,
        CircuitTrace.evalExpr, AirExpr.eval, hMact r hrM, haddr r hrM]
    have h2 : ((List.range' M (tr.height - M)).map fun r =>
        ((lowerAllocChip w).lookups.map (airLookupLedger tr r)).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro L hL
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
      rcases List.mem_range'.mp hr with ⟨i, hi, rfl⟩
      have hz := hMinact (M + i) (by omega) (by omega)
      simp [lowerAllocChip, airLookupLedger, AirLookup.push, CircuitTrace.evalExpr,
        AirExpr.eval, hz]
    rw [h1, h2, add_zero, List.map_map]
    rfl
  -- 8. Assemble all 6 conclusions.
  dsimp only
  rw [hcountEq]
  refine ⟨hMle, fun r hr => ⟨hMact r hr, haddr r hr⟩, hMinact, hextract, ?_, hled⟩
  rw [hextract]
  exact OfflineRam.allocTableValid_consecutiveForWidth hsmall hMle

/-- Every nonzero tuple in `inputLedger (lowerAllocChip w) tr` lies on the `allocTag` bus. -/
theorem lowerAllocChip_ledger_support (w : Nat) (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerAllocChip w) tr t ≠ 0 → t.head? = some (allocTag : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, lowerAllocChip, List.map_singleton, List.sum_singleton,
    airLookupLedger, AirLookup.push, Finsupp.single_apply] at hne
  split at hne
  · rename_i heq
    rw [← heq]
    simp [CircuitTrace.evalExpr, AirExpr.eval]
  · exact absurd rfl hne

/-- Multi-width `<ALLOC:w>` soundness: across distinct `ramWidths`, the combined
extracted allocation table satisfies `OfflineRam.AllocTableValid` and matches the
sum of `<ALLOC:w>` circuit ledgers. -/
theorem lowerAllocChips_sound {bound : Nat} (hsmall : OfflineRam.SmallCast F bound)
    (ramWidths : List Nat) (hnd : ramWidths.Nodup)
    (allocTraces : List (CircuitTrace F))
    (hsat : List.Forall₂ InputAirSatisfied
      (ramWidths.map (lowerAllocChip (F := F))) allocTraces)
    (hheights : ∀ tr ∈ allocTraces, tr.height ≤ bound) :
    let allocs := (List.zipWith extractAllocEntries ramWidths allocTraces).flatten
    allocs = OfflineRam.consecutiveAllocs
      (List.zipWith (fun w tr => (w, allocActiveCount tr)) ramWidths allocTraces) ∧
    OfflineRam.AllocTableValid allocs ∧
    allocs.length ≤ (allocTraces.map CircuitTrace.height).sum ∧
    (∀ a ∈ allocs, a.width ∈ ramWidths) ∧
    (List.zipWith inputLedger (ramWidths.map (lowerAllocChip (F := F))) allocTraces).sum =
      Finsupp.mapDomain (encodeAllocTuple (F := F))
        ((OfflineRam.allocPushLedger allocs).mapRange intCastAddHom intCastAddHom.map_zero) := by
  have hlen : allocTraces.length = ramWidths.length := by
    have := hsat.length_eq
    simpa using this.symm
  have hper : ∀ i (hi : i < ramWidths.length),
      let w := ramWidths[i]
      let tr := allocTraces[i]'(hlen ▸ hi)
      allocActiveCount tr ≤ tr.height ∧
      extractAllocEntries w tr = OfflineRam.consecutiveAllocsForWidth w (allocActiveCount tr) ∧
      inputLedger (lowerAllocChip w) tr =
        Finsupp.mapDomain (encodeAllocTuple (F := F))
          ((OfflineRam.allocPushLedger (extractAllocEntries w tr)).mapRange
            intCastAddHom intCastAddHom.map_zero) := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerAllocChip (F := F) ramWidths[i])
        (allocTraces[i]'(hlen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsat).2 i (by simp [hi]) (by simp [hlen, hi])
      simpa using this
    have hleI : (allocTraces[i]'(hlen ▸ hi)).height ≤ bound :=
      hheights _ (List.getElem_mem (hlen ▸ hi))
    have hsound := lowerAllocChip_sound ramWidths[i] (allocTraces[i]'(hlen ▸ hi)) hsatI
      (OfflineRam.smallCast_mono hsmall hleI)
    exact ⟨hsound.1, hsound.2.2.2.1, hsound.2.2.2.2.2⟩
  have heqConsec :
      (List.zipWith extractAllocEntries ramWidths allocTraces).flatten =
        OfflineRam.consecutiveAllocs
          (List.zipWith (fun w tr => (w, allocActiveCount tr)) ramWidths allocTraces) := by
    unfold OfflineRam.consecutiveAllocs
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < ramWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_zipWith, List.getElem_map]
      exact (hper i hi).2.1
  have hvalid : OfflineRam.AllocTableValid
      (List.zipWith extractAllocEntries ramWidths allocTraces).flatten := by
    rw [heqConsec]
    refine OfflineRam.allocTableValid_consecutive ?_ hsmall ?_
    · have hfst : (List.zipWith (fun w tr => (w, allocActiveCount tr)) ramWidths allocTraces).map
          Prod.fst = ramWidths := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          simp
      rwa [hfst]
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < ramWidths.length := by simp [hlen] at hi; exact hi
      simp only [List.getElem_zipWith]
      exact (hper i hi').1.trans (hheights _ (List.getElem_mem (hlen ▸ hi')))
  have hlenLe : (List.zipWith extractAllocEntries ramWidths allocTraces).flatten.length ≤
      (allocTraces.map CircuitTrace.height).sum := by
    rw [heqConsec]
    unfold OfflineRam.consecutiveAllocs
    rw [List.length_flatMap]
    have hmap : ((List.zipWith (fun w tr => (w, allocActiveCount tr)) ramWidths allocTraces).map
        fun x => (OfflineRam.consecutiveAllocsForWidth (F := F) x.1 x.2).length) =
        (List.zipWith (fun _ tr => allocActiveCount tr) ramWidths allocTraces) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp [OfflineRam.consecutiveAllocsForWidth]
    rw [hmap]
    clear heqConsec hvalid hmap
    induction ramWidths generalizing allocTraces with
    | nil => cases allocTraces <;> simp
    | cons w ws ih =>
        cases allocTraces with
        | nil => simp at hlen
        | cons tr trs =>
            simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
            have h0 : allocActiveCount tr ≤ tr.height := by
              have := (hper 0 (by simp)).1
              simpa using this
            have hsat' := (List.forall₂_cons.mp hsat).2
            have hh' : ∀ t ∈ trs, t.height ≤ bound := fun t ht => hheights t (List.mem_cons_of_mem _ ht)
            have hlen' : trs.length = ws.length := by simpa using hlen
            have hper' : ∀ i (hi : i < ws.length),
                let w' := ws[i]
                let tr' := trs[i]'(hlen' ▸ hi)
                allocActiveCount tr' ≤ tr'.height ∧
                extractAllocEntries w' tr' = OfflineRam.consecutiveAllocsForWidth w' (allocActiveCount tr') ∧
                inputLedger (lowerAllocChip w') tr' =
                  Finsupp.mapDomain (encodeAllocTuple (F := F))
                    ((OfflineRam.allocPushLedger (extractAllocEntries w' tr')).mapRange
                      intCastAddHom intCastAddHom.map_zero) := fun i hi => by
              have h := hper (i + 1) (by simp [hi])
              simpa [List.getElem_cons_succ] using h
            have hrest := ih (List.nodup_cons.mp hnd).2 trs hsat' hh' hlen' hper'
            omega
  have hmemW : ∀ a ∈ (List.zipWith extractAllocEntries ramWidths allocTraces).flatten,
      a.width ∈ ramWidths := by
    intro a ha
    rw [heqConsec] at ha
    obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < ramWidths.length := by simp [hlen] at hi; exact hi
    simp only [List.getElem_zipWith] at hap
    rw [OfflineRam.mem_consecutiveAllocsForWidth hap]
    exact List.getElem_mem hi'
  have hled :
      (List.zipWith inputLedger (ramWidths.map (lowerAllocChip (F := F))) allocTraces).sum =
        Finsupp.mapDomain (encodeAllocTuple (F := F))
          ((OfflineRam.allocPushLedger
            (List.zipWith extractAllocEntries ramWidths allocTraces).flatten).mapRange
              intCastAddHom intCastAddHom.map_zero) := by
    rw [allocPushLedger_to_field, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < ramWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_zipWith, List.getElem_map]
      rw [(hper i hi).2.2, allocPushLedger_to_field]
  exact ⟨heqConsec, hvalid, hlenLe, hmemW, hled⟩

end AllocChipSoundness

/-! ## 4. `<RAM_FINAL:w>` Soundness (`lowerRamFinalChip_sound`) -/

section RamFinalChipSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Extract `OfflineRam.FinalEntry F`s from all active rows (`active = 1`) of a
`<RAM_FINAL:w>` trace. -/
def extractRamFinalEntries (w : Nat) (tr : CircuitTrace F) : List (OfflineRam.FinalEntry F) :=
  (List.range tr.height).filterMap fun r =>
    if tr.mainRow r 0 = 1 then
      some { width := w
             addr := tr.mainRow r 1
             lastTs := tr.mainRow r 2
             lastVal := (List.range w).map fun k => tr.mainRow r (3 + k) }
    else none

omit [DecidableEq F] in
private theorem ramFinalPullLedger_to_field (finals : List (OfflineRam.FinalEntry F)) :
    -(Finsupp.mapDomain (encodeRamTuple (F := F))
        ((OfflineRam.ramFinalPullLedger finals).mapRange intCastAddHom intCastAddHom.map_zero)) =
    (finals.map fun f =>
      Finsupp.single (encodeRamTuple (f.width, f.addr, f.lastTs, f.lastVal)) (-1 : F)).sum := by
  induction finals with
  | nil => simp [OfflineRam.ramFinalPullLedger]
  | cons f rest ih =>
      simp only [OfflineRam.ramFinalPullLedger, List.map_cons, List.sum_cons,
        Finsupp.mapRange_add intCastAddHom.map_add, Finsupp.mapDomain_add, neg_add] at ih ⊢
      rw [ih]
      simp [intCastAddHom, Finsupp.single_neg]

/-- **`<RAM_FINAL:w>` Soundness (`lowerRamFinalChip_sound`):**
Given any `CircuitTrace F` satisfying `(lowerRamFinalChip w).constraints`:
1. Every row `r < tr.height` has `active ∈ {0, 1}`;
2. Every inactive row (`active = 0`) has zero row ledger;
3. Every extracted `FinalEntry` has `width = w` and `lastVal.length = w`, and
   `(extractRamFinalEntries w tr).length ≤ tr.height`;
4. `inputLedger (lowerRamFinalChip w) tr` equals `-OfflineRam.ramFinalPullLedger (extractRamFinalEntries w tr)`
   mapped to `Ledger F` via `encodeRamTuple`. -/
theorem lowerRamFinalChip_sound (w : Nat) (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerRamFinalChip w) tr) :
    (∀ r < tr.height, tr.mainRow r 0 = 0 ∨ tr.mainRow r 0 = 1) ∧
    (∀ r < tr.height, tr.mainRow r 0 = 0 → inputRowLedger (lowerRamFinalChip w) tr r = 0) ∧
    (∀ f ∈ extractRamFinalEntries w tr, f.width = w ∧ f.lastVal.length = w) ∧
    (extractRamFinalEntries w tr).length ≤ tr.height ∧
    inputLedger (lowerRamFinalChip w) tr =
      -(Finsupp.mapDomain (encodeRamTuple (F := F))
        ((OfflineRam.ramFinalPullLedger (extractRamFinalEntries w tr)).mapRange
          intCastAddHom intCastAddHom.map_zero)) := by
  have h01 : ∀ r < tr.height, tr.mainRow r 0 = 0 ∨ tr.mainRow r 0 = 1 := by
    intro r hr
    have h := hsat r hr
      (.mul (.main 0) (.sub (.main 0) (.const (1 : F)))) (by simp [lowerRamFinalChip])
    simp only [CircuitTrace.evalExpr, AirExpr.eval] at h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hinact : ∀ r < tr.height, tr.mainRow r 0 = 0 →
      inputRowLedger (lowerRamFinalChip w) tr r = 0 := by
    intro r _ hz
    simp [inputRowLedger, lowerRamFinalChip, airLookupLedger, AirLookup.pull,
      CircuitTrace.evalExpr, AirExpr.eval, hz]
  have hwf : ∀ f ∈ extractRamFinalEntries w tr, f.width = w ∧ f.lastVal.length = w := by
    intro f hf
    unfold extractRamFinalEntries at hf
    obtain ⟨r, _, hsome⟩ := List.mem_filterMap.mp hf
    split_ifs at hsome with h1
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp
  have hlen : (extractRamFinalEntries w tr).length ≤ tr.height := by
    unfold extractRamFinalEntries
    exact (List.length_filterMap_le _ _).trans (by simp)
  have hled : inputLedger (lowerRamFinalChip w) tr =
      -(Finsupp.mapDomain (encodeRamTuple (F := F))
        ((OfflineRam.ramFinalPullLedger (extractRamFinalEntries w tr)).mapRange
          intCastAddHom intCastAddHom.map_zero)) := by
    rw [ramFinalPullLedger_to_field]
    unfold inputLedger extractRamFinalEntries
    have haux : ∀ (rs : List Nat), (∀ r ∈ rs, tr.mainRow r 0 = 0 ∨ tr.mainRow r 0 = 1) →
        (rs.map (inputRowLedger (lowerRamFinalChip w) tr)).sum =
        ((rs.filterMap fun r =>
          if tr.mainRow r 0 = 1 then
            some ({ width := w, addr := tr.mainRow r 1, lastTs := tr.mainRow r 2,
                    lastVal := (List.range w).map fun k => tr.mainRow r (3 + k) } : OfflineRam.FinalEntry F)
          else none).map fun f =>
            Finsupp.single (encodeRamTuple (f.width, f.addr, f.lastTs, f.lastVal)) (-1 : F)).sum := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rest ih =>
          simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
          have hih := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
          rcases hrs r List.mem_cons_self with h0 | h1
          · simp only [h0, zero_ne_one, ↓reduceIte]
            have hr0 : inputRowLedger (lowerRamFinalChip w) tr r = 0 := by
              simp [inputRowLedger, lowerRamFinalChip, airLookupLedger, AirLookup.pull,
                CircuitTrace.evalExpr, AirExpr.eval, h0]
            rw [hr0, zero_add, hih]
          · simp only [h1, ↓reduceIte, List.map_cons, List.sum_cons]
            rw [hih]
            congr 1
            simp [inputRowLedger, lowerRamFinalChip, airLookupLedger, AirLookup.pull,
              encodeRamTuple, CircuitTrace.evalExpr, AirExpr.eval, h1, List.map_map,
              Function.comp_def]
    exact haux (List.range tr.height) (fun r hr => h01 r (List.mem_range.mp hr))
  exact ⟨h01, hinact, hwf, hlen, hled⟩

/-- Every nonzero tuple in `inputLedger (lowerRamFinalChip w) tr` lies on the `ramTag` bus. -/
theorem lowerRamFinalChip_ledger_support (w : Nat) (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerRamFinalChip w) tr t ≠ 0 → t.head? = some (ramTag : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, lowerRamFinalChip, List.map_singleton, List.sum_singleton,
    airLookupLedger, AirLookup.pull, Finsupp.single_apply] at hne
  split at hne
  · rename_i heq
    rw [← heq]
    simp [CircuitTrace.evalExpr, AirExpr.eval]
  · exact absurd rfl hne

/-- Multi-width `<RAM_FINAL:w>` soundness across `ramWidths`. -/
theorem lowerRamFinalChips_sound (ramWidths : List Nat)
    (ramFinalTraces : List (CircuitTrace F))
    (hsat : List.Forall₂ InputAirSatisfied
      (ramWidths.map (lowerRamFinalChip (F := F))) ramFinalTraces) :
    let finals := (List.zipWith extractRamFinalEntries ramWidths ramFinalTraces).flatten
    (∀ f ∈ finals, f.width ∈ ramWidths ∧ f.lastVal.length = f.width) ∧
    (List.zipWith inputLedger (ramWidths.map (lowerRamFinalChip (F := F))) ramFinalTraces).sum =
      -(Finsupp.mapDomain (encodeRamTuple (F := F))
        ((OfflineRam.ramFinalPullLedger finals).mapRange intCastAddHom intCastAddHom.map_zero)) := by
  have hlen : ramFinalTraces.length = ramWidths.length := by
    have := hsat.length_eq
    simpa using this.symm
  have hper : ∀ i (hi : i < ramWidths.length),
      let w := ramWidths[i]
      let tr := ramFinalTraces[i]'(hlen ▸ hi)
      (∀ f ∈ extractRamFinalEntries w tr, f.width = w ∧ f.lastVal.length = w) ∧
      inputLedger (lowerRamFinalChip w) tr =
        -(Finsupp.mapDomain (encodeRamTuple (F := F))
          ((OfflineRam.ramFinalPullLedger (extractRamFinalEntries w tr)).mapRange
            intCastAddHom intCastAddHom.map_zero)) := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerRamFinalChip (F := F) ramWidths[i])
        (ramFinalTraces[i]'(hlen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsat).2 i (by simp [hi]) (by simp [hlen, hi])
      simpa using this
    have hsound := lowerRamFinalChip_sound ramWidths[i] (ramFinalTraces[i]'(hlen ▸ hi)) hsatI
    exact ⟨hsound.2.2.1, hsound.2.2.2.2⟩
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨es, hes, hfEs⟩ := List.mem_flatten.mp hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hes
    have hi' : i < ramWidths.length := by simp [hlen] at hi; exact hi
    simp only [List.getElem_zipWith] at hfEs
    obtain ⟨hw, hlv⟩ := (hper i hi').1 f hfEs
    exact ⟨hw ▸ List.getElem_mem hi', hw ▸ hlv⟩
  · rw [ramFinalPullLedger_to_field, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < ramWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_zipWith, List.getElem_map]
      rw [(hper i hi).2, ramFinalPullLedger_to_field]

end RamFinalChipSoundness

/-! ## 5. `<RANGE16>` Soundness (`lowerRange16Chip_sound`) -/

section Range16ChipSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Trusted preprocessed table specification for `<RANGE16>`: height `≤ 2^16` and
`prepRow r 0 = (r : F)` for every row `r < tr.height`. -/
def Range16PrepValid (tr : CircuitTrace F) : Prop :=
  tr.height ≤ range16Height ∧ ∀ r < tr.height, tr.prepRow r 0 = (r : F)

/-- Every nonzero tuple in `inputLedger lowerRange16Chip tr` lies on `range16Tag`
(unconditionally, without preprocessed assumptions). -/
theorem lowerRange16Chip_ledger_tag (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerRange16Chip (F := F)) tr t ≠ 0 → t.head? = some (range16Tag : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, lowerRange16Chip, List.map_singleton, List.sum_singleton,
    airLookupLedger, AirLookup.pull, Finsupp.single_apply] at hne
  split at hne
  · rename_i heq
    rw [← heq]
    simp [CircuitTrace.evalExpr, AirExpr.eval]
  · exact absurd rfl hne

/-- Support of `inputLedger lowerRange16Chip tr` under `Range16PrepValid tr`:
every nonzero tuple has the form `[range16Tag, (n : F)]` with `n < 2 ^ 16`. -/
theorem lowerRange16Chip_ledger_support (tr : CircuitTrace F)
    (hprep : Range16PrepValid tr) :
    ∀ t, inputLedger (lowerRange16Chip (F := F)) tr t ≠ 0 →
      ∃ n : Nat, n < 2 ^ 16 ∧ t = encodeRange16Tuple (n : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  have hrLt : r < tr.height := List.mem_range.mp hr
  simp only [Function.comp_apply, lowerRange16Chip, List.map_singleton, List.sum_singleton,
    airLookupLedger, AirLookup.pull, Finsupp.single_apply] at hne
  split at hne
  · rename_i heq
    refine ⟨r, lt_of_lt_of_le hrLt hprep.1, ?_⟩
    rw [← heq]
    simp [encodeRange16Tuple, CircuitTrace.evalExpr, AirExpr.eval, hprep.2 r hrLt]
  · exact absurd rfl hne

private theorem range16_push_sum_apply (pushes : List F) (x : F) :
    (pushes.map fun y => Finsupp.single (encodeRange16Tuple y) (1 : F)).sum
      (encodeRange16Tuple x) = (pushes.count x : F) := by
  induction pushes with
  | nil => simp
  | cons y rest ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons,
        Finsupp.single_apply]
      by_cases hyx : y = x
      · subst hyx
        simp [Nat.cast_add, add_comm]
      · have hne : encodeRange16Tuple y ≠ encodeRange16Tuple x := by
          intro h
          simp only [encodeRange16Tuple, List.cons.injEq, true_and, and_true] at h
          exact hyx h
        simp [hne, beq_false_of_ne hyx]

/-- **`<RANGE16>` Soundness (`lowerRange16Chip_sound`):**
Given a `<RANGE16>` trace with `prepRow r 0 = (r : F)` (`r < 2 ^ 16`) and a balanced
`range16Tag` ledger against a list `pushes : List F` of unit-weight limb pushes
whose total count satisfies `pushes.length < bound` under `SmallCast F bound`
(e.g. `pushes.length < char(F)`), every pushed value `x ∈ pushes` satisfies
`∃ n : Nat, n < 2 ^ 16 ∧ x = (n : F)`. -/
theorem lowerRange16Chip_sound {bound : Nat} (hsmall : OfflineRam.SmallCast F bound)
    (tr : CircuitTrace F) (hprep : Range16PrepValid tr)
    (pushes : List F) (hlen : pushes.length < bound)
    (hbal : (pushes.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum +
      inputLedger (lowerRange16Chip (F := F)) tr = 0) :
    ∀ x ∈ pushes, ∃ n : Nat, n < 2 ^ 16 ∧ x = (n : F) := by
  intro x hx
  have hcntPos : 0 < pushes.count x := List.count_pos_iff.mpr hx
  have hcntLt : pushes.count x < bound := lt_of_le_of_lt List.count_le_length hlen
  have hcntNe : (pushes.count x : F) ≠ 0 := by
    intro h0
    have := hsmall (pushes.count x) hcntLt h0
    omega
  have hbalAt := congrArg (fun L : Ledger F => L (encodeRange16Tuple x)) hbal
  simp only [Finsupp.add_apply, Finsupp.zero_apply, range16_push_sum_apply] at hbalAt
  have hchipNe : inputLedger (lowerRange16Chip (F := F)) tr (encodeRange16Tuple x) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hbalAt
    exact hcntNe hbalAt
  obtain ⟨n, hn, heq⟩ := lowerRange16Chip_ledger_support tr hprep (encodeRange16Tuple x) hchipNe
  simp only [encodeRange16Tuple, List.cons.injEq, true_and, and_true] at heq
  exact ⟨n, hn, heq⟩

end Range16ChipSoundness

/-! ## 5b. `<SLICE_INIT:w>` Soundness (`lowerSliceInitChip_sound`) -/

section SliceInitChipSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Decode row `r` of a `<SLICE_INIT:w>` `CircuitTrace F` into a `Slice.SliceInitRow F`. -/
def toSliceInitRow (w : Nat) (tr : CircuitTrace F) (r : Nat) : Slice.SliceInitRow F :=
  { active := tr.mainRow r 0
    isStart := tr.mainRow r 1
    isEnd := tr.mainRow r 2
    curAddr := tr.mainRow r 3
    rem := tr.mainRow r 4
    curTs := tr.mainRow r 5
    invRemM1 := tr.mainRow r 6
    init := (List.range w).map fun j => tr.mainRow r (7 + j) }

/-- Extract all trace rows of `<SLICE_INIT:w>` as `List (Slice.SliceInitRow F)`. -/
def extractSliceInitRows (w : Nat) (tr : CircuitTrace F) : List (Slice.SliceInitRow F) :=
  (List.range tr.height).map (toSliceInitRow w tr)

private theorem eq_zero_or_one_of_mul_sub_one {x : F} (h : x * (x - 1) = 0) :
    x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with hx | hx
  · exact Or.inl hx
  · exact Or.inr (sub_eq_zero.mp hx)

private theorem sliceInit_row_ledger_eq (w : Nat) (tr : CircuitTrace F) (r : Nat)
    (hAct : tr.mainRow r 0 = 0 ∨ tr.mainRow r 0 = 1)
    (hStart : tr.mainRow r 1 = 0 ∨ tr.mainRow r 1 = 1) :
    let row := toSliceInitRow w tr r
    inputRowLedger (lowerSliceInitChip w) tr r =
      (if row.isStart = 1 then
        Finsupp.single (encodeSliceInitCall
          { width := w, tStart := row.curTs, len := row.rem, init := row.init,
            base := row.curAddr, tOut := row.curTs + row.rem }) (-1 : F)
       else 0) +
      (if row.active = 1 then
        Finsupp.single (encodeAllocTuple (w, row.curAddr)) (-1 : F)
       else 0) +
      (if row.active = 1 then
        Finsupp.single (encodeRamTuple (w, row.curAddr, row.curTs, row.init)) (1 : F)
       else 0) := by
  dsimp only
  unfold inputRowLedger lowerSliceInitChip
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hL0 : airLookupLedger tr r
      (AirLookup.pull (.main 1)
        ([.const (sliceInitTag : F), .const (w : F), .main 5, .main 4] ++
          ((List.range w).map fun j => AirExpr.main (7 + j)) ++
          [.main 3, .add (.main 5) (.main 4)])) =
      if (toSliceInitRow w tr r).isStart = 1 then
        Finsupp.single (encodeSliceInitCall
          { width := w
            tStart := (toSliceInitRow w tr r).curTs
            len := (toSliceInitRow w tr r).rem
            init := (toSliceInitRow w tr r).init
            base := (toSliceInitRow w tr r).curAddr
            tOut := (toSliceInitRow w tr r).curTs + (toSliceInitRow w tr r).rem }) (-1 : F)
      else 0 := by
    rcases hStart with h0 | h1
    · simp [airLookupLedger, AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval,
        toSliceInitRow, h0]
    · simp only [airLookupLedger, AirLookup.pull, encodeSliceInitCall, toSliceInitRow,
        CircuitTrace.evalExpr, AirExpr.eval, h1, ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil, List.map_map, Function.comp_def, List.cons_append, List.nil_append]
  have hL1 : airLookupLedger tr r
      (AirLookup.pull (.main 0) [.const (allocTag : F), .const (w : F), .main 3]) =
      if (toSliceInitRow w tr r).active = 1 then
        Finsupp.single (encodeAllocTuple (w, (toSliceInitRow w tr r).curAddr)) (-1 : F)
      else 0 := by
    rcases hAct with h0 | h1
    · simp [airLookupLedger, AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval,
        toSliceInitRow, h0]
    · simp [airLookupLedger, AirLookup.pull, encodeAllocTuple, toSliceInitRow,
        CircuitTrace.evalExpr, AirExpr.eval, h1]
  have hL2 : airLookupLedger tr r
      (AirLookup.push (.main 0)
        ([.const (ramTag : F), .const (w : F), .main 3, .main 5] ++
          ((List.range w).map fun j => AirExpr.main (7 + j)))) =
      if (toSliceInitRow w tr r).active = 1 then
        Finsupp.single (encodeRamTuple
          (w, (toSliceInitRow w tr r).curAddr, (toSliceInitRow w tr r).curTs,
            (toSliceInitRow w tr r).init)) (1 : F)
      else 0 := by
    rcases hAct with h0 | h1
    · simp [airLookupLedger, AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval,
        toSliceInitRow, h0]
    · simp only [airLookupLedger, AirLookup.push, encodeRamTuple, toSliceInitRow,
        CircuitTrace.evalExpr, AirExpr.eval, h1, ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil, List.map_map, Function.comp_def, List.cons_append, List.nil_append]
  rw [hL0, hL1, hL2, add_assoc]

/-- **`<SLICE_INIT:w>` Soundness (`lowerSliceInitChip_sound`):**
Given any `CircuitTrace F` satisfying `(lowerSliceInitChip w).constraints`:
1. `rows := extractSliceInitRows w tr` has `rows.length = tr.height` and satisfies
   `Slice.ValidSliceInitTable w rows` (all 7 AIR constraint groups);
2. `inputLedger (lowerSliceInitChip w) tr` equals the exact sum of:
   - `SLICE_INIT` pulls (`-1`) over `Slice.sliceInitCalls w rows`,
   - `ALLOC` pulls (`-1`) over `Slice.sliceInitAllocs w rows`, and
   - `RAM` pushes (`+1`) over `Slice.sliceInitRamEvents w rows`. -/
theorem lowerSliceInitChip_sound (w : Nat) (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerSliceInitChip w) tr) :
    let rows := extractSliceInitRows w tr
    rows.length = tr.height ∧
    Slice.ValidSliceInitTable w rows ∧
    inputLedger (lowerSliceInitChip w) tr =
      ((Slice.sliceInitCalls w rows).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
      ((Slice.sliceInitAllocs w rows).map fun a =>
        Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum +
      ((Slice.sliceInitRamEvents w rows).map fun t =>
        Finsupp.single (encodeRamTuple t) (1 : F)).sum := by
  have hBase : ∀ r < tr.height,
      tr.mainRow r 0 * (tr.mainRow r 0 - 1) = 0 ∧
      tr.mainRow r 1 * (tr.mainRow r 1 - 1) = 0 ∧
      tr.mainRow r 2 * (tr.mainRow r 2 - 1) = 0 ∧
      (1 - tr.mainRow r 0) * tr.mainRow r 1 = 0 ∧
      (1 - tr.mainRow r 0) * tr.mainRow r 2 = 0 ∧
      tr.mainRow r 2 * (tr.mainRow r 4 - 1) = 0 ∧
      (tr.mainRow r 0 - tr.mainRow r 2) * (1 - (tr.mainRow r 4 - 1) * tr.mainRow r 6) = 0 ∧
      (if r = 0 then (1 : F) else 0) * (tr.mainRow r 0 - tr.mainRow r 1) = 0 ∧
      (if r + 1 = tr.height then (1 : F) else 0) * (tr.mainRow r 0 - tr.mainRow r 2) = 0 ∧
      (if r + 1 < tr.height then (1 : F) else 0) *
        (tr.nextRow r 0 * (1 - tr.nextRow r 1) - (tr.mainRow r 0 - tr.mainRow r 2)) = 0 ∧
      ((if r + 1 < tr.height then (1 : F) else 0) * (tr.mainRow r 0 - tr.mainRow r 2)) *
        (tr.nextRow r 3 - tr.mainRow r 3 - 1) = 0 ∧
      ((if r + 1 < tr.height then (1 : F) else 0) * (tr.mainRow r 0 - tr.mainRow r 2)) *
        (tr.nextRow r 5 - tr.mainRow r 5 - 1) = 0 ∧
      ((if r + 1 < tr.height then (1 : F) else 0) * (tr.mainRow r 0 - tr.mainRow r 2)) *
        (tr.nextRow r 4 - tr.mainRow r 4 + 1) = 0 ∧
      (∀ j < w, ((if r + 1 < tr.height then (1 : F) else 0) * (tr.mainRow r 0 - tr.mainRow r 2)) *
        (tr.nextRow r (7 + j) - tr.mainRow r (7 + j)) = 0) := by
    intro r hr
    have hrSat := hsat r hr
    have hmem : ∀ e ∈ (lowerSliceInitChip (F := F) w).constraints, tr.evalExpr r e = 0 := hrSat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.main 0) (.sub (.main 0) (.const 1))) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.main 1) (.sub (.main 1) (.const 1))) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.main 2) (.sub (.main 2) (.const 1))) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.sub (.const 1) (.main 0)) (.main 1)) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.sub (.const 1) (.main 0)) (.main 2)) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.main 2) (.sub (.main 4) (.const 1))) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.sub (.main 0) (.main 2))
          (.sub (.const 1) (.mul (.sub (.main 4) (.const 1)) (.main 6))))
          (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul .isFirstRow (.sub (.main 0) (.main 1))) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul .isLastRow (.sub (.main 0) (.main 2))) (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul .isTransition
          (.sub (.mul (.mainNext 0) (.sub (.const 1) (.mainNext 1)))
            (.sub (.main 0) (.main 2))))
          (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.mul .isTransition (.sub (.main 0) (.main 2)))
          (.sub (.sub (.mainNext 3) (.main 3)) (.const 1)))
          (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.mul .isTransition (.sub (.main 0) (.main 2)))
          (.sub (.sub (.mainNext 5) (.main 5)) (.const 1)))
          (by simp [lowerSliceInitChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (AirExpr.mul (.mul .isTransition (.sub (.main 0) (.main 2)))
          (.add (.sub (.mainNext 4) (.main 4)) (.const 1)))
          (by simp [lowerSliceInitChip])
    · intro j hj
      have hcon : AirExpr.mul (.mul .isTransition (.sub (.main 0) (.main 2)))
          (.sub (.mainNext (7 + j)) (.main (7 + j))) ∈
          (lowerSliceInitChip (F := F) w).constraints := by
        simp only [lowerSliceInitChip, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨j, hj, rfl⟩
      simpa [CircuitTrace.evalExpr, AirExpr.eval] using hmem _ hcon
  have hContEq : ∀ r < tr.height,
      tr.mainRow r 0 * (1 - tr.mainRow r 2) = tr.mainRow r 0 - tr.mainRow r 2 := by
    intro r hr
    have hInEnd := (hBase r hr).2.2.2.2.1
    linear_combination hInEnd
  have hTable : Slice.ValidSliceInitTable w (extractSliceInitRows w tr) :=
    { row_init_len := by
        intro row hrow
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
        simp [toSliceInitRow]
      row_active_bool := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        have h := (hBase r (List.mem_range.mp hr)).1
        dsimp only [toSliceInitRow]
        linear_combination -h
      row_isStart_bool := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        have h := (hBase r (List.mem_range.mp hr)).2.1
        dsimp only [toSliceInitRow]
        linear_combination -h
      row_isEnd_bool := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        have h := (hBase r (List.mem_range.mp hr)).2.2.1
        dsimp only [toSliceInitRow]
        linear_combination -h
      row_inactive_start := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).2.2.2.1
      row_inactive_end := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).2.2.2.2.1
      row_end_rem := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).2.2.2.2.2.1
      row_cont_rem_ne_one := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).2.2.2.2.2.2.1
      first_row := by
        intro hpos
        have hpos' : 0 < tr.height := by simpa [extractSliceInitRows] using hpos
        have hInStart := (hBase 0 hpos').2.2.2.1
        have hFirst := (hBase 0 hpos').2.2.2.2.2.2.2.1
        simp only [↓reduceIte, one_mul] at hFirst
        simp only [extractSliceInitRows, List.getElem_map, List.getElem_range, toSliceInitRow]
        linear_combination hFirst + hInStart
      last_row := by
        intro hpos
        have hpos' : 0 < tr.height := by simpa [extractSliceInitRows] using hpos
        have hlastLt : tr.height - 1 < tr.height := by omega
        have hInEnd := (hBase (tr.height - 1) hlastLt).2.2.2.2.1
        have hLast := (hBase (tr.height - 1) hlastLt).2.2.2.2.2.2.2.2.1
        have hEq : tr.height - 1 + 1 = tr.height := by omega
        simp only [hEq, ↓reduceIte, one_mul] at hLast
        simp only [extractSliceInitRows, List.length_map, List.length_range, List.getElem_map,
          List.getElem_range, toSliceInitRow]
        linear_combination hLast + hInEnd
      adj_cont_start := by
        intro i hi
        have hi' : i + 1 < tr.height := by simpa [extractSliceInitRows] using hi
        have hTrans := (hBase i (by omega)).2.2.2.2.2.2.2.2.2.1
        simp only [hi', ↓reduceIte, one_mul, CircuitTrace.nextRow] at hTrans
        simp only [extractSliceInitRows, List.getElem_map, List.getElem_range, toSliceInitRow]
        rw [hContEq i (by omega)]
        exact sub_eq_zero.mp hTrans
      adj_curAddr := by
        intro i hi
        have hi' : i + 1 < tr.height := by simpa [extractSliceInitRows] using hi
        have hAddr := (hBase i (by omega)).2.2.2.2.2.2.2.2.2.2.1
        simp only [hi', ↓reduceIte, one_mul, CircuitTrace.nextRow] at hAddr
        simp only [extractSliceInitRows, List.getElem_map, List.getElem_range, toSliceInitRow]
        rw [hContEq i (by omega)]
        exact hAddr
      adj_curTs := by
        intro i hi
        have hi' : i + 1 < tr.height := by simpa [extractSliceInitRows] using hi
        have hTs := (hBase i (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
        simp only [hi', ↓reduceIte, one_mul, CircuitTrace.nextRow] at hTs
        simp only [extractSliceInitRows, List.getElem_map, List.getElem_range, toSliceInitRow]
        rw [hContEq i (by omega)]
        exact hTs
      adj_rem := by
        intro i hi
        have hi' : i + 1 < tr.height := by simpa [extractSliceInitRows] using hi
        have hRem := (hBase i (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [hi', ↓reduceIte, one_mul, CircuitTrace.nextRow] at hRem
        simp only [extractSliceInitRows, List.getElem_map, List.getElem_range, toSliceInitRow]
        rw [hContEq i (by omega)]
        exact hRem
      adj_init := by
        intro i hi j hj
        have hi' : i + 1 < tr.height := by simpa [extractSliceInitRows] using hi
        have hInit := (hBase i (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2 j hj
        simp only [hi', ↓reduceIte, one_mul, CircuitTrace.nextRow] at hInit
        simp only [extractSliceInitRows, List.getElem_map, List.getElem_range, toSliceInitRow,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.getD_some]
        rw [hContEq i (by omega)]
        exact hInit }
  have hLedger : inputLedger (lowerSliceInitChip w) tr =
      ((Slice.sliceInitCalls w (extractSliceInitRows w tr)).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
      ((Slice.sliceInitAllocs w (extractSliceInitRows w tr)).map fun a =>
        Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum +
      ((Slice.sliceInitRamEvents w (extractSliceInitRows w tr)).map fun t =>
        Finsupp.single (encodeRamTuple t) (1 : F)).sum := by
    unfold inputLedger extractSliceInitRows
    have haux : ∀ (rs : List Nat),
        (∀ r ∈ rs, tr.mainRow r 0 = 0 ∨ tr.mainRow r 0 = 1) →
        (∀ r ∈ rs, tr.mainRow r 1 = 0 ∨ tr.mainRow r 1 = 1) →
        (rs.map (inputRowLedger (lowerSliceInitChip w) tr)).sum =
        ((Slice.sliceInitCalls w (rs.map (toSliceInitRow w tr))).map fun c =>
          Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
        ((Slice.sliceInitAllocs w (rs.map (toSliceInitRow w tr))).map fun a =>
          Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum +
        ((Slice.sliceInitRamEvents w (rs.map (toSliceInitRow w tr))).map fun t =>
          Finsupp.single (encodeRamTuple t) (1 : F)).sum := by
      intro rs hAct hStart
      induction rs with
      | nil => simp [Slice.sliceInitCalls, Slice.sliceInitAllocs, Slice.sliceInitRamEvents]
      | cons r rest ih =>
          have hih := ih
            (fun x hx => hAct x (List.mem_cons_of_mem _ hx))
            (fun x hx => hStart x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons]
          rw [hih, sliceInit_row_ledger_eq w tr r (hAct r List.mem_cons_self)
            (hStart r List.mem_cons_self)]
          simp only [Slice.sliceInitCalls, Slice.sliceInitAllocs, Slice.sliceInitRamEvents,
            List.filterMap_cons]
          split_ifs <;> simp <;> abel
    exact haux (List.range tr.height)
      (fun r hr => eq_zero_or_one_of_mul_sub_one (hBase r (List.mem_range.mp hr)).1)
      (fun r hr => eq_zero_or_one_of_mul_sub_one (hBase r (List.mem_range.mp hr)).2.1)
  exact ⟨by simp [extractSliceInitRows], hTable, hLedger⟩

/-- Compiled/retuned corollary of `lowerSliceInitChip_sound`, starting directly from
`CircuitAirSatisfied` and `circuitLedger`. -/
theorem lowerSliceInitChip_sound_compiled (w : Nat) (logBlowup extDegree : Nat)
    (tr : CircuitTrace F)
    (hsat : CircuitAirSatisfied (compileRetune logBlowup extDegree (lowerSliceInitChip w)) tr) :
    let rows := extractSliceInitRows w tr
    rows.length = tr.height ∧
    Slice.ValidSliceInitTable w rows ∧
    circuitLedger (compileRetune logBlowup extDegree (lowerSliceInitChip w)) tr =
      ((Slice.sliceInitCalls w rows).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
      ((Slice.sliceInitAllocs w rows).map fun a =>
        Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum +
      ((Slice.sliceInitRamEvents w rows).map fun t =>
        Finsupp.single (encodeRamTuple t) (1 : F)).sum := by
  have hsat' := (compileRetune_airSatisfied_iff (lowerSliceInitChip w)
    logBlowup extDegree tr).mp hsat
  rw [compileRetune_ledger_eq]
  exact lowerSliceInitChip_sound w tr hsat'

/-- Unconditional bus support of `inputLedger (lowerSliceInitChip w) tr`:
every nonzero tuple lies on one of `{sliceInitTag, allocTag, ramTag}`. -/
theorem lowerSliceInitChip_ledger_support (w : Nat) (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerSliceInitChip w) tr t ≠ 0 →
      t.head? = some (sliceInitTag : F) ∨ t.head? = some (allocTag : F) ∨
      t.head? = some (ramTag : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, Tiling.System.ledger_list_sum, List.map_map] at hne
  obtain ⟨v2, hv2, hne2⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv2
  simp only [Function.comp_apply, lowerSliceInitChip, List.mem_cons, List.not_mem_nil,
    or_false] at hl hne2
  rcases hl with rfl | rfl | rfl
  · simp only [airLookupLedger, AirLookup.pull, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inl (by simp [CircuitTrace.evalExpr, AirExpr.eval])
    · exact absurd rfl hne2
  · simp only [airLookupLedger, AirLookup.pull, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inr (Or.inl (by simp [CircuitTrace.evalExpr, AirExpr.eval]))
    · exact absurd rfl hne2
  · simp only [airLookupLedger, AirLookup.push, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inr (Or.inr (by simp [CircuitTrace.evalExpr, AirExpr.eval]))
    · exact absurd rfl hne2

/-- Per-bus projections of `inputLedger (lowerSliceInitChip w) tr` under
`OfflineRam.SmallCast F 7`. -/
theorem lowerSliceInitChip_ledger_buses (hsmall : OfflineRam.SmallCast F 7)
    (w : Nat) (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerSliceInitChip w) tr) :
    let rows := extractSliceInitRows w tr
    let L := inputLedger (lowerSliceInitChip w) tr
    restrictBus sliceInitTag L =
      ((Slice.sliceInitCalls w rows).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum ∧
    restrictBus allocTag L =
      ((Slice.sliceInitAllocs w rows).map fun a =>
        Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum ∧
    restrictBus ramTag L =
      ((Slice.sliceInitRamEvents w rows).map fun t =>
        Finsupp.single (encodeRamTuple t) (1 : F)).sum := by
  dsimp only
  have ⟨_, _, hLed⟩ := lowerSliceInitChip_sound w tr hsat
  set rows := extractSliceInitRows w tr
  set Lsi : Ledger F :=
    ((Slice.sliceInitCalls w rows).map fun c =>
      Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum
  set Lal : Ledger F :=
    ((Slice.sliceInitAllocs w rows).map fun a =>
      Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum
  set Lra : Ledger F :=
    ((Slice.sliceInitRamEvents w rows).map fun t =>
      Finsupp.single (encodeRamTuple t) (1 : F)).sum
  have hSuppSi : ∀ t, Lsi t ≠ 0 → t.head? = some (sliceInitTag : F) := by
    intro t ht
    simp only [Lsi, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hSuppAl : ∀ t, Lal t ≠ 0 → t.head? = some (allocTag : F) := by
    intro t ht
    simp only [Lal, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hSuppRa : ∀ t, Lra t ≠ 0 → t.head? = some (ramTag : F) := by
    intro t ht
    simp only [Lra, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hDisj : ∀ (src dst : Nat) (L : Ledger F), (src : F) ≠ (dst : F) →
      (∀ t, L t ≠ 0 → t.head? = some (src : F)) → restrictBus dst L = 0 :=
    fun _ dst _ hne h => restrictBus_eq_zero_of_disjoint dst fun t ht hEq => by
      rw [h t ht] at hEq
      exact hne (Option.some.inj hEq)
  rw [hLed]
  refine ⟨?_, ?_, ?_⟩
  · simp only [restrictBus_add,
      restrictBus_eq_self_of_support sliceInitTag hSuppSi,
      hDisj allocTag sliceInitTag Lal (allocTag_ne_sliceInitTag hsmall) hSuppAl,
      hDisj ramTag sliceInitTag Lra (ramTag_ne_sliceInitTag hsmall) hSuppRa,
      add_zero]
  · simp only [restrictBus_add,
      hDisj sliceInitTag allocTag Lsi (allocTag_ne_sliceInitTag hsmall).symm hSuppSi,
      restrictBus_eq_self_of_support allocTag hSuppAl,
      hDisj ramTag allocTag Lra (ramTag_ne_allocTag hsmall) hSuppRa,
      zero_add, add_zero]
  · simp only [restrictBus_add,
      hDisj sliceInitTag ramTag Lsi (ramTag_ne_sliceInitTag hsmall).symm hSuppSi,
      hDisj allocTag ramTag Lal (ramTag_ne_allocTag hsmall).symm hSuppAl,
      restrictBus_eq_self_of_support ramTag hSuppRa,
      zero_add]

/-- Concrete contiguous slice-initialization segment extracted from `<SLICE_INIT:w>`. -/
structure SliceSegment (F : Type) where
  width : Nat
  len : Nat
  base : F
  tStart : F
  init : List F
  deriving Repr, BEq, DecidableEq

/-- View a contiguous `<SLICE_INIT:w>` segment `(len ≥ 1)` as a leaf
`Telescoping.ActiveMutRow (MutBusMsg F) F` with `ownTicks = len` and zero subcalls. -/
def sliceSegmentToActiveRow (seg : SliceSegment F) :
    Telescoping.ActiveMutRow (MutBusMsg F) F :=
  { claim := ⟨.sliceInit seg.width (seg.len : F) seg.init seg.base,
              seg.tStart, seg.tStart + (seg.len : F)⟩
    steps := (List.range (seg.len - 1)).map fun (k : Nat) =>
      .ramTick (seg.tStart + ((k + 1 : Nat) : F)) }

omit [DecidableEq F] in
theorem sliceSegmentToActiveRow_validTiming (seg : SliceSegment F) (hlen : 1 ≤ seg.len) :
    (sliceSegmentToActiveRow seg).ValidTiming := by
  unfold sliceSegmentToActiveRow Telescoping.ActiveMutRow.ValidTiming
  dsimp only
  have haux : ∀ (m : Nat) (cur : F),
      Telescoping.ValidSteps cur
        ((List.range m).map fun (k : Nat) =>
          (Telescoping.MutStep.ramTick (cur + (k : F)) : Telescoping.MutStep (MutBusMsg F) F))
        (cur + (m : F)) := by
    intro m
    induction m with
    | zero => intro cur; simp [Telescoping.ValidSteps]
    | succ m ih =>
        intro cur
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Telescoping.ValidSteps, Nat.cast_zero, add_zero, true_and]
        have hstep := ih (cur + 1)
        have hfin : (cur + 1) + (m : F) = cur + ((m + 1 : Nat) : F) := by push_cast; ring
        rw [hfin] at hstep
        have hmap : ((List.range m).map (fun k : Nat =>
            (Telescoping.MutStep.ramTick (cur + ((k + 1 : Nat) : F)) :
              Telescoping.MutStep (MutBusMsg F) F))) =
            ((List.range m).map fun k : Nat =>
              (Telescoping.MutStep.ramTick ((cur + 1) + (k : F)) :
                Telescoping.MutStep (MutBusMsg F) F)) := by
          apply List.map_congr_left
          intro k _
          congr 1
          push_cast; ring
        change Telescoping.ValidSteps (cur + 1)
          ((List.range m).map fun k : Nat =>
            Telescoping.MutStep.ramTick (cur + ((k + 1 : Nat) : F))) _
        rw [hmap]
        exact hstep
  have h1 := haux (seg.len - 1) (seg.tStart + 1)
  have hmapEq : ((List.range (seg.len - 1)).map fun (k : Nat) =>
      (Telescoping.MutStep.ramTick ((seg.tStart + 1) + (k : F)) :
        Telescoping.MutStep (MutBusMsg F) F)) =
      ((List.range (seg.len - 1)).map fun (k : Nat) =>
        (Telescoping.MutStep.ramTick (seg.tStart + ((k + 1 : Nat) : F)) :
          Telescoping.MutStep (MutBusMsg F) F)) := by
    apply List.map_congr_left
    intro k _
    congr 1
    push_cast; ring
  have hfinEq : (seg.tStart + 1) + ((seg.len - 1 : Nat) : F) = seg.tStart + (seg.len : F) := by
    have hnat : 1 + (seg.len - 1) = seg.len := by omega
    have hcast : ((1 + (seg.len - 1) : Nat) : F) = (seg.len : F) := congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination hcast
  rw [hmapEq, hfinEq] at h1
  exact h1

omit [DecidableEq F] in
theorem sliceSegmentToActiveRow_mutCalls (seg : SliceSegment F) :
    (sliceSegmentToActiveRow seg).mutCalls = [] := by
  unfold sliceSegmentToActiveRow Telescoping.ActiveMutRow.mutCalls
  dsimp only
  rw [List.filterMap_map]
  simp [Function.comp_def, Telescoping.MutStep.mutCall?]

omit [DecidableEq F] in
theorem sliceSegmentToActiveRow_ownTicks (seg : SliceSegment F) (hlen : 1 ≤ seg.len) :
    (sliceSegmentToActiveRow seg).ownTicks = seg.len := by
  unfold sliceSegmentToActiveRow Telescoping.ActiveMutRow.ownTicks
  dsimp only
  have hfilt : (((List.range (seg.len - 1)).map fun (k : Nat) =>
      (Telescoping.MutStep.ramTick (seg.tStart + ((k + 1 : Nat) : F)) :
        Telescoping.MutStep (MutBusMsg F) F)).filter Telescoping.MutStep.isRamTick) =
      ((List.range (seg.len - 1)).map fun (k : Nat) =>
        (Telescoping.MutStep.ramTick (seg.tStart + ((k + 1 : Nat) : F)) :
          Telescoping.MutStep (MutBusMsg F) F)) := by
    rw [List.filter_eq_self]
    intro s hs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    rfl
  rw [hfilt, List.length_map, List.length_range]
  omega

/-- Deterministic segment extractor over `Goldilocks.F` using `ZMod.val` on `c.len`. -/
def extractSliceSegmentsGF (w : Nat) (tr : CircuitTrace Aiur.Library.U32.Goldilocks.F) :
    List (SliceSegment Aiur.Library.U32.Goldilocks.F) :=
  (Slice.sliceInitCalls w (extractSliceInitRows w tr)).map fun c =>
    { width := w, len := c.len.val, base := c.base, tStart := c.tStart, init := c.init }

/-- Deterministic segment extractor across all `(sliceWidths, sliceInitTraces)` over `Goldilocks.F`. -/
def extractSystemSliceSegmentsGF (sliceWidths : List Nat)
    (sliceInitTraces : List (CircuitTrace Aiur.Library.U32.Goldilocks.F)) :
    List (SliceSegment Aiur.Library.U32.Goldilocks.F) :=
  (List.zipWith extractSliceSegmentsGF sliceWidths sliceInitTraces).flatten

/-- Exact segment soundness of `extractSliceSegmentsGF` from `lowerSliceInitChip_sound` +
`Slice.sliceInit_segments_sound`. -/
theorem extractSliceSegmentsGF_spec (w : Nat)
    (tr : CircuitTrace Aiur.Library.U32.Goldilocks.F)
    (hsat : InputAirSatisfied (lowerSliceInitChip w) tr)
    (hH : tr.height + 2 ≤ Aiur.Library.U32.Goldilocks.modulus) :
    let rows := extractSliceInitRows w tr
    let segs := extractSliceSegmentsGF w tr
    Slice.ValidSliceInitTable w rows ∧
    (∀ s ∈ segs, s.width = w ∧ 1 ≤ s.len ∧ s.len ≤ tr.height ∧
      (s.len : Aiur.Library.U32.Goldilocks.F) ≠ 0 ∧ s.init.length = w) ∧
    (segs.map (·.len)).sum ≤ tr.height ∧
    Slice.sliceInitCalls w rows = segs.map (fun s =>
      { width := w, tStart := s.tStart, len := (s.len : Aiur.Library.U32.Goldilocks.F),
        init := s.init, base := s.base,
        tOut := s.tStart + (s.len : Aiur.Library.U32.Goldilocks.F) }) ∧
    Slice.sliceInitAllocs w rows = segs.flatMap (fun s =>
      (List.range s.len).map fun (k : Nat) =>
        { width := w, addr := s.base + (k : Aiur.Library.U32.Goldilocks.F) }) ∧
    Slice.sliceInitRamEvents w rows = segs.flatMap (fun s =>
      (List.range s.len).map fun (k : Nat) =>
        (w, s.base + (k : Aiur.Library.U32.Goldilocks.F),
          s.tStart + (k : Aiur.Library.U32.Goldilocks.F), s.init)) := by
  dsimp only
  obtain ⟨hlenRows, hTable, _⟩ := lowerSliceInitChip_sound w tr hsat
  have hSmall : OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F
      ((extractSliceInitRows w tr).length + 2) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by omega)
  obtain ⟨rawSegs, hRaw, hSum, hCalls, hAllocs, hRam⟩ :=
    Slice.sliceInit_segments_sound hTable hSmall
  have hSegsEq : extractSliceSegmentsGF w tr =
      rawSegs.map (fun s => ⟨w, s.1, s.2.1, s.2.2.1, s.2.2.2⟩) := by
    unfold extractSliceSegmentsGF
    rw [hCalls, List.map_map]
    apply List.map_congr_left
    intro s hs
    have hsLe : s.1 ≤ tr.height := by rw [← hlenRows]; exact (hRaw s hs).2.1
    have hval : ((s.1 : Aiur.Library.U32.Goldilocks.F).val) = s.1 :=
      ZMod.val_natCast_of_lt (by omega)
    simp [Function.comp_def, hval]
  refine ⟨hTable, ?_, ?_, ?_, ?_, ?_⟩
  · intro seg hseg
    rw [hSegsEq] at hseg
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
    rcases hRaw s hs with ⟨h1, h2, h3, h4⟩
    exact ⟨rfl, h1, hlenRows ▸ h2, h3, h4⟩
  · rw [hSegsEq, List.map_map]
    simpa [Function.comp_def, hlenRows] using hSum
  · rw [hSegsEq, List.map_map]
    simpa [Function.comp_def] using hCalls
  · rw [hSegsEq, List.flatMap_map]
    simpa [Function.comp_def] using hAllocs
  · rw [hSegsEq, List.flatMap_map]
    simpa [Function.comp_def] using hRam

/-- Multi-width `<SLICE_INIT:w>` soundness across `sliceWidths`. -/
theorem lowerSliceInitChips_sound (hsmall : OfflineRam.SmallCast F 7)
    (sliceWidths : List Nat) (sliceInitTraces : List (CircuitTrace F))
    (hsat : List.Forall₂ InputAirSatisfied
      (sliceWidths.map (lowerSliceInitChip (F := F))) sliceInitTraces) :
    let allCalls := (List.zipWith (fun w tr => Slice.sliceInitCalls w (extractSliceInitRows w tr))
      sliceWidths sliceInitTraces).flatten
    let allAllocs := (List.zipWith (fun w tr => Slice.sliceInitAllocs w (extractSliceInitRows w tr))
      sliceWidths sliceInitTraces).flatten
    let allRam := (List.zipWith (fun w tr => Slice.sliceInitRamEvents w (extractSliceInitRows w tr))
      sliceWidths sliceInitTraces).flatten
    let L := (List.zipWith inputLedger
      (sliceWidths.map (lowerSliceInitChip (F := F))) sliceInitTraces).sum
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (sliceInitTraces[i]'(by
          have h := hsat.length_eq; simp at h; omega)))) ∧
    restrictBus sliceInitTag L =
      (allCalls.map fun c => Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum ∧
    restrictBus allocTag L =
      (allAllocs.map fun a => Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum ∧
    restrictBus ramTag L =
      (allRam.map fun t => Finsupp.single (encodeRamTuple t) (1 : F)).sum := by
  have hlen : sliceInitTraces.length = sliceWidths.length := by
    have := hsat.length_eq
    simpa using this.symm
  have hper : ∀ i (hi : i < sliceWidths.length),
      let w := sliceWidths[i]
      let tr := sliceInitTraces[i]'(hlen ▸ hi)
      let rows := extractSliceInitRows w tr
      Slice.ValidSliceInitTable w rows ∧
      restrictBus sliceInitTag (inputLedger (lowerSliceInitChip w) tr) =
        ((Slice.sliceInitCalls w rows).map fun c =>
          Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum ∧
      restrictBus allocTag (inputLedger (lowerSliceInitChip w) tr) =
        ((Slice.sliceInitAllocs w rows).map fun a =>
          Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : F)).sum ∧
      restrictBus ramTag (inputLedger (lowerSliceInitChip w) tr) =
        ((Slice.sliceInitRamEvents w rows).map fun t =>
          Finsupp.single (encodeRamTuple t) (1 : F)).sum := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerSliceInitChip (F := F) sliceWidths[i])
        (sliceInitTraces[i]'(hlen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsat).2 i (by simp [hi]) (by simp [hlen, hi])
      simpa using this
    exact ⟨(lowerSliceInitChip_sound _ _ hsatI).2.1,
      lowerSliceInitChip_ledger_buses hsmall _ _ hsatI⟩
  dsimp only
  refine ⟨fun i hi => (hper i hi).1, ?_, ?_, ?_⟩
  · rw [restrictBus_list_sum, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith]
      exact (hper i hi).2.1
  · rw [restrictBus_list_sum, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith]
      exact (hper i hi).2.2.1
  · rw [restrictBus_list_sum, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith]
      exact (hper i hi).2.2.2

private def nvSliceRow : Nat → Nat → Aiur.Library.U32.Goldilocks.F
  | 0 => fun
      | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 1
      | 6 => (2 : Aiur.Library.U32.Goldilocks.F)⁻¹ | 7 => 42 | _ => 0
  | 1 => fun
      | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 42 | _ => 0
  | 2 => fun
      | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 0 | 7 => 42 | _ => 0
  | 3 => fun
      | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 2 | 5 => 10 | 6 => 1 | 7 => 99 | _ => 0
  | 4 => fun
      | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 1 | 5 => 11 | 6 => 0 | 7 => 99 | _ => 0
  | _ => fun _ => 0

private def nvSliceTrace : CircuitTrace Aiur.Library.U32.Goldilocks.F :=
  { height := 6
    mainRow := nvSliceRow
    prepRow := fun _ _ => 0 }

private theorem nvSliceTrace_sat :
    InputAirSatisfied (lowerSliceInitChip (F := Aiur.Library.U32.Goldilocks.F) 1) nvSliceTrace := by
  let GF := Aiur.Library.U32.Goldilocks.F
  have h2ne : (2 : GF) ≠ 0 := by
    intro h0
    have h2 : (2 : Nat) = 0 := smallCast_goldilocks_seven 2 (by norm_num) (by simpa using h0)
    omega
  intro r hr e he
  simp only [lowerSliceInitChip, List.range_one, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  have hr6 : r < 6 := hr
  have hrow : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, nvSliceTrace,
        nvSliceRow, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    all_goals (try ring); try (rw [inv_mul_cancel₀ h2ne]; ring)
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, nvSliceTrace,
        nvSliceRow, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    all_goals ring
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, nvSliceTrace,
        nvSliceRow, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    all_goals ring
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, nvSliceTrace,
        nvSliceRow, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    all_goals ring
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, nvSliceTrace,
        nvSliceRow, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    all_goals ring
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, nvSliceTrace,
        nvSliceRow, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    all_goals ring

/-- Non-vacuity witness for `<SLICE_INIT:1>` AIR lowering & soundness:
a concrete 6-row Goldilocks `CircuitTrace` containing 2 contiguous segments
(`len = 3, base = 0, tStart = 1, init = [42]` and `len = 2, base = 3, tStart = 10, init = [99]`)
plus 1 trailing inactive padding row, instantiating `InputAirSatisfied (lowerSliceInitChip 1) tr`,
`CircuitAirSatisfied (compileRetune 2 goldilocksExtDegree (lowerSliceInitChip 1)) tr`,
`lowerSliceInitChip_sound`, `lowerSliceInitChip_sound_compiled`, and
`extractSliceSegmentsGF_spec`. -/
theorem lowerSliceInitChip_sound_nonvacuity :
    ∃ tr : CircuitTrace Aiur.Library.U32.Goldilocks.F,
      InputAirSatisfied (lowerSliceInitChip 1) tr ∧
      CircuitAirSatisfied (compileRetune 2 goldilocksExtDegree (lowerSliceInitChip 1)) tr ∧
      Slice.ValidSliceInitTable 1 (extractSliceInitRows 1 tr) ∧
      extractSliceSegmentsGF 1 tr =
        [{ width := 1, len := 3, base := 0, tStart := 1, init := [42] },
         { width := 1, len := 2, base := 3, tStart := 10, init := [99] }] ∧
      circuitLedger (compileRetune 2 goldilocksExtDegree (lowerSliceInitChip 1)) tr =
        ((Slice.sliceInitCalls 1 (extractSliceInitRows 1 tr)).map fun c =>
          Finsupp.single (encodeSliceInitCall c) (-1 : Aiur.Library.U32.Goldilocks.F)).sum +
        ((Slice.sliceInitAllocs 1 (extractSliceInitRows 1 tr)).map fun a =>
          Finsupp.single (encodeAllocTuple (a.width, a.addr))
            (-1 : Aiur.Library.U32.Goldilocks.F)).sum +
        ((Slice.sliceInitRamEvents 1 (extractSliceInitRows 1 tr)).map fun t =>
          Finsupp.single (encodeRamTuple t) (1 : Aiur.Library.U32.Goldilocks.F)).sum := by
  let GF := Aiur.Library.U32.Goldilocks.F
  have hsat := nvSliceTrace_sat
  have hsatComp : CircuitAirSatisfied
      (compileRetune 2 goldilocksExtDegree (lowerSliceInitChip 1)) nvSliceTrace :=
    (compileRetune_airSatisfied_iff (lowerSliceInitChip 1) 2 goldilocksExtDegree nvSliceTrace).mpr
      hsat
  obtain ⟨_, hTable, hLed⟩ :=
    lowerSliceInitChip_sound_compiled 1 2 goldilocksExtDegree nvSliceTrace hsatComp
  have hSegs : extractSliceSegmentsGF 1 nvSliceTrace =
      [{ width := 1, len := 3, base := 0, tStart := 1, init := [42] },
       { width := 1, len := 2, base := 3, tStart := 10, init := [99] }] := by
    have h0ne1 : (0 : GF) ≠ 1 := zero_ne_one
    have hval3 : (3 : GF).val = 3 := ZMod.val_natCast_of_lt (by
      unfold Aiur.Library.U32.Goldilocks.modulus; norm_num)
    have hval2 : (2 : GF).val = 2 := ZMod.val_natCast_of_lt (by
      unfold Aiur.Library.U32.Goldilocks.modulus; norm_num)
    have hrange6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
    simp only [extractSliceSegmentsGF, extractSliceInitRows, nvSliceTrace, hrange6, List.map_cons,
      List.map_nil, toSliceInitRow, List.range_one, nvSliceRow, Slice.sliceInitCalls,
      List.filterMap_cons, List.filterMap_nil, ↓reduceIte, h0ne1, hval3, hval2]
  exact ⟨nvSliceTrace, hsat, hsatComp, hTable, hSegs, hLed⟩

end SliceInitChipSoundness

/-! ## 6. Function Chip Row Soundness (`lowerMutChip_row_sound`) -/

section MutChipRowSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Every `TsRangeCheck` in `chip` has 3 limbs `[l0, l1, l2]` whose linear decomposition
`enable * (curTs - prevTs - 1 - (l0 + 2^16*l1 + 2^32*l2)) = 0` is enforced by
`chip.constraints` (true for every chip produced by `Aiur.Mutable.Circuit.compile`). -/
def TsChecksConstrained (chip : MutChip F) : Prop :=
  ∀ chk ∈ chip.tsChecks, ∃ l0 l1 l2 : Var,
    chk.limbs = [l0, l1, l2] ∧
    ArithExpr.mul chk.enable
      (.sub (.sub (.sub chk.curTs chk.prevTs) (.const 1))
        (.add (.add (.var l0) (.mul (.const ((2 ^ 16 : Nat) : F)) (.var l1)))
          (.mul (.const ((2 ^ 32 : Nat) : F)) (.var l2)))) ∈ chip.constraints

/-- Every `Range48Check` in `chip` has 3 limbs `[l0, l1, l2]` whose linear decomposition
`enable * (value - (l0 + 2^16*l1 + 2^32*l2)) = 0` is enforced by `chip.constraints`
(true for every chip produced by `Aiur.Mutable.Circuit.compile`). -/
def RangeChecksConstrained (chip : MutChip F) : Prop :=
  ∀ rc ∈ chip.rangeChecks, ∃ l0 l1 l2 : Var,
    rc.limbs = [l0, l1, l2] ∧
    ArithExpr.mul rc.enable
      (.sub rc.value
        (.add (.add (.var l0) (.mul (.const ((2 ^ 16 : Nat) : F)) (.var l1)))
          (.mul (.const ((2 ^ 32 : Nat) : F)) (.var l2)))) ∈ chip.constraints

omit [DecidableEq F] in
/-- Lift a valid 3-limb `TsRangeCheck` to `OfflineRam.TsRangeBound F 48` for any
matching `RamEvent F`. -/
theorem tsRangeBound_of_tsCheck_valid {a : Var → F} {chk : TsRangeCheck F}
    {e : OfflineRam.RamEvent F}
    (hvalid : chk.Valid a) (hlen : chk.limbs.length = 3)
    (hmatch : e.kind ≠ .alloc →
      chk.enable.denote a = 1 ∧
      (e.curTs : F) = chk.curTs.denote a ∧
      e.prevTs = chk.prevTs.denote a) :
    OfflineRam.TsRangeBound F 48 e := by
  intro hne
  obtain ⟨hen, hcur, hprev⟩ := hmatch hne
  obtain ⟨d, hd, hdiff⟩ := TsRangeCheck.valid_implies_diff_bound hvalid hen hlen
  refine ⟨d, hd, ?_⟩
  rw [hcur, hprev]
  exact hdiff

omit [DecidableEq F] in
private theorem lowerMutChip_satisfies_activate (callableId : String → Nat)
    (noMemoize : Bool) (chip : MutChip F) (tr : CircuitTrace F) (r : Nat)
    (hsat : InputRowSatisfied (lowerMutChip callableId noMemoize chip) tr r) :
    Satisfies chip.activate.constraints (tr.mainRow r) ∧
    (chip.usesFixedActiveReceive noMemoize = false →
      (1 - tr.mainRow r chip.numVars) * tr.mainRow r (chip.numVars + 1) = 0) := by
  constructor
  · intro p hp
    have hmem : lowerPoly p ∈ (lowerMutChip callableId noMemoize chip).constraints := by
      unfold lowerMutChip
      dsimp only
      split_ifs
      · exact List.mem_map.mpr ⟨p, hp, rfl⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simpa only [evalExpr_lowerPoly] using hsat (lowerPoly p) hmem
  · intro hnotFixed
    have hmem : AirExpr.mul (.sub (.const (1 : F)) (.main chip.numVars))
        (.main (chip.numVars + 1)) ∈ (lowerMutChip callableId noMemoize chip).constraints := by
      unfold lowerMutChip
      simp [hnotFixed]
    simpa [CircuitTrace.evalExpr, AirExpr.eval] using hsat _ hmem

omit [DecidableEq F] in
/-- **Function Chip Row Soundness (`lowerMutChip_row_sound`):**
Given any row `r` of `lowerMutChip callableId noMemoize chip` satisfying its AIR constraints:
1. `active := tr.mainRow r chip.numVars ∈ {0, 1}`;
2. If `active = 0` (padding row): ALL lookups (receive, send, ROM, RAM, ALLOC, RANGE16,
   SLICE_INIT) evaluate to multiplicity `0` AND the entire row LogUp ledger is `0`;
3. If `active = 1`:
   - original `chip.constraints` hold (`Satisfies chip.constraints (tr.mainRow r)`),
   - for `chip.usesFixedActiveReceive noMemoize = true` (`chip.isMutable || noMemoize`),
     the receive lookup has **exact multiplicity `-1`** (with NO free `multCol`),
   - for every `chk ∈ chip.tsChecks` (under `TsChecksConstrained chip`), `<RANGE16>`
     membership of its limbs certifies `chk.Valid (tr.mainRow r)` and yields a 48-bit
     positive timestamp increment `∃ d < 2^48, curTs - prevTs = ((d + 1 : Nat) : F)`,
   - for every `rc ∈ chip.rangeChecks` (under `RangeChecksConstrained chip`), `<RANGE16>`
     membership of its limbs certifies `rc.Valid (tr.mainRow r)` and `Slice.InRange48 F`,
   - for every `op ∈ chip.sliceInits`, its lowered `SLICE_INIT` push lookup is present in
     `(lowerMutChip callableId noMemoize chip).lookups` and evaluates to
     `Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval w))) (op.enable.denote w)`. -/
theorem lowerMutChip_row_sound (callableId : String → Nat) (noMemoize : Bool) (chip : MutChip F)
    (tr : CircuitTrace F) (r : Nat)
    (hsat : InputRowSatisfied (lowerMutChip callableId noMemoize chip) tr r) :
    let w := tr.mainRow r
    (w chip.numVars = 0 ∨ w chip.numVars = 1) ∧
    (w chip.numVars = 0 →
      (∀ l ∈ (lowerMutChip callableId noMemoize chip).lookups, tr.evalExpr r l.multiplicity = 0) ∧
      inputRowLedger (lowerMutChip callableId noMemoize chip) tr r = 0) ∧
    (w chip.numVars = 1 →
      Satisfies chip.constraints w ∧
      (chip.usesFixedActiveReceive noMemoize = true →
        ∀ l, (lowerMutChip callableId noMemoize chip).lookups.head? = some l →
          tr.evalExpr r l.multiplicity = -1) ∧
      (TsChecksConstrained chip →
        ∀ chk ∈ chip.tsChecks,
          (chk.enable.denote w = 1 → ∀ v ∈ chk.limbs, ∃ n : Nat, n < 2 ^ 16 ∧ w v = (n : F)) →
          chk.Valid w ∧
          (chk.enable.denote w = 1 →
            ∃ d : Nat, d < 2 ^ 48 ∧
              chk.curTs.denote w - chk.prevTs.denote w = ((d + 1 : Nat) : F))) ∧
      (RangeChecksConstrained chip →
        ∀ rc ∈ chip.rangeChecks,
          (rc.enable.denote w ≠ 0 → ∀ v ∈ rc.limbs, ∃ n : Nat, n < 2 ^ 16 ∧ w v = (n : F)) →
          rc.Valid w ∧
          (rc.enable.denote w ≠ 0 → Slice.InRange48 F (rc.value.denote w))) ∧
      (∀ op ∈ chip.sliceInits,
        lowerSliceInitOp (activateSliceInitOp chip.numVars op) ∈
          (lowerMutChip callableId noMemoize chip).lookups ∧
        airLookupLedger tr r (lowerSliceInitOp (activateSliceInitOp chip.numVars op)) =
          Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval w)))
            (op.enable.denote w))) := by
  obtain ⟨hactSat, hpad⟩ := lowerMutChip_satisfies_activate callableId noMemoize chip tr r hsat
  have hbool : tr.mainRow r chip.numVars = 0 ∨ tr.mainRow r chip.numVars = 1 :=
    MutChip.activate_selector_boolean hactSat
  refine ⟨hbool, ?_, ?_⟩
  · -- Inactive row (`w chip.numVars = 0`): silent padding across every lookup bus.
    intro hinact
    have hmultZero : ∀ l ∈ (lowerMutChip callableId noMemoize chip).lookups,
        tr.evalExpr r l.multiplicity = 0 := by
      intro l hl
      have hguard : ∀ g ∈ chip.activationGuards, g.denote (tr.mainRow r) = 0 :=
        fun g hg => MutChip.activate_guard_zero hactSat hinact hg
      unfold lowerMutChip at hl
      dsimp only at hl
      have hbody : ∀ l' ∈ chip.activate.sends.map (lowerMutSend callableId) ++
          chip.activate.memory.map lowerMutRomAccess ++
          chip.activate.ramOps.flatMap lowerRamOp ++
          (chip.activate.tsChecks.flatMap lowerTsCheck ++
            chip.activate.rangeChecks.flatMap lowerRangeCheck) ++
          chip.activate.sliceInits.map lowerSliceInitOp,
          tr.evalExpr r l'.multiplicity = 0 := by
        intro l' hl'
        simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hl'
        rcases hl' with ((((⟨s, hs, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨op, hop, hlOp⟩) |
            (⟨chk, hchk, hlChk⟩ | ⟨rc, hrc, hlRc⟩)) | ⟨op, hop, rfl⟩)
        · obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
          have hg : (activateSend chip.numVars s0).enable ∈ chip.activationGuards := by
            simp only [MutChip.activationGuards, activateSend, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨s0, hs0, rfl⟩)))))
          simpa [lowerMutSend, AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
        · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
          have hg : (activateMemory chip.numVars m0).enable ∈ chip.activationGuards := by
            simp only [MutChip.activationGuards, activateMemory, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨m0, hm0, rfl⟩)))))
          simpa [lowerMutRomAccess, AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
        · obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
          have hg : (activateRamOp chip.numVars op0).enable ∈ chip.activationGuards := by
            simp only [MutChip.activationGuards, activateRamOp, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨op0, hop0, rfl⟩))))
          have hen0 := hguard _ hg
          unfold lowerRamOp at hlOp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlOp
          rcases hlOp with rfl | rfl
          · cases hkind : op0.kind <;>
              (simp only [hkind, AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
                activateRamOp, neg_eq_zero]; exact hen0)
          · simp [AirLookup.push, evalExpr_lowerPoly, hen0]
        · obtain ⟨chk0, hchk0, rfl⟩ := List.mem_map.mp hchk
          have hg : (activateTsCheck chip.numVars chk0).enable ∈ chip.activationGuards := by
            simp only [MutChip.activationGuards, activateTsCheck, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨chk0, hchk0, rfl⟩)))
          have hen0 := hguard _ hg
          unfold lowerTsCheck at hlChk
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlChk
          simpa [AirLookup.push, evalExpr_lowerPoly] using hen0
        · obtain ⟨rc0, hrc0, rfl⟩ := List.mem_map.mp hrc
          have hg : (activateRangeCheck chip.numVars rc0).enable ∈ chip.activationGuards := by
            simp only [MutChip.activationGuards, activateRangeCheck, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inr ⟨rc0, hrc0, rfl⟩))
          have hen0 := hguard _ hg
          unfold lowerRangeCheck at hlRc
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlRc
          simpa [AirLookup.push, evalExpr_lowerPoly] using hen0
        · obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
          have hg : (activateSliceInitOp chip.numVars op0).enable ∈ chip.activationGuards := by
            simp only [MutChip.activationGuards, activateSliceInitOp, List.mem_append, List.mem_map]
            exact Or.inl (Or.inr ⟨op0, hop0, rfl⟩)
          simpa [lowerSliceInitOp, AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
      cases hfix : chip.usesFixedActiveReceive noMemoize with
      | true =>
          simp only [hfix, ↓reduceIte, List.cons_append, List.mem_cons] at hl
          rcases hl with rfl | hl'
          · simp [AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, hinact]
          · exact hbody l hl'
      | false =>
          simp only [hfix, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.mem_cons] at hl
          rcases hl with rfl | hl'
          · have hm0 : tr.mainRow r (chip.numVars + 1) = 0 := by
              have hp := hpad hfix
              rw [hinact, sub_zero, one_mul] at hp
              exact hp
            simp [AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, hm0]
          · exact hbody l hl'
    refine ⟨hmultZero, ?_⟩
    unfold inputRowLedger
    apply List.sum_eq_zero
    intro L hL
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hL
    simp [airLookupLedger, hmultZero l hl]
  · -- Active row (`w chip.numVars = 1`).
    intro hact
    have horig : Satisfies chip.constraints (tr.mainRow r) :=
      (MutChip.activate_active_constraints_iff hact).mp hactSat
    refine ⟨horig, ?_, ?_, ?_, ?_⟩
    · intro hfix l hl
      unfold lowerMutChip at hl
      simp only [hfix, ↓reduceIte, List.cons_append, List.head?_cons, Option.some.injEq] at hl
      subst hl
      simp [AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, hact]
    · intro htsCon chk hchk hrange
      obtain ⟨l0, l1, l2, hlimbs, hconMem⟩ := htsCon chk hchk
      have hvalid : chk.Valid (tr.mainRow r) := by
        intro hen
        refine ⟨hrange hen, ?_⟩
        rw [hlimbs]
        have hzero := horig _ hconMem
        simp only [Scalar.Circuit.ArithExpr.denote, hen, one_mul] at hzero
        linear_combination hzero
      refine ⟨hvalid, fun hen => ?_⟩
      exact TsRangeCheck.valid_implies_diff_bound hvalid hen (by simp [hlimbs])
    · intro hrcCon rc hrc hrange
      obtain ⟨l0, l1, l2, hlimbs, hconMem⟩ := hrcCon rc hrc
      have hvalid : rc.Valid (tr.mainRow r) := by
        intro hen
        refine ⟨hrange hen, ?_⟩
        rw [hlimbs]
        have hzero := horig _ hconMem
        simp only [Scalar.Circuit.ArithExpr.denote] at hzero
        have hsub : rc.value.denote (tr.mainRow r) -
            (tr.mainRow r l0 + ((2 ^ 16 : Nat) : F) * tr.mainRow r l1 +
              ((2 ^ 32 : Nat) : F) * tr.mainRow r l2) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hen
        linear_combination hsub
      exact ⟨hvalid, fun hen => Range48Check.valid_implies_inRange48 hvalid hen⟩
    · intro op hop
      refine ⟨?_, ?_⟩
      · unfold lowerMutChip
        dsimp only
        have hmemAct : lowerSliceInitOp (activateSliceInitOp chip.numVars op) ∈
            chip.activate.sliceInits.map lowerSliceInitOp :=
          List.mem_map.mpr ⟨activateSliceInitOp chip.numVars op,
            List.mem_map.mpr ⟨op, hop, rfl⟩, rfl⟩
        split_ifs <;>
          simp only [List.cons_append, List.mem_cons, List.mem_append] <;>
          exact Or.inr (Or.inr hmemAct)
      · simp only [airLookupLedger, lowerSliceInitOp, activateSliceInitOp, AirLookup.push,
          encodeSliceInitCall, sliceInitOpEvalToCall, SliceInitOp.eval,
          mutWireValue_words_map, List.map_append, List.map_cons, List.map_nil, List.map_map,
          Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
          activatePoly_active _ _ _ hact, List.cons_append, List.nil_append]

/-- Compiled/retuned corollary of `lowerMutChip_row_sound`. -/
theorem lowerMutChip_row_sound_compiled (callableId : String → Nat) (noMemoize : Bool)
    (chip : MutChip F) (logBlowup extDegree : Nat) (tr : CircuitTrace F) (r : Nat)
    (hsat : CircuitRowSatisfied
      (compileRetune logBlowup extDegree (lowerMutChip callableId noMemoize chip)) tr r) :
    let w := tr.mainRow r
    (w chip.numVars = 0 ∨ w chip.numVars = 1) ∧
    (w chip.numVars = 0 →
      circuitRowLedger (compileRetune logBlowup extDegree
        (lowerMutChip callableId noMemoize chip)) tr r = 0) ∧
    (w chip.numVars = 1 → Satisfies chip.constraints w) := by
  have hsat' := (compileRetune_rowSatisfied_iff (lowerMutChip callableId noMemoize chip)
    logBlowup extDegree tr r).mp hsat
  obtain ⟨hb, hinact, hact⟩ := lowerMutChip_row_sound callableId noMemoize chip tr r hsat'
  refine ⟨hb, fun h0 => ?_, fun h1 => (hact h1).1⟩
  rw [compileRetune_rowLedger_eq]
  exact (hinact h0).2

/-! ### Per-Bus Support & Exact Active-Row Ledger Splitting for `lowerMutChip` -/

private theorem airLookupLedger_head_eq (tr : CircuitTrace F) (r : Nat) (l : AirLookup F)
    {tag : Nat} (hhead : l.args.head? = some (.const (tag : F))) :
    ∀ t, airLookupLedger tr r l t ≠ 0 → t.head? = some (tag : F) := by
  intro t ht
  simp only [airLookupLedger, Finsupp.single_apply] at ht
  split at ht
  · rename_i heq
    rw [← heq]
    cases hargs : l.args with
    | nil => simp [hargs] at hhead
    | cons a rest =>
        simp only [hargs, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp [CircuitTrace.evalExpr, AirExpr.eval]
  · exact absurd rfl ht

private theorem restrictBus_airLookupLedger_eq (tr : CircuitTrace F) (r : Nat)
    (l : AirLookup F) {tag : Nat} (hhead : l.args.head? = some (.const (tag : F))) :
    restrictBus tag (airLookupLedger tr r l) = airLookupLedger tr r l :=
  restrictBus_eq_self_of_support tag (airLookupLedger_head_eq tr r l hhead)

private theorem restrictBus_airLookupLedger_zero (tr : CircuitTrace F) (r : Nat)
    (l : AirLookup F) {tag target : Nat} (hne : (tag : F) ≠ (target : F))
    (hhead : l.args.head? = some (.const (tag : F))) :
    restrictBus target (airLookupLedger tr r l) = 0 := by
  apply restrictBus_eq_zero_of_disjoint target
  intro t ht hEq
  have h1 := airLookupLedger_head_eq tr r l hhead t ht
  rw [h1] at hEq
  exact hne (Option.some.inj hEq)

omit [DecidableEq F] in
private theorem mutChipReceiveArgs_head (callableId : String → Nat) (chip : MutChip F) :
    (mutChipReceiveArgs callableId chip).head? = some (.const (callTag : F)) := by
  unfold mutChipReceiveArgs
  cases chip.isMutable <;> cases chip.tIn <;> cases chip.tOut <;> rfl

omit [DecidableEq F] in
private theorem lowerMutSend_head (callableId : String → Nat) (s : MutSend F) :
    (lowerMutSend callableId s).args.head? = some (.const (callTag : F)) := by
  unfold lowerMutSend
  cases s.timing <;> rfl

omit [DecidableEq F] in
private theorem lowerMutRomAccess_head (m : MutMemoryLookup F) :
    (lowerMutRomAccess m).args.head? = some (.const (romTag : F)) := rfl

omit [DecidableEq F] in
private theorem lowerTsCheck_head (chk : TsRangeCheck F) :
    ∀ l ∈ lowerTsCheck chk, l.args.head? = some (.const (range16Tag : F)) := by
  intro l hl
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
  rfl

omit [DecidableEq F] in
private theorem lowerRangeCheck_head (rc : Range48Check F) :
    ∀ l ∈ lowerRangeCheck rc, l.args.head? = some (.const (range16Tag : F)) := by
  intro l hl
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
  rfl

omit [DecidableEq F] in
private theorem lowerSliceInitOp_head (op : SliceInitOp F) :
    (lowerSliceInitOp op).args.head? = some (.const (sliceInitTag : F)) := rfl

/-- Every nonzero tuple in `inputRowLedger (lowerMutChip callableId noMemoize chip) tr r`
lies on one of the 6 protocol buses
`{callTag, romTag, ramTag, allocTag, range16Tag, sliceInitTag}`. -/
theorem lowerMutChip_rowLedger_support (callableId : String → Nat) (noMemoize : Bool)
    (chip : MutChip F) (tr : CircuitTrace F) (r : Nat) :
    ∀ t, inputRowLedger (lowerMutChip callableId noMemoize chip) tr r t ≠ 0 →
      t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
      t.head? = some (ramTag : F) ∨ t.head? = some (allocTag : F) ∨
      t.head? = some (range16Tag : F) ∨ t.head? = some (sliceInitTag : F) := by
  intro t ht
  unfold inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply] at hne
  have hbody : ∀ l' ∈ chip.activate.sends.map (lowerMutSend callableId) ++
      chip.activate.memory.map lowerMutRomAccess ++
      chip.activate.ramOps.flatMap lowerRamOp ++
      (chip.activate.tsChecks.flatMap lowerTsCheck ++
        chip.activate.rangeChecks.flatMap lowerRangeCheck) ++
      chip.activate.sliceInits.map lowerSliceInitOp,
      airLookupLedger tr r l' t ≠ 0 →
        t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
        t.head? = some (ramTag : F) ∨ t.head? = some (allocTag : F) ∨
        t.head? = some (range16Tag : F) ∨ t.head? = some (sliceInitTag : F) := by
    intro l' hl' hne'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hl'
    rcases hl' with ((((⟨s, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨op, _, hlOp⟩) |
        (⟨chk, _, hlChk⟩ | ⟨rc, _, hlRc⟩)) | ⟨op, _, rfl⟩)
    · exact Or.inl (airLookupLedger_head_eq tr r _ (lowerMutSend_head callableId s) t hne')
    · exact Or.inr (Or.inl (airLookupLedger_head_eq tr r _ (lowerMutRomAccess_head m) t hne'))
    · unfold lowerRamOp at hlOp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlOp
      rcases hlOp with rfl | rfl
      · cases hkind : op.kind with
        | alloc =>
            exact Or.inr (Or.inr (Or.inr (Or.inl
              (airLookupLedger_head_eq tr r _ (by simp [hkind, AirLookup.pull]) t hne'))))
        | read =>
            exact Or.inr (Or.inr (Or.inl
              (airLookupLedger_head_eq tr r _ (by simp [hkind, AirLookup.pull]) t hne')))
        | write =>
            exact Or.inr (Or.inr (Or.inl
              (airLookupLedger_head_eq tr r _ (by simp [hkind, AirLookup.pull]) t hne')))
      · exact Or.inr (Or.inr (Or.inl
          (airLookupLedger_head_eq tr r _ (by simp [AirLookup.push]) t hne')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (airLookupLedger_head_eq tr r l' (lowerTsCheck_head chk l' hlChk) t hne')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (airLookupLedger_head_eq tr r l' (lowerRangeCheck_head rc l' hlRc) t hne')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (airLookupLedger_head_eq tr r _ (lowerSliceInitOp_head op) t hne')))))
  unfold lowerMutChip at hl
  dsimp only at hl
  split_ifs at hl
  · simp only [List.cons_append, List.mem_cons] at hl
    rcases hl with rfl | hl'
    · exact Or.inl (airLookupLedger_head_eq tr r _
        (mutChipReceiveArgs_head callableId chip.activate) t hne)
    · exact hbody l hl' hne
  · simp only [List.cons_append, List.mem_cons] at hl
    rcases hl with rfl | hl'
    · exact Or.inl (airLookupLedger_head_eq tr r _
        (mutChipReceiveArgs_head callableId chip.activate) t hne)
    · exact hbody l hl' hne

/-- Every nonzero tuple in `inputLedger (lowerMutChip callableId noMemoize chip) tr` lies
on one of the 6 protocol buses
`{callTag, romTag, ramTag, allocTag, range16Tag, sliceInitTag}`. -/
theorem lowerMutChip_ledger_support (callableId : String → Nat) (noMemoize : Bool)
    (chip : MutChip F) (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerMutChip callableId noMemoize chip) tr t ≠ 0 →
      t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
      t.head? = some (ramTag : F) ∨ t.head? = some (allocTag : F) ∨
      t.head? = some (range16Tag : F) ∨ t.head? = some (sliceInitTag : F) := by
  intro t ht
  unfold inputLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  exact lowerMutChip_rowLedger_support callableId noMemoize chip tr r t hne

private theorem restrictBus_single_of_head {tag src : Nat} {t : List F} {v : F}
    (hhead : t.head? = some (src : F)) :
    restrictBus tag (Finsupp.single t v) =
      if (src : F) = (tag : F) then Finsupp.single t v else 0 := by
  rw [restrictBus_single, hhead]
  simp only [Option.some.injEq]

private theorem restrictBus_sum_of_support {tag : Nat} {L : Ledger F}
    (h : ∀ t, L t ≠ 0 → t.head? = some (tag : F)) :
    restrictBus tag L = L :=
  restrictBus_eq_self_of_support tag h

private theorem restrictBus_sum_of_disjoint {src dst : Nat} {L : Ledger F}
    (hne : (src : F) ≠ (dst : F))
    (h : ∀ t, L t ≠ 0 → t.head? = some (src : F)) :
    restrictBus dst L = 0 :=
  restrictBus_eq_zero_of_disjoint dst fun t ht hEq => by
    rw [h t ht] at hEq
    exact hne (Option.some.inj hEq)

private theorem sum_flatMap_eq_sum_map_sum {α M : Type*} [AddCommMonoid M]
    (xs : List α) (f : α → List M) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Exact 6-bus decomposition of `inputRowLedger (lowerMutChip callableId noMemoize chip) tr r`
on an active row (`tr.mainRow r chip.numVars = 1`) under `OfflineRam.SmallCast F 7`. -/
theorem lowerMutChip_active_rowLedger_buses (hsmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) (noMemoize : Bool) (chip : MutChip F)
    (tr : CircuitTrace F) (r : Nat) (hact : tr.mainRow r chip.numVars = 1) :
    let w := tr.mainRow r
    let L := inputRowLedger (lowerMutChip callableId noMemoize chip) tr r
    restrictBus callTag L =
      Finsupp.single ((mutChipReceiveArgs callableId chip).map (tr.evalExpr r))
        (if chip.usesFixedActiveReceive noMemoize then (-1 : F) else -(w (chip.numVars + 1))) +
      (chip.sends.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).sum ∧
    restrictBus romTag L =
      (chip.memory.map fun m => airLookupLedger tr r (lowerMutRomAccess m)).sum ∧
    restrictBus allocTag L =
      (chip.ramOps.map fun op =>
        if op.kind = .alloc then
          Finsupp.single (encodeAllocTuple (op.width, op.address.denote w)) (-(op.enable.denote w))
        else 0).sum ∧
    restrictBus ramTag L =
      (chip.ramOps.map fun op =>
        (if op.kind ≠ .alloc then
          Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.prevTs.denote w,
            op.oldValue.words.map (ArithExpr.denote w))) (-(op.enable.denote w))
        else 0) +
        Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.curTs.denote w,
          op.newValue.words.map (ArithExpr.denote w))) (op.enable.denote w)).sum ∧
    restrictBus range16Tag L =
      (chip.tsChecks.flatMap fun chk =>
        chk.limbs.map fun v =>
          Finsupp.single (encodeRange16Tuple (w v)) (chk.enable.denote w)).sum +
      (chip.rangeChecks.flatMap fun rc =>
        rc.limbs.map fun v =>
          Finsupp.single (encodeRange16Tuple (w v)) (rc.enable.denote w)).sum ∧
    restrictBus sliceInitTag L =
      (chip.sliceInits.map fun op =>
        Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval w)))
          (op.enable.denote w)).sum := by
  set w := tr.mainRow r
  set recL : Ledger F :=
    Finsupp.single ((mutChipReceiveArgs callableId chip).map (tr.evalExpr r))
      (if chip.usesFixedActiveReceive noMemoize then (-1 : F) else -(w (chip.numVars + 1)))
  set sendL : Ledger F :=
    (chip.sends.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).sum
  set romL : Ledger F :=
    (chip.memory.map fun m => airLookupLedger tr r (lowerMutRomAccess m)).sum
  set allocL : Ledger F :=
    (chip.ramOps.map fun op =>
      if op.kind = .alloc then
        Finsupp.single (encodeAllocTuple (op.width, op.address.denote w)) (-(op.enable.denote w))
      else 0).sum
  set ramL : Ledger F :=
    (chip.ramOps.map fun op =>
      (if op.kind ≠ .alloc then
        Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.prevTs.denote w,
          op.oldValue.words.map (ArithExpr.denote w))) (-(op.enable.denote w))
      else 0) +
      Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.curTs.denote w,
        op.newValue.words.map (ArithExpr.denote w))) (op.enable.denote w)).sum
  set tsR16L : Ledger F :=
    (chip.tsChecks.flatMap fun chk =>
      chk.limbs.map fun v =>
        Finsupp.single (encodeRange16Tuple (w v)) (chk.enable.denote w)).sum
  set rcR16L : Ledger F :=
    (chip.rangeChecks.flatMap fun rc =>
      rc.limbs.map fun v =>
        Finsupp.single (encodeRange16Tuple (w v)) (rc.enable.denote w)).sum
  set siL : Ledger F :=
    (chip.sliceInits.map fun op =>
      Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval w)))
        (op.enable.denote w)).sum
  -- Active-row simplification of each activated lookup list.
  have hsendsEq :
      ((chip.activate.sends.map (lowerMutSend callableId)).map (airLookupLedger tr r)).sum =
        sendL := by
    simp only [sendL, MutChip.activate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    change airLookupLedger tr r (lowerMutSend callableId (activateSend chip.numVars s)) =
      airLookupLedger tr r (lowerMutSend callableId s)
    unfold airLookupLedger
    congr 1
    simp only [lowerMutSend, activateSend, AirLookup.push, evalExpr_lowerPoly]
    exact activatePoly_active _ _ _ hact
  have hromEq :
      ((chip.activate.memory.map lowerMutRomAccess).map (airLookupLedger tr r)).sum = romL := by
    simp only [romL, MutChip.activate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    change airLookupLedger tr r (lowerMutRomAccess (activateMemory chip.numVars m)) =
      airLookupLedger tr r (lowerMutRomAccess m)
    unfold airLookupLedger
    congr 1
    simp only [lowerMutRomAccess, activateMemory, AirLookup.push, evalExpr_lowerPoly]
    exact activatePoly_active _ _ _ hact
  have hramEq :
      ((chip.activate.ramOps.flatMap lowerRamOp).map (airLookupLedger tr r)).sum =
        allocL + ramL := by
    have hsumAdd : ∀ (xs : List (RamOp F)) (f g : RamOp F → Ledger F),
        (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
      intro xs f g
      induction xs with
      | nil => simp
      | cons x rest ih => simp [List.map_cons, List.sum_cons, ih]; abel
    simp only [MutChip.activate, List.flatMap_map, List.map_flatMap, sum_flatMap_eq_sum_map_sum,
      allocL, ramL, ← hsumAdd]
    congr 1
    apply List.map_congr_left
    intro op _
    simp only [lowerRamOp, activateRamOp, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hpush : airLookupLedger tr r
        (AirLookup.push (lowerPoly (activatePoly chip.numVars op.enable))
          ([.const (ramTag : F), .const (op.width : F), lowerPoly op.address,
            lowerPoly op.curTs] ++ op.newValue.words.map lowerPoly)) =
        Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.curTs.denote w,
          op.newValue.words.map (ArithExpr.denote w))) (op.enable.denote w) := by
      simp only [airLookupLedger, AirLookup.push, encodeRamTuple, List.map_cons,
        List.map_map, Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
        activatePoly_active _ _ _ hact, List.cons_append, List.nil_append, w]
    rw [hpush]
    cases hkind : op.kind with
    | alloc =>
        have hpull : airLookupLedger tr r
            (AirLookup.pull (lowerPoly (activatePoly chip.numVars op.enable))
              [.const (allocTag : F), .const (op.width : F), lowerPoly op.address]) =
            Finsupp.single (encodeAllocTuple (op.width, op.address.denote w))
              (-(op.enable.denote w)) := by
          simp only [airLookupLedger, AirLookup.pull, encodeAllocTuple, List.map_cons, List.map_nil,
            CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
            activatePoly_active _ _ _ hact, w]
        rw [hpull]
        simp
    | read =>
        have hpull : airLookupLedger tr r
            (AirLookup.pull (lowerPoly (activatePoly chip.numVars op.enable))
              ([.const (ramTag : F), .const (op.width : F), lowerPoly op.address,
                lowerPoly op.prevTs] ++ op.oldValue.words.map lowerPoly)) =
            Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.prevTs.denote w,
              op.oldValue.words.map (ArithExpr.denote w))) (-(op.enable.denote w)) := by
          simp only [airLookupLedger, AirLookup.pull, encodeRamTuple, List.map_cons,
            List.map_map, Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
            activatePoly_active _ _ _ hact, List.cons_append, List.nil_append, w]
        rw [hpull]
        simp
    | write =>
        have hpull : airLookupLedger tr r
            (AirLookup.pull (lowerPoly (activatePoly chip.numVars op.enable))
              ([.const (ramTag : F), .const (op.width : F), lowerPoly op.address,
                lowerPoly op.prevTs] ++ op.oldValue.words.map lowerPoly)) =
            Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.prevTs.denote w,
              op.oldValue.words.map (ArithExpr.denote w))) (-(op.enable.denote w)) := by
          simp only [airLookupLedger, AirLookup.pull, encodeRamTuple, List.map_cons,
            List.map_map, Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
            activatePoly_active _ _ _ hact, List.cons_append, List.nil_append, w]
        rw [hpull]
        simp
  have htsRangeEq :
      ((chip.activate.tsChecks.flatMap lowerTsCheck).map (airLookupLedger tr r)).sum = tsR16L := by
    simp only [tsR16L, MutChip.activate, List.flatMap_map, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro chk _
    simp only [lowerTsCheck, activateTsCheck, List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, airLookupLedger, AirLookup.push, encodeRange16Tuple,
      List.map_cons, List.map_nil, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      activatePoly_active _ _ _ hact, w]
  have hrcRangeEq :
      ((chip.activate.rangeChecks.flatMap lowerRangeCheck).map (airLookupLedger tr r)).sum =
        rcR16L := by
    simp only [rcR16L, MutChip.activate, List.flatMap_map, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro rc _
    simp only [lowerRangeCheck, activateRangeCheck, List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, airLookupLedger, AirLookup.push, encodeRange16Tuple,
      List.map_cons, List.map_nil, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      activatePoly_active _ _ _ hact, w]
  have hsiEq :
      ((chip.activate.sliceInits.map lowerSliceInitOp).map (airLookupLedger tr r)).sum = siL := by
    simp only [siL, MutChip.activate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro op _
    simp only [Function.comp_apply, airLookupLedger, lowerSliceInitOp, activateSliceInitOp,
      AirLookup.push, encodeSliceInitCall, sliceInitOpEvalToCall, SliceInitOp.eval,
      mutWireValue_words_map, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      activatePoly_active _ _ _ hact, List.cons_append, List.nil_append, w]
  -- Combine into `inputRowLedger = recL + sendL + romL + allocL + ramL + tsR16L + rcR16L + siL`.
  have hsplit : inputRowLedger (lowerMutChip callableId noMemoize chip) tr r =
      recL + sendL + romL + allocL + ramL + tsR16L + rcR16L + siL := by
    have hrecArgs : mutChipReceiveArgs callableId chip.activate =
        mutChipReceiveArgs callableId chip := rfl
    unfold inputRowLedger lowerMutChip
    dsimp only
    cases hfix : chip.usesFixedActiveReceive noMemoize with
    | true =>
        simp only [↓reduceIte, List.cons_append, List.map_cons, List.sum_cons,
          List.map_append, List.sum_append, hrecArgs, hsendsEq, hromEq, hramEq,
          htsRangeEq, hrcRangeEq, hsiEq]
        have hrec : airLookupLedger tr r
            (AirLookup.pull (.main chip.numVars) (mutChipReceiveArgs callableId chip)) = recL := by
          simp [recL, hfix, airLookupLedger, AirLookup.pull, CircuitTrace.evalExpr,
            AirExpr.eval, hact, w]
        rw [hrec]
        abel
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.map_cons,
          List.sum_cons, List.map_append, List.sum_append, hrecArgs, hsendsEq, hromEq,
          hramEq, htsRangeEq, hrcRangeEq, hsiEq]
        have hrec : airLookupLedger tr r
            (AirLookup.pull (.main (chip.numVars + 1)) (mutChipReceiveArgs callableId chip)) = recL := by
          simp [recL, hfix, airLookupLedger, AirLookup.pull, CircuitTrace.evalExpr,
            AirExpr.eval, w]
        rw [hrec]
        abel
  -- Bus supports of the 8 clean summands.
  have hrecSupp : ∀ t, recL t ≠ 0 → t.head? = some (callTag : F) := by
    intro t ht
    simp only [recL, Finsupp.single_apply] at ht
    split at ht
    · rename_i heq
      rw [← heq]
      have h := mutChipReceiveArgs_head callableId chip
      cases hargs : mutChipReceiveArgs callableId chip with
      | nil => simp [hargs] at h
      | cons a rest =>
          simp only [hargs, List.head?_cons, Option.some.injEq] at h
          subst h
          simp [CircuitTrace.evalExpr, AirExpr.eval]
    · exact absurd rfl ht
  have hsendSupp : ∀ t, sendL t ≠ 0 → t.head? = some (callTag : F) := by
    intro t ht
    simp only [sendL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
    exact airLookupLedger_head_eq tr r _ (lowerMutSend_head callableId s) t hne
  have hromSupp : ∀ t, romL t ≠ 0 → t.head? = some (romTag : F) := by
    intro t ht
    simp only [romL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hv
    exact airLookupLedger_head_eq tr r _ (lowerMutRomAccess_head m) t hne
  have hallocSupp : ∀ t, allocL t ≠ 0 → t.head? = some (allocTag : F) := by
    intro t ht
    simp only [allocL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply] at hne
    split_ifs at hne with hk
    · simp only [Finsupp.single_apply] at hne
      split at hne
      · rename_i heq; rw [← heq]; rfl
      · exact absurd rfl hne
    · exact absurd rfl hne
  have hramSupp : ∀ t, ramL t ≠ 0 → t.head? = some (ramTag : F) := by
    intro t ht
    simp only [ramL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.add_apply] at hne
    by_cases h1 : (if op.kind ≠ .alloc then
        Finsupp.single (encodeRamTuple (op.width, op.address.denote w, op.prevTs.denote w,
          op.oldValue.words.map (ArithExpr.denote w))) (-(op.enable.denote w)) else 0) t ≠ 0
    · split_ifs at h1 with hk
      · simp only [Finsupp.single_apply] at h1
        split at h1
        · rename_i heq; rw [← heq]; rfl
        · exact absurd rfl h1
      · exact absurd rfl h1
    · push Not at h1
      rw [h1, zero_add, Finsupp.single_apply] at hne
      split at hne
      · rename_i heq; rw [← heq]; rfl
      · exact absurd rfl hne
  have htsR16Supp : ∀ t, tsR16L t ≠ 0 → t.head? = some (range16Tag : F) := by
    intro t ht
    simp only [tsR16L, Tiling.System.ledger_list_sum] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hv
    obtain ⟨chk, _, hLchk⟩ := List.mem_flatMap.mp hL0
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hLchk
    simp only [Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hrcR16Supp : ∀ t, rcR16L t ≠ 0 → t.head? = some (range16Tag : F) := by
    intro t ht
    simp only [rcR16L, Tiling.System.ledger_list_sum] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hv
    obtain ⟨rc, _, hLrc⟩ := List.mem_flatMap.mp hL0
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hLrc
    simp only [Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hsiSupp : ∀ t, siL t ≠ 0 → t.head? = some (sliceInitTag : F) := by
    intro t ht
    simp only [siL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  dsimp only
  rw [hsplit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [restrictBus_add,
      restrictBus_sum_of_support hrecSupp,
      restrictBus_sum_of_support hsendSupp,
      restrictBus_sum_of_disjoint (callTag_ne_romTag hsmall).symm hromSupp,
      restrictBus_sum_of_disjoint (callTag_ne_allocTag hsmall).symm hallocSupp,
      restrictBus_sum_of_disjoint (callTag_ne_ramTag hsmall).symm hramSupp,
      restrictBus_sum_of_disjoint (callTag_ne_range16Tag hsmall).symm htsR16Supp,
      restrictBus_sum_of_disjoint (callTag_ne_range16Tag hsmall).symm hrcR16Supp,
      restrictBus_sum_of_disjoint (callTag_ne_sliceInitTag hsmall).symm hsiSupp,
      add_zero]
    rfl
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint (callTag_ne_romTag hsmall) hrecSupp,
      restrictBus_sum_of_disjoint (callTag_ne_romTag hsmall) hsendSupp,
      restrictBus_sum_of_support hromSupp,
      restrictBus_sum_of_disjoint (romTag_ne_allocTag hsmall).symm hallocSupp,
      restrictBus_sum_of_disjoint (romTag_ne_ramTag hsmall).symm hramSupp,
      restrictBus_sum_of_disjoint (romTag_ne_range16Tag hsmall).symm htsR16Supp,
      restrictBus_sum_of_disjoint (romTag_ne_range16Tag hsmall).symm hrcR16Supp,
      restrictBus_sum_of_disjoint (romTag_ne_sliceInitTag hsmall).symm hsiSupp,
      zero_add, add_zero]
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint (callTag_ne_allocTag hsmall) hrecSupp,
      restrictBus_sum_of_disjoint (callTag_ne_allocTag hsmall) hsendSupp,
      restrictBus_sum_of_disjoint (romTag_ne_allocTag hsmall) hromSupp,
      restrictBus_sum_of_support hallocSupp,
      restrictBus_sum_of_disjoint (ramTag_ne_allocTag hsmall) hramSupp,
      restrictBus_sum_of_disjoint (allocTag_ne_range16Tag hsmall).symm htsR16Supp,
      restrictBus_sum_of_disjoint (allocTag_ne_range16Tag hsmall).symm hrcR16Supp,
      restrictBus_sum_of_disjoint (allocTag_ne_sliceInitTag hsmall).symm hsiSupp,
      zero_add, add_zero]
    rfl
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint (callTag_ne_ramTag hsmall) hrecSupp,
      restrictBus_sum_of_disjoint (callTag_ne_ramTag hsmall) hsendSupp,
      restrictBus_sum_of_disjoint (romTag_ne_ramTag hsmall) hromSupp,
      restrictBus_sum_of_disjoint (ramTag_ne_allocTag hsmall).symm hallocSupp,
      restrictBus_sum_of_support hramSupp,
      restrictBus_sum_of_disjoint (ramTag_ne_range16Tag hsmall).symm htsR16Supp,
      restrictBus_sum_of_disjoint (ramTag_ne_range16Tag hsmall).symm hrcR16Supp,
      restrictBus_sum_of_disjoint (ramTag_ne_sliceInitTag hsmall).symm hsiSupp,
      zero_add, add_zero]
    rfl
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint (callTag_ne_range16Tag hsmall) hrecSupp,
      restrictBus_sum_of_disjoint (callTag_ne_range16Tag hsmall) hsendSupp,
      restrictBus_sum_of_disjoint (romTag_ne_range16Tag hsmall) hromSupp,
      restrictBus_sum_of_disjoint (allocTag_ne_range16Tag hsmall) hallocSupp,
      restrictBus_sum_of_disjoint (ramTag_ne_range16Tag hsmall) hramSupp,
      restrictBus_sum_of_support htsR16Supp,
      restrictBus_sum_of_support hrcR16Supp,
      restrictBus_sum_of_disjoint (range16Tag_ne_sliceInitTag hsmall).symm hsiSupp,
      zero_add, add_zero]
    rfl
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint (callTag_ne_sliceInitTag hsmall) hrecSupp,
      restrictBus_sum_of_disjoint (callTag_ne_sliceInitTag hsmall) hsendSupp,
      restrictBus_sum_of_disjoint (romTag_ne_sliceInitTag hsmall) hromSupp,
      restrictBus_sum_of_disjoint (allocTag_ne_sliceInitTag hsmall) hallocSupp,
      restrictBus_sum_of_disjoint (ramTag_ne_sliceInitTag hsmall) hramSupp,
      restrictBus_sum_of_disjoint (range16Tag_ne_sliceInitTag hsmall) htsR16Supp,
      restrictBus_sum_of_disjoint (range16Tag_ne_sliceInitTag hsmall) hrcR16Supp,
      restrictBus_sum_of_support hsiSupp,
      zero_add]
    rfl

end MutChipRowSoundness

/-! ## 7. System Ledger Partition (`lowerMutSystem_ledgers_partition`) & `lowerMutSystem_sound` -/

section SystemLedgerPartition

variable {F : Type} [Field F] [DecidableEq F]

/-- Partitioned Stage-1 traces matching the 7 circuit groups of `lowerMutSystem`:
function chips, fixed tables, `<ROM:w>`, `<ALLOC:w>`, `<RAM_FINAL:w>`, `<SLICE_INIT:w>`,
`<RANGE16>`. -/
structure MutSystemTraces (F : Type) where
  fnTraces : List (CircuitTrace F)
  tblTraces : List (CircuitTrace F) := []
  romTraces : List (CircuitTrace F) := []
  allocTraces : List (CircuitTrace F) := []
  ramFinalTraces : List (CircuitTrace F) := []
  sliceInitTraces : List (CircuitTrace F) := []
  range16Trace : CircuitTrace F

/-- Flatten a `MutSystemTraces F` into the exact circuit-list order of `lowerMutSystem`. -/
def MutSystemTraces.toList (st : MutSystemTraces F) : List (CircuitTrace F) :=
  st.fnTraces ++ st.tblTraces ++ st.romTraces ++ st.allocTraces ++ st.ramFinalTraces ++
    st.sliceInitTraces ++ [st.range16Trace]

/-- Length compatibility of a `MutSystemTraces F` with `lowerMutSystem`. -/
def MutSystemTraces.LengthsMatch (st : MutSystemTraces F)
    (system : MutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) : Prop :=
  st.fnTraces.length = system.chips.length ∧
  st.tblTraces.length = (lowerFixedTables (F := F) fixedMaps logBlowup).length ∧
  st.romTraces.length = romWidths.length ∧
  st.allocTraces.length = ramWidths.length ∧
  st.ramFinalTraces.length = ramWidths.length ∧
  st.sliceInitTraces.length = sliceWidths.length

omit [DecidableEq F] in
/-- Split any flat trace list `traces` matching `(lowerMutSystem ...).length` into
a structured `MutSystemTraces F` whose `.toList = traces`. -/
theorem split_lowerMutSystem_traces (callableId : String → Nat)
    (system : MutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (traces : List (CircuitTrace F))
    (hlen : traces.length =
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup).length) :
    ∃ st : MutSystemTraces F,
      st.toList = traces ∧
      st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup := by
  let nFn := system.chips.length
  let nTbl := (lowerFixedTables (F := F) fixedMaps logBlowup).length
  let nRom := romWidths.length
  let nAlloc := ramWidths.length
  let nFinal := ramWidths.length
  let nSlice := sliceWidths.length
  have hlenEq : traces.length = nFn + nTbl + nRom + nAlloc + nFinal + nSlice + 1 := by
    simp only [lowerMutSystem, lowerRomCircuits, List.length_append, List.length_map,
      List.length_singleton] at hlen
    omega
  let r1 := traces.drop nFn
  let r2 := r1.drop nTbl
  let r3 := r2.drop nRom
  let r4 := r3.drop nAlloc
  let r5 := r4.drop nFinal
  let r6 := r5.drop nSlice
  have hr6len : r6.length = 1 := by
    simp only [r6, r5, r4, r3, r2, r1, List.length_drop]
    omega
  cases hr6 : r6 with
  | nil => simp [hr6] at hr6len
  | cons trR16 tail =>
      have htail : tail = [] := by
        rw [hr6, List.length_cons] at hr6len
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst htail
      let st : MutSystemTraces F :=
        { fnTraces := traces.take nFn
          tblTraces := r1.take nTbl
          romTraces := r2.take nRom
          allocTraces := r3.take nAlloc
          ramFinalTraces := r4.take nFinal
          sliceInitTraces := r5.take nSlice
          range16Trace := trR16 }
      refine ⟨st, ?_, ?_⟩
      · unfold MutSystemTraces.toList
        dsimp only [st]
        rw [← hr6]
        simp only [r6, r5, r4, r3, r2, r1, List.append_assoc, List.take_append_drop]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [st, r5, r4, r3, r2, r1, List.length_take, List.length_drop] <;> omega

private theorem forall₂_append_iff_of_len {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β} (hlen : xs₁.length = ys₁.length) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) ↔
      List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
      cases ys₁ with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys₁ with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.cons_append, List.forall₂_cons, ih (by simpa using hlen), and_assoc]

omit [DecidableEq F] in
/-- Splitting `List.Forall₂ InputAirSatisfied (lowerMutSystem ...) st.toList` into the 7 sections. -/
theorem lowerMutSystem_airSatisfied_split (callableId : String → Nat)
    (system : MutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (st : MutSystemTraces F)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup) :
    List.Forall₂ InputAirSatisfied
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList ↔
    List.Forall₂ InputAirSatisfied
      (system.chips.map (lowerMutChip callableId system.noMemoize)) st.fnTraces ∧
    List.Forall₂ InputAirSatisfied (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces ∧
    List.Forall₂ InputAirSatisfied (lowerRomCircuits (F := F) romWidths false) st.romTraces ∧
    List.Forall₂ InputAirSatisfied (ramWidths.map (lowerAllocChip (F := F))) st.allocTraces ∧
    List.Forall₂ InputAirSatisfied (ramWidths.map (lowerRamFinalChip (F := F))) st.ramFinalTraces ∧
    List.Forall₂ InputAirSatisfied (sliceWidths.map (lowerSliceInitChip (F := F))) st.sliceInitTraces ∧
    InputAirSatisfied (lowerRange16Chip (F := F)) st.range16Trace := by
  rcases hlen with ⟨hFn, hTbl, hRom, hAlloc, hFinal, hSlice⟩
  unfold lowerMutSystem MutSystemTraces.toList
  have h1 : (system.chips.map (lowerMutChip callableId system.noMemoize)).length =
      st.fnTraces.length := by simp [hFn]
  have h2 : (lowerFixedTables (F := F) fixedMaps logBlowup).length = st.tblTraces.length := hTbl.symm
  have h3 : (lowerRomCircuits (F := F) romWidths false).length = st.romTraces.length := by
    simp [lowerRomCircuits, hRom]
  have h4 : (ramWidths.map (lowerAllocChip (F := F))).length = st.allocTraces.length := by
    simp [hAlloc]
  have h5 : (ramWidths.map (lowerRamFinalChip (F := F))).length = st.ramFinalTraces.length := by
    simp [hFinal]
  have h6 : (sliceWidths.map (lowerSliceInitChip (F := F))).length = st.sliceInitTraces.length := by
    simp [hSlice]
  simp only [List.append_assoc]
  rw [forall₂_append_iff_of_len h1, forall₂_append_iff_of_len h2,
    forall₂_append_iff_of_len h3, forall₂_append_iff_of_len h4,
    forall₂_append_iff_of_len h5, forall₂_append_iff_of_len h6]
  simp

omit [DecidableEq F] in
/-- Splitting the global `lowerMutSystem` ledger sum into the 7 circuit-group sums. -/
theorem lowerMutSystem_ledger_split (callableId : String → Nat)
    (system : MutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (st : MutSystemTraces F)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup) :
    (List.zipWith inputLedger
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum =
    (List.zipWith inputLedger
      (system.chips.map (lowerMutChip callableId system.noMemoize)) st.fnTraces).sum +
    (List.zipWith inputLedger (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces).sum +
    (List.zipWith inputLedger (lowerRomCircuits (F := F) romWidths false) st.romTraces).sum +
    (List.zipWith inputLedger (ramWidths.map (lowerAllocChip (F := F))) st.allocTraces).sum +
    (List.zipWith inputLedger (ramWidths.map (lowerRamFinalChip (F := F))) st.ramFinalTraces).sum +
    (List.zipWith inputLedger (sliceWidths.map (lowerSliceInitChip (F := F))) st.sliceInitTraces).sum +
    inputLedger (lowerRange16Chip (F := F)) st.range16Trace := by
  rcases hlen with ⟨hFn, hTbl, hRom, hAlloc, hFinal, hSlice⟩
  have hzipApp : ∀ (xs₁ xs₂ : List (CircuitInput F)) (ys₁ ys₂ : List (CircuitTrace F)),
      xs₁.length = ys₁.length →
      List.zipWith inputLedger (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
        List.zipWith inputLedger xs₁ ys₁ ++ List.zipWith inputLedger xs₂ ys₂ := by
    intro xs₁ xs₂ ys₁ ys₂ h
    induction xs₁ generalizing ys₁ with
    | nil => cases ys₁ with | nil => rfl | cons _ _ => simp at h
    | cons x xs ih =>
        cases ys₁ with
        | nil => simp at h
        | cons y ys =>
            simp only [List.cons_append, List.zipWith_cons_cons]
            exact congrArg _ (ih ys (by simpa using h))
  unfold lowerMutSystem MutSystemTraces.toList
  have h1 : (system.chips.map (lowerMutChip callableId system.noMemoize)).length =
      st.fnTraces.length := by simp [hFn]
  have h2 : (lowerFixedTables (F := F) fixedMaps logBlowup).length = st.tblTraces.length := hTbl.symm
  have h3 : (lowerRomCircuits (F := F) romWidths false).length = st.romTraces.length := by
    simp [lowerRomCircuits, hRom]
  have h4 : (ramWidths.map (lowerAllocChip (F := F))).length = st.allocTraces.length := by
    simp [hAlloc]
  have h5 : (ramWidths.map (lowerRamFinalChip (F := F))).length = st.ramFinalTraces.length := by
    simp [hFinal]
  have h6 : (sliceWidths.map (lowerSliceInitChip (F := F))).length = st.sliceInitTraces.length := by
    simp [hSlice]
  simp only [List.append_assoc]
  rw [hzipApp _ _ _ _ h1, hzipApp _ _ _ _ h2, hzipApp _ _ _ _ h3,
    hzipApp _ _ _ _ h4, hzipApp _ _ _ _ h5, hzipApp _ _ _ _ h6]
  simp [List.sum_append, add_assoc]

/-! ### Bus Support Lemmas for Fixed Tables and Unsegmented Scalar ROM Circuits -/

private theorem mem_modify_or {α : Type*} (f : α → α) (xs : List α) (i : Nat) {g : α}
    (h : g ∈ xs.modify i f) : g ∈ xs ∨ ∃ g0 ∈ xs, g = f g0 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  have hk' : k < xs.length := by simpa using hk
  rw [List.getElem_modify]
  split_ifs
  · exact Or.inr ⟨xs[k]'hk', List.getElem_mem hk', rfl⟩
  · exact Or.inl (List.getElem_mem hk')

private theorem mem_groupFixedMaps (maps : List FixedMapMeta) :
    ∀ g ∈ groupFixedMaps maps, ∀ m ∈ g.2.2, m ∈ maps := by
  unfold groupFixedMaps
  suffices ∀ (xs : List FixedMapMeta) (acc : List (String × Nat × List FixedMapMeta)),
      (∀ g ∈ acc, ∀ m ∈ g.2.2, m ∈ maps) →
      (∀ x ∈ xs, x ∈ maps) →
      ∀ g ∈ xs.foldl (fun groups m =>
        match groups.findIdx? (fun (_, rows, _) => rows == m.rowCount) with
        | some idx => groups.modify idx fun (nm, rows, ms) => (nm, rows, ms ++ [m])
        | none => groups ++ [(m.inputTableName, m.rowCount, [m])]) acc,
        ∀ m ∈ g.2.2, m ∈ maps from
    this maps [] (fun _ h => by cases h) (fun _ h => h)
  intro xs
  induction xs with
  | nil => intro acc hacc _ g hg; exact hacc g hg
  | cons x rest ih =>
      intro acc hacc hxs
      simp only [List.foldl_cons]
      apply ih _ _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      intro g hg m hm
      cases hidx : acc.findIdx? (fun (_, rows, _) => rows == x.rowCount) with
      | none =>
          simp only [hidx] at hg
          rcases List.mem_append.mp hg with hg' | hg'
          · exact hacc g hg' m hm
          · simp only [List.mem_singleton] at hg'
            subst hg'
            simp only [List.mem_singleton] at hm
            rw [hm]
            exact hxs x List.mem_cons_self
      | some idx =>
          simp only [hidx] at hg
          rcases mem_modify_or (fun p : String × Nat × List FixedMapMeta =>
              (p.1, p.2.1, p.2.2 ++ [x])) acc idx hg with hg' | ⟨g0, hg0, rfl⟩
          · exact hacc g hg' m hm
          · rcases List.mem_append.mp hm with hm' | hm'
            · exact hacc g0 hg0 m hm'
            · simp only [List.mem_singleton] at hm'
              rw [hm']
              exact hxs x List.mem_cons_self

omit [DecidableEq F] in
/-- Every lookup emitted by `lowerFixedTables fixedMaps logBlowup` sits on the `callTag`
bus with callable ID `(m.callableId : F)` for some `m ∈ fixedMaps`. -/
theorem lowerFixedTables_lookup_head (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    {inp : CircuitInput F} (hinp : inp ∈ lowerFixedTables (F := F) fixedMaps logBlowup)
    {l : AirLookup F} (hl : l ∈ inp.lookups) :
    ∃ m ∈ fixedMaps, ∃ rest,
      l.args = .const (callTag : F) :: .const (m.callableId : F) :: rest := by
  unfold lowerFixedTables at hinp
  obtain ⟨⟨inputName, realHeight, groupMaps⟩, hgrp, rfl⟩ := List.mem_map.mp hinp
  have hmemMaps : ∀ m ∈ groupMaps, m ∈ fixedMaps :=
    mem_groupFixedMaps fixedMaps (inputName, realHeight, groupMaps) hgrp
  dsimp only at hl
  let height := nextPow2 realHeight
  let step : (Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)) →
      (FixedMapMeta × Nat) →
      (Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)) :=
    fun (width, cols, lookups, constraints) (m, colIdx) =>
      let (width1, cols1, inOff) :=
        match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
        | some (_, start, _) => (width, cols, start)
        | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width)
      let (width2, cols2, outOff) :=
        match cols1.find? (fun (tid, _, _) => tid == m.outputTableId) with
        | some (_, start, _) => (width1, cols1, start)
        | none => (width1 + m.outputWidth, cols1 ++ [(m.outputTableId, width1, m.outputWidth)], width1)
      let prefixArgs : List (AirExpr F) :=
        [.const (callTag : F), .const (m.callableId : F)]
      let (args, constraints') :=
        if height == 0 then
          (prefixArgs ++ List.replicate (m.inputWidth + m.outputWidth) (.const (0 : F)),
            constraints ++ [.main colIdx])
        else
          let inArgs := (List.range m.inputWidth).map fun k => AirExpr.preprocessed (inOff + k)
          let outArgs := (List.range m.outputWidth).map fun k => AirExpr.preprocessed (outOff + k)
          (prefixArgs ++ inArgs ++ outArgs, constraints)
      (width2, cols2, lookups ++ [AirLookup.pull (.main colIdx) args], constraints')
  have hinv : ∀ (xs : List (FixedMapMeta × Nat))
      (acc : Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)),
      (∀ p ∈ xs, p.1 ∈ fixedMaps) →
      (∀ l' ∈ acc.2.2.1, ∃ m ∈ fixedMaps, ∃ rest,
        l'.args = .const (callTag : F) :: .const (m.callableId : F) :: rest) →
      ∀ l' ∈ (xs.foldl step acc).2.2.1, ∃ m ∈ fixedMaps, ∃ rest,
        l'.args = .const (callTag : F) :: .const (m.callableId : F) :: rest := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
        intro acc hxs hacc
        simp only [List.foldl_cons]
        apply ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
        rcases acc with ⟨w, cols, ls, cs⟩
        rcases p with ⟨m, colIdx⟩
        intro l' hl'
        simp only [step] at hl'
        rcases List.mem_append.mp hl' with h1 | h2
        · exact hacc l' h1
        · simp only [List.mem_singleton] at h2
          subst h2
          refine ⟨m, hxs (m, colIdx) List.mem_cons_self, ?_⟩
          by_cases hz : (height == 0) = true
          · exact ⟨List.replicate (m.inputWidth + m.outputWidth) (.const (0 : F)),
              by simp [hz, AirLookup.pull]⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, AirLookup.pull]
            exact ⟨_, rfl⟩
  have hzipMem : ∀ p ∈ groupMaps.zipIdx, p.1 ∈ fixedMaps := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < groupMaps.length := by simpa using hk
    rw [List.getElem_zipIdx]
    exact hmemMaps groupMaps[k] (List.getElem_mem hk')
  exact hinv groupMaps.zipIdx (1, [], [], []) hzipMem (fun _ h => by cases h) l hl

/-- Every nonzero tuple in a lowered fixed-table ledger lies on `callTag` with callable ID
in `fixedMaps`. -/
theorem lowerFixedTables_ledger_support (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (tblTraces : List (CircuitTrace F)) :
    ∀ t, (List.zipWith inputLedger
      (lowerFixedTables (F := F) fixedMaps logBlowup) tblTraces).sum t ≠ 0 →
      t.head? = some (callTag : F) ∧
      ∃ m ∈ fixedMaps, t.tail.head? = some (m.callableId : F) := by
  intro t ht
  simp only [Tiling.System.ledger_list_sum] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  simp only [List.length_zipWith, lt_min_iff] at hi
  simp only [List.getElem_zipWith] at hne
  have hinpMem : (lowerFixedTables (F := F) fixedMaps logBlowup)[i] ∈
      lowerFixedTables (F := F) fixedMaps logBlowup := List.getElem_mem hi.1
  unfold inputLedger inputRowLedger at hne
  simp only [Tiling.System.ledger_list_sum, List.map_map] at hne
  obtain ⟨v1, hv1, hne1⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv1
  simp only [Function.comp_apply, Tiling.System.ledger_list_sum, List.map_map] at hne1
  obtain ⟨v2, hv2, hne2⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne1
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv2
  simp only [Function.comp_apply, airLookupLedger, Finsupp.single_apply] at hne2
  split at hne2
  · rename_i heq
    obtain ⟨m, hm, rest, hargs⟩ := lowerFixedTables_lookup_head fixedMaps logBlowup hinpMem hl
    rw [← heq, hargs]
    exact ⟨by simp [CircuitTrace.evalExpr, AirExpr.eval],
      m, hm, by simp [CircuitTrace.evalExpr, AirExpr.eval]⟩
  · exact absurd rfl hne2

/-- Every nonzero tuple in an unsegmented scalar `<ROM:w>` circuit ledger lies on `romTag`. -/
theorem lowerScalarRom_ledger_support (w : Nat) (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerScalarRomCircuit (F := F) w false) tr t ≠ 0 →
      t.head? = some (romTag : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, lowerScalarRomCircuit, Bool.false_eq_true, ↓reduceIte,
    List.map_singleton, List.sum_singleton, airLookupLedger, AirLookup.pull,
    Finsupp.single_apply] at hne
  split at hne
  · rename_i heq
    rw [← heq]
    simp [CircuitTrace.evalExpr, AirExpr.eval]
  · exact absurd rfl hne

private theorem zipWith_ledger_support {P : List F → Prop}
    {inps : List (CircuitInput F)} {trs : List (CircuitTrace F)}
    (h : ∀ inp ∈ inps, ∀ tr ∈ trs, ∀ t, inputLedger inp tr t ≠ 0 → P t) :
    ∀ t, (List.zipWith inputLedger inps trs).sum t ≠ 0 → P t := by
  intro t ht
  simp only [Tiling.System.ledger_list_sum] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  simp only [List.length_zipWith, lt_min_iff] at hi
  simp only [List.getElem_zipWith] at hne
  exact h inps[i] (List.getElem_mem hi.1) trs[i] (List.getElem_mem hi.2) t hne

/-- **`lowerMutSystem_ledgers_partition`:**
Because `callTag = 1`, `romTag = 2`, `ramTag = 3`, `allocTag = 4`, `range16Tag = 5`,
`sliceInitTag = 6` are pairwise distinct in `F` under `OfflineRam.SmallCast F 7`
(discharged automatically for `Goldilocks.F`), a single global LogUp ledger balance across
`lowerMutSystem` against any `callTag`-supported `claimLedger` is **equivalent** to 6
independent per-bus field ledger equations (`CALL`, `ROM`, `RAM`, `ALLOC`, `RANGE16`,
`SLICE_INIT`), with every foreign circuit family eliminated from each bus! -/
theorem lowerMutSystem_ledgers_partition (hsmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) (system : MutSystem F)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2)
    (st : MutSystemTraces F)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup)
    (claimLedger : Ledger F)
    (hclaimSupp : ∀ t, claimLedger t ≠ 0 → t.head? = some (callTag : F)) :
    let fnL := (List.zipWith inputLedger
      (system.chips.map (lowerMutChip callableId system.noMemoize)) st.fnTraces).sum
    let tblL := (List.zipWith inputLedger
      (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces).sum
    let romL := (List.zipWith inputLedger
      (lowerRomCircuits (F := F) romWidths false) st.romTraces).sum
    let allocL := (List.zipWith inputLedger
      (ramWidths.map (lowerAllocChip (F := F))) st.allocTraces).sum
    let ramFinalL := (List.zipWith inputLedger
      (ramWidths.map (lowerRamFinalChip (F := F))) st.ramFinalTraces).sum
    let sliceInitL := (List.zipWith inputLedger
      (sliceWidths.map (lowerSliceInitChip (F := F))) st.sliceInitTraces).sum
    let range16L := inputLedger (lowerRange16Chip (F := F)) st.range16Trace
    (List.zipWith inputLedger
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum + claimLedger = 0 ↔
    (restrictBus callTag fnL + tblL + claimLedger = 0 ∧
     restrictBus romTag fnL + romL = 0 ∧
     restrictBus ramTag fnL + ramFinalL + restrictBus ramTag sliceInitL = 0 ∧
     restrictBus allocTag fnL + allocL + restrictBus allocTag sliceInitL = 0 ∧
     restrictBus range16Tag fnL + range16L = 0 ∧
     restrictBus sliceInitTag fnL + restrictBus sliceInitTag sliceInitL = 0) := by
  dsimp only
  set fnL := (List.zipWith inputLedger
    (system.chips.map (lowerMutChip callableId system.noMemoize)) st.fnTraces).sum
  set tblL := (List.zipWith inputLedger
    (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces).sum
  set romL := (List.zipWith inputLedger
    (lowerRomCircuits (F := F) romWidths false) st.romTraces).sum
  set allocL := (List.zipWith inputLedger
    (ramWidths.map (lowerAllocChip (F := F))) st.allocTraces).sum
  set ramFinalL := (List.zipWith inputLedger
    (ramWidths.map (lowerRamFinalChip (F := F))) st.ramFinalTraces).sum
  set sliceInitL := (List.zipWith inputLedger
    (sliceWidths.map (lowerSliceInitChip (F := F))) st.sliceInitTraces).sum
  set range16L := inputLedger (lowerRange16Chip (F := F)) st.range16Trace
  have htot := lowerMutSystem_ledger_split callableId system romWidths ramWidths
    sliceWidths fixedMaps logBlowup st hlen
  -- Support of each circuit family's ledger.
  have hfnSupp : ∀ t, fnL t ≠ 0 →
      t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
      t.head? = some (ramTag : F) ∨ t.head? = some (allocTag : F) ∨
      t.head? = some (range16Tag : F) ∨ t.head? = some (sliceInitTag : F) :=
    zipWith_ledger_support fun inp hinp tr _ t ht => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerMutChip_ledger_support callableId system.noMemoize c tr t ht
  have htblSupp : ∀ t, tblL t ≠ 0 → t.head? = some (callTag : F) := fun t ht =>
    (lowerFixedTables_ledger_support fixedMaps logBlowup st.tblTraces t ht).1
  have hromSupp : ∀ t, romL t ≠ 0 → t.head? = some (romTag : F) :=
    zipWith_ledger_support fun inp hinp tr _ t ht => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerScalarRom_ledger_support w tr t ht
  have hallocSupp : ∀ t, allocL t ≠ 0 → t.head? = some (allocTag : F) :=
    zipWith_ledger_support fun inp hinp tr _ t ht => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerAllocChip_ledger_support w tr t ht
  have hfinalSupp : ∀ t, ramFinalL t ≠ 0 → t.head? = some (ramTag : F) :=
    zipWith_ledger_support fun inp hinp tr _ t ht => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerRamFinalChip_ledger_support w tr t ht
  have hsiSupp : ∀ t, sliceInitL t ≠ 0 →
      t.head? = some (sliceInitTag : F) ∨ t.head? = some (allocTag : F) ∨
      t.head? = some (ramTag : F) :=
    zipWith_ledger_support fun inp hinp tr _ t ht => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerSliceInitChip_ledger_support w tr t ht
  have hr16Supp : ∀ t, range16L t ≠ 0 → t.head? = some (range16Tag : F) :=
    lowerRange16Chip_ledger_tag st.range16Trace
  have hrestrictSame : ∀ (tag : Nat) (L : Ledger F),
      (∀ t, L t ≠ 0 → t.head? = some (tag : F)) → restrictBus tag L = L :=
    fun tag _ h => restrictBus_eq_self_of_support tag h
  have hrestrictDiff : ∀ (srcTag dstTag : Nat) (L : Ledger F),
      (srcTag : F) ≠ (dstTag : F) →
      (∀ t, L t ≠ 0 → t.head? = some (srcTag : F)) → restrictBus dstTag L = 0 :=
    fun _ dstTag _ hne h => restrictBus_eq_zero_of_disjoint dstTag fun t ht hEq => by
      rw [h t ht] at hEq
      exact hne (Option.some.inj hEq)
  have hsiNotCall : restrictBus callTag sliceInitL = 0 :=
    restrictBus_eq_zero_of_disjoint callTag fun t ht hEq => by
      rcases hsiSupp t ht with h | h | h <;> rw [h] at hEq
      · exact (callTag_ne_sliceInitTag hsmall).symm (Option.some.inj hEq)
      · exact (callTag_ne_allocTag hsmall).symm (Option.some.inj hEq)
      · exact (callTag_ne_ramTag hsmall).symm (Option.some.inj hEq)
  have hsiNotRom : restrictBus romTag sliceInitL = 0 :=
    restrictBus_eq_zero_of_disjoint romTag fun t ht hEq => by
      rcases hsiSupp t ht with h | h | h <;> rw [h] at hEq
      · exact (romTag_ne_sliceInitTag hsmall).symm (Option.some.inj hEq)
      · exact (romTag_ne_allocTag hsmall).symm (Option.some.inj hEq)
      · exact (romTag_ne_ramTag hsmall).symm (Option.some.inj hEq)
  have hsiNotR16 : restrictBus range16Tag sliceInitL = 0 :=
    restrictBus_eq_zero_of_disjoint range16Tag fun t ht hEq => by
      rcases hsiSupp t ht with h | h | h <;> rw [h] at hEq
      · exact (range16Tag_ne_sliceInitTag hsmall).symm (Option.some.inj hEq)
      · exact (allocTag_ne_range16Tag hsmall) (Option.some.inj hEq)
      · exact (ramTag_ne_range16Tag hsmall) (Option.some.inj hEq)
  set G : Ledger F := fnL + tblL + romL + allocL + ramFinalL + sliceInitL + range16L + claimLedger
  have hGCall : restrictBus callTag G = restrictBus callTag fnL + tblL + claimLedger := by
    simp only [G, restrictBus_add,
      hrestrictSame callTag tblL htblSupp,
      hrestrictSame callTag claimLedger hclaimSupp,
      hrestrictDiff romTag callTag romL (callTag_ne_romTag hsmall).symm hromSupp,
      hrestrictDiff allocTag callTag allocL (callTag_ne_allocTag hsmall).symm hallocSupp,
      hrestrictDiff ramTag callTag ramFinalL (callTag_ne_ramTag hsmall).symm hfinalSupp,
      hsiNotCall,
      hrestrictDiff range16Tag callTag range16L (callTag_ne_range16Tag hsmall).symm hr16Supp,
      add_zero]
  have hGRom : restrictBus romTag G = restrictBus romTag fnL + romL := by
    simp only [G, restrictBus_add,
      hrestrictSame romTag romL hromSupp,
      hrestrictDiff callTag romTag tblL (callTag_ne_romTag hsmall) htblSupp,
      hrestrictDiff callTag romTag claimLedger (callTag_ne_romTag hsmall) hclaimSupp,
      hrestrictDiff allocTag romTag allocL (romTag_ne_allocTag hsmall).symm hallocSupp,
      hrestrictDiff ramTag romTag ramFinalL (romTag_ne_ramTag hsmall).symm hfinalSupp,
      hsiNotRom,
      hrestrictDiff range16Tag romTag range16L (romTag_ne_range16Tag hsmall).symm hr16Supp,
      add_zero]
  have hGRam : restrictBus ramTag G =
      restrictBus ramTag fnL + ramFinalL + restrictBus ramTag sliceInitL := by
    simp only [G, restrictBus_add,
      hrestrictSame ramTag ramFinalL hfinalSupp,
      hrestrictDiff callTag ramTag tblL (callTag_ne_ramTag hsmall) htblSupp,
      hrestrictDiff callTag ramTag claimLedger (callTag_ne_ramTag hsmall) hclaimSupp,
      hrestrictDiff romTag ramTag romL (romTag_ne_ramTag hsmall) hromSupp,
      hrestrictDiff allocTag ramTag allocL (ramTag_ne_allocTag hsmall).symm hallocSupp,
      hrestrictDiff range16Tag ramTag range16L (ramTag_ne_range16Tag hsmall).symm hr16Supp,
      add_zero]
  have hGAlloc : restrictBus allocTag G =
      restrictBus allocTag fnL + allocL + restrictBus allocTag sliceInitL := by
    simp only [G, restrictBus_add,
      hrestrictSame allocTag allocL hallocSupp,
      hrestrictDiff callTag allocTag tblL (callTag_ne_allocTag hsmall) htblSupp,
      hrestrictDiff callTag allocTag claimLedger (callTag_ne_allocTag hsmall) hclaimSupp,
      hrestrictDiff romTag allocTag romL (romTag_ne_allocTag hsmall) hromSupp,
      hrestrictDiff ramTag allocTag ramFinalL (ramTag_ne_allocTag hsmall) hfinalSupp,
      hrestrictDiff range16Tag allocTag range16L (allocTag_ne_range16Tag hsmall).symm hr16Supp,
      add_zero]
  have hGR16 : restrictBus range16Tag G = restrictBus range16Tag fnL + range16L := by
    simp only [G, restrictBus_add,
      hrestrictSame range16Tag range16L hr16Supp,
      hrestrictDiff callTag range16Tag tblL (callTag_ne_range16Tag hsmall) htblSupp,
      hrestrictDiff callTag range16Tag claimLedger (callTag_ne_range16Tag hsmall) hclaimSupp,
      hrestrictDiff romTag range16Tag romL (romTag_ne_range16Tag hsmall) hromSupp,
      hrestrictDiff allocTag range16Tag allocL (allocTag_ne_range16Tag hsmall) hallocSupp,
      hrestrictDiff ramTag range16Tag ramFinalL (ramTag_ne_range16Tag hsmall) hfinalSupp,
      hsiNotR16,
      add_zero]
  have hGSi : restrictBus sliceInitTag G =
      restrictBus sliceInitTag fnL + restrictBus sliceInitTag sliceInitL := by
    simp only [G, restrictBus_add,
      hrestrictDiff callTag sliceInitTag tblL (callTag_ne_sliceInitTag hsmall) htblSupp,
      hrestrictDiff callTag sliceInitTag claimLedger (callTag_ne_sliceInitTag hsmall) hclaimSupp,
      hrestrictDiff romTag sliceInitTag romL (romTag_ne_sliceInitTag hsmall) hromSupp,
      hrestrictDiff allocTag sliceInitTag allocL (allocTag_ne_sliceInitTag hsmall) hallocSupp,
      hrestrictDiff ramTag sliceInitTag ramFinalL (ramTag_ne_sliceInitTag hsmall) hfinalSupp,
      hrestrictDiff range16Tag sliceInitTag range16L (range16Tag_ne_sliceInitTag hsmall) hr16Supp,
      add_zero]
  rw [htot]
  change G = 0 ↔ _
  constructor
  · intro hG0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hGCall, hG0, restrictBus_zero]
    · rw [← hGRom, hG0, restrictBus_zero]
    · rw [← hGRam, hG0, restrictBus_zero]
    · rw [← hGAlloc, hG0, restrictBus_zero]
    · rw [← hGR16, hG0, restrictBus_zero]
    · rw [← hGSi, hG0, restrictBus_zero]
  · rintro ⟨hC, hRo, hRa, hAl, hR16, hSi⟩
    ext t
    have hAt : ∀ tag : Nat, t.head? = some (tag : F) → restrictBus tag G = 0 → G t = 0 := by
      intro tag htag hzero
      have := congrArg (fun L : Ledger F => L t) hzero
      simpa [restrictBus_apply, htag] using this
    by_cases hc : t.head? = some (callTag : F)
    · exact hAt callTag hc (hGCall.trans hC)
    by_cases hro : t.head? = some (romTag : F)
    · exact hAt romTag hro (hGRom.trans hRo)
    by_cases hra : t.head? = some (ramTag : F)
    · exact hAt ramTag hra (hGRam.trans hRa)
    by_cases hal : t.head? = some (allocTag : F)
    · exact hAt allocTag hal (hGAlloc.trans hAl)
    by_cases hr16 : t.head? = some (range16Tag : F)
    · exact hAt range16Tag hr16 (hGR16.trans hR16)
    by_cases hsi : t.head? = some (sliceInitTag : F)
    · exact hAt sliceInitTag hsi (hGSi.trans hSi)
    -- Outside all 6 buses, every summand vanishes at `t`.
    have h0fn : fnL t = 0 := by
      by_contra hne
      rcases hfnSupp t hne with h | h | h | h | h | h
      · exact hc h
      · exact hro h
      · exact hra h
      · exact hal h
      · exact hr16 h
      · exact hsi h
    have h0tbl : tblL t = 0 := by by_contra hne; exact hc (htblSupp t hne)
    have h0rom : romL t = 0 := by by_contra hne; exact hro (hromSupp t hne)
    have h0alloc : allocL t = 0 := by by_contra hne; exact hal (hallocSupp t hne)
    have h0final : ramFinalL t = 0 := by by_contra hne; exact hra (hfinalSupp t hne)
    have h0si : sliceInitL t = 0 := by
      by_contra hne
      rcases hsiSupp t hne with h | h | h
      · exact hsi h
      · exact hal h
      · exact hra h
    have h0r16 : range16L t = 0 := by by_contra hne; exact hr16 (hr16Supp t hne)
    have h0claim : claimLedger t = 0 := by by_contra hne; exact hc (hclaimSupp t hne)
    simp [G, h0fn, h0tbl, h0rom, h0alloc, h0final, h0si, h0r16, h0claim]

/-- Extract all `RANGE16` limb values pushed by active rows of `(chip, tr)` across both
`tsChecks` and `rangeChecks`. -/
def extractChipRange16Pushes (chip : MutChip F) (tr : CircuitTrace F) : List F :=
  (List.range tr.height).flatMap fun r =>
    let w := tr.mainRow r
    if w chip.numVars = 1 then
      (chip.tsChecks.flatMap fun chk =>
        if chk.enable.denote w = 1 then chk.limbs.map w else []) ++
      (chip.rangeChecks.flatMap fun rc =>
        if rc.enable.denote w = 1 then rc.limbs.map w else [])
    else []

/-- Extract all `RANGE16` limb values pushed across all function chips in `(chips, fnTraces)`. -/
def extractSystemRange16Pushes (chips : List (MutChip F)) (fnTraces : List (CircuitTrace F)) :
    List F :=
  (List.zipWith extractChipRange16Pushes chips fnTraces).flatten

private theorem chip_range16_ledger_eq (hsmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) (noMemoize : Bool) (chip : MutChip F)
    (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerMutChip callableId noMemoize chip) tr)
    (hbool : ∀ a : Var → F, Satisfies chip.constraints a →
      (∀ chk ∈ chip.tsChecks, chk.enable.denote a = 0 ∨ chk.enable.denote a = 1) ∧
      (∀ rc ∈ chip.rangeChecks, rc.enable.denote a = 0 ∨ rc.enable.denote a = 1)) :
    restrictBus range16Tag (inputLedger (lowerMutChip callableId noMemoize chip) tr) =
      ((extractChipRange16Pushes chip tr).map fun x =>
        Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
  have hrow : ∀ r < tr.height,
      restrictBus range16Tag (inputRowLedger (lowerMutChip callableId noMemoize chip) tr r) =
      ((if tr.mainRow r chip.numVars = 1 then
          (chip.tsChecks.flatMap fun chk =>
            if chk.enable.denote (tr.mainRow r) = 1 then chk.limbs.map (tr.mainRow r) else []) ++
          (chip.rangeChecks.flatMap fun rc =>
            if rc.enable.denote (tr.mainRow r) = 1 then rc.limbs.map (tr.mainRow r) else [])
        else []).map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
    intro r hr
    obtain ⟨h01, hinact, hactSound⟩ :=
      lowerMutChip_row_sound callableId noMemoize chip tr r (hsat r hr)
    rcases h01 with h0 | h1
    · rw [(hinact h0).2, restrictBus_zero]
      simp [h0]
    · have hcon := (hactSound h1).1
      obtain ⟨hboolT, hboolRc⟩ := hbool (tr.mainRow r) hcon
      have hB := (lowerMutChip_active_rowLedger_buses hsmall callableId noMemoize chip tr r h1).2.2.2.2.1
      simp only [h1, ↓reduceIte, List.map_append, List.sum_append]
      rw [hB]
      congr 1
      · rw [List.map_flatMap, sum_flatMap_eq_sum_map_sum, sum_flatMap_eq_sum_map_sum]
        congr 1
        apply List.map_congr_left
        intro chk hchk
        rcases hboolT chk hchk with hc0 | hc1
        · simp [hc0]
        · simp [hc1, List.map_map, Function.comp_def]
      · rw [List.map_flatMap, sum_flatMap_eq_sum_map_sum, sum_flatMap_eq_sum_map_sum]
        congr 1
        apply List.map_congr_left
        intro rc hrc
        rcases hboolRc rc hrc with hc0 | hc1
        · simp [hc0]
        · simp [hc1, List.map_map, Function.comp_def]
  unfold inputLedger extractChipRange16Pushes
  rw [restrictBus_list_sum, List.map_map]
  have haux : ∀ (rs : List Nat), (∀ r ∈ rs, r < tr.height) →
      (rs.map (restrictBus range16Tag ∘ inputRowLedger (lowerMutChip callableId noMemoize chip) tr)).sum =
      ((rs.flatMap fun r =>
        if tr.mainRow r chip.numVars = 1 then
          (chip.tsChecks.flatMap fun chk =>
            if chk.enable.denote (tr.mainRow r) = 1 then chk.limbs.map (tr.mainRow r) else []) ++
          (chip.rangeChecks.flatMap fun rc =>
            if rc.enable.denote (tr.mainRow r) = 1 then rc.limbs.map (tr.mainRow r) else [])
        else []).map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, Function.comp_apply]
        rw [hrow r (hrs r List.mem_cons_self), ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
  exact haux (List.range tr.height) (fun r hr => List.mem_range.mp hr)

/-- **Field-Generic System Soundness (`lowerMutSystem_sound`):**
From Stage-1 AIR satisfaction of `lowerMutSystem` and a single global LogUp ledger
balance across all 6 channels (`CALL`, `ROM`, `RAM`, `ALLOC`, `RANGE16`, `SLICE_INIT`):
1. All 6 per-bus field ledger equations hold simultaneously;
2. Every `<ALLOC:w>` chip satisfies `OfflineRam.AllocTableValid` (consecutive addresses)
   and matches `OfflineRam.allocPushLedger`;
3. Every `<RAM_FINAL:w>` chip matches `-OfflineRam.ramFinalPullLedger`;
4. Every `<SLICE_INIT:w>` chip satisfies `Slice.ValidSliceInitTable w` and its `SLICE_INIT`,
   `ALLOC`, and `RAM` bus ledgers equal `Slice.sliceInitCalls`, `Slice.sliceInitAllocs`,
   and `Slice.sliceInitRamEvents`;
5. Every `RANGE16` limb pushed across all chips (both `tsChecks` and `rangeChecks`) lies
   in `[0, 2^16)`;
6. Every active function chip row satisfies `chip.constraints`, enforces unit receive
   multiplicity `-1` whenever `chip.isMutable || system.noMemoize`, and satisfies
   `TsRangeCheck.Valid` and `Range48Check.Valid` (hence `Slice.InRange48 F`). -/
theorem lowerMutSystem_sound {allocBound r16Bound : Nat}
    (hsmall7 : OfflineRam.SmallCast F 7)
    (hsmallAlloc : OfflineRam.SmallCast F allocBound)
    (hsmallR16 : OfflineRam.SmallCast F r16Bound)
    (callableId : String → Nat) (system : MutSystem F)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2)
    (st : MutSystemTraces F)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup)
    (claimLedger : Ledger F)
    (hclaimSupp : ∀ t, claimLedger t ≠ 0 → t.head? = some (callTag : F))
    (hsat : List.Forall₂ InputAirSatisfied
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList)
    (hbal : (List.zipWith inputLedger
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum + claimLedger = 0)
    (hprep : Range16PrepValid st.range16Trace)
    (hRamWidthsNd : ramWidths.Nodup)
    (hAllocHeights : ∀ tr ∈ st.allocTraces, tr.height ≤ allocBound)
    (hR16Len : (extractSystemRange16Pushes system.chips st.fnTraces).length < r16Bound)
    (hChecks : ∀ c ∈ system.chips,
      TsChecksConstrained c ∧ RangeChecksConstrained c ∧
      ∀ a : Var → F, Satisfies c.constraints a →
        (∀ chk ∈ c.tsChecks, chk.enable.denote a = 0 ∨ chk.enable.denote a = 1) ∧
        (∀ rc ∈ c.rangeChecks, rc.enable.denote a = 0 ∨ rc.enable.denote a = 1)) :
    let fnL := (List.zipWith inputLedger
      (system.chips.map (lowerMutChip callableId system.noMemoize)) st.fnTraces).sum
    let tblL := (List.zipWith inputLedger
      (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces).sum
    let romL := (List.zipWith inputLedger
      (lowerRomCircuits (F := F) romWidths false) st.romTraces).sum
    let allocL := (List.zipWith inputLedger
      (ramWidths.map (lowerAllocChip (F := F))) st.allocTraces).sum
    let ramFinalL := (List.zipWith inputLedger
      (ramWidths.map (lowerRamFinalChip (F := F))) st.ramFinalTraces).sum
    let sliceInitL := (List.zipWith inputLedger
      (sliceWidths.map (lowerSliceInitChip (F := F))) st.sliceInitTraces).sum
    let range16L := inputLedger (lowerRange16Chip (F := F)) st.range16Trace
    let allocs := (List.zipWith extractAllocEntries ramWidths st.allocTraces).flatten
    let finals := (List.zipWith extractRamFinalEntries ramWidths st.ramFinalTraces).flatten
    (restrictBus callTag fnL + tblL + claimLedger = 0 ∧
     restrictBus romTag fnL + romL = 0 ∧
     restrictBus ramTag fnL + ramFinalL + restrictBus ramTag sliceInitL = 0 ∧
     restrictBus allocTag fnL + allocL + restrictBus allocTag sliceInitL = 0 ∧
     restrictBus range16Tag fnL + range16L = 0 ∧
     restrictBus sliceInitTag fnL + restrictBus sliceInitTag sliceInitL = 0) ∧
    OfflineRam.AllocTableValid allocs ∧
    allocL = Finsupp.mapDomain (encodeAllocTuple (F := F))
      ((OfflineRam.allocPushLedger allocs).mapRange intCastAddHom intCastAddHom.map_zero) ∧
    ramFinalL = -(Finsupp.mapDomain (encodeRamTuple (F := F))
      ((OfflineRam.ramFinalPullLedger finals).mapRange intCastAddHom intCastAddHom.map_zero)) ∧
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (st.sliceInitTraces[i]'(hlen.2.2.2.2.2 ▸ hi)))) ∧
    (∀ x ∈ extractSystemRange16Pushes system.chips st.fnTraces,
      ∃ n : Nat, n < 2 ^ 16 ∧ x = (n : F)) ∧
    (∀ i (hi : i < system.chips.length) r (hr : r < (st.fnTraces[i]'(hlen.1 ▸ hi)).height),
      let chip := system.chips[i]
      let tr := st.fnTraces[i]'(hlen.1 ▸ hi)
      let w := tr.mainRow r
      (w chip.numVars = 0 ∨ w chip.numVars = 1) ∧
      (w chip.numVars = 0 →
        inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r = 0) ∧
      (w chip.numVars = 1 →
        Satisfies chip.constraints w ∧
        (chip.usesFixedActiveReceive system.noMemoize = true →
          ∀ l, (lowerMutChip callableId system.noMemoize chip).lookups.head? = some l →
            tr.evalExpr r l.multiplicity = -1) ∧
        (∀ chk ∈ chip.tsChecks, chk.Valid w) ∧
        (∀ rc ∈ chip.rangeChecks, rc.Valid w))) := by
  dsimp only
  obtain ⟨hsatFn, _, _, hsatAlloc, hsatFinal, hsatSlice, _⟩ :=
    (lowerMutSystem_airSatisfied_split callableId system romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen).mp hsat
  obtain ⟨hBusCall, hBusRom, hBusRam, hBusAlloc, hBusR16, hBusSi⟩ :=
    (lowerMutSystem_ledgers_partition hsmall7 callableId system romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen claimLedger hclaimSupp).mp hbal
  obtain ⟨_, hAllocValid, _, _, hAllocLed⟩ :=
    lowerAllocChips_sound hsmallAlloc ramWidths hRamWidthsNd st.allocTraces hsatAlloc hAllocHeights
  obtain ⟨_, hFinalLed⟩ :=
    lowerRamFinalChips_sound ramWidths st.ramFinalTraces hsatFinal
  obtain ⟨hSliceTabs, _, _, _⟩ :=
    lowerSliceInitChips_sound hsmall7 sliceWidths st.sliceInitTraces hsatSlice
  have hfnLen : st.fnTraces.length = system.chips.length := hlen.1
  have hR16Eq :
      restrictBus range16Tag
        (List.zipWith inputLedger
          (system.chips.map (lowerMutChip callableId system.noMemoize)) st.fnTraces).sum =
      ((extractSystemRange16Pushes system.chips st.fnTraces).map fun x =>
        Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
    rw [restrictBus_list_sum]
    simp only [extractSystemRange16Pushes, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hfnLen]
    · intro i hi1 hi2
      have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith]
      have hsatI : InputAirSatisfied (lowerMutChip callableId system.noMemoize system.chips[i])
          (st.fnTraces[i]'(hfnLen ▸ hi)) := by
        have := (List.forall₂_iff_get.mp hsatFn).2 i (by simp [hi]) (by simp [hfnLen, hi])
        simpa using this
      exact chip_range16_ledger_eq hsmall7 callableId system.noMemoize system.chips[i]
        (st.fnTraces[i]'(hfnLen ▸ hi)) hsatI (hChecks _ (List.getElem_mem hi)).2.2
  have hR16Sound : ∀ x ∈ extractSystemRange16Pushes system.chips st.fnTraces,
      ∃ n : Nat, n < 2 ^ 16 ∧ x = (n : F) := by
    rw [hR16Eq] at hBusR16
    exact lowerRange16Chip_sound hsmallR16 st.range16Trace hprep _ hR16Len hBusR16
  refine ⟨⟨hBusCall, hBusRom, hBusRam, hBusAlloc, hBusR16, hBusSi⟩,
    hAllocValid, hAllocLed, hFinalLed, hSliceTabs, hR16Sound, ?_⟩
  intro i hi r hr
  have hsatI : InputAirSatisfied (lowerMutChip callableId system.noMemoize system.chips[i])
      (st.fnTraces[i]'(hfnLen ▸ hi)) := by
    have := (List.forall₂_iff_get.mp hsatFn).2 i (by simp [hi]) (by simp [hfnLen, hi])
    simpa using this
  obtain ⟨h01, hinact, hact⟩ :=
    lowerMutChip_row_sound callableId system.noMemoize system.chips[i]
      (st.fnTraces[i]'(hfnLen ▸ hi)) r (hsatI r hr)
  refine ⟨h01, fun h0 => (hinact h0).2, fun h1 => ?_⟩
  obtain ⟨hcon, hfix, hts, hrc, _⟩ := hact h1
  obtain ⟨htsCon, hrcCon, hbool⟩ := hChecks system.chips[i] (List.getElem_mem hi)
  refine ⟨hcon, hfix, ?_, ?_⟩
  · intro chk hchk
    refine (hts htsCon chk hchk fun hen v hv => ?_).1
    apply hR16Sound
    refine List.mem_flatten.mpr ⟨extractChipRange16Pushes system.chips[i]
      (st.fnTraces[i]'(hfnLen ▸ hi)), ?_, ?_⟩
    · exact List.mem_iff_getElem.mpr ⟨i, by simp [hfnLen, hi], by simp⟩
    · unfold extractChipRange16Pushes
      refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
      simp only [h1, ↓reduceIte]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨chk, hchk, ?_⟩)
      simp only [hen, ↓reduceIte]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
  · intro rc hrcMem
    refine (hrc hrcCon rc hrcMem fun hen v hv => ?_).1
    have hen1 : rc.enable.denote ((st.fnTraces[i]'(hfnLen ▸ hi)).mainRow r) = 1 := by
      rcases (hbool _ hcon).2 rc hrcMem with h0 | h1'
      · exact absurd h0 hen
      · exact h1'
    apply hR16Sound
    refine List.mem_flatten.mpr ⟨extractChipRange16Pushes system.chips[i]
      (st.fnTraces[i]'(hfnLen ▸ hi)), ?_, ?_⟩
    · exact List.mem_iff_getElem.mpr ⟨i, by simp [hfnLen, hi], by simp⟩
    · unfold extractChipRange16Pushes
      refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
      simp only [h1, ↓reduceIte]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨rc, hrcMem, ?_⟩)
      simp only [hen1, ↓reduceIte]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩

end SystemLedgerPartition

/-! ## 8. Chronological Tree Walk & Goldilocks End-to-End Bridge -/

section TreeWalkAndGoldilocksBridge

/-! ### 8.1 Unified Chronological Pre-Order Extraction of `RamEvent`s from a `MutTree` -/

section TreeWalk

variable {F : Type}

/-- Source of RAM events for a node in the unified mutable `MutTree`:
either a mutable function row's `RamOpEval`s or a `<SLICE_INIT:w>` segment's bulk `.alloc`s. -/
inductive RowRamSource (F : Type) where
  | fnOps (ops : List (RamOpEval F))
  | sliceSeg (seg : SliceSegment F)
  deriving Repr

/-- Timestamp-projected descriptor of an `OfflineRam.RamEvent F` for bus-ledger matching. -/
abbrev RamEventDesc (F : Type) :=
  OfflineRam.RamOpKind × Nat × F × F × F × List F × List F

def eventDesc [Field F] (e : OfflineRam.RamEvent F) : RamEventDesc F :=
  (e.kind, e.width, e.addr, e.prevTs, (e.curTs : F), e.oldVal, e.newVal)

def fnOpDesc [Field F] (op : RamOpEval F) : RamEventDesc F :=
  (toOfflineKind op.kind, op.width, op.address, op.prevTs, op.curTs,
    op.oldValue.words, op.newValue.words)

def sliceSegDescs [Field F] (seg : SliceSegment F) : List (RamEventDesc F) :=
  (List.range seg.len).map fun (k : Nat) =>
    (.alloc, seg.width, seg.base + (k : F), 0, seg.tStart + (k : F), [], seg.init)

def RowRamSource.descs [Field F] : RowRamSource F → List (RamEventDesc F)
  | .fnOps ops => ops.map fnOpDesc
  | .sliceSeg seg => sliceSegDescs seg

/-- Alignment between a `RowRamSource F` and its corresponding `ActiveMutRow (MutBusMsg F) F`. -/
def RowRamSource.MatchesRow [Field F] (src : RowRamSource F)
    (row : Telescoping.ActiveMutRow (MutBusMsg F) F) : Prop :=
  match src with
  | .fnOps ops => ops.map (·.curTs) = row.ramTicks
  | .sliceSeg seg => 1 ≤ seg.len ∧ row = sliceSegmentToActiveRow seg

/-- Step-by-step chronological traversal pairing each `.ramTick` in a mutable function
row's `MutStep`s with its aligned `RamOpEval F` and natural timestamp `cur : Nat`. -/
def walkStepsEvents [Field F] :
    List (Telescoping.MutStep (MutBusMsg F) F) →
    List (RamOpEval F) →
    List (Nat → Nat × List (OfflineRam.RamEvent F)) →
    Nat → Nat × List (OfflineRam.RamEvent F)
  | [], _, _, cur => (cur, [])
  | .ramTick _ :: rest, op :: ops, children, cur =>
      let (fin, restEvs) := walkStepsEvents rest ops children (cur + 1)
      (fin, ramOpEvalToRamEvent op cur :: restEvs)
  | .ramTick _ :: rest, [], children, cur =>
      walkStepsEvents rest [] children (cur + 1)
  | .mutCall _ :: rest, ops, [], cur =>
      walkStepsEvents rest ops [] cur
  | .mutCall _ :: rest, ops, childFn :: restFns, cur =>
      let (afterChild, childEvs) := childFn cur
      let (fin, restEvs) := walkStepsEvents rest ops restFns afterChild
      (fin, childEvs ++ restEvs)

/-- Unified chronological pre-order traversal of a `MutTree` over `MutBusMsg F`,
collecting `OfflineRam.RamEvent F`s from both mutable function rows and `<SLICE_INIT:w>`
leaf segments in exact source evaluation order. -/
def walkTreeEvents [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → RowRamSource F) :
    Telescoping.MutTree rows → Nat → Nat × List (OfflineRam.RamEvent F)
  | .node idx children, start =>
      match rowSrc idx with
      | .fnOps ops =>
          walkStepsEvents (rows[idx]).steps ops
            (children.attach.map fun ⟨c, _⟩ => walkTreeEvents rowSrc c) (start + 1)
      | .sliceSeg seg =>
          (start + seg.len,
            Slice.segmentToOfflineRamEvents seg.width seg.len seg.base start seg.init)

@[simp] theorem walkTreeEvents_node_fnOps [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → RowRamSource F)
    (idx : Fin rows.length) (children : List (Telescoping.MutTree rows)) (start : Nat)
    {ops : List (RamOpEval F)} (hsrc : rowSrc idx = .fnOps ops) :
    walkTreeEvents rowSrc (.node idx children) start =
      walkStepsEvents (rows[idx]).steps ops
        (children.map (walkTreeEvents rowSrc)) (start + 1) := by
  simp [walkTreeEvents, hsrc]

@[simp] theorem walkTreeEvents_node_sliceSeg [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → RowRamSource F)
    (idx : Fin rows.length) (children : List (Telescoping.MutTree rows)) (start : Nat)
    {seg : SliceSegment F} (hsrc : rowSrc idx = .sliceSeg seg) :
    walkTreeEvents rowSrc (.node idx children) start =
      (start + seg.len,
        Slice.segmentToOfflineRamEvents seg.width seg.len seg.base start seg.init) := by
  simp [walkTreeEvents, hsrc]

/-- Chronological list of all `OfflineRam.RamEvent F`s extracted from a unified `MutTree`. -/
def treeAllRamEvents [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → RowRamSource F)
    (t : Telescoping.MutTree rows) (start : Nat) : List (OfflineRam.RamEvent F) :=
  (walkTreeEvents rowSrc t start).2

private theorem walkStepsWith_ramTicks_fst [Field F]
    (ts : List F) (cur : Nat) :
    (Telescoping.walkStepsWith
      (ts.map (fun x => (Telescoping.MutStep.ramTick x : Telescoping.MutStep (MutBusMsg F) F)))
      [] cur).1 = cur + ts.length := by
  induction ts generalizing cur with
  | nil => simp [Telescoping.walkStepsWith]
  | cons x rest ih =>
      simp only [List.map_cons, Telescoping.walkStepsWith, ih, List.length_cons]
      omega

private theorem walkStepsEvents_spec [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → RowRamSource F)
    (steps : List (Telescoping.MutStep (MutBusMsg F) F))
    (ops : List (RamOpEval F))
    (children : List (Telescoping.MutTree rows))
    (cur : Nat) (finF : F)
    (hvalid : Telescoping.ValidSteps (cur : F) steps finF)
    (hmatchOps : ops.map (·.curTs) = steps.filterMap Telescoping.MutStep.ramTimestamp?)
    (hmatchCalls : children.map (fun c => (rows[c.rootIdx]).claim) =
      steps.filterMap Telescoping.MutStep.mutCall?)
    (hchild : ∀ c ∈ children, ∀ s : Nat,
      (rows[c.rootIdx]).claim.tIn = (s : F) →
      (walkTreeEvents rowSrc c s).1 = (c.walkTree s).1 ∧
      (rows[c.rootIdx]).claim.tOut = ((walkTreeEvents rowSrc c s).1 : F) ∧
      s < (walkTreeEvents rowSrc c s).1 ∧
      (∀ e ∈ (walkTreeEvents rowSrc c s).2,
        s ≤ e.curTs ∧ e.curTs < (walkTreeEvents rowSrc c s).1) ∧
      (walkTreeEvents rowSrc c s).2.Pairwise (fun a b => a.curTs < b.curTs) ∧
      ((walkTreeEvents rowSrc c s).2.map eventDesc).Perm
        (c.indices.flatMap fun i => (rowSrc i).descs)) :
    let resO := walkStepsEvents steps ops (children.map (walkTreeEvents rowSrc)) cur
    let resT := Telescoping.walkStepsWith steps (children.map Telescoping.MutTree.walkTree) cur
    resO.1 = resT.1 ∧
    (resO.1 : F) = finF ∧
    cur ≤ resO.1 ∧
    (∀ e ∈ resO.2, cur ≤ e.curTs ∧ e.curTs < resO.1) ∧
    resO.2.Pairwise (fun a b => a.curTs < b.curTs) ∧
    (resO.2.map eventDesc).Perm
      (ops.map fnOpDesc ++ children.flatMap fun c => c.indices.flatMap fun i => (rowSrc i).descs) := by
  induction steps generalizing ops children cur with
  | nil =>
      cases ops with
      | cons _ _ => simp at hmatchOps
      | nil =>
          cases children with
          | cons _ _ => simp at hmatchCalls
          | nil =>
              simp only [Telescoping.ValidSteps] at hvalid
              simp [walkStepsEvents, Telescoping.walkStepsWith, hvalid]
  | cons step rest ih =>
      cases step with
      | ramTick ts =>
          cases ops with
          | nil => simp [Telescoping.MutStep.ramTimestamp?] at hmatchOps
          | cons op restOps =>
              rcases hvalid with ⟨htsEq, hrestValid⟩
              simp only [List.map_cons, List.filterMap_cons, Telescoping.MutStep.ramTimestamp?,
                List.cons.injEq] at hmatchOps
              rcases hmatchOps with ⟨hcurEq, hrestOps⟩
              have hcalls' : children.map (fun c => (rows[c.rootIdx]).claim) =
                  rest.filterMap Telescoping.MutStep.mutCall? := by
                simpa [List.filterMap_cons, Telescoping.MutStep.mutCall?] using hmatchCalls
              have hrestValid' : Telescoping.ValidSteps ((cur + 1 : Nat) : F) rest finF := by
                simpa [Nat.cast_add, Nat.cast_one] using hrestValid
              have ⟨h1, h2, h3, h4, h5, h6⟩ :=
                ih restOps children (cur + 1) hrestValid' hrestOps hcalls' hchild
              simp only [walkStepsEvents, Telescoping.walkStepsWith, List.map_cons,
                List.cons_append]
              refine ⟨h1, h2, by omega, ?_, ?_, ?_⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | he'
                · simp [ramOpEvalToRamEvent]; omega
                · have ⟨hlo, hhi⟩ := h4 e he'
                  exact ⟨by omega, hhi⟩
              · rw [List.pairwise_cons]
                refine ⟨fun e he => ?_, h5⟩
                have ⟨hlo, _⟩ := h4 e he
                simp only [ramOpEvalToRamEvent]
                omega
              · have hdesc : eventDesc (ramOpEvalToRamEvent op cur) = fnOpDesc op := by
                  simp [eventDesc, fnOpDesc, ramOpEvalToRamEvent, hcurEq, htsEq]
                rw [hdesc]
                exact h6.cons (fnOpDesc op)
      | mutCall c =>
          cases children with
          | nil => simp [Telescoping.MutStep.mutCall?] at hmatchCalls
          | cons ch restCh =>
              rcases hvalid with ⟨hcIn, hrestValid⟩
              have hops' : ops.map (·.curTs) =
                  rest.filterMap Telescoping.MutStep.ramTimestamp? := by
                simpa [List.filterMap_cons, Telescoping.MutStep.ramTimestamp?] using hmatchOps
              simp only [List.map_cons, List.filterMap_cons, Telescoping.MutStep.mutCall?,
                List.cons.injEq] at hmatchCalls
              rcases hmatchCalls with ⟨hchClaim, hrestCalls⟩
              have hchIn : (rows[ch.rootIdx]).claim.tIn = (cur : F) := by
                rw [hchClaim, hcIn]
              have ⟨hc1, hcOut, hcLt, hcRng, hcPw, hcPerm⟩ :=
                hchild ch List.mem_cons_self cur hchIn
              have hrestValid' :
                  Telescoping.ValidSteps ((walkTreeEvents rowSrc ch cur).1 : F) rest finF := by
                rw [← hcOut, hchClaim]
                exact hrestValid
              have ⟨hr1, hr2, hrLe, hrRng, hrPw, hrPerm⟩ :=
                ih ops restCh (walkTreeEvents rowSrc ch cur).1 hrestValid' hops' hrestCalls
                  (fun d hd => hchild d (List.mem_cons_of_mem _ hd))
              simp only [walkStepsEvents, Telescoping.walkStepsWith, List.map_cons,
                List.flatMap_cons]
              refine ⟨?_, hr2, by omega, ?_, ?_, ?_⟩
              · rw [← hc1]; exact hr1
              · intro e he
                rcases List.mem_append.mp he with he₁ | he₂
                · have ⟨hlo, hhi⟩ := hcRng e he₁
                  exact ⟨hlo, lt_of_lt_of_le hhi hrLe⟩
                · have ⟨hlo, hhi⟩ := hrRng e he₂
                  exact ⟨le_trans (le_of_lt hcLt) hlo, hhi⟩
              · rw [List.pairwise_append]
                refine ⟨hcPw, hrPw, fun e₁ he₁ e₂ he₂ => ?_⟩
                exact lt_of_lt_of_le (hcRng e₁ he₁).2 (hrRng e₂ he₂).1
              · rw [List.map_append]
                have h1 := hcPerm.append hrPerm
                have h2 :
                    ((ch.indices.flatMap fun i => (rowSrc i).descs) ++
                      (ops.map fnOpDesc ++
                        restCh.flatMap fun d => d.indices.flatMap fun i => (rowSrc i).descs)).Perm
                    (ops.map fnOpDesc ++
                      ((ch.indices.flatMap fun i => (rowSrc i).descs) ++
                        restCh.flatMap fun d => d.indices.flatMap fun i => (rowSrc i).descs)) := by
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.perm_append_comm.append_right _
                exact h1.trans h2

/-- Specification of `walkTreeEvents`: exact end timestamp matching `t.walkTree`,
strict monotonicity (`Pairwise (<)`), exact timestamp bounds `[start, end)`, and
exact `List.Perm` of all RAM event descriptors across `t.indices`. -/
theorem walkTreeEvents_spec [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → RowRamSource F)
    (hmatch : ∀ i : Fin rows.length, (rowSrc i).MatchesRow rows[i])
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (t : Telescoping.MutTree rows) (hwf : t.WellFormed)
    (start : Nat) (hstart : (rows[t.rootIdx]).claim.tIn = (start : F)) :
    (walkTreeEvents rowSrc t start).1 = (t.walkTree start).1 ∧
    (rows[t.rootIdx]).claim.tOut = ((walkTreeEvents rowSrc t start).1 : F) ∧
    start < (walkTreeEvents rowSrc t start).1 ∧
    (∀ e ∈ (walkTreeEvents rowSrc t start).2,
      start ≤ e.curTs ∧ e.curTs < (walkTreeEvents rowSrc t start).1) ∧
    (walkTreeEvents rowSrc t start).2.Pairwise (fun a b => a.curTs < b.curTs) ∧
    ((walkTreeEvents rowSrc t start).2.map eventDesc).Perm
      (t.indices.flatMap fun i => (rowSrc i).descs) := by
  match t with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at hwf
      rcases hwf with ⟨hcallsEq, hchWf⟩
      have hmi := hmatch idx
      cases hsrc : rowSrc idx with
      | fnOps ops =>
          rw [hsrc] at hmi
          change ops.map (·.curTs) = (rows[idx]).ramTicks at hmi
          have htimIdx : (rows[idx]).ValidTiming := htiming _ (List.getElem_mem idx.isLt)
          simp only [Telescoping.MutTree.rootIdx] at hstart
          have hvalid : Telescoping.ValidSteps ((start + 1 : Nat) : F)
              (rows[idx]).steps (rows[idx]).claim.tOut := by
            rw [Telescoping.ActiveMutRow.ValidTiming, hstart] at htimIdx
            simpa [Nat.cast_add, Nat.cast_one] using htimIdx
          have hchildRec : ∀ c ∈ children, ∀ s : Nat,
              (rows[c.rootIdx]).claim.tIn = (s : F) →
              (walkTreeEvents rowSrc c s).1 = (c.walkTree s).1 ∧
              (rows[c.rootIdx]).claim.tOut = ((walkTreeEvents rowSrc c s).1 : F) ∧
              s < (walkTreeEvents rowSrc c s).1 ∧
              (∀ e ∈ (walkTreeEvents rowSrc c s).2,
                s ≤ e.curTs ∧ e.curTs < (walkTreeEvents rowSrc c s).1) ∧
              (walkTreeEvents rowSrc c s).2.Pairwise (fun a b => a.curTs < b.curTs) ∧
              ((walkTreeEvents rowSrc c s).2.map eventDesc).Perm
                (c.indices.flatMap fun i => (rowSrc i).descs) :=
            fun c hc s hs => walkTreeEvents_spec rowSrc hmatch htiming c (hchWf c hc) s hs
          have ⟨h1, h2, h3, h4, h5, h6⟩ :=
            walkStepsEvents_spec rowSrc (rows[idx]).steps ops children (start + 1)
              (rows[idx]).claim.tOut hvalid hmi hcallsEq hchildRec
          simp only [walkTreeEvents_node_fnOps rowSrc idx children start hsrc,
            Telescoping.MutTree.walkTree_node, Telescoping.MutTree.indices_node,
            Telescoping.MutTree.rootIdx, List.flatMap_cons]
          refine ⟨h1, h2.symm, by omega, fun e he => ⟨by have := (h4 e he).1; omega, (h4 e he).2⟩,
            h5, ?_⟩
          have hhead : (rowSrc idx).descs = ops.map fnOpDesc := by
            rw [hsrc]; rfl
          rw [hhead]
          simpa only [List.flatMap_assoc] using h6
      | sliceSeg seg =>
          rw [hsrc] at hmi
          change 1 ≤ seg.len ∧ rows[idx] = sliceSegmentToActiveRow seg at hmi
          rcases hmi with ⟨hLenPos, hRowEq⟩
          have hchNil : children = [] := by
            have hmc : (rows[idx]).mutCalls = [] := by
              rw [hRowEq]; exact sliceSegmentToActiveRow_mutCalls seg
            rw [hmc] at hcallsEq
            exact List.map_eq_nil_iff.mp hcallsEq
          subst hchNil
          have htStartEq : seg.tStart = (start : F) := by
            simpa [Telescoping.MutTree.rootIdx, hRowEq, sliceSegmentToActiveRow] using hstart
          have hWalkFst : (Telescoping.MutTree.walkTree (.node idx []) start).1 =
              start + seg.len := by
            simp only [Telescoping.MutTree.walkTree_node, List.map_nil, hRowEq,
              sliceSegmentToActiveRow]
            have hmapComp :
                ((List.range (seg.len - 1)).map fun (k : Nat) =>
                  (Telescoping.MutStep.ramTick (seg.tStart + ((k + 1 : Nat) : F)) :
                    Telescoping.MutStep (MutBusMsg F) F)) =
                (((List.range (seg.len - 1)).map fun (k : Nat) =>
                  seg.tStart + ((k + 1 : Nat) : F)).map Telescoping.MutStep.ramTick) := by
              simp [List.map_map, Function.comp_def]
            rw [hmapComp, walkStepsWith_ramTicks_fst, List.length_map, List.length_range]
            omega
          simp only [walkTreeEvents_node_sliceSeg rowSrc idx [] start hsrc,
            Telescoping.MutTree.indices_node, Telescoping.MutTree.rootIdx,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, hsrc, RowRamSource.descs]
          refine ⟨hWalkFst.symm, ?_, by omega, ?_, ?_, ?_⟩
          · rw [hRowEq]
            simp [sliceSegmentToActiveRow, htStartEq, Nat.cast_add]
          · intro e he
            unfold Slice.segmentToOfflineRamEvents at he
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
            have hkLt := List.mem_range.mp hk
            dsimp only
            omega
          · exact Slice.segmentToOfflineRamEvents_pairwise_curTs seg.width seg.len
              seg.base start seg.init
          · have hdescsEq :
                (Slice.segmentToOfflineRamEvents seg.width seg.len seg.base start seg.init).map
                  eventDesc = sliceSegDescs seg := by
              unfold Slice.segmentToOfflineRamEvents sliceSegDescs eventDesc
              rw [List.map_map]
              apply List.map_congr_left
              intro k _
              simp [Function.comp_def, Nat.cast_add, htStartEq]
            rw [hdescsEq]
termination_by t

private theorem walkStepsWith_fst_eq {Msg : Type}
    {rows : List (Telescoping.ActiveMutRow Msg F)}
    (steps : List (Telescoping.MutStep Msg F))
    (children : List (Telescoping.MutTree rows))
    (cur : Nat)
    (hlen : children.length = (steps.filterMap Telescoping.MutStep.mutCall?).length)
    (hch : ∀ c ∈ children, ∀ s, (c.walkTree s).1 = s + c.totalOwnTicks) :
    (Telescoping.walkStepsWith steps (children.map Telescoping.MutTree.walkTree) cur).1 =
      cur + (steps.filter Telescoping.MutStep.isRamTick).length +
        (children.map Telescoping.MutTree.totalOwnTicks).sum := by
  induction steps generalizing children cur with
  | nil =>
      have hnil : children = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil; simp [Telescoping.walkStepsWith]
  | cons s rest ih =>
      cases s with
      | ramTick ts =>
          simp only [Telescoping.walkStepsWith, List.filter_cons,
            Telescoping.MutStep.isRamTick, ↓reduceIte, List.length_cons]
          have hih := ih children (cur + 1) (by simpa [List.filterMap_cons,
            Telescoping.MutStep.mutCall?] using hlen) hch
          omega
      | mutCall c =>
          cases children with
          | nil => simp [List.filterMap_cons, Telescoping.MutStep.mutCall?] at hlen
          | cons ch restCh =>
              simp only [Telescoping.walkStepsWith, List.map_cons, List.sum_cons,
                List.filter_cons, Telescoping.MutStep.isRamTick, Bool.false_eq_true, ↓reduceIte]
              have hch1 := hch ch List.mem_cons_self cur
              have hih := ih restCh (ch.walkTree cur).1
                (by simpa [List.filterMap_cons, Telescoping.MutStep.mutCall?] using hlen)
                (fun d hd => hch d (List.mem_cons_of_mem _ hd))
              omega

private theorem walkTree_fst_eq_totalOwnTicks {Msg : Type}
    {rows : List (Telescoping.ActiveMutRow Msg F)}
    (t : Telescoping.MutTree rows) (hwf : t.WellFormed) (start : Nat) :
    (t.walkTree start).1 = start + t.totalOwnTicks := by
  match t with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at hwf
      rcases hwf with ⟨hcalls, hchWf⟩
      have hlen : children.length =
          ((rows[idx]).steps.filterMap Telescoping.MutStep.mutCall?).length := by
        simpa [Telescoping.ActiveMutRow.mutCalls] using congrArg List.length hcalls
      have hch : ∀ c ∈ children, ∀ s, (c.walkTree s).1 = s + c.totalOwnTicks :=
        fun c hc s => walkTree_fst_eq_totalOwnTicks c (hchWf c hc) s
      have hstep := walkStepsWith_fst_eq (rows[idx]).steps children (start + 1) hlen hch
      simp only [Telescoping.MutTree.walkTree_node, Telescoping.MutTree.totalOwnTicks_node,
        Telescoping.ActiveMutRow.ownTicks]
      omega
termination_by t

end TreeWalk

/-! ### 8.2 Compiled Chip Invariants & Active-Row Extraction -/

section Extraction

variable {F : Type} [Field F] [DecidableEq F]

/-- Input `(MutTy, wordCount)` signature shapes of a `MutChip F`. -/
def chipInShapes (c : MutChip F) : List (MutTy × Nat) :=
  c.inputs.map fun v => (v.type, v.words.length)

/-- Output `(MutTy, wordCount)` signature shape of a `MutChip F`. -/
def chipOutShape (c : MutChip F) : MutTy × Nat :=
  (c.output.type, c.output.words.length)

/-- Certified compiler invariants on a `MutChip F` (proved for every chip emitted by
`Aiur.Mutable.Circuit.compile` in `CompileFacts.{compile_wellFormed, compile_enables_boolean,
compile_mutable_validTiming}`). -/
structure MutChipCompiledSpec (chip : MutChip F) : Prop where
  wellFormed : chip.wellFormed = true
  tsConstrained : TsChecksConstrained chip
  rangeConstrained : RangeChecksConstrained chip
  enablesBool : ∀ a : Var → F, Satisfies chip.constraints a →
    (∀ s ∈ chip.sends, s.enable.denote a = 0 ∨ s.enable.denote a = 1) ∧
    (∀ m ∈ chip.memory, m.enable.denote a = 0 ∨ m.enable.denote a = 1) ∧
    (∀ op ∈ chip.ramOps, op.enable.denote a = 0 ∨ op.enable.denote a = 1) ∧
    (∀ chk ∈ chip.tsChecks, chk.enable.denote a = 0 ∨ chk.enable.denote a = 1) ∧
    (∀ rc ∈ chip.rangeChecks, rc.enable.denote a = 0 ∨ rc.enable.denote a = 1) ∧
    (∀ op ∈ chip.sliceInits, op.enable.denote a = 0 ∨ op.enable.denote a = 1)
  ramOpSpec : ∀ a : Var → F, Satisfies chip.constraints a →
    ∀ op ∈ chip.ramOps, op.enable.denote a = 1 →
      (op.kind = .read →
        op.newValue.words.map (ArithExpr.denote a) = op.oldValue.words.map (ArithExpr.denote a)) ∧
      op.newValue.words.length = op.width ∧
      (op.kind ≠ .alloc →
        ∃ chk ∈ chip.tsChecks, chk.enable.denote a = 1 ∧
          chk.curTs.denote a = op.curTs.denote a ∧
          chk.prevTs.denote a = op.prevTs.denote a)
  sliceInitSpec : ∀ op ∈ chip.sliceInits, op.init.words.length = op.width
  mutTiming : chip.isMutable = true → ∀ a : Var → F, Satisfies chip.constraints a →
    (chip.toActiveMutRowAssign a).ValidTiming ∧
    (chip.toActiveMutRowAssign a).mutCalls.Perm
      (chip.sends.filterMap (fun s =>
         if s.enable.denote a = 1 then s.callClaim? a else none) ++
       chip.sliceInits.filterMap (fun op =>
         if op.enable.denote a = 1 then some (op.callClaim a) else none)) ∧
    MutEvent.activeRamOps a chip.events =
      chip.ramOps.filter (fun op => decide (op.enable.denote a = 1)) ∧
    MutEvent.activeSliceInits a chip.events =
      chip.sliceInits.filter (fun op => decide (op.enable.denote a = 1))

/-- Pure `Prop` callable-ID separation and signature-shape discipline on `system`,
`fixedMaps`, and `root`. -/
structure MutCallableDiscipline (callableId : String → Nat) (system : MutSystem F)
    (fixedMaps : List FixedMapMeta)
    (root : Telescoping.CallClaim (MutCallPayload F) F) : Prop where
  mutIdsInj : ∀ c₁ ∈ system.chips, c₁.isMutable = true →
    ∀ c₂ ∈ system.chips, c₂.isMutable = true →
    (callableId c₁.name : F) = (callableId c₂.name : F) → c₁ = c₂
  mutNameNotSliceInit : ∀ m ∈ system.chips, m.isMutable = true →
    ∀ w : Nat, m.name ≠ sliceInitChannel w
  pureDisjoint : ∀ c ∈ system.chips, c.isMutable = false →
    ∀ m ∈ system.chips, m.isMutable = true →
    (callableId c.name : F) ≠ (callableId m.name : F)
  pureSendDisjoint : ∀ c ∈ system.chips, ∀ s ∈ c.sends, s.timing = none →
    ∀ m ∈ system.chips, m.isMutable = true →
    (callableId s.channel : F) ≠ (callableId m.name : F)
  fixedMapDisjoint : ∀ fm ∈ fixedMaps,
    ∀ m ∈ system.chips, m.isMutable = true →
    (fm.callableId : F) ≠ (callableId m.name : F)
  mutSendTarget : ∀ c ∈ system.chips, ∀ s ∈ c.sends, s.timing.isSome = true →
    ∃ m ∈ system.chips, m.isMutable = true ∧ m.name = s.channel ∧
      s.args.map (fun v => (v.type, v.words.length)) = chipInShapes m ∧
      (s.result.type, s.result.words.length) = chipOutShape m
  rootTarget : ∃ m ∈ system.chips, m.isMutable = true ∧ m.name = root.msg.1 ∧
    PayloadHasShape (chipInShapes m) (chipOutShape m) root.msg

/-- Extracted record for one active mutable row (`chip.isMutable = true`, `active = 1`). -/
structure ExtractedMutRow (F : Type) where
  chip : MutChip F
  assign : Var → F
  activeRow : Telescoping.ActiveMutRow (MutCallPayload F) F
  ramOps : List (RamOpEval F)
  sliceInits : List (SliceInitOpEval F)

/-- Extract all active mutable rows from one `(chip, tr)` pair (empty if `chip.isMutable = false`). -/
def extractChipMutRows (chip : MutChip F) (tr : CircuitTrace F) : List (ExtractedMutRow F) :=
  if chip.isMutable then
    (List.range tr.height).filterMap fun r =>
      let w := tr.mainRow r
      if w chip.numVars = 1 then
        some {
          chip := chip
          assign := w
          activeRow := chip.toActiveMutRowAssign w
          ramOps := (MutEvent.activeRamOps w chip.events).map (·.eval w)
          sliceInits := (MutEvent.activeSliceInits w chip.events).map (·.eval w)
        }
      else none
  else []

/-- Extract all active mutable rows across `(chips, fnTraces)`. -/
def extractSystemMutRows (chips : List (MutChip F)) (fnTraces : List (CircuitTrace F)) :
    List (ExtractedMutRow F) :=
  (List.zipWith extractChipMutRows chips fnTraces).flatten

/-- Restrict a `Ledger F` to mutable `CALL` tuples targeting some mutable chip in `system`. -/
noncomputable def restrictMutCalls (callableId : String → Nat) (system : MutSystem F)
    (L : Ledger F) : Ledger F :=
  L.filter fun t =>
    t.head? = some (callTag : F) ∧
    ∃ m ∈ system.chips, m.isMutable = true ∧ t.tail.head? = some (callableId m.name : F)

theorem restrictMutCalls_zero (callableId : String → Nat) (system : MutSystem F) :
    restrictMutCalls (F := F) callableId system 0 = 0 := by
  ext t; simp [restrictMutCalls, Finsupp.filter_apply]

theorem restrictMutCalls_add (callableId : String → Nat) (system : MutSystem F)
    (L₁ L₂ : Ledger F) :
    restrictMutCalls callableId system (L₁ + L₂) =
      restrictMutCalls callableId system L₁ + restrictMutCalls callableId system L₂ := by
  ext t
  simp only [restrictMutCalls, Finsupp.filter_apply, Finsupp.add_apply]
  split_ifs <;> simp

theorem restrictMutCalls_list_sum (callableId : String → Nat) (system : MutSystem F) :
    ∀ Ls : List (Ledger F),
      restrictMutCalls callableId system Ls.sum =
        (Ls.map (restrictMutCalls callableId system)).sum
  | [] => by simp [restrictMutCalls_zero]
  | L :: Ls => by simp [restrictMutCalls_add, restrictMutCalls_list_sum callableId system Ls]

private theorem mutWireValue_type_map {α β : Type} (f : α → β) (w : MutWireValue α) :
    (w.map f).type = w.type := rfl

private theorem flatMap_flatten_aux {α β : Type} (l : List (List α)) (f : α → List β) :
    l.flatten.flatMap f = (l.map (·.flatMap f)).flatten := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_append, ih]

theorem restrictMutCalls_restrictBus_call (callableId : String → Nat) (system : MutSystem F)
    (L : Ledger F) :
    restrictMutCalls callableId system (restrictBus callTag L) =
      restrictMutCalls callableId system L := by
  ext t
  simp only [restrictMutCalls, restrictBus_apply, Finsupp.filter_apply]
  split_ifs with h1 h2
  · rfl
  · exact absurd h1.1 h2
  · rfl

private theorem restrictMutCalls_single_eq (callableId : String → Nat) (system : MutSystem F)
    {t : List F} {v : F} (hhead : t.head? = some (callTag : F))
    (hmut : ∃ m ∈ system.chips, m.isMutable = true ∧ t.tail.head? = some (callableId m.name : F)) :
    restrictMutCalls callableId system (Finsupp.single t v) = Finsupp.single t v := by
  ext k
  simp only [restrictMutCalls, Finsupp.filter_apply]
  split_ifs with hk
  · rfl
  · simp only [Finsupp.single_apply]
    split_ifs with heq
    · subst heq; exact absurd ⟨hhead, hmut⟩ hk
    · rfl

private theorem restrictMutCalls_single_zero (callableId : String → Nat) (system : MutSystem F)
    {t : List F} {v : F}
    (hdisj : ∀ m ∈ system.chips, m.isMutable = true → t.tail.head? ≠ some (callableId m.name : F)) :
    restrictMutCalls callableId system (Finsupp.single t v) = 0 := by
  ext k
  simp only [restrictMutCalls, Finsupp.filter_apply, Finsupp.zero_apply]
  split_ifs with hk
  · simp only [Finsupp.single_apply]
    split_ifs with heq
    · subst heq
      rcases hk with ⟨_, m, hm, hmMut, htail⟩
      exact absurd htail (hdisj m hm hmMut)
    · rfl
  · rfl

omit [Field F] [DecidableEq F] in
private theorem pure_chip_wellFormed_parts {chip : MutChip F}
    (hwf : chip.wellFormed = true) (hpure : chip.isMutable = false) :
    chip.tIn = none ∧ chip.tOut = none ∧ chip.ramOps = [] ∧ chip.tsChecks = [] ∧
      chip.sliceInits = [] ∧ chip.events = [] ∧ ∀ s ∈ chip.sends, s.timing = none := by
  simp only [MutChip.wellFormed, hpure, Bool.and_eq_true, List.all_eq_true] at hwf
  have hmut := hwf.1.1.1.1.1.1.1.1.2
  cases htIn : chip.tIn with
  | some _ => simp [htIn] at hmut
  | none =>
      cases htOut : chip.tOut with
      | some _ => simp [htIn, htOut] at hmut
      | none =>
          simp only [htIn, htOut, Bool.and_eq_true, List.isEmpty_iff,
            List.all_eq_true, Option.isNone_iff_eq_none] at hmut
          exact ⟨rfl, rfl, hmut.1.1.1.1, hmut.1.1.1.2, hmut.1.1.2, hmut.1.2, hmut.2⟩

omit [Field F] [DecidableEq F] in
private theorem mut_chip_wellFormed_timing {chip : MutChip F}
    (hwf : chip.wellFormed = true) (hmut : chip.isMutable = true) :
    ∃ v e, chip.tIn = some v ∧ chip.tOut = some e := by
  simp only [MutChip.wellFormed, hmut, Bool.and_eq_true] at hwf
  have hm := hwf.1.1.1.1.1.1.1.1.2
  cases htIn : chip.tIn with
  | none => simp [htIn] at hm
  | some v =>
      cases htOut : chip.tOut with
      | none => simp [htIn, htOut] at hm
      | some e => exact ⟨v, e, rfl, rfl⟩

private theorem mutChip_receiveArgs_eval_mut (callableId : String → Nat) {chip : MutChip F}
    (hmut : chip.isMutable = true) (hwf : chip.wellFormed = true)
    (tr : CircuitTrace F) (r : Nat) :
    (mutChipReceiveArgs callableId chip).map (tr.evalExpr r) =
      encodeMutCallClaim callableId (chip.toActiveMutRowAssign (tr.mainRow r)).claim := by
  obtain ⟨v, e, hv, he⟩ := mut_chip_wellFormed_timing hwf hmut
  simp only [mutChipReceiveArgs, hmut, hv, he, encodeMutCallClaim, MutChip.toActiveMutRowAssign,
    List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly, List.flatMap_map, List.map_flatMap,
    mutWireValue_words_map]

omit [DecidableEq F] in
private theorem mutSend_eval_mut (callableId : String → Nat) {s : MutSend F}
    {tIn : ArithExpr F} {tOut : Var} (htim : s.timing = some (tIn, tOut))
    (tr : CircuitTrace F) (r : Nat) :
    (lowerMutSend callableId s).args.map (tr.evalExpr r) =
      encodeMutCallClaim callableId
        ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
          s.result.map (tr.mainRow r)), tIn.denote (tr.mainRow r), tr.mainRow r tOut⟩ := by
  simp only [lowerMutSend, htim, AirLookup.push, encodeMutCallClaim, List.map_append,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def, CircuitTrace.evalExpr,
    AirExpr.eval, eval_lowerPoly, List.flatMap_map, List.map_flatMap, mutWireValue_words_map]

/-- Per-chip extraction of the 5 bus ledgers (`mutCalls + sliceInit`, `ALLOC`, `RAM`, `RANGE16`)
from `InputAirSatisfied (lowerMutChip callableId system.noMemoize chip) tr` and
`MutChipCompiledSpec chip`. -/
private theorem lowerMutChip_extracted_ledgers (hsmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) {system : MutSystem F} {fixedMaps : List FixedMapMeta}
    {root : Telescoping.CallClaim (MutCallPayload F) F}
    (hdisc : MutCallableDiscipline callableId system fixedMaps root)
    {chip : MutChip F} (hmem : chip ∈ system.chips) (hspec : MutChipCompiledSpec chip)
    (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerMutChip callableId system.noMemoize chip) tr) :
    let ers := extractChipMutRows chip tr
    let r16s := extractChipRange16Pushes chip tr
    let L := inputLedger (lowerMutChip callableId system.noMemoize chip) tr
    restrictMutCalls callableId system L + restrictBus sliceInitTag L =
      (ers.map fun er =>
        let br := mapRowMsg eraseMutCallPayload er.activeRow
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : F) +
        (br.mutCalls.map fun c =>
          Finsupp.single (encodeMutBusClaim callableId c) (1 : F)).sum).sum ∧
    restrictBus allocTag L =
      ((ers.flatMap (·.ramOps)).map fun op =>
        if op.kind = .alloc then
          Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : F)
        else 0).sum ∧
    restrictBus ramTag L =
      ((ers.flatMap (·.ramOps)).map fun op =>
        (if op.kind ≠ .alloc then
          Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
            (-1 : F)
        else 0) +
        Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
          (1 : F)).sum ∧
    restrictBus range16Tag L =
      (r16s.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
  have hrow : ∀ r < tr.height,
      let w := tr.mainRow r
      let rowL := inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r
      (restrictMutCalls callableId system rowL + restrictBus sliceInitTag rowL =
        if chip.isMutable = true ∧ w chip.numVars = 1 then
          let br := mapRowMsg eraseMutCallPayload (chip.toActiveMutRowAssign w)
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : F) +
            (br.mutCalls.map fun c => Finsupp.single (encodeMutBusClaim callableId c) (1 : F)).sum
        else 0) ∧
      (restrictBus allocTag rowL =
        if chip.isMutable = true ∧ w chip.numVars = 1 then
          (((MutEvent.activeRamOps w chip.events).map (·.eval w)).map fun op =>
            if op.kind = .alloc then
              Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : F)
            else 0).sum
        else 0) ∧
      (restrictBus ramTag rowL =
        if chip.isMutable = true ∧ w chip.numVars = 1 then
          (((MutEvent.activeRamOps w chip.events).map (·.eval w)).map fun op =>
            (if op.kind ≠ .alloc then
              Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
                (-1 : F)
            else 0) +
            Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
              (1 : F)).sum
        else 0) := by
    intro r hr
    obtain ⟨h01, hinact, hactSound⟩ :=
      lowerMutChip_row_sound callableId system.noMemoize chip tr r (hsat r hr)
    rcases h01 with h0 | h1
    · have hrow0 : inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r = 0 :=
        (hinact h0).2
      simp only [hrow0, h0, zero_ne_one, and_false, ↓reduceIte, restrictMutCalls_zero,
        restrictBus_zero, add_zero, and_self]
    · have hcon : Satisfies chip.constraints (tr.mainRow r) := (hactSound h1).1
      obtain ⟨hboolS, _, hboolR, _, _, hboolSi⟩ := hspec.enablesBool (tr.mainRow r) hcon
      obtain ⟨hBcall, _, hBalloc, hBram, _, hBsi⟩ :=
        lowerMutChip_active_rowLedger_buses hsmall callableId system.noMemoize chip tr r h1
      cases hmut : chip.isMutable with
      | false =>
          obtain ⟨_, _, hramNil, _, hsiNil, _, hpureSends⟩ :=
            pure_chip_wellFormed_parts hspec.wellFormed hmut
          have hcall0 : restrictMutCalls callableId system
              (inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r) = 0 := by
            rw [← restrictMutCalls_restrictBus_call, hBcall, restrictMutCalls_add]
            have hrec0 : restrictMutCalls callableId system
                (Finsupp.single ((mutChipReceiveArgs callableId chip).map (tr.evalExpr r))
                  (if chip.usesFixedActiveReceive system.noMemoize = true then (-1 : F)
                   else -(tr.mainRow r (chip.numVars + 1)))) = 0 := by
              apply restrictMutCalls_single_zero
              intro m hm hmMut htail
              simp only [mutChipReceiveArgs, hmut, List.map_append, List.map_cons,
                CircuitTrace.evalExpr, AirExpr.eval, List.cons_append, List.tail_cons,
                List.head?_cons, Option.some.injEq] at htail
              exact hdisc.pureDisjoint chip hmem hmut m hm hmMut htail
            have hsend0 : restrictMutCalls callableId system
                (chip.sends.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).sum = 0 := by
              rw [restrictMutCalls_list_sum]
              apply List.sum_eq_zero
              intro L hL
              obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hL
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hL0
              have htimNone := hpureSends s hs
              unfold airLookupLedger
              apply restrictMutCalls_single_zero
              intro m hm hmMut htail
              simp only [lowerMutSend, htimNone, AirLookup.push, List.map_append,
                List.map_cons, CircuitTrace.evalExpr, AirExpr.eval, List.cons_append,
                List.tail_cons, List.head?_cons, Option.some.injEq] at htail
              exact hdisc.pureSendDisjoint chip hmem s hs htimNone m hm hmMut htail
            rw [hrec0, hsend0, add_zero]
          refine ⟨by simp [hcall0, hBsi, hsiNil], by simp [hBalloc, hramNil],
            by simp [hBram, hramNil]⟩
      | true =>
          obtain ⟨_, hcallsPerm, hramOpsEq, _⟩ := hspec.mutTiming hmut (tr.mainRow r) hcon
          have hfix : chip.usesFixedActiveReceive system.noMemoize = true := by
            simp [MutChip.usesFixedActiveReceive, hmut]
          have hcallMut : restrictMutCalls callableId system
              (inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r) =
              Finsupp.single (encodeMutCallClaim callableId (chip.toActiveMutRowAssign (tr.mainRow r)).claim)
                (-1 : F) +
              ((chip.sends.filterMap fun s =>
                if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                fun c => Finsupp.single (encodeMutCallClaim callableId c) (1 : F)).sum := by
            rw [← restrictMutCalls_restrictBus_call, hBcall, restrictMutCalls_add,
              mutChip_receiveArgs_eval_mut callableId hmut hspec.wellFormed tr r]
            simp only [hfix, ↓reduceIte]
            have hrecKeep : restrictMutCalls callableId system
                (Finsupp.single (encodeMutCallClaim callableId
                  (chip.toActiveMutRowAssign (tr.mainRow r)).claim) (-1 : F)) =
                Finsupp.single (encodeMutCallClaim callableId
                  (chip.toActiveMutRowAssign (tr.mainRow r)).claim) (-1 : F) := by
              apply restrictMutCalls_single_eq
              · simp [encodeMutCallClaim]
              · exact ⟨chip, hmem, hmut, by simp [encodeMutCallClaim, MutChip.toActiveMutRowAssign]⟩
            rw [hrecKeep]
            congr 1
            rw [restrictMutCalls_list_sum]
            have hsAux : ∀ (ss : List (MutSend F)),
                (∀ s ∈ ss, s ∈ chip.sends) →
                ((ss.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).map
                  (restrictMutCalls callableId system)).sum =
                ((ss.filterMap fun s =>
                  if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                  fun c => Finsupp.single (encodeMutCallClaim callableId c) (1 : F)).sum := by
              intro ss hss
              induction ss with
              | nil => simp
              | cons s rest ih =>
                  have hsIn := hss s List.mem_cons_self
                  have hih := ih (fun x hx => hss x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
                  rw [hih]
                  cases htim : s.timing with
                  | none =>
                      have hzero : restrictMutCalls callableId system
                          (airLookupLedger tr r (lowerMutSend callableId s)) = 0 := by
                        unfold airLookupLedger
                        apply restrictMutCalls_single_zero
                        intro m hm hmMut htail
                        simp only [lowerMutSend, htim, AirLookup.push, List.map_append,
                          List.map_cons, CircuitTrace.evalExpr, AirExpr.eval, List.cons_append,
                          List.tail_cons, List.head?_cons, Option.some.injEq] at htail
                        exact hdisc.pureSendDisjoint chip hmem s hsIn htim m hm hmMut htail
                      have hcallNone : s.callClaim? (tr.mainRow r) = none := by
                        simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?, htim]
                      rw [hzero, zero_add]
                      split_ifs <;> simp [hcallNone]
                  | some pair =>
                      rcases pair with ⟨tInE, tOutV⟩
                      have htimSome : s.timing.isSome = true := by simp [htim]
                      obtain ⟨m, hm, hmMut, hmName, _, _⟩ :=
                        hdisc.mutSendTarget chip hmem s hsIn htimSome
                      rcases hboolS s hsIn with hs0 | hs1
                      · have hl0 : airLookupLedger tr r (lowerMutSend callableId s) = 0 := by
                          unfold airLookupLedger
                          have hmul : tr.evalExpr r (lowerMutSend callableId s).multiplicity = 0 := by
                            simpa [lowerMutSend, AirLookup.push, evalExpr_lowerPoly] using hs0
                          simp [hmul]
                        simp [hl0, restrictMutCalls_zero, hs0]
                      · have hclaim : s.callClaim? (tr.mainRow r) = some
                            ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
                              s.result.map (tr.mainRow r)), tInE.denote (tr.mainRow r),
                              tr.mainRow r tOutV⟩ := by
                          simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                            MutMessage.payload, htim]
                        have hlEq : airLookupLedger tr r (lowerMutSend callableId s) =
                            Finsupp.single (encodeMutCallClaim callableId
                              ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
                                s.result.map (tr.mainRow r)), tInE.denote (tr.mainRow r),
                                tr.mainRow r tOutV⟩) (1 : F) := by
                          unfold airLookupLedger
                          rw [mutSend_eval_mut callableId htim tr r]
                          have hmul : tr.evalExpr r (lowerMutSend callableId s).multiplicity = 1 := by
                            simpa [lowerMutSend, AirLookup.push, evalExpr_lowerPoly] using hs1
                          rw [hmul]
                        have hkeep : restrictMutCalls callableId system
                            (airLookupLedger tr r (lowerMutSend callableId s)) =
                            Finsupp.single (encodeMutCallClaim callableId
                              ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
                                s.result.map (tr.mainRow r)), tInE.denote (tr.mainRow r),
                                tr.mainRow r tOutV⟩) (1 : F) := by
                          rw [hlEq]
                          apply restrictMutCalls_single_eq
                          · simp [encodeMutCallClaim]
                          · exact ⟨m, hm, hmMut, by simp [encodeMutCallClaim, hmName]⟩
                        simp [hs1, hclaim, hkeep]
            exact hsAux chip.sends (fun _ h => h)
          have hsiMut : restrictBus sliceInitTag
              (inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r) =
              ((chip.sliceInits.filterMap fun op =>
                if op.enable.denote (tr.mainRow r) = 1 then some (op.callClaim (tr.mainRow r))
                else none).map fun c =>
                  Finsupp.single (encodeMutBusClaim callableId
                    (mapClaimMsg eraseMutCallPayload c)) (1 : F)).sum := by
            rw [hBsi]
            have haux : ∀ (ops : List (SliceInitOp F)),
                (∀ op ∈ ops, op ∈ chip.sliceInits) →
                (ops.map fun op =>
                  Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval (tr.mainRow r))))
                    (op.enable.denote (tr.mainRow r))).sum =
                ((ops.filterMap fun op =>
                  if op.enable.denote (tr.mainRow r) = 1 then some (op.callClaim (tr.mainRow r))
                  else none).map fun c =>
                    Finsupp.single (encodeMutBusClaim callableId
                      (mapClaimMsg eraseMutCallPayload c)) (1 : F)).sum := by
              intro ops hops
              induction ops with
              | nil => simp
              | cons op rest ih =>
                  have hopIn := hops op List.mem_cons_self
                  have hih := ih (fun x hx => hops x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
                  rcases hboolSi op hopIn with h0 | h1'
                  · simp [h0, hih]
                  · simp only [h1', ↓reduceIte, List.map_cons, List.sum_cons]
                    rw [hih]
                    congr 1
                    have herase := eraseMutCallPayload_sliceInitOp op (tr.mainRow r)
                      (hspec.sliceInitSpec op hopIn)
                    simp only [SliceInitOp.callClaim, mapClaimMsg, herase, encodeMutBusClaim,
                      sliceInitOpEvalToCall, SliceInitOp.eval, mutWireValue_words_map]
            exact haux chip.sliceInits (fun _ h => h)
          have hcombined : restrictMutCalls callableId system
              (inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r) +
              restrictBus sliceInitTag
                (inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r) =
              let br := mapRowMsg eraseMutCallPayload (chip.toActiveMutRowAssign (tr.mainRow r))
              Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : F) +
              (br.mutCalls.map fun c =>
                Finsupp.single (encodeMutBusClaim callableId c) (1 : F)).sum := by
            dsimp only
            rw [hcallMut, hsiMut, add_assoc]
            have hrecBus : encodeMutBusClaim callableId
                (mapRowMsg eraseMutCallPayload (chip.toActiveMutRowAssign (tr.mainRow r))).claim =
                encodeMutCallClaim callableId (chip.toActiveMutRowAssign (tr.mainRow r)).claim := by
              have hne : ∀ w, (chip.toActiveMutRowAssign (tr.mainRow r)).claim.msg.1 ≠
                  sliceInitChannel w :=
                fun w => hdisc.mutNameNotSliceInit chip hmem hmut w
              simp [mapRowMsg, mapClaimMsg, eraseMutCallPayload_of_ne_sliceInit hne,
                encodeMutBusClaim]
            rw [hrecBus]
            congr 1
            have hsendBus :
                ((chip.sends.filterMap fun s =>
                  if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                  fun c => Finsupp.single (encodeMutCallClaim callableId c) (1 : F)) =
                ((chip.sends.filterMap fun s =>
                  if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                  fun c => Finsupp.single (encodeMutBusClaim callableId
                    (mapClaimMsg eraseMutCallPayload c)) (1 : F)) := by
              apply List.map_congr_left
              intro c hc
              obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hc
              split_ifs at hsome with hsEn
              cases htim : s.timing with
              | none => simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?, htim] at hsome
              | some pair =>
                  simp only [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                    MutMessage.payload, htim, Option.map_some, Option.some.injEq] at hsome
                  subst hsome
                  obtain ⟨m, hm, hmMut, hmName, _, _⟩ :=
                    hdisc.mutSendTarget chip hmem s hs (by simp [htim])
                  have hne : ∀ w, s.channel ≠ sliceInitChannel w := by
                    intro w; rw [← hmName]; exact hdisc.mutNameNotSliceInit m hm hmMut w
                  simp [mapClaimMsg, eraseMutCallPayload_mk_of_ne_sliceInit hne, encodeMutBusClaim]
            rw [hsendBus, ← List.sum_append, ← List.map_append, mapRowMsg_mutCalls, List.map_map]
            exact ((hcallsPerm.map (fun c =>
              Finsupp.single (encodeMutBusClaim callableId
                (mapClaimMsg eraseMutCallPayload c)) (1 : F))).sum_eq).symm
          have hallocMut : restrictBus allocTag
              (inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r) =
              (((MutEvent.activeRamOps (tr.mainRow r) chip.events).map (·.eval (tr.mainRow r))).map
                fun op => if op.kind = .alloc then
                  Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : F) else 0).sum := by
            rw [hBalloc, hramOpsEq, List.map_map]
            have haux : ∀ (ops : List (RamOp F)),
                (∀ op ∈ ops, op.enable.denote (tr.mainRow r) = 0 ∨ op.enable.denote (tr.mainRow r) = 1) →
                (ops.map fun op =>
                  if op.kind = .alloc then
                    Finsupp.single (encodeAllocTuple (op.width, op.address.denote (tr.mainRow r)))
                      (-(op.enable.denote (tr.mainRow r)))
                  else 0).sum =
                ((ops.filter fun op => decide (op.enable.denote (tr.mainRow r) = 1)).map
                  ((fun op : RamOpEval F =>
                    if op.kind = .alloc then
                      Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : F)
                    else 0) ∘ fun op => op.eval (tr.mainRow r))).sum := by
              intro ops hops
              induction ops with
              | nil => simp
              | cons op rest ih =>
                  have hih := ih (fun x hx => hops x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, List.filter_cons]
                  rcases hops op List.mem_cons_self with h0 | h1'
                  · rw [hih]
                    by_cases hk : op.kind = .alloc <;> simp [hk, h0]
                  · simp only [h1', decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
                    exact congrArg₂ (· + ·) (by simp [RamOp.eval]) hih
            exact haux chip.ramOps hboolR
          have hramMut : restrictBus ramTag
              (inputRowLedger (lowerMutChip callableId system.noMemoize chip) tr r) =
              (((MutEvent.activeRamOps (tr.mainRow r) chip.events).map (·.eval (tr.mainRow r))).map
                fun op =>
                  (if op.kind ≠ .alloc then
                    Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
                      (-1 : F)
                  else 0) +
                  Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
                    (1 : F)).sum := by
            rw [hBram, hramOpsEq, List.map_map]
            have haux : ∀ (ops : List (RamOp F)),
                (∀ op ∈ ops, op.enable.denote (tr.mainRow r) = 0 ∨ op.enable.denote (tr.mainRow r) = 1) →
                (ops.map fun op =>
                  (if op.kind ≠ .alloc then
                    Finsupp.single (encodeRamTuple (op.width, op.address.denote (tr.mainRow r),
                      op.prevTs.denote (tr.mainRow r),
                      op.oldValue.words.map (ArithExpr.denote (tr.mainRow r))))
                      (-(op.enable.denote (tr.mainRow r)))
                  else 0) +
                  Finsupp.single (encodeRamTuple (op.width, op.address.denote (tr.mainRow r),
                    op.curTs.denote (tr.mainRow r),
                    op.newValue.words.map (ArithExpr.denote (tr.mainRow r))))
                    (op.enable.denote (tr.mainRow r))).sum =
                ((ops.filter fun op => decide (op.enable.denote (tr.mainRow r) = 1)).map
                  ((fun op : RamOpEval F =>
                    (if op.kind ≠ .alloc then
                      Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
                        (-1 : F)
                    else 0) +
                    Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
                      (1 : F)) ∘ fun op => op.eval (tr.mainRow r))).sum := by
              intro ops hops
              induction ops with
              | nil => simp
              | cons op rest ih =>
                  have hih := ih (fun x hx => hops x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, List.filter_cons]
                  rcases hops op List.mem_cons_self with h0 | h1'
                  · rw [hih]
                    by_cases hk : op.kind = .alloc <;> simp [hk, h0]
                  · simp only [h1', decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
                    exact congrArg₂ (· + ·) (by simp [RamOp.eval, mutWireValue_words_map]) hih
            exact haux chip.ramOps hboolR
          refine ⟨by simp [h1, hcombined], by simp [h1, hallocMut], by simp [h1, hramMut]⟩
  have hsumFilterMap : ∀ {α : Type} (rs : List Nat) (f : Nat → Ledger F)
      (g : Nat → Option α) (h : α → Ledger F),
      (∀ r ∈ rs, f r = match g r with | some a => h a | none => 0) →
      (rs.map f).sum = ((rs.filterMap g).map h).sum := by
    intro α rs f g h heq
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
        rw [heq r List.mem_cons_self, ih (fun x hx => heq x (List.mem_cons_of_mem _ hx))]
        cases g r <;> simp
  have hsumAdd : ∀ (rs : List Nat) (f g : Nat → Ledger F),
      (rs.map f).sum + (rs.map g).sum = (rs.map fun r => f r + g r).sum := by
    intro rs f g
    induction rs with
    | nil => simp
    | cons r rest ih => simp [List.map_cons, List.sum_cons, ← ih]; abel
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold inputLedger extractChipMutRows
    rw [restrictMutCalls_list_sum, restrictBus_list_sum, List.map_map, List.map_map, hsumAdd]
    cases hmut : chip.isMutable with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
        apply List.sum_eq_zero
        intro L hL
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
        have h := (hrow r (List.mem_range.mp hr)).1
        simpa [hmut] using h
    | true =>
        simp only [↓reduceIte]
        exact hsumFilterMap (List.range tr.height) _ _ _ fun r hr => by
          have h := (hrow r (List.mem_range.mp hr)).1
          dsimp only at h ⊢
          split_ifs with h1 <;> simpa [hmut, h1] using h
  · unfold inputLedger extractChipMutRows
    rw [restrictBus_list_sum, List.map_map]
    cases hmut : chip.isMutable with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.map_nil, List.sum_nil]
        apply List.sum_eq_zero
        intro L hL
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
        have h := (hrow r (List.mem_range.mp hr)).2.1
        simpa [hmut] using h
    | true =>
        simp only [↓reduceIte, List.map_flatMap, sum_flatMap_eq_sum_map_sum]
        exact hsumFilterMap (List.range tr.height) _ _ _ fun r hr => by
          have h := (hrow r (List.mem_range.mp hr)).2.1
          split_ifs with h1 <;> simpa [hmut, h1] using h
  · unfold inputLedger extractChipMutRows
    rw [restrictBus_list_sum, List.map_map]
    cases hmut : chip.isMutable with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.map_nil, List.sum_nil]
        apply List.sum_eq_zero
        intro L hL
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
        have h := (hrow r (List.mem_range.mp hr)).2.2
        simpa [hmut] using h
    | true =>
        simp only [↓reduceIte, List.map_flatMap, sum_flatMap_eq_sum_map_sum]
        exact hsumFilterMap (List.range tr.height) _ _ _ fun r hr => by
          have h := (hrow r (List.mem_range.mp hr)).2.2
          split_ifs with h1 <;> simpa [hmut, h1] using h
  · exact chip_range16_ledger_eq hsmall callableId system.noMemoize chip tr hsat
      (fun a ha => let h := hspec.enablesBool a ha; ⟨h.2.2.2.1, h.2.2.2.2.1⟩)

end Extraction

/-! ### 8.3 Factored Bus-to-Model Lift Lemmas & Goldilocks End-to-End Bridge -/

section GoldilocksBridge

private abbrev GF := Aiur.Library.U32.Goldilocks.F

/-- Assign each index in `fnBusRows ++ segBusRows` its `RowRamSource GF`. -/
def busRowRamSource (extracted : List (ExtractedMutRow GF))
    (sliceSegs : List (SliceSegment GF))
    (i : Fin (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow).length) : RowRamSource GF :=
  if h : i.val < extracted.length then
    .fnOps (extracted[i.val]'h).ramOps
  else
    .sliceSeg (sliceSegs[i.val - extracted.length]'(by
      have hi := i.isLt
      simp only [List.length_append, List.length_map] at hi
      omega))

/-- Lift the combined `CALL`-bus + `SLICE_INIT`-bus equations to
`Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus = 0`. -/
private theorem mutBusFieldBal_of_buses
    (callableId : String → Nat) (system : MutSystem GF)
    (sliceWidths : List Nat) (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (fnTraces tblTraces sliceInitTraces : List (CircuitTrace GF))
    (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (hspec : ∀ c ∈ system.chips, MutChipCompiledSpec c)
    (hdisc : MutCallableDiscipline callableId system fixedMaps root)
    (hSliceOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hBusCall :
      restrictBus callTag
        (List.zipWith inputLedger
          (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum +
      (List.zipWith inputLedger
        (lowerFixedTables (F := GF) fixedMaps logBlowup) tblTraces).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0)
    (hBusSi :
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum +
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (sliceWidths.map (lowerSliceInitChip (F := GF))) sliceInitTraces).sum = 0)
    (hfnBusEq :
      restrictMutCalls callableId system
        (List.zipWith inputLedger
          (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum +
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum =
      ((extractSystemMutRows system.chips fnTraces).map fun er =>
        let br := mapRowMsg eraseMutCallPayload er.activeRow
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
        (br.mutCalls.map fun cl =>
          Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum)
    (hsiBusEq :
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (sliceWidths.map (lowerSliceInitChip (F := GF))) sliceInitTraces).sum =
      ((extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).map fun seg =>
        Finsupp.single (encodeMutBusClaim callableId (sliceSegmentToActiveRow seg).claim)
          (-1 : GF)).sum)
    (hErChip : ∀ er ∈ extractSystemMutRows system.chips fnTraces,
      er.chip ∈ system.chips ∧ er.chip.isMutable = true ∧
      Satisfies er.chip.constraints er.assign ∧
      er.activeRow = er.chip.toActiveMutRowAssign er.assign)
    (hSegInfo : ∀ seg ∈ extractSystemSliceSegmentsGF sliceWidths sliceInitTraces,
      seg.width ∈ sliceWidths ∧ seg.init.length = seg.width) :
    let extracted := extractSystemMutRows system.chips fnTraces
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths sliceInitTraces
    let allBusRows :=
      extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow
    let rootBus : Telescoping.CallClaim (MutBusMsg GF) GF :=
      ⟨.fnCall root.msg, root.tIn, root.tOut⟩
    Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus = 0 := by
  dsimp only
  set extracted := extractSystemMutRows system.chips fnTraces
  set sliceSegs := extractSystemSliceSegmentsGF sliceWidths sliceInitTraces
  set fnBusRows := extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow)
  set segBusRows := sliceSegs.map sliceSegmentToActiveRow
  set allBusRows := fnBusRows ++ segBusRows
  set rootBus : Telescoping.CallClaim (MutBusMsg GF) GF := ⟨.fnCall root.msg, root.tIn, root.tOut⟩
  -- 1. Project `hBusCall` via `restrictMutCalls` and add `hBusSi`.
  have hprojCall := congrArg (restrictMutCalls callableId system) hBusCall
  rw [restrictMutCalls_zero, restrictMutCalls_add, restrictMutCalls_add,
    restrictMutCalls_restrictBus_call] at hprojCall
  have htbl0 : restrictMutCalls callableId system
      (List.zipWith inputLedger (lowerFixedTables (F := GF) fixedMaps logBlowup)
        tblTraces).sum = 0 := by
    ext t
    simp only [restrictMutCalls, Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with ht
    · by_contra hne
      obtain ⟨_, fm, hfm, htail⟩ :=
        lowerFixedTables_ledger_support fixedMaps logBlowup tblTraces t hne
      rcases ht with ⟨_, m, hm, hmMut, htailM⟩
      rw [htail] at htailM
      exact hdisc.fixedMapDisjoint fm hfm m hm hmMut (Option.some.inj htailM)
    · rfl
  have hrootKeep : restrictMutCalls callableId system
      (Finsupp.single (encodeMutCallClaim callableId root) (1 : GF)) =
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) := by
    apply restrictMutCalls_single_eq
    · simp [encodeMutCallClaim]
    · obtain ⟨m, hm, hmMut, hmName, _⟩ := hdisc.rootTarget
      exact ⟨m, hm, hmMut, by simp [encodeMutCallClaim, hmName]⟩
  rw [htbl0, add_zero, hrootKeep] at hprojCall
  have hCombZero :
      (allBusRows.map fun br =>
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
        (br.mutCalls.map fun cl =>
          Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum +
      Finsupp.single (encodeMutBusClaim callableId rootBus) (1 : GF) = 0 := by
    have hsumZero :
        (restrictMutCalls callableId system
          (List.zipWith inputLedger
            (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum +
          Finsupp.single (encodeMutCallClaim callableId root) (1 : GF)) +
        (restrictBus sliceInitTag
          (List.zipWith inputLedger
            (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum +
          restrictBus sliceInitTag
            (List.zipWith inputLedger
              (sliceWidths.map (lowerSliceInitChip (F := GF))) sliceInitTraces).sum) = 0 := by
      rw [hprojCall, hBusSi, add_zero]
    have hrearr :
        (restrictMutCalls callableId system
          (List.zipWith inputLedger
            (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum +
          restrictBus sliceInitTag
            (List.zipWith inputLedger
              (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum) +
        restrictBus sliceInitTag
          (List.zipWith inputLedger
            (sliceWidths.map (lowerSliceInitChip (F := GF))) sliceInitTraces).sum +
        Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0 := by
      rw [← hsumZero]; abel
    rw [hfnBusEq, hsiBusEq] at hrearr
    have hallExpand :
        (allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum =
        (extracted.map fun er =>
          let br := mapRowMsg eraseMutCallPayload er.activeRow
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum +
        (sliceSegs.map fun seg =>
          Finsupp.single (encodeMutBusClaim callableId (sliceSegmentToActiveRow seg).claim)
            (-1 : GF)).sum := by
      simp only [allBusRows, fnBusRows, segBusRows, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, sliceSegmentToActiveRow_mutCalls, List.map_nil,
        List.sum_nil, add_zero]
    rw [hallExpand]
    simpa [encodeMutBusClaim, rootBus] using hrearr
  -- 2. Relate to `Finsupp.mapDomain (encodeMutBusClaim callableId) (provide - demand)`.
  have hmapEq :
      Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus) =
      -((allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum +
        Finsupp.single (encodeMutBusClaim callableId rootBus) (1 : GF)) := by
    rw [sub_eq_add_neg, Finsupp.mapDomain_add]
    have hprov : Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (Telescoping.provideLedger allBusRows) =
        (allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (1 : GF)).sum := by
      rw [Telescoping.provideLedger_eq_sum, mapDomain_list_sum]
      simp only [List.map_map, Function.comp_def, Finsupp.mapDomain_single]
    have hdem : Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (-(Telescoping.demandLedger allBusRows rootBus)) =
        -(Finsupp.single (encodeMutBusClaim callableId rootBus) (1 : GF)) +
        -((allBusRows.map fun br =>
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum) := by
      rw [mapDomain_neg, Telescoping.demandLedger_eq_single_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, neg_add, mapDomain_list_sum]
      congr 1
      congr 1
      simp only [List.map_flatMap, sum_flatMap_eq_sum_map_sum, List.map_map,
        Function.comp_def, Finsupp.mapDomain_single]
    rw [hprov, hdem]
    have hnegSum :
        -((allBusRows.map fun br =>
            Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
            (br.mutCalls.map fun cl =>
              Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum) =
        (allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (1 : GF)).sum +
        -((allBusRows.map fun br =>
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum) := by
      clear hCombZero hprov hdem hBusCall hBusSi hfnBusEq hsiBusEq hErChip hSegInfo
        hprojCall htbl0 hrootKeep
      induction allBusRows with
      | nil => simp
      | cons br rest ih =>
          simp only [List.map_cons, List.sum_cons, neg_add, Finsupp.single_neg, neg_neg] at ih ⊢
          rw [ih]
          abel
    rw [neg_add, hnegSum]
    abel
  have hmapZero :
      Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus) = 0 := by
    rw [hmapEq, hCombZero, neg_zero]
  -- 3. Prove injectivity of `encodeMutBusClaim` on the union of valid fnCalls and sliceInits.
  have hMod : OfflineRam.SmallCast GF Aiur.Library.U32.Goldilocks.modulus :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus le_rfl
  let inSh : String → List (MutTy × Nat) := fun nm =>
    match system.chips.find? (fun c => c.isMutable && (c.name == nm)) with
    | some m => chipInShapes m
    | none => []
  let outSh : String → MutTy × Nat := fun nm =>
    match system.chips.find? (fun c => c.isMutable && (c.name == nm)) with
    | some m => chipOutShape m
    | none => (.field, 0)
  have hfindMut : ∀ m ∈ system.chips, m.isMutable = true →
      system.chips.find? (fun c => c.isMutable && (c.name == m.name)) = some m := by
    intro m hm hmut
    cases hf : system.chips.find? (fun c => c.isMutable && (c.name == m.name)) with
    | none =>
        have hnone := List.find?_eq_none.mp hf m hm
        simp [hmut] at hnone
    | some m' =>
        have hm'Mem := List.mem_of_find?_eq_some hf
        have hm'Pred := List.find?_some (p := fun c : MutChip GF => c.isMutable && (c.name == m.name)) hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hm'Pred
        have heq : m' = m := hdisc.mutIdsInj m' hm'Mem hm'Pred.1 m hm hmut (by rw [hm'Pred.2])
        rw [heq]
  let Sfn : Set (Telescoping.CallClaim (MutCallPayload GF) GF) :=
    {c | ∃ m ∈ system.chips, m.isMutable = true ∧ m.name = c.msg.1 ∧
         PayloadHasShape (chipInShapes m) (chipOutShape m) c.msg}
  have hinjFn : Set.InjOn (encodeMutCallClaim (F := GF) callableId) Sfn := by
    refine encodeMutCallClaim_injOn callableId inSh outSh Sfn ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ hidEq
      obtain ⟨m₁, hm₁, hm₁Mut, hm₁Name, _⟩ := hc₁
      obtain ⟨m₂, hm₂, hm₂Mut, hm₂Name, _⟩ := hc₂
      have hmEq : m₁ = m₂ := hdisc.mutIdsInj m₁ hm₁ hm₁Mut m₂ hm₂ hm₂Mut
        (by rw [hm₁Name, hm₂Name]; exact hidEq)
      rw [← hm₁Name, ← hm₂Name, hmEq]
    · intro c hc
      obtain ⟨m, hm, hmut, hname, hsh⟩ := hc
      simpa only [inSh, outSh, ← hname, hfindMut m hm hmut] using hsh
  let S : Set (Telescoping.CallClaim (MutBusMsg GF) GF) :=
    {c | match c.msg with
         | .fnCall p => (⟨p, c.tIn, c.tOut⟩ : Telescoping.CallClaim (MutCallPayload GF) GF) ∈ Sfn
         | .sliceInit w _ init _ => w < Aiur.Library.U32.Goldilocks.modulus ∧ init.length = w}
  have hinjS : Set.InjOn (encodeMutBusClaim (F := GF) callableId) S := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases c₁ with ⟨m₁, tI₁, tO₁⟩
    rcases c₂ with ⟨m₂, tI₂, tO₂⟩
    cases m₁ with
    | fnCall p₁ =>
        cases m₂ with
        | fnCall p₂ =>
            have h := hinjFn hc₁ hc₂ heq
            simp only [Telescoping.CallClaim.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rfl
        | sliceInit w₂ len₂ init₂ base₂ =>
            have hhd := congrArg List.head? heq
            simp only [encodeMutBusClaim, encodeMutCallClaim, encodeSliceInitCall,
              List.cons_append, List.head?_cons, Option.some.injEq] at hhd
            exact absurd hhd (callTag_ne_sliceInitTag smallCast_goldilocks_seven)
    | sliceInit w₁ len₁ init₁ base₁ =>
        cases m₂ with
        | fnCall p₂ =>
            have hhd := congrArg List.head? heq
            simp only [encodeMutBusClaim, encodeMutCallClaim, encodeSliceInitCall,
              List.cons_append, List.head?_cons, Option.some.injEq] at hhd
            exact absurd hhd.symm (callTag_ne_sliceInitTag smallCast_goldilocks_seven)
        | sliceInit w₂ len₂ init₂ base₂ =>
            have h := encodeSliceInitCall_injOn hMod hc₁ hc₂ heq
            simp only [Slice.SliceInitCall.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            rfl
  -- 4. Show every provided and demanded claim lies in `S`.
  have hclaimInS : ∀ c ∈ allBusRows.map (·.claim), c ∈ S := by
    intro c hc
    obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hbr with hfn | hseg
    · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hfn
      obtain ⟨hcmem, hcmut, _, har⟩ := hErChip er her
      have hne : ∀ w, er.activeRow.claim.msg.1 ≠ sliceInitChannel w := by
        rw [har]; exact fun w => hdisc.mutNameNotSliceInit er.chip hcmem hcmut w
      simp only [S, Set.mem_setOf_eq, mapRowMsg, mapClaimMsg,
        eraseMutCallPayload_of_ne_sliceInit hne]
      rw [har]
      refine ⟨er.chip, hcmem, hcmut, rfl, ?_, ?_⟩
      · simp [MutChip.toActiveMutRowAssign, chipInShapes, List.map_map, Function.comp_def,
          mutWireValue_type_map, mutWireValue_words_map]
      · simp [MutChip.toActiveMutRowAssign, chipOutShape, mutWireValue_type_map,
          mutWireValue_words_map]
    · obtain ⟨seg, hsegMem, rfl⟩ := List.mem_map.mp hseg
      obtain ⟨hwMem, hinitLen⟩ := hSegInfo seg hsegMem
      exact ⟨hSliceWidthsSmall seg.width hwMem, hinitLen⟩
  have hdemInS : ∀ c ∈ rootBus :: allBusRows.flatMap (·.mutCalls), c ∈ S := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmemD
    · exact hdisc.rootTarget
    · obtain ⟨br, hbr, hcBr⟩ := List.mem_flatMap.mp hmemD
      rcases List.mem_append.mp hbr with hfn | hseg
      · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hfn
        obtain ⟨hcmem, hcmut, hcon, har⟩ := hErChip er her
        rw [mapRowMsg_mutCalls] at hcBr
        obtain ⟨rawC, hrawC, rfl⟩ := List.mem_map.mp hcBr
        have hperm := ((hspec er.chip hcmem).mutTiming hcmut er.assign hcon).2.1
        rw [har] at hrawC
        have hrawIn := hperm.subset hrawC
        rcases List.mem_append.mp hrawIn with hsendIn | hsiIn
        · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hsendIn
          split_ifs at hsome with hen1
          cases htim : s.timing with
          | none => simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?, htim] at hsome
          | some pair =>
              simp only [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                MutMessage.payload, htim, Option.map_some, Option.some.injEq] at hsome
              subst hsome
              have htimSome : s.timing.isSome = true := by simp [htim]
              obtain ⟨m, hm, hmMut, hmName, hInS, hOutS⟩ :=
                hdisc.mutSendTarget er.chip hcmem s hs htimSome
              have hne : ∀ w, s.channel ≠ sliceInitChannel w := by
                intro w; rw [← hmName]; exact hdisc.mutNameNotSliceInit m hm hmMut w
              simp only [S, Set.mem_setOf_eq, mapClaimMsg,
                eraseMutCallPayload_mk_of_ne_sliceInit hne]
              refine ⟨m, hm, hmMut, hmName, ?_, ?_⟩
              · simpa [List.map_map, Function.comp_def, mutWireValue_type_map,
                  mutWireValue_words_map] using hInS
              · simpa [mutWireValue_type_map, mutWireValue_words_map] using hOutS
        · obtain ⟨op, hop, hsome⟩ := List.mem_filterMap.mp hsiIn
          split_ifs at hsome with hen1
          simp only [Option.some.injEq] at hsome
          subst hsome
          have herase := eraseMutCallPayload_sliceInitOp op er.assign
            ((hspec er.chip hcmem).sliceInitSpec op hop)
          simp only [S, Set.mem_setOf_eq, mapClaimMsg, SliceInitOp.callClaim, herase]
          refine ⟨hSliceOpWidthsSmall er.chip hcmem op hop, ?_⟩
          simpa using (hspec er.chip hcmem).sliceInitSpec op hop
      · obtain ⟨seg, _, rfl⟩ := List.mem_map.mp hseg
        simp [sliceSegmentToActiveRow_mutCalls] at hcBr
  have hlistSupp : ∀ {α : Type} (xs : List α) (a : α),
      Telescoping.listLedger (F := GF) xs a ≠ 0 → a ∈ xs := by
    intro α xs a hne
    classical
    have hcnt : (xs.count a : GF) ≠ 0 := by
      simpa [Telescoping.listLedger_apply] using hne
    have hpos : xs.count a ≠ 0 := fun h0 => hcnt (by simp [h0])
    exact List.count_pos_iff.mp (Nat.pos_of_ne_zero hpos)
  refine mapDomain_eq_zero_of_injOn (S := S) ?_ hinjS hmapZero
  intro c hc
  have hne : (Telescoping.provideLedger allBusRows -
      Telescoping.demandLedger allBusRows rootBus) c ≠ 0 :=
    Finsupp.mem_support_iff.mp hc
  simp only [Finsupp.sub_apply] at hne
  by_cases hp : Telescoping.provideLedger allBusRows c ≠ 0
  · exact hclaimInS c (hlistSupp _ c hp)
  · push Not at hp
    have hd : Telescoping.demandLedger allBusRows rootBus c ≠ 0 := by
      intro h0; exact hne (by simp [hp, h0])
    exact hdemInS c (hlistSupp _ c hd)

/-- Lift the `ALLOC`-bus equation (covering both function-chip `.alloc`s and `<SLICE_INIT:w>`
segment `.alloc`s) to `OfflineRam.allocFieldLedger events allocs = 0`. -/
private theorem allocFieldBal_of_busAlloc
    (hMod : OfflineRam.SmallCast GF Aiur.Library.U32.Goldilocks.modulus)
    (fnOps : List (RamOpEval GF)) (sliceSegs : List (SliceSegment GF))
    (events : List (OfflineRam.RamEvent GF))
    (allocs : List (OfflineRam.AllocEntry GF))
    (hPerm : (events.map eventDesc).Perm (fnOps.map fnOpDesc ++ sliceSegs.flatMap sliceSegDescs))
    (hBus :
      (fnOps.map fun op =>
        if op.kind = .alloc then
          Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : GF)
        else 0).sum +
      Finsupp.mapDomain (encodeAllocTuple (F := GF))
        ((OfflineRam.allocPushLedger allocs).mapRange intCastAddHom intCastAddHom.map_zero) +
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          ({ width := s.width, addr := s.base + (k : GF) } : OfflineRam.AllocEntry GF)).map fun a =>
        Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : GF)).sum = 0)
    (hAllocWidthSmall : ∀ a ∈ allocs, a.width < Aiur.Library.U32.Goldilocks.modulus)
    (hEvWidthSmall : ∀ e ∈ events, e.width < Aiur.Library.U32.Goldilocks.modulus) :
    OfflineRam.allocFieldLedger events allocs = 0 := by
  let descAlloc : RamEventDesc GF → Ledger GF := fun d =>
    if d.1 = .alloc then Finsupp.single (encodeAllocTuple (d.2.1, d.2.2.1)) (-1 : GF) else 0
  have hPermSum : (events.map fun e => descAlloc (eventDesc e)).sum =
      (fnOps.map fun op => descAlloc (fnOpDesc op)).sum +
      ((sliceSegs.flatMap sliceSegDescs).map descAlloc).sum := by
    have h := (hPerm.map descAlloc).sum_eq
    simpa [List.map_map, List.map_append, List.sum_append, Function.comp_def] using h
  have hFnEq : (fnOps.map fun op => descAlloc (fnOpDesc op)).sum =
      (fnOps.map fun op =>
        if op.kind = .alloc then
          Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : GF)
        else 0).sum := by
    congr 1
    apply List.map_congr_left
    intro op _
    simp [descAlloc, fnOpDesc, toOfflineKind_eq_alloc_iff]
  have hSegEq : ((sliceSegs.flatMap sliceSegDescs).map descAlloc).sum =
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          ({ width := s.width, addr := s.base + (k : GF) } : OfflineRam.AllocEntry GF)).map fun a =>
        Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : GF)).sum := by
    simp only [List.map_flatMap, sliceSegDescs, descAlloc]
    congr 1
    apply List.flatMap_congr
    intro s _
    simp [List.map_map, Function.comp_def]
  have hMapAllocZero :
      Finsupp.mapDomain (encodeAllocTuple (F := GF))
        (OfflineRam.allocFieldLedger events allocs) = 0 := by
    rw [OfflineRam.allocFieldLedger_eq_combined, Finsupp.mapDomain_add,
      mapDomain_list_sum, mapDomain_list_sum, List.map_map, List.map_map]
    have h1 : (allocs.map (Finsupp.mapDomain (encodeAllocTuple (F := GF)) ∘
        fun a => Finsupp.single (a.width, a.addr) (1 : GF))).sum =
        Finsupp.mapDomain (encodeAllocTuple (F := GF))
          ((OfflineRam.allocPushLedger allocs).mapRange intCastAddHom intCastAddHom.map_zero) := by
      rw [allocPushLedger_to_field]
      congr 1
      apply List.map_congr_left
      intro a _
      simp [Function.comp_apply, Finsupp.mapDomain_single]
    have h2 : (events.map (Finsupp.mapDomain (encodeAllocTuple (F := GF)) ∘
        fun e => if e.kind = .alloc then Finsupp.single (e.width, e.addr) (-1 : GF) else 0)).sum =
        (events.map fun e => descAlloc (eventDesc e)).sum := by
      congr 1
      apply List.map_congr_left
      intro e _
      by_cases hk : e.kind = .alloc <;> simp [hk, descAlloc, eventDesc, mapDomain_neg]
    rw [h1, h2, hPermSum, hFnEq, hSegEq]
    exact Eq.trans (by abel) hBus
  refine mapDomain_eq_zero_of_injOn
    (S := {t : OfflineRam.AllocTuple GF | t.1 < Aiur.Library.U32.Goldilocks.modulus})
    ?_ (encodeAllocTuple_injOn hMod) hMapAllocZero
  intro t ht
  change t.1 < Aiur.Library.U32.Goldilocks.modulus
  have hne : OfflineRam.allocFieldLedger events allocs t ≠ 0 := Finsupp.mem_support_iff.mp ht
  rw [OfflineRam.allocFieldLedger_apply] at hne
  have hneZ : OfflineRam.allocLedger events allocs t ≠ 0 := fun h0 => hne (by simp [h0])
  simp only [OfflineRam.allocLedger, Finsupp.sub_apply] at hneZ
  by_cases hp : OfflineRam.allocPushLedger allocs t ≠ 0
  · rw [OfflineRam.allocPushLedger_apply] at hp
    have hpos : 0 < allocs.countP (fun a => decide ((a.width, a.addr) = t)) := by omega
    obtain ⟨a, ha, hat⟩ := List.countP_pos_iff.mp hpos
    have hw : a.width = t.1 := congrArg Prod.fst (of_decide_eq_true hat)
    rw [← hw]
    exact hAllocWidthSmall a ha
  · push Not at hp
    have hq : OfflineRam.allocPullLedger events t ≠ 0 := by
      intro h0; exact hneZ (by simp [hp, h0])
    rw [OfflineRam.allocPullLedger_apply] at hq
    have hpos : 0 < events.countP (fun e => decide (e.kind = .alloc ∧ (e.width, e.addr) = t)) := by
      omega
    obtain ⟨e, he, het⟩ := List.countP_pos_iff.mp hpos
    have hw : e.width = t.1 := congrArg Prod.fst (of_decide_eq_true het).2
    rw [← hw]
    exact hEvWidthSmall e he

/-- Lift the `RAM`-bus equation (covering function-chip RAM ops, `<SLICE_INIT:w>` segment
`.alloc` pushes, and `<RAM_FINAL:w>` pulls) to `OfflineRam.ramFieldLedger events finals = 0`. -/
private theorem ramFieldBal_of_busRam
    (hMod : OfflineRam.SmallCast GF Aiur.Library.U32.Goldilocks.modulus)
    (fnOps : List (RamOpEval GF)) (sliceSegs : List (SliceSegment GF))
    (events : List (OfflineRam.RamEvent GF))
    (finals : List (OfflineRam.FinalEntry GF))
    (hPerm : (events.map eventDesc).Perm (fnOps.map fnOpDesc ++ sliceSegs.flatMap sliceSegDescs))
    (hBus :
      (fnOps.map fun op =>
        (if op.kind ≠ .alloc then
          Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
            (-1 : GF)
        else 0) +
        Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
          (1 : GF)).sum +
      -(Finsupp.mapDomain (encodeRamTuple (F := GF))
        ((OfflineRam.ramFinalPullLedger finals).mapRange intCastAddHom intCastAddHom.map_zero)) +
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF), s.init)).map fun t =>
        Finsupp.single (encodeRamTuple t) (1 : GF)).sum = 0)
    (hFinalWidthSmall : ∀ f ∈ finals, f.width < Aiur.Library.U32.Goldilocks.modulus)
    (hEvWidthSmall : ∀ e ∈ events, e.width < Aiur.Library.U32.Goldilocks.modulus) :
    OfflineRam.ramFieldLedger events finals = 0 := by
  let descRam : RamEventDesc GF → Ledger GF := fun d =>
    (if d.1 ≠ .alloc then
      Finsupp.single (encodeRamTuple (d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.2.1)) (-1 : GF)
     else 0) +
    Finsupp.single (encodeRamTuple (d.2.1, d.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.2)) (1 : GF)
  have hPermSum : (events.map fun e => descRam (eventDesc e)).sum =
      (fnOps.map fun op => descRam (fnOpDesc op)).sum +
      ((sliceSegs.flatMap sliceSegDescs).map descRam).sum := by
    have h := (hPerm.map descRam).sum_eq
    simpa [List.map_map, List.map_append, List.sum_append, Function.comp_def] using h
  have hFnEq : (fnOps.map fun op => descRam (fnOpDesc op)).sum =
      (fnOps.map fun op =>
        (if op.kind ≠ .alloc then
          Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
            (-1 : GF)
        else 0) +
        Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
          (1 : GF)).sum := by
    congr 1
    apply List.map_congr_left
    intro op _
    simp [descRam, fnOpDesc, toOfflineKind_eq_alloc_iff]
  have hSegEq : ((sliceSegs.flatMap sliceSegDescs).map descRam).sum =
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF), s.init)).map fun t =>
        Finsupp.single (encodeRamTuple t) (1 : GF)).sum := by
    simp only [List.map_flatMap, sliceSegDescs, descRam]
    congr 1
    apply List.flatMap_congr
    intro s _
    simp [List.map_map, Function.comp_def]
  have hMapRamZero :
      Finsupp.mapDomain (encodeRamTuple (F := GF))
        (OfflineRam.ramFieldLedger events finals) = 0 := by
    rw [OfflineRam.ramFieldLedger_eq_combined, Finsupp.mapDomain_add,
      mapDomain_list_sum, mapDomain_list_sum]
    have h1 : ((events.map fun e =>
        Finsupp.single (e.width, e.addr, (e.curTs : GF), e.newVal) (1 : GF) +
          (if e.kind ≠ .alloc then
            Finsupp.single (e.width, e.addr, e.prevTs, e.oldVal) (-1 : GF) else 0)).map
          (Finsupp.mapDomain (encodeRamTuple (F := GF)))).sum =
        (events.map fun e => descRam (eventDesc e)).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro e _
      by_cases hk : e.kind = .alloc
      · simp [hk, descRam, eventDesc, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte, descRam, eventDesc,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single, Function.comp_apply]
        abel
    have h2 : ((finals.map fun f =>
        Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (-1 : GF)).map
          (Finsupp.mapDomain (encodeRamTuple (F := GF)))).sum =
        -(Finsupp.mapDomain (encodeRamTuple (F := GF))
          ((OfflineRam.ramFinalPullLedger finals).mapRange
            intCastAddHom intCastAddHom.map_zero)) := by
      rw [ramFinalPullLedger_to_field, List.map_map]
      congr 1
      apply List.map_congr_left
      intro f _
      simp [mapDomain_neg]
    rw [h1, h2, hPermSum, hFnEq, hSegEq]
    exact Eq.trans (by abel) hBus
  refine mapDomain_eq_zero_of_injOn
    (S := {t : OfflineRam.RamTuple GF | t.1 < Aiur.Library.U32.Goldilocks.modulus})
    ?_ (encodeRamTuple_injOn hMod) hMapRamZero
  intro t ht
  change t.1 < Aiur.Library.U32.Goldilocks.modulus
  have hne : OfflineRam.ramFieldLedger events finals t ≠ 0 := Finsupp.mem_support_iff.mp ht
  rw [OfflineRam.ramFieldLedger_apply] at hne
  have hneZ : OfflineRam.ramLedger events finals t ≠ 0 := fun h0 => hne (by simp [h0])
  simp only [OfflineRam.ramLedger, Finsupp.sub_apply] at hneZ
  by_cases h1 : OfflineRam.ramPushLedger events t ≠ 0
  · rw [OfflineRam.ramPushLedger_apply] at h1
    have hpos : 0 < events.countP (fun e => decide ((e.width, e.addr, (e.curTs : GF), e.newVal) = t)) := by
      omega
    obtain ⟨e, he, het⟩ := List.countP_pos_iff.mp hpos
    have hw : e.width = t.1 := congrArg Prod.fst (of_decide_eq_true het)
    rw [← hw]
    exact hEvWidthSmall e he
  · push Not at h1
    by_cases h2 : OfflineRam.ramEventPullLedger events t ≠ 0
    · rw [OfflineRam.ramEventPullLedger_apply] at h2
      have hpos : 0 < events.countP (fun e =>
          decide (e.kind ≠ .alloc ∧ (e.width, e.addr, e.prevTs, e.oldVal) = t)) := by omega
      obtain ⟨e, he, het⟩ := List.countP_pos_iff.mp hpos
      have hw : e.width = t.1 := congrArg Prod.fst (of_decide_eq_true het).2
      rw [← hw]
      exact hEvWidthSmall e he
    · push Not at h2
      have h3 : OfflineRam.ramFinalPullLedger finals t ≠ 0 := by
        intro h0; exact hneZ (by simp [h1, h2, h0])
      rw [OfflineRam.ramFinalPullLedger_apply] at h3
      have hpos : 0 < finals.countP (fun f => decide ((f.width, f.addr, f.lastTs, f.lastVal) = t)) := by
        omega
      obtain ⟨f, hf, hft⟩ := List.countP_pos_iff.mp hpos
      have hw : f.width = t.1 := congrArg Prod.fst (of_decide_eq_true hft)
      rw [← hw]
      exact hFinalWidthSmall f hf

private theorem perm_flatMap_aux {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- System-wide aggregation of per-chip extracted bus ledgers and active-row metadata. -/
private theorem system_fnTraces_extracted_ledgers
    (callableId : String → Nat) (system : MutSystem GF)
    (fixedMaps : List FixedMapMeta) (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (fnTraces : List (CircuitTrace GF))
    (hsatFn : List.Forall₂ InputAirSatisfied
      (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces)
    (hspec : ∀ c ∈ system.chips, MutChipCompiledSpec c)
    (hdisc : MutCallableDiscipline callableId system fixedMaps root) :
    let extracted := extractSystemMutRows system.chips fnTraces
    let fnL := (List.zipWith inputLedger
      (system.chips.map (lowerMutChip callableId system.noMemoize)) fnTraces).sum
    restrictMutCalls callableId system fnL + restrictBus sliceInitTag fnL =
      (extracted.map fun er =>
        let br := mapRowMsg eraseMutCallPayload er.activeRow
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
        (br.mutCalls.map fun cl =>
          Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum ∧
    restrictBus allocTag fnL =
      ((extracted.flatMap (·.ramOps)).map fun op =>
        if op.kind = .alloc then
          Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : GF)
        else 0).sum ∧
    restrictBus ramTag fnL =
      ((extracted.flatMap (·.ramOps)).map fun op =>
        (if op.kind ≠ .alloc then
          Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
            (-1 : GF)
        else 0) +
        Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
          (1 : GF)).sum ∧
    restrictBus range16Tag fnL =
      ((extractSystemRange16Pushes system.chips fnTraces).map fun x =>
        Finsupp.single (encodeRange16Tuple x) (1 : GF)).sum ∧
    (∀ er ∈ extracted,
      er.chip ∈ system.chips ∧ er.chip.isMutable = true ∧
      Satisfies er.chip.constraints er.assign ∧
      er.activeRow = er.chip.toActiveMutRowAssign er.assign ∧
      er.ramOps = (MutEvent.activeRamOps er.assign er.chip.events).map (·.eval er.assign) ∧
      (∀ chk ∈ er.chip.tsChecks, chk.enable.denote er.assign = 1 →
        ∀ v ∈ chk.limbs, er.assign v ∈ extractSystemRange16Pushes system.chips fnTraces)) := by
  dsimp only
  have hfnLen : fnTraces.length = system.chips.length := by
    have := hsatFn.length_eq
    simpa using this.symm
  have hfnPer : ∀ (i : Nat) (hi : i < system.chips.length),
      let c := system.chips[i]
      let tr := fnTraces[i]'(hfnLen ▸ hi)
      let ers := extractChipMutRows c tr
      let r16s := extractChipRange16Pushes c tr
      let L := inputLedger (lowerMutChip callableId system.noMemoize c) tr
      InputAirSatisfied (lowerMutChip callableId system.noMemoize c) tr ∧
      restrictMutCalls callableId system L + restrictBus sliceInitTag L =
        (ers.map fun er =>
          let br := mapRowMsg eraseMutCallPayload er.activeRow
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum ∧
      restrictBus allocTag L =
        ((ers.flatMap (·.ramOps)).map fun op =>
          if op.kind = .alloc then
            Finsupp.single (encodeAllocTuple (op.width, op.address)) (-1 : GF)
          else 0).sum ∧
      restrictBus ramTag L =
        ((ers.flatMap (·.ramOps)).map fun op =>
          (if op.kind ≠ .alloc then
            Finsupp.single (encodeRamTuple (op.width, op.address, op.prevTs, op.oldValue.words))
              (-1 : GF)
          else 0) +
          Finsupp.single (encodeRamTuple (op.width, op.address, op.curTs, op.newValue.words))
            (1 : GF)).sum ∧
      restrictBus range16Tag L =
        (r16s.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : GF)).sum := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerMutChip callableId system.noMemoize system.chips[i])
        (fnTraces[i]'(hfnLen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsatFn).2 i (by simp [hi]) (by simp [hfnLen, hi])
      simpa using this
    have hmemI := List.getElem_mem hi
    have hL := lowerMutChip_extracted_ledgers smallCast_goldilocks_seven callableId hdisc hmemI
      (hspec _ hmemI) (fnTraces[i]'(hfnLen ▸ hi)) hsatI
    exact ⟨hsatI, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2⟩
  have hsumPair : ∀ (xs : List (Ledger GF)) (f g : Ledger GF → Ledger GF),
      (xs.map f).sum + (xs.map g).sum = (xs.map fun L => f L + g L).sum := by
    intro xs f g
    induction xs with
    | nil => simp
    | cons x rest ih => simp [List.map_cons, List.sum_cons, ← ih]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [restrictMutCalls_list_sum, restrictBus_list_sum, hsumPair]
    simp only [extractSystemMutRows, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hfnLen]
    · intro i hi1 hi2
      have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith]
      exact (hfnPer i hi).2.1
  · rw [restrictBus_list_sum]
    simp only [extractSystemMutRows, flatMap_flatten_aux, List.map_flatten,
      List.sum_flatten, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp [hfnLen]
    · intro i hi1 hi2
      have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith, Function.comp_apply]
      exact (hfnPer i hi).2.2.1
  · rw [restrictBus_list_sum]
    simp only [extractSystemMutRows, flatMap_flatten_aux, List.map_flatten,
      List.sum_flatten, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp [hfnLen]
    · intro i hi1 hi2
      have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith, Function.comp_apply]
      exact (hfnPer i hi).2.2.2.1
  · rw [restrictBus_list_sum]
    simp only [extractSystemRange16Pushes, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hfnLen]
    · intro i hi1 hi2
      have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith]
      exact (hfnPer i hi).2.2.2.2
  · intro er her
    obtain ⟨ers, hers, herIn⟩ := List.mem_flatten.mp her
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hers
    have hi' : i < system.chips.length := by simp [hfnLen] at hi; exact hi
    simp only [List.getElem_zipWith, extractChipMutRows] at herIn
    cases hmut : system.chips[i].isMutable with
    | false => simp [hmut] at herIn
    | true =>
        simp only [hmut, ↓reduceIte] at herIn
        obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.mp herIn
        have hrLt : r < (fnTraces[i]'(hfnLen ▸ hi')).height := List.mem_range.mp hr
        split_ifs at hsome with hact1
        simp only [Option.some.injEq] at hsome
        subst hsome
        have hsatI := (hfnPer i hi').1
        have hcon := ((lowerMutChip_row_sound callableId system.noMemoize system.chips[i]
          (fnTraces[i]'(hfnLen ▸ hi')) r (hsatI r hrLt)).2.2 hact1).1
        refine ⟨List.getElem_mem hi', hmut, hcon, rfl, rfl, fun chk hchk hen v hv => ?_⟩
        refine List.mem_flatten.mpr ⟨extractChipRange16Pushes system.chips[i]
          (fnTraces[i]'(hfnLen ▸ hi')), ?_, ?_⟩
        · exact List.mem_iff_getElem.mpr ⟨i, by simp [hfnLen, hi'], by simp⟩
        · unfold extractChipRange16Pushes
          refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
          simp only [hact1, ↓reduceIte]
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨chk, hchk, ?_⟩)
          simp only [hen, ↓reduceIte]
          exact List.mem_map.mpr ⟨v, hv, rfl⟩

/-- Local per-op RAM properties (read preservation, width match, small width, 48-bit ts diff). -/
private theorem extracted_ramOps_local_spec
    (system : MutSystem GF) (fnTraces : List (CircuitTrace GF))
    (hspec : ∀ c ∈ system.chips, MutChipCompiledSpec c)
    (hOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hErInfo : ∀ er ∈ extractSystemMutRows system.chips fnTraces,
      er.chip ∈ system.chips ∧ er.chip.isMutable = true ∧
      Satisfies er.chip.constraints er.assign ∧
      er.activeRow = er.chip.toActiveMutRowAssign er.assign ∧
      er.ramOps = (MutEvent.activeRamOps er.assign er.chip.events).map (·.eval er.assign) ∧
      (∀ chk ∈ er.chip.tsChecks, chk.enable.denote er.assign = 1 →
        ∀ v ∈ chk.limbs, er.assign v ∈ extractSystemRange16Pushes system.chips fnTraces))
    (hR16Sound : ∀ x ∈ extractSystemRange16Pushes system.chips fnTraces,
      ∃ n : Nat, n < 2 ^ 16 ∧ x = (n : GF)) :
    ∀ op ∈ (extractSystemMutRows system.chips fnTraces).flatMap (·.ramOps),
      (op.kind = .read → op.newValue.words = op.oldValue.words) ∧
      op.newValue.words.length = op.width ∧
      op.width < Aiur.Library.U32.Goldilocks.modulus ∧
      (op.kind ≠ .alloc →
        ∃ d : Nat, d < 2 ^ 48 ∧ op.curTs - op.prevTs = ((d + 1 : Nat) : GF)) := by
  intro op hop
  obtain ⟨er, her, hopEr⟩ := List.mem_flatMap.mp hop
  obtain ⟨hcmem, hcmut, hcon, _, hrops, hr16Mem⟩ := hErInfo er her
  rw [hrops, ((hspec er.chip hcmem).mutTiming hcmut er.assign hcon).2.2.1] at hopEr
  obtain ⟨rawOp, hrawFilt, rfl⟩ := List.mem_map.mp hopEr
  have ⟨hrawMem, hrawEn⟩ := List.mem_filter.mp hrawFilt
  have hen1 : rawOp.enable.denote er.assign = 1 := of_decide_eq_true hrawEn
  obtain ⟨hreadEq, hwidthEq, htsPair⟩ :=
    (hspec er.chip hcmem).ramOpSpec er.assign hcon rawOp hrawMem hen1
  refine ⟨?_, ?_, hOpWidthsSmall er.chip hcmem rawOp hrawMem, ?_⟩
  · intro hkd
    simpa [RamOp.eval, mutWireValue_words_map] using hreadEq hkd
  · simpa [RamOp.eval, mutWireValue_words_map] using hwidthEq
  · intro hne
    obtain ⟨chk, hchk, hchkEn, hchkCur, hchkPrev⟩ := htsPair hne
    obtain ⟨l0, l1, l2, hlimbs, hconMem⟩ := (hspec er.chip hcmem).tsConstrained chk hchk
    have hchkValid : chk.Valid er.assign := by
      intro hen
      refine ⟨fun v hv => hR16Sound _ (hr16Mem chk hchk hen v hv), ?_⟩
      rw [hlimbs]
      have hzero := hcon _ hconMem
      simp only [Scalar.Circuit.ArithExpr.denote, hen, one_mul] at hzero
      linear_combination hzero
    obtain ⟨d, hd, hdiff⟩ :=
      TsRangeCheck.valid_implies_diff_bound hchkValid hchkEn (by simp [hlimbs])
    refine ⟨d, hd, ?_⟩
    simpa [RamOp.eval, hchkCur, hchkPrev] using hdiff

/-- Aggregate `<SLICE_INIT:w>` segment facts across `sliceWidths` and `sliceInitTraces`. -/
private theorem system_sliceInitTraces_segments_spec
    (callableId : String → Nat)
    (sliceWidths : List Nat) (sliceInitTraces : List (CircuitTrace GF))
    (hsatSlice : List.Forall₂ InputAirSatisfied
      (sliceWidths.map (lowerSliceInitChip (F := GF))) sliceInitTraces)
    (hHeights : ∀ tr ∈ sliceInitTraces, tr.height + 2 ≤ Aiur.Library.U32.Goldilocks.modulus) :
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths sliceInitTraces
    let sliceInitL := (List.zipWith inputLedger
      (sliceWidths.map (lowerSliceInitChip (F := GF))) sliceInitTraces).sum
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (sliceInitTraces[i]'(by
          have h := hsatSlice.length_eq; simp at h; omega)))) ∧
    (∀ s ∈ sliceSegs, s.width ∈ sliceWidths ∧ 1 ≤ s.len ∧ s.init.length = s.width) ∧
    (sliceSegs.map (·.len)).sum ≤ (sliceInitTraces.map CircuitTrace.height).sum ∧
    restrictBus sliceInitTag sliceInitL =
      (sliceSegs.map fun seg =>
        Finsupp.single (encodeMutBusClaim callableId (sliceSegmentToActiveRow seg).claim)
          (-1 : GF)).sum ∧
    restrictBus allocTag sliceInitL =
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          ({ width := s.width, addr := s.base + (k : GF) } : OfflineRam.AllocEntry GF)).map fun a =>
        Finsupp.single (encodeAllocTuple (a.width, a.addr)) (-1 : GF)).sum ∧
    restrictBus ramTag sliceInitL =
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF), s.init)).map fun t =>
        Finsupp.single (encodeRamTuple t) (1 : GF)).sum := by
  dsimp only
  have hlen : sliceInitTraces.length = sliceWidths.length := by
    have := hsatSlice.length_eq
    simpa using this.symm
  obtain ⟨hTabs, hBusSi, hBusAl, hBusRa⟩ :=
    lowerSliceInitChips_sound smallCast_goldilocks_seven sliceWidths sliceInitTraces hsatSlice
  have hPer : ∀ i (hi : i < sliceWidths.length),
      let w := sliceWidths[i]
      let tr := sliceInitTraces[i]'(hlen ▸ hi)
      let rows := extractSliceInitRows w tr
      let segs := extractSliceSegmentsGF w tr
      (∀ s ∈ segs, s.width = w ∧ 1 ≤ s.len ∧ s.len ≤ tr.height ∧
        (s.len : GF) ≠ 0 ∧ s.init.length = w) ∧
      (segs.map (·.len)).sum ≤ tr.height ∧
      Slice.sliceInitCalls w rows = segs.map (fun s =>
        { width := w, tStart := s.tStart, len := (s.len : GF), init := s.init,
          base := s.base, tOut := s.tStart + (s.len : GF) }) ∧
      Slice.sliceInitAllocs w rows = segs.flatMap (fun s =>
        (List.range s.len).map fun (k : Nat) => { width := w, addr := s.base + (k : GF) }) ∧
      Slice.sliceInitRamEvents w rows = segs.flatMap (fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (w, s.base + (k : GF), s.tStart + (k : GF), s.init)) := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerSliceInitChip (F := GF) sliceWidths[i])
        (sliceInitTraces[i]'(hlen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsatSlice).2 i (by simp [hi]) (by simp [hlen, hi])
      simpa using this
    exact (extractSliceSegmentsGF_spec sliceWidths[i] (sliceInitTraces[i]'(hlen ▸ hi)) hsatI
      (hHeights _ (List.getElem_mem (hlen ▸ hi)))).2
  have hSegMem : ∀ s ∈ extractSystemSliceSegmentsGF sliceWidths sliceInitTraces,
      s.width ∈ sliceWidths ∧ 1 ≤ s.len ∧ s.init.length = s.width := by
    intro s hs
    obtain ⟨segs, hsegs, hsIn⟩ := List.mem_flatten.mp hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsegs
    have hi' : i < sliceWidths.length := by simp [hlen] at hi; exact hi
    simp only [List.getElem_zipWith] at hsIn
    rcases (hPer i hi').1 s hsIn with ⟨hw, h1, _, _, hinit⟩
    exact ⟨hw ▸ List.getElem_mem hi', h1, hw ▸ hinit⟩
  have hLenSum : ((extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).map (·.len)).sum ≤
      (sliceInitTraces.map CircuitTrace.height).sum := by
    unfold extractSystemSliceSegmentsGF
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    have haux : ∀ (ws : List Nat) (trs : List (CircuitTrace GF))
        (hlen' : trs.length = ws.length),
        (∀ i (hi : i < ws.length),
          ((extractSliceSegmentsGF ws[i] (trs[i]'(hlen' ▸ hi))).map (·.len)).sum ≤
            (trs[i]'(hlen' ▸ hi)).height) →
        ((List.zipWith extractSliceSegmentsGF ws trs).map
          (List.sum ∘ List.map (·.len))).sum ≤
          (trs.map CircuitTrace.height).sum := by
      intro ws
      induction ws with
      | nil => intro trs h _; cases trs <;> simp at h ⊢
      | cons w ws ih =>
          intro trs h hle
          cases trs with
          | nil => simp at h
          | cons tr rest =>
              simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, Function.comp_apply]
              have h0 : ((extractSliceSegmentsGF w tr).map (·.len)).sum ≤ tr.height :=
                hle 0 (by simp)
              have hrest := ih rest (by simpa using h) (fun i hi => by
                have := hle (i + 1) (by simp [hi])
                simpa using this)
              omega
    exact haux sliceWidths sliceInitTraces hlen (fun i hi => (hPer i hi).2.1)
  have hCallsEq :
      (List.zipWith (fun w tr => Slice.sliceInitCalls w (extractSliceInitRows w tr))
        sliceWidths sliceInitTraces).flatten =
      (extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).map fun s =>
        { width := s.width, tStart := s.tStart, len := (s.len : GF), init := s.init,
          base := s.base, tOut := s.tStart + (s.len : GF) } := by
    unfold extractSystemSliceSegmentsGF
    rw [List.map_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_zipWith, List.getElem_map]
      rw [(hPer i hi).2.2.1]
      apply List.map_congr_left
      intro s hs
      have hw := ((hPer i hi).1 s hs).1
      simp [hw]
  have hAllocsEq :
      (List.zipWith (fun w tr => Slice.sliceInitAllocs w (extractSliceInitRows w tr))
        sliceWidths sliceInitTraces).flatten =
      (extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          ({ width := s.width, addr := s.base + (k : GF) } : OfflineRam.AllocEntry GF) := by
    unfold extractSystemSliceSegmentsGF
    rw [flatMap_flatten_aux]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_zipWith, List.getElem_map]
      rw [(hPer i hi).2.2.2.1]
      apply List.flatMap_congr
      intro s hs
      have hw := ((hPer i hi).1 s hs).1
      simp [hw]
  have hRamEq :
      (List.zipWith (fun w tr => Slice.sliceInitRamEvents w (extractSliceInitRows w tr))
        sliceWidths sliceInitTraces).flatten =
      (extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF), s.init) := by
    unfold extractSystemSliceSegmentsGF
    rw [flatMap_flatten_aux]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
      simp only [List.getElem_zipWith, List.getElem_map]
      rw [(hPer i hi).2.2.2.2]
      apply List.flatMap_congr
      intro s hs
      have hw := ((hPer i hi).1 s hs).1
      simp [hw]
  refine ⟨hTabs, hSegMem, hLenSum, ?_, ?_, ?_⟩
  · rw [hBusSi, hCallsEq, List.map_map]
    rfl
  · rw [hBusAl, hAllocsEq]
  · rw [hBusRa, hRamEq]

/-- **Goldilocks End-to-End Multi-STARK Bridge (`lowerMutSystem_goldilocks_bridge`):**
Starting from Stage-1 AIR satisfaction of `lowerMutSystem` over `Goldilocks.F` across ALL
6 channels (`CALL`, `ROM`, `RAM`, `ALLOC`, `RANGE16`, `SLICE_INIT`) and global
`system.noMemoize`, trusted `<RANGE16>` preprocessed table `0 .. 2^16 - 1`, and a single
global LogUp ledger balance against the public mutable root claim `root` (`root.tIn = 0`):

1. **Valid `<ALLOC:w>`, `<SLICE_INIT:w>`, and `Range48Check`:**
   - Every `<ALLOC:w>` chip satisfies `OfflineRam.AllocTableValid` (consecutive addresses);
   - Every `<SLICE_INIT:w>` chip satisfies `Slice.ValidSliceInitTable w`;
   - Every active `Range48Check` across all function chips (pure and mutable) satisfies
     `Range48Check.Valid` (hence `Slice.InRange48 GF`).
2. **Unique Finite Execution Tree (`Telescoping.rooted_tree_unique` + `tree_nat_timestamps`):**
   There exists a **unique** well-formed finite `MutTree allBusRows` rooted at `rootBus`
   visiting every active mutable function row AND every active `<SLICE_INIT:w>` segment
   exactly once (zero ghost rows, zero orphan slice-inits, zero cycles), with every node
   interval `[a, b)` satisfying `a < b ≤ totalOwnTicks ≤ 2^44` and strictly increasing,
   globally unique natural and field RAM timestamps.
3. **Exact Chronological Mutable RAM Replay (`OfflineRam.goldilocks_ram_replay_sound`):**
   Walking `t` in pre-order yields the unified chronological `OfflineRam.RamEvent` stream
   `events := treeAllRamEvents rowSrc t 0` (covering both single-cell ops and bulk
   `<SLICE_INIT:w>` `.alloc`s) whose sequential replay from the empty store succeeds
   (`∃ finalState, OfflineRam.replay (fun _ => none) events = some finalState`),
   backed by exact integer `allocBalance` and `ramBalance` and 48-bit
   `OfflineRam.TsRangeBound GF 48` on every non-alloc event. -/
theorem lowerMutSystem_goldilocks_bridge
    (callableId : String → Nat) (system : MutSystem GF)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2)
    (st : MutSystemTraces GF)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup)
    (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (hrootZero : root.tIn = 0)
    (hsat : List.Forall₂ InputAirSatisfied
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList)
    (hbal : (List.zipWith inputLedger
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0)
    (hspec : ∀ c ∈ system.chips, MutChipCompiledSpec c)
    (hdisc : MutCallableDiscipline callableId system fixedMaps root)
    (hprep : Range16PrepValid st.range16Trace)
    (hRamWidthsNd : ramWidths.Nodup)
    (hRamWidthsSmall : ∀ w ∈ ramWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceInitOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hOwnTotal :
      ((extractSystemMutRows system.chips st.fnTraces).map (·.activeRow.ownTicks)).sum +
        (st.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 44)
    (hSends : 1 + ((extractSystemMutRows system.chips st.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus)
    (hRamFinalsBound :
      ((extractSystemMutRows system.chips st.fnTraces).flatMap (·.ramOps)).length +
        (st.sliceInitTraces.map CircuitTrace.height).sum +
        ((List.zipWith extractRamFinalEntries ramWidths st.ramFinalTraces).flatten).length <
        2 ^ 44)
    (hAllocHeights : (st.allocTraces.map CircuitTrace.height).sum <
      Aiur.Library.U32.Goldilocks.modulus)
    (hRange16Len : (extractSystemRange16Pushes system.chips st.fnTraces).length <
      Aiur.Library.U32.Goldilocks.modulus) :
    let extracted := extractSystemMutRows system.chips st.fnTraces
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
    let allBusRows :=
      extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow
    let rowSrc := busRowRamSource extracted sliceSegs
    let rootBus : Telescoping.CallClaim (MutBusMsg GF) GF :=
      ⟨.fnCall root.msg, root.tIn, root.tOut⟩
    let allocs := (List.zipWith extractAllocEntries ramWidths st.allocTraces).flatten
    let finals := (List.zipWith extractRamFinalEntries ramWidths st.ramFinalTraces).flatten
    (allBusRows.map (·.ownTicks)).sum ≤ 2 ^ 44 ∧
    OfflineRam.AllocTableValid allocs ∧
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (st.sliceInitTraces[i]'(hlen.2.2.2.2.2 ▸ hi)))) ∧
    (∀ i (hi : i < system.chips.length) r (hr : r < (st.fnTraces[i]'(hlen.1 ▸ hi)).height),
      let chip := system.chips[i]
      let w := (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r
      w chip.numVars = 1 → ∀ rc ∈ chip.rangeChecks, rc.Valid w) ∧
    ∃! t : Telescoping.MutTree allBusRows,
      t.WellFormed ∧
      (allBusRows[t.rootIdx]).claim = rootBus ∧
      t.indices.Perm (List.finRange allBusRows.length) ∧
      (∀ i : Fin allBusRows.length, ∃ a b : Nat,
        (allBusRows[i]).claim.tIn = (a : GF) ∧
        (allBusRows[i]).claim.tOut = (b : GF) ∧
        a < b ∧ b ≤ (allBusRows.map (·.ownTicks)).sum) ∧
      (∀ p ∈ Telescoping.treeRamTimestamps t 0,
        p.2 = (p.1 : GF) ∧ 1 ≤ p.1 ∧ p.1 < (allBusRows.map (·.ownTicks)).sum) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Perm
        (allBusRows.flatMap (·.ramTicks)) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Pairwise (· < ·) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Nodup ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Nodup ∧
      (allBusRows.flatMap (·.ramTicks)).Nodup ∧
      let events := treeAllRamEvents rowSrc t 0
      events.Pairwise (fun a b => a.curTs < b.curTs) ∧
      (∀ e ∈ events, e.curTs < 2 ^ 44) ∧
      OfflineRam.allocBalance events allocs ∧
      OfflineRam.ramBalance events finals ∧
      (∀ e ∈ events, OfflineRam.TsRangeBound GF 48 e) ∧
      (∃ finalState, OfflineRam.replay (fun _ => none) events = some finalState) := by
  dsimp only
  set extracted := extractSystemMutRows system.chips st.fnTraces
  set sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
  set allBusRows :=
    extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
    sliceSegs.map sliceSegmentToActiveRow
  set rowSrc := busRowRamSource extracted sliceSegs
  set rootBus : Telescoping.CallClaim (MutBusMsg GF) GF := ⟨.fnCall root.msg, root.tIn, root.tOut⟩
  set allocs := (List.zipWith extractAllocEntries ramWidths st.allocTraces).flatten
  set finals := (List.zipWith extractRamFinalEntries ramWidths st.ramFinalTraces).flatten
  have hMod : OfflineRam.SmallCast GF Aiur.Library.U32.Goldilocks.modulus :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus le_rfl
  have h7 : OfflineRam.SmallCast GF 7 := smallCast_goldilocks_seven
  have h44LtMod : 2 ^ 44 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; norm_num
  -- 1. Split Stage-1 AIR satisfaction and global ledger into the 6 protocol buses.
  obtain ⟨hsatFn, _, _, hsatAlloc, hsatFinal, hsatSlice, _⟩ :=
    (lowerMutSystem_airSatisfied_split callableId system romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen).mp hsat
  have hclaimSupp : ∀ t, Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) t ≠ 0 →
      t.head? = some (callTag : GF) := by
    intro t ht
    simp only [Finsupp.single_apply] at ht
    split at ht
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl ht
  obtain ⟨hBusCall, _, hBusRam, hBusAlloc, hBusR16, hBusSi⟩ :=
    (lowerMutSystem_ledgers_partition h7 callableId system romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen _ hclaimSupp).mp hbal
  -- 2. Aggregate function-chip ledgers and `<SLICE_INIT:w>` segment facts.
  obtain ⟨hfnBusEq, hfnAllocEq, hfnRamEq, hfnR16Eq, hErInfo⟩ :=
    system_fnTraces_extracted_ledgers callableId system fixedMaps root st.fnTraces
      hsatFn hspec hdisc
  have hSliceHeightSmall : ∀ tr ∈ st.sliceInitTraces,
      tr.height + 2 ≤ Aiur.Library.U32.Goldilocks.modulus := by
    intro tr htr
    have hle : tr.height ≤ (st.sliceInitTraces.map CircuitTrace.height).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨tr, htr, rfl⟩)
    omega
  obtain ⟨hSliceTabs, hSegInfo, hSegLenSum, hSiCallEq, hSiAllocEq, hSiRamEq⟩ :=
    system_sliceInitTraces_segments_spec callableId sliceWidths st.sliceInitTraces
      hsatSlice hSliceHeightSmall
  change (sliceSegs.map (·.len)).sum ≤ (st.sliceInitTraces.map CircuitTrace.height).sum at hSegLenSum
  -- 3. Discharge `<RANGE16>`, active `Range48Check.Valid`, `<ALLOC:w>`, and `<RAM_FINAL:w>`.
  have hR16Sound : ∀ x ∈ extractSystemRange16Pushes system.chips st.fnTraces,
      ∃ n : Nat, n < 2 ^ 16 ∧ x = (n : GF) := by
    rw [hfnR16Eq] at hBusR16
    exact lowerRange16Chip_sound hMod st.range16Trace hprep _ hRange16Len hBusR16
  have hAllocHeightLe : ∀ tr ∈ st.allocTraces, tr.height ≤ Aiur.Library.U32.Goldilocks.modulus := by
    intro tr htr
    have hle : tr.height ≤ (st.allocTraces.map CircuitTrace.height).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨tr, htr, rfl⟩)
    omega
  obtain ⟨_, hAllocValid, hAllocLenLe, hAllocWidths, hAllocLedgerEq⟩ :=
    lowerAllocChips_sound hMod ramWidths hRamWidthsNd st.allocTraces hsatAlloc hAllocHeightLe
  obtain ⟨hFinalWidths, hFinalLedgerEq⟩ :=
    lowerRamFinalChips_sound ramWidths st.ramFinalTraces hsatFinal
  have hRange48Valid :
      ∀ i (hi : i < system.chips.length) r (hr : r < (st.fnTraces[i]'(hlen.1 ▸ hi)).height),
        let chip := system.chips[i]
        let w := (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r
        w chip.numVars = 1 → ∀ rc ∈ chip.rangeChecks, rc.Valid w := by
    intro i hi r hr chip w hact rc hrc
    have hsatI : InputAirSatisfied (lowerMutChip callableId system.noMemoize system.chips[i])
        (st.fnTraces[i]'(hlen.1 ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsatFn).2 i (by simp [hi]) (by simp [hlen.1, hi])
      simpa using this
    obtain ⟨hcon, _, _, hrcFn, _⟩ :=
      ((lowerMutChip_row_sound callableId system.noMemoize system.chips[i]
        (st.fnTraces[i]'(hlen.1 ▸ hi)) r (hsatI r hr)).2.2 hact)
    have hsp := hspec system.chips[i] (List.getElem_mem hi)
    refine (hrcFn hsp.rangeConstrained rc hrc fun hen v hv => ?_).1
    have hen1 : rc.enable.denote ((st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r) = 1 := by
      rcases (hsp.enablesBool _ hcon).2.2.2.2.1 rc hrc with h0 | h1'
      · exact absurd h0 hen
      · exact h1'
    apply hR16Sound
    refine List.mem_flatten.mpr ⟨extractChipRange16Pushes system.chips[i]
      (st.fnTraces[i]'(hlen.1 ▸ hi)), ?_, ?_⟩
    · exact List.mem_iff_getElem.mpr ⟨i, by simp [hlen.1, hi], by simp⟩
    · unfold extractChipRange16Pushes
      refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
      have hact' : (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r system.chips[i].numVars = 1 := hact
      simp only [hact', ↓reduceIte]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨rc, hrc, ?_⟩)
      simp only [hen1, ↓reduceIte]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
  -- 4. Unified `CALL` + `SLICE_INIT` field balance → `Telescoping.MutCallBalanced`.
  have hBusFieldBal :
      Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus = 0 :=
    mutBusFieldBal_of_buses callableId system sliceWidths fixedMaps logBlowup
      st.fnTraces st.tblTraces st.sliceInitTraces root hspec hdisc
      hSliceInitOpWidthsSmall hSliceWidthsSmall hBusCall hBusSi hfnBusEq hSiCallEq
      (fun er her => let h := hErInfo er her; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun s hs => let h := hSegInfo s hs; ⟨h.1, h.2.2⟩)
  have hOwnBound : (allBusRows.map (·.ownTicks)).sum ≤ 2 ^ 44 := by
    have hFnOwn : ((extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).map
        (·.ownTicks)).sum = (extracted.map (·.activeRow.ownTicks)).sum := by
      simp only [List.map_map, Function.comp_def, mapRowMsg_ownTicks]
    have hSegOwn : ((sliceSegs.map sliceSegmentToActiveRow).map (·.ownTicks)).sum =
        (sliceSegs.map (·.len)).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro s hs
      exact sliceSegmentToActiveRow_ownTicks s (hSegInfo s hs).2.1
    simp only [allBusRows, List.map_append, List.sum_append, hFnOwn, hSegOwn]
    omega
  have hAllLenLeOwn : allBusRows.length ≤ (allBusRows.map (·.ownTicks)).sum := by
    have haux : ∀ (rs : List (Telescoping.ActiveMutRow (MutBusMsg GF) GF)),
        rs.length ≤ (rs.map (·.ownTicks)).sum := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rest ih =>
          have hpos := r.ownTicks_pos
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
    exact haux allBusRows
  have hAllSendsLt : 1 + (allBusRows.flatMap (·.mutCalls)).length <
      Aiur.Library.U32.Goldilocks.modulus := by
    have hEq : (allBusRows.flatMap (·.mutCalls)).length =
        (extracted.flatMap (·.activeRow.mutCalls)).length := by
      have hsegNil : (sliceSegs.map sliceSegmentToActiveRow).flatMap (·.mutCalls) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
        exact sliceSegmentToActiveRow_mutCalls s
      simp only [allBusRows, List.flatMap_append, hsegNil, List.append_nil,
        List.flatMap_map, List.length_flatMap, Function.comp_def,
        mapRowMsg_mutCalls, List.length_map]
    omega
  have hMutBal : Telescoping.MutCallBalanced allBusRows rootBus :=
    Telescoping.mutCallBalanced_of_field_ledger (p := Aiur.Library.U32.Goldilocks.modulus)
      hBusFieldBal (by omega) hAllSendsLt
  have hTiming : ∀ r ∈ allBusRows, r.ValidTiming := by
    intro r hr
    rcases List.mem_append.mp hr with hfn | hseg
    · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hfn
      obtain ⟨hcmem, hcmut, hcon, har, _, _⟩ := hErInfo er her
      apply mapRowMsg_validTiming
      rw [har]
      exact ((hspec er.chip hcmem).mutTiming hcmut er.assign hcon).1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
      exact sliceSegmentToActiveRow_validTiming s (hSegInfo s hs).2.1
  have hChar : ∀ k : Nat, 0 < k → k ≤ (allBusRows.map (·.ownTicks)).sum → (k : GF) ≠ 0 := by
    intro k hkpos hkle h0
    have hk := hMod k (by omega) h0
    omega
  -- 5. Unique `MutTree` and natural-number timestamps via `Telescoping`.
  obtain ⟨t, ⟨htWf, htRoot, htPerm⟩, htUniq⟩ :=
    Telescoping.rooted_tree_unique hMutBal hTiming hChar
  have htNat := Telescoping.tree_nat_timestamps htWf htRoot htPerm hTiming hChar hrootZero
  rcases htNat with ⟨htIntervals, htTicksSpec, htTicksPerm, htTicksPw, htTicksNd1, htTicksNd2,
    htFlatNd⟩
  -- 6. Connect `treeAllRamEvents rowSrc t 0` to `OfflineRam.goldilocks_ram_replay_sound`.
  have hRowSrcMatch : ∀ i : Fin allBusRows.length,
      (rowSrc i).MatchesRow allBusRows[i] := by
    intro i
    unfold RowRamSource.MatchesRow rowSrc busRowRamSource
    split_ifs with hlt
    · dsimp only
      have hget : allBusRows[i] = mapRowMsg eraseMutCallPayload (extracted[i.val]'hlt).activeRow := by
        have hlt' : i.val < (extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).length := by
          simpa using hlt
        change (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
          sliceSegs.map sliceSegmentToActiveRow)[i.val] = _
        rw [List.getElem_append_left hlt']
        simp
      obtain ⟨_, _, _, har, hrops, _⟩ := hErInfo (extracted[i.val]'hlt) (List.getElem_mem hlt)
      rw [hget, mapRowMsg_ramTicks, har, hrops, List.map_map]
      simpa [MutChip.toActiveMutRowAssign, Telescoping.ActiveMutRow.ramTicks, RamOp.eval,
        Function.comp_def] using
        (MutEvent.activeSteps_ramTicks (extracted[i.val]'hlt).assign
          (extracted[i.val]'hlt).chip.events).symm
    · dsimp only
      have hge : (extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).length ≤ i.val := by
        simp; omega
      have hidx : i.val - extracted.length < sliceSegs.length := by
        have hi := i.isLt
        simp only [allBusRows, List.length_append, List.length_map] at hi
        omega
      refine ⟨(hSegInfo _ (List.getElem_mem hidx)).2.1, ?_⟩
      change (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
        sliceSegs.map sliceSegmentToActiveRow)[i.val] = _
      rw [List.getElem_append_right hge]
      simp
  have hRootStart : (allBusRows[t.rootIdx]).claim.tIn = ((0 : Nat) : GF) := by
    rw [htRoot]; simpa [rootBus] using hrootZero
  obtain ⟨hWalkFst, _, _, hWalkRng, hEventsSorted, hWalkPerm⟩ :=
    walkTreeEvents_spec (rows := allBusRows) rowSrc hRowSrcMatch hTiming t htWf 0 hRootStart
  set events := treeAllRamEvents rowSrc t 0
  have hTotEq : (t.walkTree 0).1 = (allBusRows.map (·.ownTicks)).sum := by
    have hfin := walkTree_fst_eq_totalOwnTicks t htWf 0
    have htot : t.totalOwnTicks = (allBusRows.map (·.ownTicks)).sum := by
      rw [t.totalOwnTicks_eq_indices_sum, (htPerm.map _).sum_eq]
      have hfinRange : ((List.finRange allBusRows.length).map
          fun i : Fin allBusRows.length => (allBusRows[i]).ownTicks) =
          allBusRows.map (·.ownTicks) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2; simp
      exact congrArg List.sum hfinRange
    omega
  have hEventsBound : ∀ e ∈ events, e.curTs < 2 ^ 44 := by
    intro e he
    have hhi := (hWalkRng e he).2
    omega
  have hPermDescs :
      (events.map eventDesc).Perm
        ((extracted.flatMap (·.ramOps)).map fnOpDesc ++ sliceSegs.flatMap sliceSegDescs) := by
    have hpermFin : (t.indices.flatMap fun i => (rowSrc i).descs).Perm
        ((List.finRange allBusRows.length).flatMap fun i => (rowSrc i).descs) :=
      perm_flatMap_aux (fun i => (rowSrc i).descs) htPerm
    have hfinEq :
        ((List.finRange allBusRows.length).flatMap fun i => (rowSrc i).descs) =
        (extracted.flatMap (·.ramOps)).map fnOpDesc ++ sliceSegs.flatMap sliceSegDescs := by
      have hfinSplit : List.finRange allBusRows.length =
          (List.finRange extracted.length).map (fun i =>
            ⟨i.val, by simp only [allBusRows, List.length_append, List.length_map]; omega⟩) ++
          (List.finRange sliceSegs.length).map (fun j =>
            ⟨extracted.length + j.val, by
              have hj := j.isLt
              simp only [allBusRows, List.length_append, List.length_map]; omega⟩) := by
        apply List.ext_getElem
        · simp [allBusRows]
        · intro k hk1 hk2
          simp only [List.getElem_finRange]
          by_cases hk : k < extracted.length
          · rw [List.getElem_append_left (by simp [hk])]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            apply Fin.ext
            simp
            omega
      rw [hfinSplit, List.flatMap_append, List.flatMap_map, List.flatMap_map]
      congr 1
      · have hleft : ((List.finRange extracted.length).flatMap fun i =>
            (rowSrc ⟨i.val, by simp only [allBusRows, List.length_append, List.length_map]; omega⟩).descs) =
            (extracted.map fun er => er.ramOps.map fnOpDesc).flatten := by
          rw [List.flatMap_def]
          congr 1
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            have hk : k < extracted.length := by simpa using hk1
            simp [rowSrc, busRowRamSource, hk, RowRamSource.descs]
        rw [hleft, ← List.flatMap_def, List.map_flatMap]
      · have hright : ((List.finRange sliceSegs.length).flatMap fun j =>
            (rowSrc ⟨extracted.length + j.val, by
              have hj := j.isLt
              simp only [allBusRows, List.length_append, List.length_map]; omega⟩).descs) =
            (sliceSegs.map sliceSegDescs).flatten := by
          rw [List.flatMap_def]
          congr 1
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            have hk : k < sliceSegs.length := by simpa using hk1
            simp [rowSrc, busRowRamSource, RowRamSource.descs]
        rw [hright, ← List.flatMap_def]
    exact hWalkPerm.trans (hfinEq ▸ hpermFin)
  have hOpLocal := extracted_ramOps_local_spec system st.fnTraces hspec hOpWidthsSmall hErInfo
    hR16Sound
  have hEvLocal : ∀ e ∈ events,
      (e.kind = .read → e.newVal = e.oldVal) ∧
      e.newVal.length = e.width ∧
      e.width < Aiur.Library.U32.Goldilocks.modulus ∧
      OfflineRam.TsRangeBound GF 48 e := by
    intro e he
    have hdescMem := hPermDescs.subset (List.mem_map.mpr ⟨e, he, rfl⟩)
    rcases List.mem_append.mp hdescMem with hfnD | hsegD
    · obtain ⟨op, hop, hdeq⟩ := List.mem_map.mp hfnD
      simp only [fnOpDesc, eventDesc, Prod.mk.injEq] at hdeq
      rcases hdeq with ⟨hkind, hw, haddr, hprev, hcur, hold, hnew⟩
      obtain ⟨hread, hlenW, hwSm, hts⟩ := hOpLocal op hop
      refine ⟨fun hkd => ?_, ?_, ?_, ?_⟩
      · rw [← hnew, ← hold]
        exact hread ((toOfflineKind_eq_read_iff op.kind).mp (hkind.trans hkd))
      · rw [← hnew, ← hw]; exact hlenW
      · rw [← hw]; exact hwSm
      · intro hne
        have hneOp : op.kind ≠ .alloc := fun h =>
          hne (hkind.symm.trans ((toOfflineKind_eq_alloc_iff op.kind).mpr h))
        obtain ⟨d, hd, hdiff⟩ := hts hneOp
        refine ⟨d, hd, ?_⟩
        rw [← hcur, ← hprev]
        exact hdiff
    · obtain ⟨s, hs, hdIn⟩ := List.mem_flatMap.mp hsegD
      obtain ⟨k, _, hdeq⟩ := List.mem_map.mp hdIn
      simp only [eventDesc, Prod.mk.injEq] at hdeq
      rcases hdeq with ⟨hkind, hw, _, _, _, _, hnew⟩
      obtain ⟨hwMem, _, hinitLen⟩ := hSegInfo s hs
      refine ⟨(fun hkd => by rw [← hkind] at hkd; cases hkd), ?_, ?_, ?_⟩
      · rw [← hnew, ← hw]; exact hinitLen
      · rw [← hw]; exact hSliceWidthsSmall s.width hwMem
      · intro hne; exact absurd hkind.symm hne
  have hAllocFieldBal : OfflineRam.allocFieldLedger events allocs = 0 := by
    rw [hfnAllocEq, hAllocLedgerEq, hSiAllocEq] at hBusAlloc
    exact allocFieldBal_of_busAlloc hMod _ sliceSegs events allocs hPermDescs hBusAlloc
      (fun a ha => hRamWidthsSmall a.width (hAllocWidths a ha))
      (fun e he => (hEvLocal e he).2.2.1)
  have hRamFieldBal : OfflineRam.ramFieldLedger events finals = 0 := by
    rw [hfnRamEq, hFinalLedgerEq, hSiRamEq] at hBusRam
    exact ramFieldBal_of_busRam hMod _ sliceSegs events finals hPermDescs hBusRam
      (fun f hf => hRamWidthsSmall f.width (hFinalWidths f hf).1)
      (fun e he => (hEvLocal e he).2.2.1)
  have hEventsLen : events.length =
      (extracted.flatMap (·.ramOps)).length + (sliceSegs.map (·.len)).sum := by
    have h1 := hPermDescs.length_eq
    simp only [List.length_map, List.length_append, List.length_flatMap, sliceSegDescs,
      List.length_range] at h1
    simpa only [List.length_flatMap] using h1
  have hAllocLenMod : allocs.length < Aiur.Library.U32.Goldilocks.modulus :=
    lt_of_le_of_lt hAllocLenLe hAllocHeights
  have hRamLenMod : events.length + finals.length < Aiur.Library.U32.Goldilocks.modulus := by
    omega
  have hAllocBal : OfflineRam.allocBalance events allocs :=
    OfflineRam.allocBalance_of_field_ledger hMod hAllocLenMod (by omega) hAllocFieldBal
  have hRamBal : OfflineRam.ramBalance events finals :=
    OfflineRam.ramBalance_of_field_ledger hMod hRamLenMod hRamFieldBal
  have hReplay : ∃ finalState, OfflineRam.replay (fun _ => none) events = some finalState :=
    OfflineRam.goldilocks_ram_replay_sound
      hEventsSorted hEventsBound
      (fun e he => (hEvLocal e he).1)
      (fun e he => (hEvLocal e he).2.1)
      hAllocValid hAllocBal hRamBal
      (fun e he => (hEvLocal e he).2.2.2)
  refine ⟨hOwnBound, hAllocValid, hSliceTabs, hRange48Valid, t,
    ⟨htWf, htRoot, htPerm, htIntervals, htTicksSpec, htTicksPerm, htTicksPw,
     htTicksNd1, htTicksNd2, htFlatNd,
     hEventsSorted, hEventsBound, hAllocBal, hRamBal,
     fun e he => (hEvLocal e he).2.2.2, hReplay⟩,
    fun t' ht' => htUniq t' ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩⟩

/-- Compiled/retuned corollary of `lowerMutSystem_goldilocks_bridge`, starting directly
from `CircuitAirSatisfied` and `circuitLedger` over `lowerMutSystemCompiled`. -/
theorem lowerMutSystemCompiled_goldilocks_bridge
    (callableId : String → Nat) (system : MutSystem GF)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (extDegree : Nat := goldilocksExtDegree)
    (st : MutSystemTraces GF)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup)
    (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (hrootZero : root.tIn = 0)
    (hsat : List.Forall₂ CircuitAirSatisfied
      (lowerMutSystemCompiled callableId system romWidths ramWidths sliceWidths fixedMaps
        logBlowup extDegree)
      st.toList)
    (hbal : (List.zipWith circuitLedger
      (lowerMutSystemCompiled callableId system romWidths ramWidths sliceWidths fixedMaps
        logBlowup extDegree)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0)
    (hspec : ∀ c ∈ system.chips, MutChipCompiledSpec c)
    (hdisc : MutCallableDiscipline callableId system fixedMaps root)
    (hprep : Range16PrepValid st.range16Trace)
    (hRamWidthsNd : ramWidths.Nodup)
    (hRamWidthsSmall : ∀ w ∈ ramWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceInitOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hOwnTotal :
      ((extractSystemMutRows system.chips st.fnTraces).map (·.activeRow.ownTicks)).sum +
        (st.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 44)
    (hSends : 1 + ((extractSystemMutRows system.chips st.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus)
    (hRamFinalsBound :
      ((extractSystemMutRows system.chips st.fnTraces).flatMap (·.ramOps)).length +
        (st.sliceInitTraces.map CircuitTrace.height).sum +
        ((List.zipWith extractRamFinalEntries ramWidths st.ramFinalTraces).flatten).length <
        2 ^ 44)
    (hAllocHeights : (st.allocTraces.map CircuitTrace.height).sum <
      Aiur.Library.U32.Goldilocks.modulus)
    (hRange16Len : (extractSystemRange16Pushes system.chips st.fnTraces).length <
      Aiur.Library.U32.Goldilocks.modulus) :
    let extracted := extractSystemMutRows system.chips st.fnTraces
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
    let allBusRows :=
      extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow
    let rowSrc := busRowRamSource extracted sliceSegs
    let rootBus : Telescoping.CallClaim (MutBusMsg GF) GF :=
      ⟨.fnCall root.msg, root.tIn, root.tOut⟩
    let allocs := (List.zipWith extractAllocEntries ramWidths st.allocTraces).flatten
    let finals := (List.zipWith extractRamFinalEntries ramWidths st.ramFinalTraces).flatten
    (allBusRows.map (·.ownTicks)).sum ≤ 2 ^ 44 ∧
    OfflineRam.AllocTableValid allocs ∧
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (st.sliceInitTraces[i]'(hlen.2.2.2.2.2 ▸ hi)))) ∧
    (∀ i (hi : i < system.chips.length) r (hr : r < (st.fnTraces[i]'(hlen.1 ▸ hi)).height),
      let chip := system.chips[i]
      let w := (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r
      w chip.numVars = 1 → ∀ rc ∈ chip.rangeChecks, rc.Valid w) ∧
    ∃! t : Telescoping.MutTree allBusRows,
      t.WellFormed ∧
      (allBusRows[t.rootIdx]).claim = rootBus ∧
      t.indices.Perm (List.finRange allBusRows.length) ∧
      (∀ i : Fin allBusRows.length, ∃ a b : Nat,
        (allBusRows[i]).claim.tIn = (a : GF) ∧
        (allBusRows[i]).claim.tOut = (b : GF) ∧
        a < b ∧ b ≤ (allBusRows.map (·.ownTicks)).sum) ∧
      (∀ p ∈ Telescoping.treeRamTimestamps t 0,
        p.2 = (p.1 : GF) ∧ 1 ≤ p.1 ∧ p.1 < (allBusRows.map (·.ownTicks)).sum) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Perm
        (allBusRows.flatMap (·.ramTicks)) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Pairwise (· < ·) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Nodup ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Nodup ∧
      (allBusRows.flatMap (·.ramTicks)).Nodup ∧
      let events := treeAllRamEvents rowSrc t 0
      events.Pairwise (fun a b => a.curTs < b.curTs) ∧
      (∀ e ∈ events, e.curTs < 2 ^ 44) ∧
      OfflineRam.allocBalance events allocs ∧
      OfflineRam.ramBalance events finals ∧
      (∀ e ∈ events, OfflineRam.TsRangeBound GF 48 e) ∧
      (∃ finalState, OfflineRam.replay (fun _ => none) events = some finalState) := by
  have hsatUncomp : List.Forall₂ InputAirSatisfied
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList := by
    unfold lowerMutSystemCompiled at hsat
    rw [List.forall₂_map_left_iff] at hsat
    exact hsat.imp fun inp tr h => (compileRetune_airSatisfied_iff inp logBlowup extDegree tr).mp h
  have hbalUncomp : (List.zipWith inputLedger
      (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0 := by
    have hzip : List.zipWith circuitLedger
        (lowerMutSystemCompiled callableId system romWidths ramWidths sliceWidths fixedMaps
          logBlowup extDegree)
        st.toList =
        List.zipWith inputLedger
          (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
          st.toList := by
      unfold lowerMutSystemCompiled
      have hlenEq : st.toList.length =
          (lowerMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps
            logBlowup).length :=
        hsatUncomp.length_eq.symm
      apply List.ext_getElem
      · simp [hlenEq]
      · intro i hi1 hi2
        simp only [List.getElem_zipWith, List.getElem_map]
        exact compileRetune_ledger_eq _ logBlowup extDegree _
    rwa [hzip] at hbal
  exact lowerMutSystem_goldilocks_bridge callableId system romWidths ramWidths sliceWidths
    fixedMaps logBlowup st hlen root hrootZero hsatUncomp hbalUncomp hspec hdisc hprep
    hRamWidthsNd hRamWidthsSmall hSliceWidthsSmall hOpWidthsSmall hSliceInitOpWidthsSmall
    hOwnTotal hSends hRamFinalsBound hAllocHeights hRange16Len

/-! ### 8.4 Concrete Goldilocks Non-Vacuity Witness -/

section NonVacuityWitness

private def nvCallableId : String → Nat := fun _ => 0

private def nvAllocOp : RamOp GF :=
  { kind := .alloc
    width := 1
    address := .var 1
    prevTs := .const 0
    curTs := .add (.var 0) (.const 1)
    oldValue := { type := .field, words := [.const 0] }
    newValue := { type := .field, words := [.const 42] }
    enable := .const 1 }

private def nvReadOp : RamOp GF :=
  { kind := .read
    width := 1
    address := .var 1
    prevTs := .add (.var 0) (.const 1)
    curTs := .add (.var 0) (.const 2)
    oldValue := { type := .field, words := [.var 2] }
    newValue := { type := .field, words := [.var 2] }
    enable := .const 1 }

private def nvTsCheck : TsRangeCheck GF :=
  { curTs := .add (.var 0) (.const 2)
    prevTs := .add (.var 0) (.const 1)
    limbs := [3, 4, 5]
    enable := .const 1 }

private def nvTsConstraint : Constraint GF :=
  ArithExpr.mul (.const 1)
    (.sub (.sub (.sub (.add (.var 0) (.const 2)) (.add (.var 0) (.const 1))) (.const 1))
      (.add (.add (.var 3) (.mul (.const ((2 ^ 16 : Nat) : GF)) (.var 4)))
        (.mul (.const ((2 ^ 32 : Nat) : GF)) (.var 5))))

private def nvChip : MutChip GF :=
  { name := "alloc_read"
    isMutable := true
    inputs := []
    output := { type := .field, words := [.var 2] }
    tIn := some 0
    tOut := some (.add (.var 0) (.const 3))
    numVars := 6
    constraints := [nvTsConstraint]
    sends := []
    memory := []
    ramOps := [nvAllocOp, nvReadOp]
    tsChecks := [nvTsCheck]
    rangeChecks := []
    sliceInits := []
    events := [.ram nvAllocOp, .ram nvReadOp] }

private def nvSystem : MutSystem GF := { chips := [nvChip], noMemoize := false }

private def nvRoot : Telescoping.CallClaim (MutCallPayload GF) GF :=
  ⟨("alloc_read", [], { type := .field, words := [42] }), 0, 3⟩

private def nvFnRow : Nat → GF
  | 0 => 0
  | 1 => 0
  | 2 => 42
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | _ => 0

private def nvFnTrace : CircuitTrace GF :=
  { height := 1
    mainRow := fun _ => nvFnRow
    prepRow := fun _ _ => 0 }

private def nvAllocTrace : CircuitTrace GF :=
  { height := 1
    mainRow := fun _ col => if col = 0 then 1 else 0
    prepRow := fun _ _ => 0 }

private def nvRamFinalTrace : CircuitTrace GF :=
  { height := 1
    mainRow := fun _ col =>
      match col with
      | 0 => 1
      | 1 => 0
      | 2 => 2
      | 3 => 42
      | _ => 0
    prepRow := fun _ _ => 0 }

private def nvRange16Trace : CircuitTrace GF :=
  { height := range16Height
    mainRow := fun r _ => if r = 0 then 3 else 0
    prepRow := fun r _ => (r : GF) }

private def nvTraces : MutSystemTraces GF :=
  { fnTraces := [nvFnTrace]
    tblTraces := []
    romTraces := []
    allocTraces := [nvAllocTrace]
    ramFinalTraces := [nvRamFinalTrace]
    sliceInitTraces := []
    range16Trace := nvRange16Trace }

private theorem nv_spec : ∀ c ∈ nvSystem.chips, MutChipCompiledSpec c := by
  intro c hc
  simp only [nvSystem, List.mem_singleton] at hc
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MutChip.wellFormed, nvChip, nvTsConstraint, nvAllocOp, nvReadOp, nvTsCheck,
      ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, RamOp.inBounds,
      TsRangeCheck.inBounds, MutEvent.inBounds]
  · intro chk hchk
    simp only [nvChip, List.mem_singleton] at hchk
    subst hchk
    exact ⟨3, 4, 5, rfl, by simp [nvChip, nvTsCheck, nvTsConstraint]⟩
  · intro rc hrc; simp [nvChip] at hrc
  · intro a _
    refine ⟨by simp [nvChip], by simp [nvChip], ?_, ?_, by simp [nvChip], by simp [nvChip]⟩
    · intro op hop
      simp only [nvChip, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl <;> simp [nvAllocOp, nvReadOp, Scalar.Circuit.ArithExpr.denote]
    · intro chk hchk
      simp only [nvChip, List.mem_singleton] at hchk
      subst hchk
      simp [nvTsCheck, Scalar.Circuit.ArithExpr.denote]
  · intro a _ op hop _
    simp only [nvChip, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · refine ⟨by simp [nvAllocOp], rfl, by simp [nvAllocOp]⟩
    · refine ⟨fun _ => rfl, rfl, fun _ => ?_⟩
      exact ⟨nvTsCheck, by simp [nvChip],
        by simp [nvTsCheck, Scalar.Circuit.ArithExpr.denote], rfl, rfl⟩
  · intro op hop; simp [nvChip] at hop
  · intro _ a _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [MutChip.toActiveMutRowAssign, nvChip, MutEvent.activeSteps, MutEvent.activeStepsOf,
        nvAllocOp, nvReadOp, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ↓reduceIte,
        List.cons_append, List.nil_append, Telescoping.ActiveMutRow.ValidTiming,
        Telescoping.ValidSteps]
      exact ⟨trivial, by ring, by ring⟩
    · simp [MutChip.toActiveMutRowAssign, nvChip, MutEvent.activeStepsOf,
        nvAllocOp, nvReadOp, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
        Telescoping.ActiveMutRow.mutCalls, Telescoping.MutStep.mutCall?]
    · simp [nvChip, MutEvent.activeRamOpsOf, nvAllocOp, nvReadOp,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    · simp [nvChip, MutEvent.activeSliceInitsOf, nvAllocOp, nvReadOp]

private theorem nv_name_ne_sliceInit (w : Nat) : "alloc_read" ≠ sliceInitChannel w := by
  intro h
  have hhd := congrArg (fun s : String => s.toList.head?) h
  have hsi : (sliceInitChannel w).toList.head? = some '<' := by
    simp [sliceInitChannel, String.toList_append]
    left
    rfl
  rw [hsi] at hhd
  simp at hhd

private theorem nv_disc : MutCallableDiscipline nvCallableId nvSystem [] nvRoot := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ hc₁ _ c₂ hc₂ _ _
    simp only [nvSystem, List.mem_singleton] at hc₁ hc₂
    rw [hc₁, hc₂]
  · intro m hm _ w
    simp only [nvSystem, List.mem_singleton] at hm
    subst hm
    exact nv_name_ne_sliceInit w
  · intro c hc hpure
    simp only [nvSystem, List.mem_singleton] at hc
    subst hc
    simp [nvChip] at hpure
  · intro c hc s hs
    simp only [nvSystem, List.mem_singleton] at hc
    subst hc
    simp [nvChip] at hs
  · intro fm hfm; cases hfm
  · intro c hc s hs
    simp only [nvSystem, List.mem_singleton] at hc
    subst hc
    simp [nvChip] at hs
  · exact ⟨nvChip, by simp [nvSystem], rfl, rfl, by simp [PayloadHasShape, chipInShapes,
      chipOutShape, nvChip, nvRoot]⟩

private theorem nv_lowerFixedTables_nil : lowerFixedTables (F := GF) [] 2 = [] := by
  simp [lowerFixedTables, groupFixedMaps]

private theorem nv_sat :
    List.Forall₂ InputAirSatisfied
      (lowerMutSystem nvCallableId nvSystem [] [1] [] [] 2) nvTraces.toList := by
  have hfnSat : InputAirSatisfied (lowerMutChip nvCallableId false nvChip) nvFnTrace := by
    intro r hr
    have hr0 : r = 0 := by simpa [nvFnTrace] using hr
    subst hr0
    intro e he
    have hfix : nvChip.usesFixedActiveReceive false = true := rfl
    simp only [lowerMutChip, hfix, ↓reduceIte, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    rw [evalExpr_lowerPoly]
    change p.denote nvFnRow = 0
    simp only [MutChip.activate, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨g, _, rfl⟩
    · simp [booleanPoly, Scalar.Circuit.ArithExpr.denote, nvChip, nvFnRow]
    · simp only [nvChip, List.mem_singleton] at hq
      subst hq
      simp only [activatePoly, nvChip, nvTsConstraint, Scalar.Circuit.ArithExpr.denote, nvFnRow]
      ring
    · simp [silentPoly, Scalar.Circuit.ArithExpr.denote, nvChip, nvFnRow]
  have hallocSat : InputAirSatisfied (lowerAllocChip (F := GF) 1) nvAllocTrace := by
    intro r hr
    have hr0 : r = 0 := by simpa [nvAllocTrace] using hr
    subst hr0
    intro e he
    simp only [lowerAllocChip, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [CircuitTrace.evalExpr, AirExpr.eval, nvAllocTrace]
  have hfinalSat : InputAirSatisfied (lowerRamFinalChip (F := GF) 1) nvRamFinalTrace := by
    intro r hr
    have hr0 : r = 0 := by simpa [nvRamFinalTrace] using hr
    subst hr0
    intro e he
    simp only [lowerRamFinalChip, List.mem_singleton] at he
    subst he
    simp [CircuitTrace.evalExpr, AirExpr.eval, nvRamFinalTrace]
  have hr16Sat : InputAirSatisfied (lowerRange16Chip (F := GF)) nvRange16Trace := by
    intro r _ e he
    simp [lowerRange16Chip] at he
  simp only [lowerMutSystem, nv_lowerFixedTables_nil, lowerRomCircuits, nvSystem,
    MutSystemTraces.toList, nvTraces, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append]
  exact List.Forall₂.cons hfnSat
    (List.Forall₂.cons hallocSat
      (List.Forall₂.cons hfinalSat
        (List.Forall₂.cons hr16Sat List.Forall₂.nil)))

private theorem nv_bal :
    (List.zipWith inputLedger
      (lowerMutSystem nvCallableId nvSystem [] [1] [] [] 2) nvTraces.toList).sum +
      Finsupp.single (encodeMutCallClaim nvCallableId nvRoot) (1 : GF) = 0 := by
  have hfnL : inputLedger (lowerMutChip nvCallableId false nvChip) nvFnTrace =
      Finsupp.single [(callTag : GF), (0 : GF), (0 : GF), (3 : GF), (42 : GF)] (-1 : GF) +
      Finsupp.single [(allocTag : GF), (1 : GF), (0 : GF)] (-1 : GF) +
      Finsupp.single [(ramTag : GF), (1 : GF), (0 : GF), (1 : GF), (42 : GF)] (1 : GF) +
      Finsupp.single [(ramTag : GF), (1 : GF), (0 : GF), (1 : GF), (42 : GF)] (-1 : GF) +
      Finsupp.single [(ramTag : GF), (1 : GF), (0 : GF), (2 : GF), (42 : GF)] (1 : GF) +
      Finsupp.single [(range16Tag : GF), (0 : GF)] (1 : GF) +
      Finsupp.single [(range16Tag : GF), (0 : GF)] (1 : GF) +
      Finsupp.single [(range16Tag : GF), (0 : GF)] (1 : GF) := by
    have h01 : (0 : GF) + 1 = 1 := by ring
    have h02 : (0 : GF) + 2 = 2 := by ring
    have h03 : (0 : GF) + 3 = 3 := by ring
    simp only [inputLedger, inputRowLedger, nvFnTrace, List.range_one, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, lowerMutChip, nvChip,
      MutChip.usesFixedActiveReceive, Bool.true_or, ↓reduceIte, MutChip.activate,
      mutChipReceiveArgs, lowerRamOp, lowerTsCheck, activateRamOp, activateTsCheck,
      activatePoly, nvAllocOp, nvReadOp, nvTsCheck, airLookupLedger, AirLookup.pull,
      AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      Scalar.Circuit.ArithExpr.denote, nvFnRow, List.append_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, Nat.cast_zero, Nat.cast_one,
      nvCallableId, sub_zero, sub_self, mul_zero, h01, h02, h03]
    abel
  have hallocL : inputLedger (lowerAllocChip (F := GF) 1) nvAllocTrace =
      Finsupp.single [(allocTag : GF), (1 : GF), (0 : GF)] (1 : GF) := by
    simp [inputLedger, inputRowLedger, nvAllocTrace, lowerAllocChip, airLookupLedger,
      AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval]
  have hfinalL : inputLedger (lowerRamFinalChip (F := GF) 1) nvRamFinalTrace =
      Finsupp.single [(ramTag : GF), (1 : GF), (0 : GF), (2 : GF), (42 : GF)] (-1 : GF) := by
    simp [inputLedger, inputRowLedger, nvRamFinalTrace, lowerRamFinalChip, airLookupLedger,
      AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval]
  have hr16L : inputLedger (lowerRange16Chip (F := GF)) nvRange16Trace =
      Finsupp.single [(range16Tag : GF), (0 : GF)] (-3 : GF) := by
    unfold inputLedger
    have hrange : List.range nvRange16Trace.height =
        0 :: (List.range (range16Height - 1)).map (· + 1) := by
      have hsucc : nvRange16Trace.height = (range16Height - 1) + 1 := by
        simp [nvRange16Trace, range16Height]
      rw [hsucc, List.range_succ_eq_map]
    rw [hrange, List.map_cons, List.sum_cons]
    have htail : (((List.range (range16Height - 1)).map (· + 1)).map
        (inputRowLedger (lowerRange16Chip (F := GF)) nvRange16Trace)).sum = 0 := by
      apply List.sum_eq_zero
      intro L hL
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      simp [inputRowLedger, lowerRange16Chip, airLookupLedger, AirLookup.pull,
        CircuitTrace.evalExpr, AirExpr.eval, nvRange16Trace]
    rw [htail, add_zero]
    simp [inputRowLedger, lowerRange16Chip, airLookupLedger, AirLookup.pull,
      CircuitTrace.evalExpr, AirExpr.eval, nvRange16Trace]
  have hrootEnc : encodeMutCallClaim nvCallableId nvRoot =
      [(callTag : GF), (0 : GF), (0 : GF), (3 : GF), (42 : GF)] := by
    simp [encodeMutCallClaim, nvRoot, nvCallableId]
  have h3r16 : Finsupp.single [(range16Tag : GF), (0 : GF)] (1 : GF) +
      Finsupp.single [(range16Tag : GF), (0 : GF)] (1 : GF) +
      Finsupp.single [(range16Tag : GF), (0 : GF)] (1 : GF) +
      Finsupp.single [(range16Tag : GF), (0 : GF)] (-3 : GF) = 0 := by
    rw [← Finsupp.single_add, ← Finsupp.single_add, ← Finsupp.single_add]
    have h0 : (1 : GF) + 1 + 1 + (-3 : GF) = 0 := by ring
    rw [h0, Finsupp.single_zero]
  simp only [lowerMutSystem, nv_lowerFixedTables_nil, lowerRomCircuits, nvSystem,
    MutSystemTraces.toList, nvTraces, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
    List.sum_nil, add_zero]
  rw [hfnL, hallocL, hfinalL, hr16L, hrootEnc]
  have hclean :
      (Finsupp.single [(callTag : GF), 0, 0, 3, 42] (-1 : GF) +
        Finsupp.single [(allocTag : GF), 1, 0] (-1 : GF) +
        Finsupp.single [(ramTag : GF), 1, 0, 1, 42] (1 : GF) +
        Finsupp.single [(ramTag : GF), 1, 0, 1, 42] (-1 : GF) +
        Finsupp.single [(ramTag : GF), 1, 0, 2, 42] (1 : GF) +
        Finsupp.single [(range16Tag : GF), 0] (1 : GF) +
        Finsupp.single [(range16Tag : GF), 0] (1 : GF) +
        Finsupp.single [(range16Tag : GF), 0] (1 : GF)) +
      (Finsupp.single [(allocTag : GF), 1, 0] (1 : GF) +
        (Finsupp.single [(ramTag : GF), 1, 0, 2, 42] (-1 : GF) +
          Finsupp.single [(range16Tag : GF), 0] (-3 : GF))) +
      Finsupp.single [(callTag : GF), 0, 0, 3, 42] (1 : GF) =
      (Finsupp.single [(range16Tag : GF), 0] (1 : GF) +
        Finsupp.single [(range16Tag : GF), 0] (1 : GF) +
        Finsupp.single [(range16Tag : GF), 0] (1 : GF) +
        Finsupp.single [(range16Tag : GF), 0] (-3 : GF)) := by
    simp only [Finsupp.single_neg]
    abel
  rw [hclean, h3r16]

/-- Non-vacuity witness for `lowerMutSystem_goldilocks_bridge`:
instantiates every hypothesis on a concrete 1-chip Goldilocks mutable system
(`alloc(42)` → `read(p)` → return `42`) with concrete `<ALLOC:1>`, `<RAM_FINAL:1>`,
and `<RANGE16>` traces, applying `lowerMutSystem_goldilocks_bridge` to obtain the
unique 1-node `MutTree` and verified sequential `OfflineRam.replay`. -/
theorem lowerMutSystem_goldilocks_bridge_nonvacuity :
    ∃ (callableId : String → Nat) (system : MutSystem GF)
      (romWidths ramWidths sliceWidths : List Nat) (fixedMaps : List FixedMapMeta)
      (logBlowup : Nat) (st : MutSystemTraces GF)
      (root : Telescoping.CallClaim (MutCallPayload GF) GF),
      let extracted := extractSystemMutRows system.chips st.fnTraces
      let sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
      let allBusRows :=
        extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
        sliceSegs.map sliceSegmentToActiveRow
      let rowSrc := busRowRamSource extracted sliceSegs
      let rootBus : Telescoping.CallClaim (MutBusMsg GF) GF :=
        ⟨.fnCall root.msg, root.tIn, root.tOut⟩
      let allocs := (List.zipWith extractAllocEntries ramWidths st.allocTraces).flatten
      let finals := (List.zipWith extractRamFinalEntries ramWidths st.ramFinalTraces).flatten
      (allBusRows.map (·.ownTicks)).sum ≤ 2 ^ 44 ∧
      OfflineRam.AllocTableValid allocs ∧
      ∃! t : Telescoping.MutTree allBusRows,
        t.WellFormed ∧
        (allBusRows[t.rootIdx]).claim = rootBus ∧
        t.indices.Perm (List.finRange allBusRows.length) ∧
        (∀ i : Fin allBusRows.length, ∃ a b : Nat,
          (allBusRows[i]).claim.tIn = (a : GF) ∧
          (allBusRows[i]).claim.tOut = (b : GF) ∧
          a < b ∧ b ≤ (allBusRows.map (·.ownTicks)).sum) ∧
        (∀ p ∈ Telescoping.treeRamTimestamps t 0,
          p.2 = (p.1 : GF) ∧ 1 ≤ p.1 ∧ p.1 < (allBusRows.map (·.ownTicks)).sum) ∧
        ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Perm
          (allBusRows.flatMap (·.ramTicks)) ∧
        ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Pairwise (· < ·) ∧
        ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Nodup ∧
        ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Nodup ∧
        (allBusRows.flatMap (·.ramTicks)).Nodup ∧
        let events := treeAllRamEvents rowSrc t 0
        events.Pairwise (fun a b => a.curTs < b.curTs) ∧
        (∀ e ∈ events, e.curTs < 2 ^ 44) ∧
        OfflineRam.allocBalance events allocs ∧
        OfflineRam.ramBalance events finals ∧
        (∀ e ∈ events, OfflineRam.TsRangeBound GF 48 e) ∧
        (∃ finalState, OfflineRam.replay (fun _ => none) events = some finalState) := by
  refine ⟨nvCallableId, nvSystem, [], [1], [], [], 2, nvTraces, nvRoot, ?_⟩
  have hlen : nvTraces.LengthsMatch nvSystem [] [1] [] [] 2 := by
    simp [MutSystemTraces.LengthsMatch, nvTraces, nvSystem, nv_lowerFixedTables_nil]
  have hprep : Range16PrepValid nvTraces.range16Trace := ⟨le_rfl, fun _ _ => rfl⟩
  have hMod1 : 1 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; norm_num
  have hMod3 : 3 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; norm_num
  have hown :
      ((extractSystemMutRows nvSystem.chips nvTraces.fnTraces).map (·.activeRow.ownTicks)).sum +
        (nvTraces.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 44 := by
    have hsum :
        ((extractSystemMutRows nvSystem.chips nvTraces.fnTraces).map (·.activeRow.ownTicks)).sum = 3 := by
      simp only [extractSystemMutRows, extractChipMutRows, nvSystem, nvTraces, nvChip, nvFnTrace,
        nvFnRow, MutChip.toActiveMutRowAssign, MutEvent.activeSteps_cons, MutEvent.activeSteps_nil,
        MutEvent.activeStepsOf, nvAllocOp, nvReadOp, ArithExpr.denote,
        Scalar.Circuit.ArithExpr.denote, Telescoping.ActiveMutRow.ownTicks,
        Telescoping.MutStep.isRamTick, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.range_one, List.filterMap_cons,
        List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, ↓reduceIte, List.cons_append, List.nil_append,
        List.filter_cons, List.filter_nil, List.length_cons, List.length_nil]
    rw [hsum]
    simp [nvTraces]
  have hsends : 1 + ((extractSystemMutRows nvSystem.chips nvTraces.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus := by
    have h0 : ((extractSystemMutRows nvSystem.chips nvTraces.fnTraces).flatMap
        (·.activeRow.mutCalls)).length = 0 := by
      simp [extractSystemMutRows, extractChipMutRows, nvSystem, nvTraces, nvChip, nvFnTrace,
        nvFnRow, MutChip.toActiveMutRowAssign, MutEvent.activeStepsOf, nvAllocOp, nvReadOp,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, Telescoping.ActiveMutRow.mutCalls,
        Telescoping.MutStep.mutCall?]
    rw [h0]
    exact hMod1
  have hramFin :
      ((extractSystemMutRows nvSystem.chips nvTraces.fnTraces).flatMap (·.ramOps)).length +
        (nvTraces.sliceInitTraces.map CircuitTrace.height).sum +
        ((List.zipWith extractRamFinalEntries [1] nvTraces.ramFinalTraces).flatten).length <
        2 ^ 44 := by
    have hops : ((extractSystemMutRows nvSystem.chips nvTraces.fnTraces).flatMap
        (·.ramOps)).length = 2 := by
      simp [extractSystemMutRows, extractChipMutRows, nvSystem, nvTraces, nvChip, nvFnTrace,
        nvFnRow, MutEvent.activeRamOpsOf, nvAllocOp, nvReadOp,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    have hfin : ((List.zipWith extractRamFinalEntries [1] nvTraces.ramFinalTraces).flatten).length = 1 := by
      simp [extractRamFinalEntries, nvTraces, nvRamFinalTrace]
    rw [hops, hfin]
    simp [nvTraces]
  have hr16Len : (extractSystemRange16Pushes nvSystem.chips nvTraces.fnTraces).length <
      Aiur.Library.U32.Goldilocks.modulus := by
    have hlen3 : (extractSystemRange16Pushes nvSystem.chips nvTraces.fnTraces).length = 3 := by
      simp [extractSystemRange16Pushes, extractChipRange16Pushes, nvSystem, nvTraces, nvChip,
        nvFnTrace, nvFnRow, nvTsCheck, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    rw [hlen3]
    exact hMod3
  have hbridge := lowerMutSystem_goldilocks_bridge nvCallableId nvSystem [] [1] [] [] 2 nvTraces
    hlen nvRoot rfl nv_sat nv_bal nv_spec nv_disc hprep (by simp) (by simp [hMod1]) (by simp)
    (by
      intro c hc op hop
      simp only [nvSystem, List.mem_singleton] at hc
      subst hc
      simp only [nvChip, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl <;> exact hMod1)
    (by
      intro c hc op hop
      simp only [nvSystem, List.mem_singleton] at hc
      subst hc
      simp [nvChip] at hop)
    hown hsends hramFin
    (by simp [nvTraces, nvAllocTrace, hMod1]) hr16Len
  exact ⟨hbridge.1, hbridge.2.1, hbridge.2.2.2.2⟩

end NonVacuityWitness

end GoldilocksBridge

end TreeWalkAndGoldilocksBridge

end Aiur.Mutable.MultiStark
