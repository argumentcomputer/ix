import IxCC.Xv.XlSemantics

/-!
# Frame layouts

Stacking turns each Xl function into typed x86 with one `rsp`-relative
frame. Seen from a body instruction (after the prologue's `sub rsp, size`):

```text
[rsp, rsp + 8·outArgs)          outgoing stack arguments (outArg i at rsp + 8i)
[8·outArgs, size)               slots and callee-saved saves, 8-byte cells
[rsp + size]                    the return address
[rsp + size + 8 + 8i]           incoming stack argument inArg i
```

The layout is certificate data (D17): an untrusted oracle
(`FrameLayout.produce`) proposes it and `FrameLayout.check`, on the recheck
path, validates it against facts computed from the function (`Func.facts`):
every slot has a cell, cells are 8-aligned, in bounds and in strictly
increasing order (so pairwise distinct), the saved registers are exactly the callee-saved registers the
allocation writes (as in Cranelift, `machinst/vcode.rs:668-710`), a
function that calls keeps `rsp` 16-aligned at its calls, and the frame is
small enough for disp32 offsets and a non-wrapping stack check. Frameless
functions (size 0) have no cells, no outgoing arguments and no calls.

Everything here is in kernel-evaluable style (D17): lists, folds and
structural recursion. -/

namespace IxCC.Xv.Stacking

open IxCC.Lir (FunId Label)

/-! ## Convention constants -/

/-- The internal callee-saved registers an allocation may write (`rbx`, `rbp`,
`r12`, `r13`, `r14`). The context register `r15` is never written, so it is
never saved. -/
def calleeSaved : List X86.GPR := [.rbx, .rbp, .r12, .r13, .r14]

theorem mem_calleeSaved_rbp : X86.GPR.rbp ∈ calleeSaved := by decide

/-- Bytes below a checked frame that code without its own check may use: a
frameless leaf's return address, or a small leaf's frame with it.
A callee skips the prologue check exactly when it makes no call and its
frame plus return address fit in the slack. -/
def slack : Nat := 64

/-- The largest frame plus slack. Far below 2^31, so every frame offset is a
disp32 field, and the prologue's `lea` cannot wrap while the driver keeps
`stackLimit ≥ maxFrame + slack`. -/
def maxFrame : Nat := 2 ^ 20

/-! ## Facts about an Xl function -/

/-- What the frame of an Xl function must hold, read off its locations. -/
structure Facts where
  /-- One more than the largest slot index (0: no slots). -/
  slots : Nat := 0
  /-- One more than the largest outgoing-argument cell index. -/
  outArgs : Nat := 0
  /-- One more than the largest incoming-argument cell index read. -/
  inArgsUsed : Nat := 0
  /-- Incoming stack arguments: parameters past the seven argument registers. -/
  inArgs : Nat := 0
  /-- Whether the function makes a call (a tail call does not count). -/
  calls : Bool := false
  /-- Registers the function defines, in first-definition order. -/
  writes : List X86.GPR := []
  deriving DecidableEq, Repr, Inhabited

namespace Facts

/-- Record a location the function names. -/
def noteLoc (a : Facts) : Loc → Facts
  | .reg _ => a
  | .slot i => { a with slots := max a.slots (i + 1) }
  | .outArg i => { a with outArgs := max a.outArgs (i + 1) }
  | .inArg i => { a with inArgsUsed := max a.inArgsUsed (i + 1) }

/-- Record a location the function defines. -/
def noteDef (a : Facts) : Loc → Facts
  | .reg r => if a.writes.contains r then a else { a with writes := a.writes ++ [r] }
  | l => a.noteLoc l

def inst (a : Facts) (i : Inst Loc) : Facts :=
  let a := i.uses.foldl noteLoc a
  let a := i.defs.foldl noteDef a
  match i with
  | .call .. => { a with calls := true }
  | _ => a

def term (a : Facts) (t : Term Loc) : Facts :=
  let a := (t.uses ++ t.edgeUses).foldl noteLoc a
  t.defs.foldl noteDef a

def block (a : Facts) (b : Block Loc) : Facts :=
  let a := b.params.foldl noteDef a
  (b.body.toList.foldl inst a).term b.term

end Facts

/-- The facts of a function: every block, with its parameter count. -/
def _root_.IxCC.Xv.Func.facts (f : Func Loc) : Facts :=
  f.blocks.toList.foldl Facts.block { inArgs := f.params.length - Xl.nArgRegs }

/-- The callee-saved registers a function writes, in `calleeSaved` order:
exactly the registers its frame must save. -/
def saves (a : Facts) : List X86.GPR := calleeSaved.filter a.writes.contains

/-! ## Layouts -/

/-- A frame layout. Offsets are from `rsp` after the prologue. -/
structure FrameLayout where
  /-- Bytes from `rsp` to the return address (`sub rsp, size`); 0 is frameless. -/
  size : Nat
  /-- The cell of each Xl slot, by slot index. -/
  slotOff : List Nat
  /-- The cell of each saved callee-saved register. -/
  saveOff : List (X86.GPR × Nat)
  /-- Outgoing-argument cells at `[rsp, rsp + 8·outArgs)`. -/
  outArgs : Nat
  deriving DecidableEq, Repr, Inhabited

namespace FrameLayout

/-- Every 8-byte cell of the layout: slots, then saves. -/
def cells (l : FrameLayout) : List Nat := l.slotOff ++ l.saveOff.map Prod.snd

/-- The registers the layout saves. -/
def saved (l : FrameLayout) : List X86.GPR := l.saveOff.map Prod.fst

/-- A cell is 8-aligned and lies between the outgoing arguments and the
return address. -/
def cellOk (l : FrameLayout) (o : Nat) : Bool :=
  o % 8 == 0 && decide (8 * l.outArgs ≤ o) && decide (o + 8 ≤ l.size)

/-- Offsets in strictly increasing order: a loop, linear in the list. A
frame may hold 2^17 cells, too many for a pairwise distinctness test; the
oracle's cells are in increasing order, which implies distinct
(`ascending_nodup`). -/
def ascending : List Nat → Bool
  | a :: b :: rest => decide (a < b) && ascending (b :: rest)
  | _ => true

theorem ascending_cons {a : Nat} {s : List Nat} (h : ascending (a :: s) = true) :
    ascending s = true ∧ ∀ y ∈ s, a < y := by
  induction s generalizing a with
  | nil => simp [ascending]
  | cons b rest ih =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hrest⟩ := h
    obtain ⟨-, hb⟩ := ih hrest
    refine ⟨hrest, fun y hy => ?_⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hab
    · exact Nat.lt_trans hab (hb y hy)

theorem ascending_nodup : ∀ {s : List Nat}, ascending s = true → s.Nodup
  | [], _ => List.nodup_nil
  | a :: s, h => by
    obtain ⟨hs, ha⟩ := ascending_cons h
    exact List.nodup_cons.2 ⟨fun m => Nat.lt_irrefl a (ha a m), ascending_nodup hs⟩

/-- Round a multiple-of-8 byte count up so `(size + 8) % 16 == 0` (keeping `rsp`
16-byte aligned after the 8-byte return address is pushed). -/
def align16_8 (raw : Nat) : Nat :=
  if (raw + 8) % 16 == 0 then raw else raw + 8

/-- The exact minimal frame size required by `a`: `0` when frameless (no
outgoing arguments, slots, callee-saved registers, or calls), otherwise
`align16_8 (8 * (a.outArgs + a.slots + (saves a).length))`. -/
def expectedSize (a : Facts) : Nat :=
  let raw := 8 * (a.outArgs + a.slots + (saves a).length)
  if raw == 0 && !a.calls then 0 else align16_8 raw

/-- The recheck-path validator of a proposed layout. Requires the exact minimal
frame size (`expectedSize a`) and exact outgoing-argument count (`a.outArgs`),
preventing a dishonest producer from inflating leaf frames to exhaust stack
budgets on honest hashes (`FE-5`). -/
def check (a : Facts) (l : FrameLayout) : Bool :=
  decide (l.size + slack ≤ maxFrame) &&
  l.slotOff.length == a.slots &&
  decide (l.saveOff.length ≤ (saves a).length) &&
  l.outArgs == a.outArgs &&
  l.size == expectedSize a &&
  decide (8 * l.outArgs ≤ l.size) &&
  (!a.calls || l.size != 0) &&
  (l.size == 0 || (l.size + 8) % 16 == 0) &&
  l.saved.all (saves a).contains &&
  (saves a).all l.saved.contains &&
  decide l.saved.Nodup &&
  l.cells.all l.cellOk &&
  decide (8 * l.cells.length ≤ l.size) &&
  ascending l.cells

/-- The untrusted oracle: outgoing arguments at the bottom, then the slots
in index order, then the saves, rounded up so that `rsp` is 16-aligned at a
call. A function with no cells and no call is frameless. -/
def produce (a : Facts) : FrameLayout :=
  let base := 8 * a.outArgs
  let slotOff := (List.range a.slots).map fun i => base + 8 * i
  let size := expectedSize a
  let saveBase := base + 8 * a.slots
  let saveOff := (saves a).zipIdx.map fun (r, j) => (r, saveBase + 8 * j)
  { size, slotOff, saveOff, outArgs := a.outArgs }

/-- `produce` always chooses `expectedSize a`. -/
theorem produce_size_eq (a : Facts) : (produce a).size = expectedSize a := rfl

/-- Whether the saved registers fill the entire frame (`size = 8·k` with `k > 0`,
no slots, outgoing arguments, or alignment padding), allowing pure `push`/`pop`
prologues and epilogues with zero `sub`/`add rsp` and zero stack-engine sync uops. -/
def topSaves (l : FrameLayout) : Bool :=
  !l.saveOff.isEmpty &&
  l.size == 8 * l.saveOff.length &&
  l.saveOff.zipIdx.all fun ((_, o), j) => o == 8 * j

theorem topSaves_spec {l : FrameLayout} (h : l.topSaves = true) :
    l.saveOff ≠ [] ∧ 8 * l.saveOff.length ≤ l.size ∧
      ∀ i p, l.saveOff[i]? = some p → p.2 = l.size - 8 * l.saveOff.length + 8 * i := by
  simp only [topSaves, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hne, hsize⟩, hall⟩ := h
  refine ⟨hne, by omega, fun i p hi => ?_⟩
  have hmem : (p, i) ∈ l.saveOff.zipIdx := by
    rw [List.mem_iff_getElem?]
    exact ⟨i, by simp [List.getElem?_zipIdx, hi]⟩
  have ho := hall (p, i) hmem
  dsimp only at ho
  rw [hsize]
  omega

/-- Whether the prologue checks the stack: a frame with a call, or one too
big for the caller's slack. Frameless functions never check. -/
def checked (a : Facts) (l : FrameLayout) : Bool :=
  l.size != 0 && (a.calls || decide (slack < l.size + 8))

/-! ## What `check` guarantees -/

/-- The properties `check` establishes (disjoint, aligned, in bounds,
saves exact), with the coverage, alignment and size facts stacking uses. -/
structure Sound (a : Facts) (l : FrameLayout) : Prop where
  covers : l.slotOff.length = a.slots
  outArgs : a.outArgs ≤ l.outArgs
  outArgsFit : 8 * l.outArgs ≤ l.size
  aligned : ∀ o ∈ l.cells, o % 8 = 0
  inBounds : ∀ o ∈ l.cells, 8 * l.outArgs ≤ o ∧ o + 8 ≤ l.size
  distinct : l.cells.Nodup
  savesDistinct : l.saved.Nodup
  savesExact : ∀ r, r ∈ l.saved ↔ r ∈ saves a
  calls : a.calls = true → l.size ≠ 0
  aligned16 : l.size ≠ 0 → (l.size + 8) % 16 = 0
  bounded : l.size + slack ≤ maxFrame

theorem check_sound {a : Facts} {l : FrameLayout} (h : l.check a = true) : l.Sound a := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bounded, covers⟩, _⟩, outArgsEq⟩, _sizeEq⟩, fit⟩, calls⟩, aligned16⟩, sub⟩,
    sup⟩, savesDistinct⟩, cells⟩, _⟩, distinct⟩ := h
  refine ⟨covers, Nat.le_of_eq outArgsEq.symm, fit, ?_, ?_, ascending_nodup distinct, savesDistinct,
    ?_, ?_, ?_, bounded⟩
  · intro o member
    have ok := cells o member
    simp only [cellOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    exact ok.1.1
  · intro o member
    have ok := cells o member
    simp only [cellOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    exact ⟨ok.1.2, ok.2⟩
  · intro r
    constructor
    · intro member
      simpa using sub r member
    · intro member
      simpa using sup r member
  · intro called
    rcases calls with notCalled | nonzero
    · simp [called] at notCalled
    · exact nonzero
  · intro nonzero
    rcases aligned16 with zero | aligned
    · exact absurd zero nonzero
    · exact aligned

/-- `check` pins both `l.outArgs` and `l.size` to the exact minimal values
computed from `a` (`FE-5` anti-bloat guarantee). -/
theorem check_exact {a : Facts} {l : FrameLayout} (h : l.check a = true) :
    l.outArgs = a.outArgs ∧ l.size = expectedSize a := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2⟩

/-- Distinct cells of a sound layout do not overlap: their offsets are
distinct multiples of 8. -/
theorem Sound.separated {a : Facts} {l : FrameLayout} (sound : l.Sound a) {o₁ o₂ : Nat}
    (m₁ : o₁ ∈ l.cells) (m₂ : o₂ ∈ l.cells) (different : o₁ ≠ o₂) : o₁ + 8 ≤ o₂ ∨ o₂ + 8 ≤ o₁ := by
  have a₁ := sound.aligned o₁ m₁
  have a₂ := sound.aligned o₂ m₂
  omega

/-- A frameless layout has no cells, no outgoing arguments, no saves and no
calls (frameless ↔ size 0 with no calls, slots or saves). -/
theorem Sound.frameless {a : Facts} {l : FrameLayout} (sound : l.Sound a) (zero : l.size = 0) :
    a.slots = 0 ∧ l.outArgs = 0 ∧ a.outArgs = 0 ∧ saves a = [] ∧ a.calls = false := by
  have noCells : l.cells = [] := by
    cases cells : l.cells with
    | nil => rfl
    | cons o rest =>
        have bound := (sound.inBounds o (by simp [cells])).2
        omega
  have noSlots : l.slotOff = [] := by
    simp only [cells, List.append_eq_nil_iff] at noCells
    exact noCells.1
  have noSaved : l.saved = [] := by
    simp only [cells, List.append_eq_nil_iff, List.map_eq_nil_iff] at noCells
    simp [saved, noCells.2]
  have outZero : l.outArgs = 0 := by
    have := sound.outArgsFit
    omega
  refine ⟨?_, outZero, ?_, ?_, ?_⟩
  · have := sound.covers
    simp [noSlots] at this
    omega
  · have := sound.outArgs
    omega
  · cases savesList : saves a with
    | nil => rfl
    | cons r rest =>
        have := (sound.savesExact r).2 (by simp [savesList])
        simp [noSaved] at this
  · cases called : a.calls with
    | false => rfl
    | true => exact absurd zero (sound.calls called)

/-- The empty (frameless) layout: size 0, no slots, no saves, no outgoing arguments. -/
def empty : FrameLayout :=
  { size := 0, slotOff := [], saveOff := [], outArgs := 0 }

theorem empty_sound : empty.Sound {} := by
  refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, ?_, ?_, List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, ?_⟩
  · intro o ho; simp [empty, cells] at ho
  · intro o ho; simp [empty, cells] at ho
  · intro r; simp [empty, saved, saves]
  · intro h; cases h
  · intro h; exact absurd rfl h
  · decide

end FrameLayout

/-! ## Entry-prefix shrink-wrapping -/

/-- Whether a single block can execute before the function prologue (frameless):
no stack cells (slots, outgoing or incoming args), no calls, no writes to any
saved register, and (when the prologue checks the stack) no writes to `r11`. -/
def blockFrameless (chk : Bool) (l : FrameLayout) (b : Block Loc) : Bool :=
  let bf := Facts.block {} b
  bf.slots == 0 && bf.outArgs == 0 && bf.inArgsUsed == 0 && !bf.calls &&
    bf.writes.all (!l.saved.contains ·) && (!chk || !bf.writes.contains .r11)

/-- Whether a terminator is a fast-path exit that benefits from skipping the prologue. -/
def isFastExit : Term Loc → Bool
  | .ret _ | .tail .. => true
  | _ => false

/-- A shrink-wrapping plan for a framed function (`l.size ≠ 0`, `a.inArgs = 0`):
- `preLabels`: distinct labels `< f.blocks.size`, headed by `0`, each frameless-safe.
- `targets`: distinct labels `< f.blocks.size`, disjoint from `preLabels`,
  covering every successor of a block in `preLabels` that lies outside `preLabels`. -/
structure ShrinkPlan where
  preLabels : List Label
  targets : List Label
  deriving DecidableEq, Repr, Inhabited

/-- Kernel-evaluable validity check for a shrink-wrapping plan. -/
def ShrinkPlan.valid (f : Func Loc) (l : FrameLayout) (a : Facts) (p : ShrinkPlan) : Bool :=
  let chk := FrameLayout.checked a l
  l.size != 0 &&
  a.inArgs == 0 &&
  p.preLabels.head? == some 0 &&
  decide p.preLabels.Nodup &&
  decide p.targets.Nodup &&
  p.preLabels.all (fun L =>
    match f.blocks[L]? with
    | some b =>
        blockFrameless chk l b &&
        b.term.succs.all (fun s => p.preLabels.contains s || p.targets.contains s)
    | none => false) &&
  p.targets.all (fun t => decide (t < f.blocks.size) && !p.preLabels.contains t) &&
  p.preLabels.any (fun L => match f.blocks[L]? with | some b => isFastExit b.term | none => false)

/-- Maximum pre-prologue blocks considered for shrink-wrapping. -/
def maxShrinkPre : Nat := 96

/-- Maximum distinct crossing targets (prologue bridges) for shrink-wrapping. -/
def maxShrinkTargets : Nat := 16

/-- Maximum pre-prologue blocks also targeted by framed blocks (the only blocks
duplicated in the laid-out code). -/
def maxShrinkDup : Nat := 16

/-- Breadth-first exploration of frameless-safe blocks starting from `queue`. -/
def shrinkExplore (f : Func Loc) (chk : Bool) (l : FrameLayout) :
    Nat → List Label → List Label → List Label → Option (List Label × List Label)
  | _, [], preRev, tgtRev => some (preRev.reverse, tgtRev.reverse)
  | 0, _ :: _, _, _ => none
  | fuel + 1, L :: rest, preRev, tgtRev =>
      if preRev.contains L || tgtRev.contains L then
        shrinkExplore f chk l fuel rest preRev tgtRev
      else
        match f.blocks[L]? with
        | none => none
        | some b =>
            if blockFrameless chk l b then
              shrinkExplore f chk l fuel (rest ++ b.term.succs) (L :: preRev) tgtRev
            else
              shrinkExplore f chk l fuel rest preRev (L :: tgtRev)

/-- Compute a validated shrink-wrapping plan for `(f, l, a)`, or `none` if
not applicable. -/
def ShrinkPlan.compute (f : Func Loc) (l : FrameLayout) (a : Facts) : Option ShrinkPlan :=
  let chk := FrameLayout.checked a l
  if l.size == 0 || a.inArgs != 0 || f.blocks.size ≤ 1 then none
  else
    match shrinkExplore f chk l (3 * maxShrinkPre + maxShrinkTargets + 4) [0] [] [] with
    | none => none
    | some (preLabels, targets) =>
        if preLabels.length ≤ maxShrinkPre && targets.length ≤ maxShrinkTargets then
          let plan : ShrinkPlan := { preLabels, targets }
          let dupTargets := f.blocks.toList.zipIdx.foldl (init := ([] : List Label)) fun acc (b, lbl) =>
            if preLabels.contains lbl then acc
            else b.term.succs.foldl (fun acc' t =>
              if preLabels.contains t && !acc'.contains t then t :: acc' else acc') acc
          if dupTargets.length ≤ maxShrinkDup && plan.valid f l a then some plan else none
        else none

theorem ShrinkPlan.compute_valid {f : Func Loc} {l : FrameLayout} {a : Facts} {plan : ShrinkPlan}
    (h : ShrinkPlan.compute f l a = some plan) : plan.valid f l a = true := by
  unfold ShrinkPlan.compute at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq] at h
          subst h
          exact (Bool.and_eq_true _ _ ▸ hc).2
        · cases h
      · cases h

/-- Properties guaranteed by a validated shrink-wrapping plan. -/
structure ShrinkPlan.Spec (f : Func Loc) (l : FrameLayout) (a : Facts) (p : ShrinkPlan) : Prop where
  sizeNe : l.size ≠ 0
  inArgsZero : a.inArgs = 0
  headZero : p.preLabels.head? = some 0
  preNodup : p.preLabels.Nodup
  tgtNodup : p.targets.Nodup
  preBlocks : ∀ L ∈ p.preLabels, ∃ b, f.blocks[L]? = some b ∧
    blockFrameless (FrameLayout.checked a l) l b = true ∧
    ∀ s ∈ b.term.succs, s ∈ p.preLabels ∨ s ∈ p.targets
  tgtValid : ∀ t ∈ p.targets, t < f.blocks.size ∧ t ∉ p.preLabels

theorem ShrinkPlan.valid_spec {f : Func Loc} {l : FrameLayout} {a : Facts} {p : ShrinkPlan}
    (h : p.valid f l a = true) : p.Spec f l a := by
  simp only [valid, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hsz, hin⟩, hhead⟩, hpreNd⟩, htgtNd⟩, hpre⟩, htgt⟩, _⟩ := h
  refine ⟨hsz, hin, hhead, hpreNd, htgtNd, ?_, ?_⟩
  · intro L hL
    have := hpre L hL
    cases hb : f.blocks[L]? with
    | none => simp [hb] at this
    | some b =>
      simp only [hb, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at this
      refine ⟨b, rfl, this.1, fun s hs => ?_⟩
      rcases this.2 s hs with h1 | h2
      · exact .inl (List.contains_iff_mem.1 h1)
      · exact .inr (List.contains_iff_mem.1 h2)
  · intro t ht
    have := htgt t ht
    exact ⟨this.1, fun hm => by rw [List.contains_iff_mem.2 hm] at this; exact Bool.noConfusion this.2⟩

end IxCC.Xv.Stacking
