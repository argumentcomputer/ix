import IxCCAiur.Compression.StarkWire

/-!
# Block-bounded BLAKE3 block loop

`StarkWire.blake3HashBlocksFuel` nests one executor frame per 64-byte block, and each frame holds
the registers of an inlined `blake3Compress`, so a long stream sets the executor's register stack.
`blake3HashBlocksBlk` runs the same loop in blocks of `1024` compressions: the inner loop
`blake3HashBlocksStep` nests at most `1024` deep and hands its state back, and the outer driver
recurses on that state with one small frame per block of `1024`.

When the outer fuel runs out, the driver runs the remaining fuel through `blake3HashBlocksStep`
in one piece, which is the original loop. `blake3HashBlocksFuel_eq_blk` states the two loops agree
on every input, so it can stand in for `blake3HashBlocksFuel` as a compile equation. Neither
definition refers to `blake3HashBlocksFuel`, so that substitution does not recurse.
-/

open scoped Ix.Circuit
open StarkWire

namespace Blake3BlocksBlk

/-- The state of the block loop after a bounded run: finished with a layer stack, or the
arguments for the next call. -/
inductive HashStep where
  | done (layer : LayerStack)
  | more (input : ByteList) (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32)
      (layer : LayerStack)

/-- At most `k` iterations of the `blake3HashBlocksFuel` body. -/
@[circuit_noinline]
def blake3HashBlocksStep (keyCv : Digest32) (baseFlag : UInt32) :
    Nat → ByteList → Nat → UInt32 → UInt32 → Digest32 → LayerStack → HashStep
  | 0, input, blockNo, ctrLo, ctrHi, cv, layer => .more input blockNo ctrLo ctrHi cv layer
  | k + 1, input, blockNo, ctrLo, ctrHi, cv, layer =>
    let taken := takeBlock64 input
    let empty := match taken.rest with | .nil => 1 | .cons _ _ => 0
    let at15 := if blockNo == 15 then 1 else 0
    let startFlag := if blockNo == 0 then 1 else 0
    let endFlag := if empty == 1 || at15 == 1 then 2 else 0
    let isChunk0 := if ctrLo.toNat == 0 && ctrHi.toNat == 0 then 1 else 0
    let rootFlag := if empty == 1 && isChunk0 == 1 then 8 else 0
    let flags := u32AddFast baseFlag (u32OfNatMod (startFlag + endFlag + rootFlag))
    let digest := blake3Compress cv taken.block ctrLo ctrHi (u32OfNatMod taken.len) flags
    if empty == 1 then
      .done (.push layer digest)
    else if at15 == 1 then
      let nextLo := u32AddFast ctrLo (u32Lit 1)
      let nextHi := if nextLo.toNat == 0 then u32AddFast ctrHi (u32Lit 1) else ctrHi
      blake3HashBlocksStep keyCv baseFlag k taken.rest 0 nextLo nextHi keyCv (.push layer digest)
    else
      blake3HashBlocksStep keyCv baseFlag k taken.rest (blockNo + 1) ctrLo ctrHi digest layer
termination_by structural k => k

/-- The layer stack a bounded run leaves: its result, or, with the fuel spent, the stack it had
reached (what `blake3HashBlocksFuel` returns at fuel `0`). -/
@[circuit_noinline]
def HashStep.finish : HashStep → LayerStack
  | .done layer => layer
  | .more _ _ _ _ _ layer => layer

/-- `blake3HashBlocksFuel` in blocks of `bs` iterations. The first argument bounds the number of
blocks; the second is the fuel of `blake3HashBlocksFuel`. The block size is a parameter rather
than a literal so the equation lemmas never unfold `blake3HashBlocksStep` at a closed numeral. -/
@[circuit_noinline]
def blake3HashBlocksBlk (keyCv : Digest32) (baseFlag : UInt32) (bs : Nat) :
    Nat → Nat → ByteList → Nat → UInt32 → UInt32 → Digest32 → LayerStack → LayerStack
  | 0, fuel, input, blockNo, ctrLo, ctrHi, cv, layer =>
    (blake3HashBlocksStep keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer).finish
  | g + 1, fuel, input, blockNo, ctrLo, ctrHi, cv, layer =>
    if fuel ≤ bs then
      (blake3HashBlocksStep keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer).finish
    else
      match blake3HashBlocksStep keyCv baseFlag bs input blockNo ctrLo ctrHi cv layer with
      | .done layer' => layer'
      | .more input' blockNo' ctrLo' ctrHi' cv' layer' =>
        blake3HashBlocksBlk keyCv baseFlag bs g (fuel - bs) input' blockNo' ctrLo' ctrHi' cv' layer'
termination_by structural g => g

/-- `k` iterations of the loop followed by the rest of the fuel. -/
theorem blake3HashBlocksFuel_split (keyCv : Digest32) (baseFlag : UInt32) :
    ∀ (k f : Nat) (input : ByteList) (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32)
      (layer : LayerStack),
      blake3HashBlocksFuel keyCv baseFlag (k + f) input blockNo ctrLo ctrHi cv layer =
        match blake3HashBlocksStep keyCv baseFlag k input blockNo ctrLo ctrHi cv layer with
        | .done layer' => layer'
        | .more input' blockNo' ctrLo' ctrHi' cv' layer' =>
          blake3HashBlocksFuel keyCv baseFlag f input' blockNo' ctrLo' ctrHi' cv' layer'
  | 0, f, input, blockNo, ctrLo, ctrHi, cv, layer => by
    simp only [Nat.zero_add, blake3HashBlocksStep]
  | k + 1, f, input, blockNo, ctrLo, ctrHi, cv, layer => by
    rw [show k + 1 + f = (k + f) + 1 by omega, blake3HashBlocksFuel, blake3HashBlocksStep]
    dsimp only
    cases hrest : (takeBlock64 input).rest with
    | nil => simp
    | cons b r =>
      by_cases hb : blockNo = 15
      · simp [hb, blake3HashBlocksFuel_split keyCv baseFlag k f]
      · simp [hb, blake3HashBlocksFuel_split keyCv baseFlag k f]

theorem blake3HashBlocksFuel_eq_step (keyCv : Digest32) (baseFlag : UInt32) (fuel : Nat)
    (input : ByteList) (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32) (layer : LayerStack) :
    blake3HashBlocksFuel keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer =
      (blake3HashBlocksStep keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer).finish := by
  rw [← Nat.add_zero fuel, blake3HashBlocksFuel_split keyCv baseFlag fuel 0, Nat.add_zero]
  cases blake3HashBlocksStep keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer <;>
    simp [HashStep.finish, blake3HashBlocksFuel]

theorem blake3HashBlocksBlk_eq (keyCv : Digest32) (baseFlag : UInt32) (bs g : Nat) :
    ∀ (fuel : Nat) (input : ByteList) (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32)
      (layer : LayerStack),
      blake3HashBlocksBlk keyCv baseFlag bs g fuel input blockNo ctrLo ctrHi cv layer =
        blake3HashBlocksFuel keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer := by
  induction g with
  | zero =>
    intro fuel input blockNo ctrLo ctrHi cv layer
    rw [blake3HashBlocksBlk.eq_1]
    exact (blake3HashBlocksFuel_eq_step keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer).symm
  | succ g ih =>
    intro fuel input blockNo ctrLo ctrHi cv layer
    rw [blake3HashBlocksBlk.eq_2]
    by_cases h : fuel ≤ bs
    · simp only [h, ↓reduceIte]
      exact (blake3HashBlocksFuel_eq_step keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer).symm
    · simp only [h, ↓reduceIte]
      have hf : fuel = bs + (fuel - bs) := by omega
      conv => rhs; rw [hf]
      rw [blake3HashBlocksFuel_split keyCv baseFlag bs (fuel - bs)]
      generalize blake3HashBlocksStep keyCv baseFlag bs input blockNo ctrLo ctrHi cv layer = s
      cases s with
      | done layer' => rfl
      | more input' blockNo' ctrLo' ctrHi' cv' layer' => exact ih _ _ _ _ _ _ _

/-- The compile equation: `2^24` blocks of `1024` compressions cover any stream of up to `2^40`
bytes before the driver falls back to the unblocked loop. -/
theorem blake3HashBlocksFuel_eq_blk (keyCv : Digest32) (baseFlag : UInt32) (fuel : Nat)
    (input : ByteList) (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32) (layer : LayerStack) :
    blake3HashBlocksFuel keyCv baseFlag fuel input blockNo ctrLo ctrHi cv layer =
      blake3HashBlocksBlk keyCv baseFlag 1024 16777216 fuel input blockNo ctrLo ctrHi cv layer :=
  (blake3HashBlocksBlk_eq keyCv baseFlag _ _ _ _ _ _ _ _ _).symm

end Blake3BlocksBlk
