import IxCC.X86.Basic
import IxCC.Src.NatMap

/-!
# Certified Bottom-Up Block Sharing & Tail-Merging (`IxCC.X86.BlockSharing`)

Deduplicates structurally identical basic blocks (identical cold/fail exits,
shared epilogue + `ret` / `tailCall` blocks, and cascading identical predecessors)
via iterated bottom-up fixpoint interning over `X86.Program`.

The hash table (`Std.HashMap Block Nat`) is strictly an untrusted emission aid:
every shared program is validated by the tiny, hash-free graph-homomorphism
checker `checkSharing p q map`, whose machine-level bisimulation soundness is
proved in `IxCC.X86.Proof.BackendSharing` (`sharing_run`, `sharing_end`,
`sharing_ends`). No correctness theorem assumes an injective hash or a correct
cache.
-/

set_option autoImplicit false

namespace IxCC.X86

deriving instance Hashable for GPR, XMM, IndexReg, Width, MulWidth, Scale, MemAddr,
  FrameSize, StackSlot, MoveSource, AluSource, AluOp, Condition, Compare,
  Intrinsic, Mnemonic, OpEn, Op, Arg, Instr, Reach, Terminator, Block

instance : LawfulHashable Block where
  hash_eq _ _ h := congrArg hash (beq_iff_eq.mp h)

namespace BlockSharing

/-! ## Incremental Block-Interning Emitter State -/

structure State where
  blocks : Array Block := #[]
  known : Std.HashMap Block BlockId := {}
  sharing : Bool := true

abbrev Emit := StateT State (Except String)

def emit (instructions : List Instr) (terminator : Terminator) : Emit BlockId := do
  let state ← get
  let block : Block := ⟨instructions.toArray, terminator⟩
  if state.sharing then
    if let some entry := state.known[block]? then return entry
  if state.blocks.size + 1 >= UInt32.size then throw "scalar target exceeds the block-address range"
  let entry := UInt32.ofNat state.blocks.size
  set { state with
    blocks := state.blocks.push block
    known := if state.sharing then state.known.insert block entry else state.known }
  return entry

/-! ## Whole-Program Iterated Tail-Merging & Certified Checking -/

/-- Apply a block-index remapping array `map` to a `BlockId`. -/
def remapBlockId (map : Array Nat) (t : BlockId) : BlockId :=
  UInt32.ofNat (map[t.toNat]?.getD t.toNat)

/-- Rewrite call targets in an instruction using `map`. -/
def remapInstr (map : Array Nat) : Instr → Instr
  | .call t => .call (remapBlockId map t)
  | i => i

/-- Strip encoding-only branch `Reach` annotations so structurally identical
blocks match regardless of fall-through placement. -/
def clearReachTerm : Terminator → Terminator
  | .branch producer args condition yes no _ => .branch producer args condition yes no .rel32
  | t => t

/-- Rewrite terminator block targets using `map` (normalizing branch `Reach` to `.rel32`). -/
def remapTerm (map : Array Nat) : Terminator → Terminator
  | .jump t => .jump (remapBlockId map t)
  | .tailCall t => .tailCall (remapBlockId map t)
  | .ret => .ret
  | .externBlob k => .externBlob k
  | .branch producer args condition yes no _ =>
      .branch producer args condition (remapBlockId map yes) (remapBlockId map no) .rel32

/-- Strip encoding-only `Reach` annotations from a block. -/
def clearReachBlock (b : Block) : Block :=
  { b with terminator := clearReachTerm b.terminator }

/-- Rewrite every call and terminator target in a block using `map`. -/
def remapBlock (map : Array Nat) (b : Block) : Block :=
  { instructions := (b.instructions.toList.map (remapInstr map)).toArray
    terminator := remapTerm map b.terminator }

/-- Restore `.fall` annotations on branches whose false target is the immediately
following block (`i + 1`), preserving zero-byte fall-through encoding. -/
def markFallthrough (p : Program) : Program :=
  let blocks := p.blocks.toList.zipIdx.map fun (b, i) =>
    match b.terminator with
    | .branch producer args condition yes no _ =>
        let reach : Reach := if no.toNat == i + 1 then .fall else .rel32
        { b with terminator := .branch producer args condition yes no reach }
    | _ => b
  { p with blocks := blocks.toArray }

/-- Identity remapping `[0, 1, ..., n - 1]`. -/
def idMap (n : Nat) : Array Nat :=
  (List.range n).toArray

/-- Compose two block remappings (`m₂ ∘ m₁`). -/
def composeMap (m₁ m₂ : Array Nat) : Array Nat :=
  (m₁.toList.map fun idx => m₂[idx]?.getD idx).toArray

private def findBucket : List (Block × Nat) → Block → Option Nat
  | [], _ => none
  | (b, idx) :: rest, key =>
      if b == key then some idx else findBucket rest key

/-- The bucket of a block in `shareStepLoop`'s table, from its instruction count and its
terminator's kind and targets: blocks equal after `clearReachBlock` share a bucket, which is
all the deduplication needs (`findBucket` compares blocks). Structural, unlike `hash`, whose
derived instances go through the opaque `mixHash` and do not reduce in the kernel. -/
def bucketOf (b : Block) : Nat :=
  let t := match b.terminator with
    | .jump t => 1 + 4 * t.toNat
    | .tailCall t => 2 + 4 * t.toNat
    | .ret => 3
    | .externBlob k => 5 + 4 * k.tag
    | .branch _ _ _ yes no _ => 4 * (yes.toNat + 4099 * no.toNat)
  (b.instructions.size + 97 * t) % 4096

private def shareStepLoop (bs : List Block)
    (seen : IxCC.Src.NatMap (List (Block × Nat)))
    (uniqueRev : List Block) (uniqueCount : Nat) (mapRev : List Nat) :
    List Block × List Nat :=
  match bs with
  | [] => (uniqueRev.reverse, mapRev.reverse)
  | b :: rest =>
      let key := clearReachBlock b
      let h := bucketOf key
      let bucket := (seen.get? h).getD []
      match findBucket bucket key with
      | some canonical =>
          shareStepLoop rest seen uniqueRev uniqueCount (canonical :: mapRev)
      | none =>
          let seen' := IxCC.Src.NatMap.setF 13 seen h (some ((key, uniqueCount) :: bucket))
          shareStepLoop rest seen' (key :: uniqueRev) (uniqueCount + 1) (uniqueCount :: mapRev)

/-- Single bottom-up deduplication pass: collapses structurally identical blocks
(ignoring encoding-only `Reach`) into their first occurrence, compacts block IDs,
and rewrites all control-flow targets accordingly. Uses only structural list
recursion and a bounded-depth `Src.NatMap` bucket table (D17 kernel-evaluable). -/
def shareStep (p : Program) : Program × Array Nat :=
  let (unique, stepMapList) := shareStepLoop p.blocks.toList .leaf [] 0 []
  let stepMap := stepMapList.toArray
  let remapped := (unique.map (remapBlock stepMap)).toArray
  ({ blocks := remapped, entry := remapBlockId stepMap p.entry }, stepMap)

private def remapBlockFast (map : Array Nat) (b : Block) : Block :=
  { instructions := b.instructions.map (remapInstr map)
    terminator := remapTerm map b.terminator }

private def shareStepFastAux (bs : Array Block) (i : Nat) :
    Nat → Std.HashMap Block Nat → Array Block → Array Nat → Array Block × Array Nat
  | 0, _, unique, stepMap => (unique, stepMap)
  | rem + 1, seen, unique, stepMap =>
      if h : i < bs.size then
        let key := clearReachBlock bs[i]
        match seen[key]? with
        | some canonical =>
            shareStepFastAux bs (i + 1) rem seen unique (stepMap.push canonical)
        | none =>
            let idx := unique.size
            let seen' := seen.insert key idx
            shareStepFastAux bs (i + 1) rem seen' (unique.push key) (stepMap.push idx)
      else (unique, stepMap)

/-- Fast compiled twin of `shareStep` using `Std.HashMap Block Nat` and pre-sized arrays
(`shareStep_csimp`). -/
def shareStepFast (p : Program) : Program × Array Nat :=
  let n := p.blocks.size
  let (unique, stepMap) :=
    shareStepFastAux p.blocks 0 n (Std.HashMap.emptyWithCapacity n)
      (Array.mkEmpty n) (Array.mkEmpty n)
  let remapped := unique.map (remapBlockFast stepMap)
  ({ blocks := remapped, entry := remapBlockId stepMap p.entry }, stepMap)

private theorem remapBlockFast_eq (map : Array Nat) (b : Block) :
    remapBlockFast map b = remapBlock map b := by
  simp only [remapBlockFast, remapBlock]
  congr 1
  apply Array.ext'
  simp [Array.toList_map]

private theorem natMap_get?_setF {α : Type} :
    ∀ (fuel : Nat) (m : IxCC.Src.NatMap α) (k k' : Nat) (x : Option α),
      k < 2 ^ fuel →
      (IxCC.Src.NatMap.setF fuel m k x).get? k' = if k' = k then x else m.get? k'
  | 0, m, k, k', x, hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      cases m with
      | leaf =>
        unfold IxCC.Src.NatMap.setF IxCC.Src.NatMap.parts IxCC.Src.NatMap.get?
        by_cases h0 : k' = 0
        · subst h0; simp
        · simp only [beq_iff_eq, h0, ↓reduceIte]
          split <;> rfl
      | node v z o =>
        unfold IxCC.Src.NatMap.setF IxCC.Src.NatMap.parts IxCC.Src.NatMap.get?
        by_cases h0 : k' = 0
        · subst h0; simp
        · simp only [beq_iff_eq, h0, ↓reduceIte]
  | fuel + 1, m, k, k', x, hk => by
      by_cases hk0 : k = 0
      · subst hk0
        cases m with
        | leaf =>
          unfold IxCC.Src.NatMap.setF IxCC.Src.NatMap.parts IxCC.Src.NatMap.get?
          by_cases h0 : k' = 0
          · subst h0; simp
          · simp only [beq_iff_eq, h0, ↓reduceIte]
            split <;> rfl
        | node v z o =>
          unfold IxCC.Src.NatMap.setF IxCC.Src.NatMap.parts IxCC.Src.NatMap.get?
          by_cases h0 : k' = 0
          · subst h0; simp
          · simp only [beq_iff_eq, h0, ↓reduceIte]
      · have hhalf : k / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        cases m with
        | leaf =>
          rw [IxCC.Src.NatMap.setF_succ_eq]
          simp only [IxCC.Src.NatMap.parts, beq_iff_eq, hk0, ↓reduceIte]
          by_cases heven : k % 2 = 0
          · simp only [heven, ↓reduceIte, IxCC.Src.NatMap.get?_node_eq, IxCC.Src.NatMap.get?]
            by_cases hk'0 : k' = 0
            · subst hk'0; simp [Ne.symm hk0]
            · simp only [beq_iff_eq, hk'0, ↓reduceIte]
              by_cases heven' : k' % 2 = 0
              · simp only [heven', ↓reduceIte]
                rw [natMap_get?_setF fuel .leaf (k / 2) (k' / 2) x hhalf]
                have hiff : (k' / 2 = k / 2) ↔ (k' = k) := by omega
                by_cases hEq : k' = k
                · simp [hEq]
                · have hdiv : k' / 2 ≠ k / 2 := fun h => hEq (hiff.mp h)
                  simp [hEq, hdiv, IxCC.Src.NatMap.get?]
              · have hne : k' ≠ k := by omega
                simp [heven', hne]
          · simp only [heven, ↓reduceIte, IxCC.Src.NatMap.get?_node_eq, IxCC.Src.NatMap.get?]
            by_cases hk'0 : k' = 0
            · subst hk'0; simp [Ne.symm hk0]
            · simp only [beq_iff_eq, hk'0, ↓reduceIte]
              by_cases heven' : k' % 2 = 0
              · have hne : k' ≠ k := by omega
                simp [heven', hne]
              · simp only [heven', ↓reduceIte]
                rw [natMap_get?_setF fuel .leaf (k / 2) (k' / 2) x hhalf]
                have hiff : (k' / 2 = k / 2) ↔ (k' = k) := by omega
                by_cases hEq : k' = k
                · simp [hEq]
                · have hdiv : k' / 2 ≠ k / 2 := fun h => hEq (hiff.mp h)
                  simp [hEq, hdiv, IxCC.Src.NatMap.get?]
        | node v z o =>
          rw [IxCC.Src.NatMap.setF_succ_eq]
          simp only [IxCC.Src.NatMap.parts, beq_iff_eq, hk0, ↓reduceIte]
          by_cases heven : k % 2 = 0
          · simp only [heven, ↓reduceIte, IxCC.Src.NatMap.get?_node_eq]
            by_cases hk'0 : k' = 0
            · subst hk'0; simp [Ne.symm hk0]
            · simp only [beq_iff_eq, hk'0, ↓reduceIte]
              by_cases heven' : k' % 2 = 0
              · simp only [heven', ↓reduceIte]
                rw [natMap_get?_setF fuel z (k / 2) (k' / 2) x hhalf]
                have hiff : (k' / 2 = k / 2) ↔ (k' = k) := by omega
                by_cases hEq : k' = k
                · simp [hEq]
                · have hdiv : k' / 2 ≠ k / 2 := fun h => hEq (hiff.mp h)
                  simp [hEq, hdiv]
              · have hne : k' ≠ k := by omega
                simp [heven', hne]
          · simp only [heven, ↓reduceIte, IxCC.Src.NatMap.get?_node_eq]
            by_cases hk'0 : k' = 0
            · subst hk'0; simp [Ne.symm hk0]
            · simp only [beq_iff_eq, hk'0, ↓reduceIte]
              by_cases heven' : k' % 2 = 0
              · have hne : k' ≠ k := by omega
                simp [heven', hne]
              · simp only [heven', ↓reduceIte]
                rw [natMap_get?_setF fuel o (k / 2) (k' / 2) x hhalf]
                have hiff : (k' / 2 = k / 2) ↔ (k' = k) := by omega
                by_cases hEq : k' = k
                · simp [hEq]
                · have hdiv : k' / 2 ≠ k / 2 := fun h => hEq (hiff.mp h)
                  simp [hEq, hdiv]

private theorem bucketOf_lt (b : Block) : bucketOf b < 2 ^ 13 := by
  unfold bucketOf
  dsimp only
  exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

private def MapsAgree (seenSlow : IxCC.Src.NatMap (List (Block × Nat)))
    (seenFast : Std.HashMap Block Nat) : Prop :=
  ∀ k : Block, findBucket ((seenSlow.get? (bucketOf k)).getD []) k = seenFast[k]?

private theorem mapsAgree_insert {seenSlow : IxCC.Src.NatMap (List (Block × Nat))}
    {seenFast : Std.HashMap Block Nat} (hagree : MapsAgree seenSlow seenFast)
    (key : Block) (idx : Nat) :
    MapsAgree
      (IxCC.Src.NatMap.setF 13 seenSlow (bucketOf key)
        (some ((key, idx) :: (seenSlow.get? (bucketOf key)).getD [])))
      (seenFast.insert key idx) := by
  intro k
  rw [natMap_get?_setF 13 seenSlow (bucketOf key) (bucketOf k) _ (bucketOf_lt key)]
  by_cases hEq : k = key
  · subst hEq
    simp [findBucket]
  · have hne : (key == k) = false := beq_false_of_ne (Ne.symm hEq)
    rw [Std.HashMap.getElem?_insert, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hbk : bucketOf k = bucketOf key
    · simp only [hbk, ↓reduceIte, Option.getD_some, findBucket, hne, Bool.false_eq_true]
      rw [← hbk]
      exact hagree k
    · simp only [hbk, ↓reduceIte]
      exact hagree k

private theorem shareStepFastAux_eq (bs : Array Block) :
    ∀ (rem i : Nat) (seenSlow : IxCC.Src.NatMap (List (Block × Nat)))
      (seenFast : Std.HashMap Block Nat) (unique : Array Block) (stepMap : Array Nat),
      i + rem = bs.size →
      MapsAgree seenSlow seenFast →
      let slow := shareStepLoop (bs.toList.drop i) seenSlow unique.toList.reverse unique.size
        stepMap.toList.reverse
      let fast := shareStepFastAux bs i rem seenFast unique stepMap
      fast.1.toList = slow.1 ∧ fast.2.toList = slow.2
  | 0, i, seenSlow, seenFast, unique, stepMap, hlen, _ => by
      have hi : bs.toList.length ≤ i := by simp; omega
      simp [List.drop_eq_nil_of_le hi, shareStepLoop, shareStepFastAux]
  | rem + 1, i, seenSlow, seenFast, unique, stepMap, hlen, hagree => by
      have hlt : i < bs.size := by omega
      have hdrop : bs.toList.drop i = bs[i] :: bs.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        rfl
      simp only [hdrop, shareStepLoop, shareStepFastAux, hlt, ↓reduceDIte]
      have hlook := hagree (clearReachBlock bs[i])
      rw [hlook]
      cases hget : seenFast[clearReachBlock bs[i]]? with
      | some canonical =>
        have ih := shareStepFastAux_eq bs rem (i + 1) seenSlow seenFast unique
          (stepMap.push canonical) (by omega) hagree
        simpa [Array.toList_push, List.reverse_append] using ih
      | none =>
        have hagree' := mapsAgree_insert hagree (clearReachBlock bs[i]) unique.size
        have ih := shareStepFastAux_eq bs rem (i + 1)
          (IxCC.Src.NatMap.setF 13 seenSlow (bucketOf (clearReachBlock bs[i]))
            (some ((clearReachBlock bs[i], unique.size) ::
              (seenSlow.get? (bucketOf (clearReachBlock bs[i]))).getD [])))
          (seenFast.insert (clearReachBlock bs[i]) unique.size)
          (unique.push (clearReachBlock bs[i])) (stepMap.push unique.size)
          (by omega) hagree'
        simpa [Array.toList_push, Array.size_push, List.reverse_append] using ih

theorem shareStep_eq_fast (p : Program) : shareStep p = shareStepFast p := by
  unfold shareStep shareStepFast
  have hagree0 : MapsAgree .leaf (Std.HashMap.emptyWithCapacity p.blocks.size) := by
    intro k
    simp [IxCC.Src.NatMap.get?, findBucket]
  have h := shareStepFastAux_eq p.blocks p.blocks.size 0 .leaf
    (Std.HashMap.emptyWithCapacity p.blocks.size)
    (Array.mkEmpty p.blocks.size) (Array.mkEmpty p.blocks.size) (by omega) hagree0
  simp only [List.drop_zero] at h
  have hmkB : (Array.mkEmpty p.blocks.size : Array Block).toList = [] := rfl
  have hmkBsz : (Array.mkEmpty p.blocks.size : Array Block).size = 0 := rfl
  have hmkN : (Array.mkEmpty p.blocks.size : Array Nat).toList = [] := rfl
  rw [hmkB, hmkBsz, hmkN] at h
  simp only [List.reverse_nil] at h
  rcases h with ⟨hu, hm⟩
  have hmap : (shareStepFastAux p.blocks 0 p.blocks.size
      (Std.HashMap.emptyWithCapacity p.blocks.size)
      (Array.mkEmpty p.blocks.size) (Array.mkEmpty p.blocks.size)).2 =
      (shareStepLoop p.blocks.toList .leaf [] 0 []).2.toArray := by
    apply Array.ext'
    simpa using hm
  have hremapped :
      ((shareStepLoop p.blocks.toList .leaf [] 0 []).1.map
        (remapBlock (shareStepLoop p.blocks.toList .leaf [] 0 []).2.toArray)).toArray =
      (shareStepFastAux p.blocks 0 p.blocks.size
        (Std.HashMap.emptyWithCapacity p.blocks.size)
        (Array.mkEmpty p.blocks.size) (Array.mkEmpty p.blocks.size)).1.map
        (remapBlockFast (shareStepFastAux p.blocks 0 p.blocks.size
          (Std.HashMap.emptyWithCapacity p.blocks.size)
          (Array.mkEmpty p.blocks.size) (Array.mkEmpty p.blocks.size)).2) := by
    apply Array.ext'
    rw [Array.toList_map, hu, hmap]
    exact List.map_congr_left fun b _ => (remapBlockFast_eq _ b).symm
  dsimp only
  rw [hremapped, ← hmap]

/-- Compiled code runs the `Std.HashMap`- and `Array`-backed `shareStepFast` in place of
`shareStep`. -/
@[csimp] theorem shareStep_csimp : @shareStep = @shareStepFast :=
  funext shareStep_eq_fast

/-- Run up to `rounds` bottom-up sharing passes until fixpoint (cascading tail-merging
from terminal epilogue/fail blocks upward to identical predecessors), then mark
fall-through branches. -/
def shareLoop : Nat → Program → Array Nat → Program × Array Nat
  | 0, cur, acc => (markFallthrough cur, acc)
  | fuel + 1, cur, acc =>
      let (next, stepMap) := shareStep cur
      if next.blocks.size == cur.blocks.size then
        (markFallthrough cur, acc)
      else
        shareLoop fuel next (composeMap acc stepMap)

/-- Bottom-up fixpoint block sharing / tail-merging over a typed `X86.Program`.
Returns the compact program and the many-to-one block remapping from `p` to `q`. -/
def shareProgram (p : Program) (rounds : Nat := 8) : Program × Array Nat :=
  shareLoop rounds p (idMap p.blocks.size)

/-- Check that `dst` is the exact `map`-remapped image of `src` modulo `Reach`. -/
def blockMatches (map : Array Nat) (src dst : Block) : Bool :=
  dst.instructions.toList == src.instructions.toList.map (remapInstr map) &&
    clearReachTerm dst.terminator == remapTerm map src.terminator

/-- **Trusted hash-free certificate checker** for block sharing / tail-merging:
verifies that `map` is a total graph homomorphism from `p` to `q` preserving the
entry block, all instruction streams (with remapped call targets), and all
terminators (with remapped targets, modulo encoding-only `Reach`). -/
def checkSharing (p q : Program) (map : Array Nat) : Bool :=
  decide (map.size = p.blocks.size) &&
  decide (q.blocks.size < UInt32.size) &&
  decide (p.entry.toNat < map.size) &&
  (q.entry == remapBlockId map p.entry) &&
  (List.range p.blocks.size).all fun i =>
    match p.blocks[i]?, map[i]? with
    | some src, some j =>
        match q.blocks[j]? with
        | some dst => decide (j < q.blocks.size) && blockMatches map src dst
        | none => false
    | _, _ => false

/-- Run `shareProgram` and verify the result with `checkSharing`, returning `some (q, map)`
only when the certificate check succeeds. -/
def shareProgramChecked (p : Program) (rounds : Nat := 8) : Option (Program × Array Nat) :=
  let (q, map) := shareProgram p rounds
  if checkSharing p q map then some (q, map) else none

/-- Run `shareProgram` and fall back to the identity program if `checkSharing` rejects. -/
def shareProgramSafe (p : Program) (rounds : Nat := 8) : Program × Array Nat :=
  match shareProgramChecked p rounds with
  | some res => res
  | none => (p, idMap p.blocks.size)

/-- Update exported symbol entry blocks through a sharing remapping `map`. -/
def remapExports (map : Array Nat) (exports : List (String × BlockId)) : List (String × BlockId) :=
  exports.map fun (sym, blk) => (sym, remapBlockId map blk)

end BlockSharing

end IxCC.X86
