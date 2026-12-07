import IxCC.X86.Basic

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
  | .branch producer args condition yes no _ =>
      .branch producer args condition (remapBlockId map yes) (remapBlockId map no) .rel32

/-- Strip encoding-only `Reach` annotations from a block. -/
def clearReachBlock (b : Block) : Block :=
  { b with terminator := clearReachTerm b.terminator }

/-- Rewrite every call and terminator target in a block using `map`. -/
def remapBlock (map : Array Nat) (b : Block) : Block :=
  { instructions := b.instructions.map (remapInstr map)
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
  Array.ofFn (fun i : Fin n => i.val)

/-- Compose two block remappings (`m₂ ∘ m₁`). -/
def composeMap (m₁ m₂ : Array Nat) : Array Nat :=
  m₁.map fun idx => m₂[idx]?.getD idx

/-- Single bottom-up deduplication pass: collapses structurally identical blocks
(ignoring encoding-only `Reach`) into their first occurrence, compacts block IDs,
and rewrites all control-flow targets accordingly. -/
def shareStep (p : Program) : Program × Array Nat :=
  let (_seen, unique, stepMap) :=
    p.blocks.foldl (init := (({} : Std.HashMap Block Nat), (#[] : Array Block), (#[] : Array Nat)))
      fun (seen, unique, stepMap) b =>
        let key := clearReachBlock b
        match seen[key]? with
        | some canonical => (seen, unique, stepMap.push canonical)
        | none =>
            let idx := unique.size
            (seen.insert key idx, unique.push key, stepMap.push idx)
  let remapped := unique.map (remapBlock stepMap)
  ({ blocks := remapped, entry := remapBlockId stepMap p.entry }, stepMap)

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
  dst.instructions == src.instructions.map (remapInstr map) &&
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
