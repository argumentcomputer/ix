module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena

@[expose] public section

/-!
# 3-Pass Radix Namespace Scheduler (`IxCK.ConIx.Order`)

Track 2 Multiplier (iv) of `ConIx-KHM` (`con-ix-06-design.md` §2.2):
* Computes dependency-safe 32-bit `(sweep[9b] << 23) | nsGroup[23b]` schedule keys
  for Phase-B tasks while pinning the first `4,096` declarations (`Init.Prelude`)
  at `schedKey = 0` so file order is preserved there.
* Runs a 3-pass 11-bit LSD stable radix sort (`2048` buckets × `3` passes = `33` bits)
  over `.packed .w32` arrays to partition Phase-B tasks into `32`-decl
  namespace-coherent chunks (`TaskPermSoA`).
* Stability preserves strictly ascending `taskDeclLimit` within equal `(sweep, nsGroup)`
  clusters, and per-chunk limit sorting (`sortChunkLimits`) guarantees monotonically
  increasing `taskDeclLimit` inside every `32`-decl chunk for warm cross-decl positive
  `EpochMap` cache hits (`entry.reqLim ≤ task.taskDeclLimit`).
* Pure total `Nat`-fueled definitions: zero `String`, zero `Std.HashMap`, zero `USize`,
  zero `unsafe`/`partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

local instance (priority := high) instBEqU8Order : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32Order : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64Order : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatOrder : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolOrder : BEq Bool := ⟨beqBool⟩

/-! ## Scheduler Constants -/

/-- Declarations below index `4,096` (`Init.Prelude`, basis, `Nat` ops, `Quot`) stay pinned at `schedKey = 0`. -/
def preludePinCutoff : UInt32 := 4096

/-- Target Phase-B namespace-coherent chunk size (`32` declarations per chunk). -/
def orderChunkSize : Nat := 32

/-- 23-bit mask extracting `nsGroup ∈ [0, 2^23 - 1]` from a 32-bit `schedKey`. -/
def nsGroupMask23 : UInt32 := 0x007FFFFF

/-- Maximum 9-bit sweep index (`511`), keeping `(sweep <<< 23) ||| nsGroup` inside `UInt32`. -/
def maxSweep9 : UInt32 := 511

/-- 11-bit radix width (`2048` buckets; 3 passes cover `33 ≥ 32` bits). -/
def radixBits11 : UInt32 := 11
def radixBuckets2048 : Nat := 2048
def radixMask11 : UInt32 := 0x000007FF

/-! ## Pure Byte-Level Namespace Group Derivation (Zero `String`) -/

/-- Check if byte slice `bs[off .. off + len)` starts with a Lean auto-generated
suffix marker (`_`, `eq_`, `match_`, `proof_`). -/
def isGeneratedComponent (bs : Array UInt8) (off len : Nat) : Bool :=
  if Nat.beq len 0 then true
  else
    let b0 := bs.getD off (0 : UInt8)
    -- `_` (0x5F)
    if b0 == (0x5F : UInt8) then true
    -- `eq_` (0x65 0x71 0x5F)
    else if Nat.ble 3 len &&
        b0 == (0x65 : UInt8) &&
        bs.getD (off + 1) (0 : UInt8) == (0x71 : UInt8) &&
        bs.getD (off + 2) (0 : UInt8) == (0x5F : UInt8) then true
    -- `match_` (0x6D 0x61 0x74 0x63 0x68 0x5F)
    else if Nat.ble 6 len &&
        b0 == (0x6D : UInt8) &&
        bs.getD (off + 1) (0 : UInt8) == (0x61 : UInt8) &&
        bs.getD (off + 2) (0 : UInt8) == (0x74 : UInt8) &&
        bs.getD (off + 3) (0 : UInt8) == (0x63 : UInt8) &&
        bs.getD (off + 4) (0 : UInt8) == (0x68 : UInt8) &&
        bs.getD (off + 5) (0 : UInt8) == (0x5F : UInt8) then true
    -- `proof_` (0x70 0x72 0x6F 0x6F 0x66 0x5F)
    else if Nat.ble 6 len &&
        b0 == (0x70 : UInt8) &&
        bs.getD (off + 1) (0 : UInt8) == (0x72 : UInt8) &&
        bs.getD (off + 2) (0 : UInt8) == (0x6F : UInt8) &&
        bs.getD (off + 3) (0 : UInt8) == (0x6F : UInt8) &&
        bs.getD (off + 4) (0 : UInt8) == (0x66 : UInt8) &&
        bs.getD (off + 5) (0 : UInt8) == (0x5F : UInt8) then true
    else false

/-- Fold a 32-bit namespace hash into a strictly non-zero 23-bit group ID `[1, 2^23 - 1]`. -/
@[inline] def hashToNsGroup23 (h : UInt32) : UInt32 :=
  let g := hash32 h &&& nsGroupMask23
  if g == (0 : UInt32) then (1 : UInt32) else g

def hashSliceU8Loop (bs : Array UInt8) (off len : Nat) : Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble len i then acc
    else
      let b := (bs.getD (off + i) (0 : UInt8)).toUInt32
      hashSliceU8Loop bs off len rem (i + 1) (mixHash32 acc b)

/-- Hash the enclosing non-generated namespace of a dot-separated (`0x2E`) ASCII name
slice into a 23-bit `nsGroup ∈ [1, 2^23 - 1]`. -/
def nsGroupOfDottedBytesLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Nat → UInt32 → UInt32 → UInt32
  | 0, _, _, _, prevNs => prevNs
  | rem + 1, cur, segStart, curHash, prevNs =>
    if Nat.ble endPos cur then
      -- Final component reached: parent namespace hash is `prevNs`
      if prevNs == (0 : UInt32) then hashToNsGroup23 curHash else hashToNsGroup23 prevNs
    else
      let b := bs.getD cur (0 : UInt8)
      if b == (0x2E : UInt8) then
        let segLen := cur - segStart
        let nextHash := hashSliceU8Loop bs segStart segLen segLen 0 (mixHash32 curHash (0x2E : UInt32))
        let nextPrev :=
          if isGeneratedComponent bs segStart segLen then prevNs
          else nextHash
        nsGroupOfDottedBytesLoop bs endPos rem (cur + 1) (cur + 1) nextHash nextPrev
      else
        nsGroupOfDottedBytesLoop bs endPos rem (cur + 1) segStart curHash prevNs

def nsGroupOfDottedBytes (bs : Array UInt8) (startPos endPos : Nat) : UInt32 :=
  if Nat.ble endPos startPos then (1 : UInt32)
  else
    let len := endPos - startPos
    nsGroupOfDottedBytesLoop bs endPos (len + 1) startPos startPos (0x13579BDF : UInt32) (0 : UInt32)

/-! ## Dependency-Safe Schedule Key Computation -/

/-- Compute the dependency-safe 32-bit schedule key `(sweep <<< 23) ||| nsGroup`:
* Declarations with `declIdx < 4096` (`preludePinCutoff`) get `schedKey = 0`.
* Otherwise, given `last = maxDepKey` across all `dep ∈ constRefs(declIdx)`:
  `sweep = min 511 ((last >>> 23) + (if (last &&& 0x7FFFFF) > nsGroup then 1 else 0))`.
Guarantees `schedKey ≥ maxDepKey` whenever `last >>> 23 < 511`! -/
@[inline] def computeSchedKey (declIdx nsGroup maxDepKey : UInt32) : UInt32 :=
  if u32Lt declIdx preludePinCutoff then (0 : UInt32)
  else
    let ng := nsGroup &&& nsGroupMask23
    let ng := if ng == (0 : UInt32) then (1 : UInt32) else ng
    let lastSweep := maxDepKey >>> (23 : UInt32)
    let lastNs := maxDepKey &&& nsGroupMask23
    let bump : UInt32 := if u32Lt ng lastNs then (1 : UInt32) else (0 : UInt32)
    let sw := u32Min (lastSweep + bump) maxSweep9
    (sw <<< (23 : UInt32)) ||| ng

/-- Compute maximum `schedKey` over a dependency slice `deps[start .. start + len)`. -/
def maxDepKeySliceLoop (depIds constSchedKeys : Array UInt32) (start len : Nat) :
    Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble len i then acc
    else
      let depCid := (depIds.getD (start + i) (0 : UInt32)) ||| (0 : UInt32)
      let dk := (constSchedKeys.getD depCid.toNat (0 : UInt32)) ||| (0 : UInt32)
      maxDepKeySliceLoop depIds constSchedKeys start len rem (i + 1) (u32Max acc dk)

@[inline] def maxDepKeyOfSlice (depIds constSchedKeys : Array UInt32) (start len : Nat) : UInt32 :=
  maxDepKeySliceLoop depIds constSchedKeys start len len 0 (0 : UInt32)

/-! ## 3-Pass 11-Bit LSD Stable Radix Sort (`.packed .w32`, Zero Allocation Churn) -/

def initIdentityPermLoop : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc => initIdentityPermLoop rem (i + 1) (acc.push (UInt32.ofNat i))

def radixCountLoop (keys src : Array UInt32) (shift : UInt32) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, counts => counts
  | rem + 1, i, counts =>
    if Nat.ble src.size i then counts
    else
      let idx := (src.getD i (0 : UInt32)) ||| (0 : UInt32)
      let k := (keys.getD idx.toNat (0 : UInt32)) ||| (0 : UInt32)
      let b := ((k >>> shift) &&& radixMask11).toNat
      let c := (counts.getD b (0 : UInt32)) ||| (0 : UInt32)
      radixCountLoop keys src shift rem (i + 1) (counts.setIfInBounds b (c + (1 : UInt32)))

def radixPrefixSumLoop : Nat → Nat → UInt32 → Array UInt32 → Array UInt32
  | 0, _, _, offs => offs
  | rem + 1, b, running, offs =>
    if Nat.ble radixBuckets2048 b then offs
    else
      let c := (offs.getD b (0 : UInt32)) ||| (0 : UInt32)
      radixPrefixSumLoop rem (b + 1) (running + c) (offs.setIfInBounds b running)

def radixScatterLoop (keys src : Array UInt32) (shift : UInt32) :
    Nat → Nat → Array UInt32 → Array UInt32 → Array UInt32
  | 0, _, _, dst => dst
  | rem + 1, i, offs, dst =>
    if Nat.ble src.size i then dst
    else
      let idx := (src.getD i (0 : UInt32)) ||| (0 : UInt32)
      let k := (keys.getD idx.toNat (0 : UInt32)) ||| (0 : UInt32)
      let b := ((k >>> shift) &&& radixMask11).toNat
      let pos := (offs.getD b (0 : UInt32)) ||| (0 : UInt32)
      let offs' := offs.setIfInBounds b (pos + (1 : UInt32))
      let dst' := dst.setIfInBounds pos.toNat idx
      radixScatterLoop keys src shift rem (i + 1) offs' dst'

/-- Single 11-bit LSD stable radix pass at bit offset `shift ∈ {0, 11, 22}`. -/
def radixPass11 (keys src dst : Array UInt32) (shift : UInt32) : Array UInt32 :=
  let counts0 := mkFill32 radixBuckets2048 (0 : UInt32)
  let counts1 := radixCountLoop keys src shift src.size 0 counts0
  let offs := radixPrefixSumLoop radixBuckets2048 0 (0 : UInt32) counts1
  radixScatterLoop keys src shift src.size 0 offs dst

/-- 3-pass 11-bit LSD stable radix sort over `keys : Array UInt32` (`keys.size = n`).
Returns permutation `perm : Array UInt32` of `0 .. n - 1` sorted ascending by `keys[perm[i]]`,
breaking ties strictly stably by original index `perm[i]`! -/
def radixSortPerm3Pass (keys : Array UInt32) : Array UInt32 :=
  let n := keys.size
  if Nat.ble n 1 then initIdentityPermLoop n 0 (emptyU32 n)
  else
    let p0 := initIdentityPermLoop n 0 (emptyU32 n)
    let tmp := mkFill32 n (0 : UInt32)
    let p1 := radixPass11 keys p0 tmp (0 : UInt32)
    let p2 := radixPass11 keys p1 p0 (11 : UInt32)
    radixPass11 keys p2 tmp (22 : UInt32)

/-! ## Per-Chunk (`32`-Decl) `taskDeclLimit` Monotonicity Polish -/

/-- Insertion-sort a single `32`-decl chunk `perm[lo .. hi)` by `taskDeclLimit[perm[j]]`
ascending so every worker chunk has monotonically non-decreasing `taskDeclLimit`
(maximizing warm cross-decl `EpochMap` hits where `entry.reqLim ≤ taskDeclLimit`). -/
def chunkInsertStepLoop (limits : Array UInt32) (lo : Nat) (elem lim : UInt32) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, j, perm => perm.setIfInBounds j elem
  | rem + 1, j, perm =>
    if Nat.ble j lo then perm.setIfInBounds j elem
    else
      let prev := (perm.getD (j - 1) (0 : UInt32)) ||| (0 : UInt32)
      let prevLim := (limits.getD prev.toNat (0 : UInt32)) ||| (0 : UInt32)
      if u32Le prevLim lim then perm.setIfInBounds j elem
      else chunkInsertStepLoop limits lo elem lim rem (j - 1) (perm.setIfInBounds j prev)

def sortOneChunkLoop (limits : Array UInt32) (lo hi : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, perm => perm
  | rem + 1, i, perm =>
    if Nat.ble hi i then perm
    else
      let elem := (perm.getD i (0 : UInt32)) ||| (0 : UInt32)
      let lim := (limits.getD elem.toNat (0 : UInt32)) ||| (0 : UInt32)
      let perm' := chunkInsertStepLoop limits lo elem lim (i - lo) i perm
      sortOneChunkLoop limits lo hi rem (i + 1) perm'

def sortAllChunksLoop (limits : Array UInt32) (n chunkSz : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, perm => perm
  | rem + 1, lo, perm =>
    if Nat.ble n lo then perm
    else
      let hi := natMin n (lo + chunkSz)
      let perm' := sortOneChunkLoop limits lo hi (hi - lo) (lo + 1) perm
      sortAllChunksLoop limits n chunkSz rem hi perm'

/-- Polish permutation `perm` so every `32`-decl chunk is sorted by ascending `taskDeclLimit`. -/
def sortChunksByLimit (perm limits : Array UInt32) (chunkSz : Nat := orderChunkSize) :
    Array UInt32 :=
  let cs := if Nat.blt chunkSz 1 then 1 else chunkSz
  let n := perm.size
  let numChunks := (n + cs - 1) / cs
  sortAllChunksLoop limits n cs numChunks 0 perm

/-! ## Reordering `TaskPermSoA` & `ConIxEnv` Integration -/

def gatherU32Loop (src perm : Array UInt32) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble perm.size i then dst
    else
      let oldIdx := ((perm.getD i (0 : UInt32)) ||| (0 : UInt32)).toNat
      let v := (src.getD oldIdx (0 : UInt32)) ||| (0 : UInt32)
      gatherU32Loop src perm rem (i + 1) (dst.push v)

/-- Apply permutation `perm` to all 6 `.packed .w32` columns of `TaskPermSoA`. -/
def permuteTaskSoA (tasks : TaskPermSoA) (perm : Array UInt32) : TaskPermSoA :=
  let n := perm.size
  { taskCid       := gatherU32Loop tasks.taskCid perm n 0 (envEmptyU32 n)
    taskDeclLimit := gatherU32Loop tasks.taskDeclLimit perm n 0 (envEmptyU32 n)
    taskCapsSnap  := gatherU32Loop tasks.taskCapsSnap perm n 0 (envEmptyU32 n)
    taskFlags     := gatherU32Loop tasks.taskFlags perm n 0 (envEmptyU32 n)
    proofByteOff  := gatherU32Loop tasks.proofByteOff perm n 0 (envEmptyU32 n)
    proofByteLen  := gatherU32Loop tasks.proofByteLen perm n 0 (envEmptyU32 n) }

/-- Build per-task schedule keys from `tasks.taskCid`, `tasks.taskDeclLimit`,
`env.consts.maxDepKey`, and per-task `nsGroups`. -/
def buildTaskSchedKeysLoop (env : ConIxEnv) (nsGroups : Array UInt32) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble env.tasks.size i then acc
    else
      let cid := (env.tasks.taskCid.getD i (0 : UInt32)) ||| (0 : UInt32)
      let lim := (env.tasks.taskDeclLimit.getD i (0 : UInt32)) ||| (0 : UInt32)
      let ng := (nsGroups.getD i (1 : UInt32)) ||| (0 : UInt32)
      let depKey := env.consts.maxDepKeyAt cid
      let sk := computeSchedKey lim ng depKey
      buildTaskSchedKeysLoop env nsGroups rem (i + 1) (acc.push sk)

/-- Full 3-pass radix namespace scheduler on `TaskPermSoA`:
1. Computes 32-bit `schedKeys` (`(sweep <<< 23) ||| nsGroup`, `0` for `lim < 4096`).
2. Runs 3-pass 11-bit LSD stable radix sort (`radixSortPerm3Pass`).
3. Polishes each `32`-decl chunk for ascending `taskDeclLimit` monotonicity.
4. Gathers all 6 `TaskPermSoA` columns and returns `(reorderedTasks, perm)`. -/
def scheduleTasks (tasks : TaskPermSoA) (schedKeys : Array UInt32)
    (chunkSz : Nat := orderChunkSize) : TaskPermSoA × Array UInt32 :=
  let perm0 := radixSortPerm3Pass schedKeys
  let perm1 := sortChunksByLimit perm0 tasks.taskDeclLimit chunkSz
  (permuteTaskSoA tasks perm1, perm1)

/-- Schedule all Phase-B tasks of `env` into `32`-decl namespace-coherent chunks,
returning `(env', perm)`. -/
def scheduleEnvTasks (env : ConIxEnv) (taskNsGroups : Array UInt32)
    (chunkSz : Nat := orderChunkSize) : ConIxEnv × Array UInt32 :=
  let n := env.tasks.size
  if Nat.ble n 1 then (env, initIdentityPermLoop n 0 (emptyU32 n))
  else
    let keys := buildTaskSchedKeysLoop env taskNsGroups n 0 (emptyU32 n)
    let (tasks', perm) := scheduleTasks env.tasks keys chunkSz
    ({ env with tasks := tasks' }, perm)

/-! ## Specification Hooks for Track 3 (`IxCK.ConIx.Verify.IngressSound`) -/

/-- Check that `perm` is a bijection on `[0, n)` (pure executable verifier). -/
def checkPermBijectionLoop (perm : Array UInt32) (n : Nat) :
    Nat → Nat → Array UInt8 → Bool
  | 0, _, _ => true
  | rem + 1, i, seen =>
    if Nat.ble n i then true
    else
      let v := ((perm.getD i notFound32) ||| (0 : UInt32)).toNat
      if !Nat.blt v n then false
      else if seen.getD v (0 : UInt8) != (0 : UInt8) then false
      else checkPermBijectionLoop perm n rem (i + 1) (seen.setIfInBounds v (1 : UInt8))

def isPermBijection (perm : Array UInt32) (n : Nat) : Bool :=
  Nat.beq perm.size n &&
  checkPermBijectionLoop perm n n 0 (mkFillU8 n (0 : UInt8))

/-- Check that every `chunkSz`-decl chunk of `tasks` has non-decreasing `taskDeclLimit`. -/
def checkChunkLimitsMonotoneLoop (limits : Array UInt32) (n chunkSz : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble n (i + 1) then true
    else
      let sameChunk := Nat.beq (i / chunkSz) ((i + 1) / chunkSz)
      if sameChunk && !u32Le (limits.getD i (0 : UInt32)) (limits.getD (i + 1) (0 : UInt32)) then
        false
      else
        checkChunkLimitsMonotoneLoop limits n chunkSz rem (i + 1)

def chunkLimitsMonotone (tasks : TaskPermSoA) (chunkSz : Nat := orderChunkSize) : Bool :=
  let cs := if Nat.blt chunkSz 1 then 1 else chunkSz
  checkChunkLimitsMonotoneLoop tasks.taskDeclLimit tasks.size cs tasks.size 0

/-- Pure specification predicate: `perm` is a valid permutation of `[0, n)` and every
reordered task entry equals its original entry at `perm[i]`. -/
def TaskScheduleValid (orig reordered : TaskPermSoA) (perm : Array UInt32) : Prop :=
  isPermBijection perm orig.size = true ∧
  reordered.size = orig.size ∧
  ∀ i : Nat, i < orig.size →
    let src := (perm.getD i (0 : UInt32)).toNat
    reordered.taskCid.getD i 0 = orig.taskCid.getD src 0 ∧
    reordered.taskDeclLimit.getD i 0 = orig.taskDeclLimit.getD src 0 ∧
    reordered.taskCapsSnap.getD i 0 = orig.taskCapsSnap.getD src 0 ∧
    reordered.taskFlags.getD i 0 = orig.taskFlags.getD src 0 ∧
    reordered.proofByteOff.getD i 0 = orig.proofByteOff.getD src 0 ∧
    reordered.proofByteLen.getD i 0 = orig.proofByteLen.getD src 0

end Ix.ConIx
