module

public import Ix.Ixon
public import IxCK.Kernel.Ixon.Reader
public import IxCK.Kernel.Ixon.Prelude

/-!
# An Ixon environment's check order (executable; not a statement)

The order the certified Ixon entry checks a whole environment's records in:
primary records (a projection replaced by its owner) in dependency order, an
iterative depth-first postorder over table references and the extra edges
(the `Nat` operations' certificate ground, `groundEdges`, and the literal
edges), with a given prefix first (the prelude's owners). Moved verbatim
from the environment-check harness (`Benchmarks.Kernel.CheckIxeStep`, which
re-exports these names) for the resource validator's adapter (step 10),
which submits a whole environment in the order `wholeEnv` gives. Nothing here
is trusted: a wrong order is a decline at the entry, never an acceptance.
-/

public section
@[expose] section

namespace Ixon.CheckOrder

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader

abbrev RecordStore := Std.HashMap Address Ixon.Constant

def owner (address : Address) (source : Ixon.Constant) : Address :=
  match source.info with
  | .dPrj p => p.block
  | .iPrj p => p.block
  | .rPrj p => p.block
  | .cPrj p => p.block
  | _ => address

/-- Tight byte comparison starting at byte `start` (zero `Range`/`Ordering`
allocation). When `a` and `b` agree on bytes `[0, start)`, agrees identically
with `a.cmpBytes b == .lt`. -/
def addrLtFrom (start : Nat) (a b : @& Address) : Bool :=
  let x := a.hash
  let y := b.hash
  go x y start (Nat.min x.size y.size)
where
  go (x y : @& ByteArray) (i n : Nat) : Bool :=
    if _ : i < n then
      let xi := x[i]!
      let yi := y[i]!
      if xi < yi then true
      else if yi < xi then false
      else go x y (i + 1) n
    else
      x.size < y.size
  termination_by n - i

def rangesOf (step hi lo : Nat) : List (Nat × Nat) :=
  if lo < hi then
    let nxt := Nat.min hi (lo + step + 1)
    (lo, nxt) :: rangesOf step hi nxt
  else []
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem take_append_drop_take {α : Type} (l : List α) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) = (l.drop lo).take (hi - lo) := by
  have hmid : l.drop mid = (l.drop lo).drop (mid - lo) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hmid]
  have hadd : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hadd, List.take_add]

private theorem rangesOf_flatten {α : Type} (l : List α) (step hi lo : Nat) :
    ((rangesOf step hi lo).map fun (a, b) => (l.drop a).take (b - a)).flatten =
      (l.drop lo).take (hi - lo) := by
  unfold rangesOf
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.map_cons, List.flatten_cons]
    rw [rangesOf_flatten l step hi (Nat.min hi (lo + step + 1))]
    exact take_append_drop_take l (Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩) (Nat.min_le_left _ _)
  · simp only [h, ↓reduceIte, List.map_nil, List.flatten_nil]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

def mapRangeAcc {α : Type} (f : Nat → α) (lo hi : Nat) (acc : Array α) : Array α :=
  if lo < hi then
    mapRangeAcc f (lo + 1) hi (acc.push (f lo))
  else acc
termination_by hi - lo

private theorem mapRangeAcc_toList {α : Type} (f : Nat → α) (lo hi : Nat) (acc : Array α) :
    (mapRangeAcc f lo hi acc).toList =
      acc.toList ++ ((List.range (hi - lo)).map fun d => f (lo + d)) := by
  unfold mapRangeAcc
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte]
    rw [mapRangeAcc_toList f (lo + 1) hi (acc.push (f lo))]
    have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
    rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Array.toList_push, List.append_assoc, List.singleton_append, Function.comp_def,
      Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro d _
    congr 1; omega
  · simp only [h, ↓reduceIte]
    have h0 : hi - lo = 0 := by omega
    simp [h0]
termination_by hi - lo

private theorem drop_take_range_map {α : Type} (f : Nat → α) (n lo hi : Nat)
    (hhi : hi ≤ n) :
    (((List.range n).map f).drop lo).take (hi - lo) =
      (List.range (hi - lo)).map fun d => f (lo + d) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

private theorem foldl_append_array_toList {α : Type} :
    ∀ (xs : List (Array α)) (acc : Array α),
      (xs.foldl (fun a b => a ++ b) acc).toList = acc.toList ++ (xs.map Array.toList).flatten
  | [], acc => by simp
  | x :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
    rw [foldl_append_array_toList rest (acc ++ x), Array.toList_append, List.append_assoc]

private theorem task_spawn_get {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem rangesOf_hi_le (step n : Nat) :
    ∀ lo, lo ≤ n → ∀ p ∈ rangesOf step n lo, p.2 ≤ n := by
  intro lo hlo p hp
  unfold rangesOf at hp
  by_cases h : lo < n
  · simp only [h, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact Nat.min_le_left _ _
    · exact rangesOf_hi_le step n (Nat.min n (lo + step + 1)) (Nat.min_le_left _ _) p hrest
  · simp [h] at hp
termination_by lo => n - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

def mapRangeChunks {α : Type} (workers : Nat) (minChunk : Nat) (n : Nat) (f : Nat → α) :
    Array α :=
  if workers ≤ 1 || n ≤ minChunk then
    mapRangeAcc f 0 n (Array.emptyWithCapacity n)
  else
    let chunk := Nat.max minChunk ((n + workers - 1) / workers)
    let tasks := (rangesOf (chunk - 1) n 0).map fun (lo, hi) =>
      Task.spawn fun _ => mapRangeAcc f lo hi (Array.emptyWithCapacity (hi - lo))
    tasks.foldl (fun acc t => acc ++ t.get) (Array.emptyWithCapacity n)

private theorem mapRangeChunks_eq {α : Type} (workers : Nat) (minChunk : Nat) (n : Nat)
    (f : Nat → α) :
    mapRangeChunks workers minChunk n f = mapRangeAcc f 0 n (Array.emptyWithCapacity n) := by
  unfold mapRangeChunks
  split
  · rfl
  · dsimp only
    apply Array.ext'
    have hfold : ∀ (ts : List (Task (Array α))) (acc : Array α),
        ts.foldl (fun a t => a ++ t.get) acc = (ts.map Task.get).foldl (fun a b => a ++ b) acc := by
      intro ts
      induction ts with
      | nil => intro _; rfl
      | cons t rest ih => intro acc; simp only [List.foldl_cons, List.map_cons]; exact ih _
    rw [hfold, foldl_append_array_toList]
    have hEmpty : (Array.emptyWithCapacity n : Array α).toList = [] := rfl
    rw [hEmpty, List.nil_append, mapRangeAcc_toList, hEmpty, List.nil_append]
    simp only [List.map_map, Function.comp_def, task_spawn_get]
    have hslice : ((rangesOf (Nat.max minChunk ((n + workers - 1) / workers) - 1) n 0).map
        fun x => (mapRangeAcc f x.1 x.2 (Array.emptyWithCapacity (x.2 - x.1))).toList) =
        ((rangesOf (Nat.max minChunk ((n + workers - 1) / workers) - 1) n 0).map
        fun x => (((List.range n).map f).drop x.1).take (x.2 - x.1)) := by
      apply List.map_congr_left
      intro p hp
      have hle : p.2 ≤ n := rangesOf_hi_le _ n 0 (Nat.zero_le _) p hp
      rw [mapRangeAcc_toList]
      have hE : (Array.emptyWithCapacity (p.2 - p.1) : Array α).toList = [] := rfl
      rw [hE, List.nil_append, drop_take_range_map f n p.1 p.2 hle]
    rw [hslice, rangesOf_flatten]
    simp only [List.drop_zero, Nat.sub_zero, Nat.zero_add]
    rw [List.take_of_length_le (by simp)]

def mapRangeTasks {α : Type} (workers : Nat) (minChunk : Nat) (n : Nat) (f : Nat → α) :
    List (Task (Array α)) :=
  if workers ≤ 1 || n ≤ minChunk then
    [Task.pure (mapRangeAcc f 0 n (Array.emptyWithCapacity n))]
  else
    let chunk := Nat.max minChunk ((n + workers - 1) / workers)
    (rangesOf (chunk - 1) n 0).map fun (lo, hi) =>
      Task.spawn fun _ => mapRangeAcc f lo hi (Array.emptyWithCapacity (hi - lo))

def joinRangeTasks {α : Type} (n : Nat) (ts : List (Task (Array α))) : Array α :=
  ts.foldl (fun acc t => acc ++ t.get) (Array.emptyWithCapacity n)

private theorem joinRangeTasks_mapRangeTasks {α : Type} (workers : Nat) (minChunk : Nat)
    (n : Nat) (f : Nat → α) :
    joinRangeTasks n (mapRangeTasks workers minChunk n f) =
      mapRangeAcc f 0 n (Array.emptyWithCapacity n) := by
  have hEq : joinRangeTasks n (mapRangeTasks workers minChunk n f) =
      mapRangeChunks workers minChunk n f := by
    unfold joinRangeTasks mapRangeTasks mapRangeChunks
    split
    · simp only [List.foldl_cons, List.foldl_nil]
      have hEmpty : (Array.emptyWithCapacity n : Array α) = #[] := rfl
      rw [hEmpty, Array.empty_append]
    · rfl
  rw [hEq, mapRangeChunks_eq]

/-- 256-bucket MSD radix sort on byte 0 with parallel per-bucket `qsort` using
`addrLtFrom 1`, producing the ascending `Address.cmpBytes` order. -/
def sortAddressesWith (workers : Nat) (xs : Array Address) : Array Address :=
  if xs.size ≤ 512 then
    xs.qsort (addrLtFrom 0)
  else Id.run do
    let cap := xs.size / 200 + 8
    let mut empty : Array Address := #[]
    let mut buckets : Array (Array Address) := Array.replicate 256 #[]
    for i in [0:256] do
      buckets := buckets.set! i (Array.emptyWithCapacity cap)
    for a in xs do
      let h := a.hash
      if h.size == 0 then
        empty := empty.push a
      else
        let b := (h.get! 0).toNat
        buckets := buckets.modify b (·.push a)
    let sortedBuckets := mapRangeChunks workers 4 256 fun b =>
      (buckets[b]!).qsort (addrLtFrom 1)
    let mut out := Array.emptyWithCapacity xs.size
    for a in empty do out := out.push a
    for b in sortedBuckets do
      out := out ++ b
    return out

def sortAddresses (xs : Array Address) : Array Address :=
  sortAddressesWith 32 xs

theorem sortAddressesWith_eq (workers : Nat) (xs : Array Address) :
    sortAddressesWith workers xs = sortAddresses xs := by
  unfold sortAddresses sortAddressesWith
  split
  · rfl
  · simp only [mapRangeChunks_eq]

def zeroByteArray (n : Nat) : ByteArray := Id.run do
  if n == 0 then return ByteArray.empty
  let mut b := ByteArray.emptyWithCapacity n
  let initLen := Nat.min n 64
  for _ in [0:initLen] do b := b.push 0
  for _ in [0:32] do
    if b.size * 2 ≤ n then
      b := b ++ b
    else
      break
  if b.size < n then
    b := b ++ b.extract 0 (n - b.size)
  return b

def nextPow2AtLeast (n : Nat) : Nat := Id.run do
  let mut p := 16
  for _ in [0:32] do
    if p ≥ n then return p
    p := p * 2
  return p

def spawnIfPar {α : Type} (workers : Nat) (f : Unit → α) : Task α :=
  if workers ≤ 1 then Task.pure (f ()) else Task.spawn f

private theorem spawnIfPar_get {α : Type} (workers : Nat) (f : Unit → α) :
    (spawnIfPar workers f).get = f () := by
  unfold spawnIfPar
  split <;> rfl

def runPostorderPar {α β γ : Type} (workers : Nat)
    (fExtra : Unit → β)
    (numRootChunks : Nat) (fRoot : Nat → α)
    (numChunks : Nat) (fChunk : Nat → γ) :
    β × Array α × Array γ :=
  let tExtra := spawnIfPar workers fExtra
  let tRoots := mapRangeTasks workers 1 numRootChunks fRoot
  let tChunks := mapRangeTasks workers 1 numChunks fChunk
  (tExtra.get, joinRangeTasks numRootChunks tRoots, joinRangeTasks numChunks tChunks)

private theorem runPostorderPar_eq {α β γ : Type} (workers : Nat)
    (fExtra : Unit → β)
    (numRootChunks : Nat) (fRoot : Nat → α)
    (numChunks : Nat) (fChunk : Nat → γ) :
    runPostorderPar workers fExtra numRootChunks fRoot numChunks fChunk =
      (fExtra (),
       mapRangeAcc fRoot 0 numRootChunks (Array.emptyWithCapacity numRootChunks),
       mapRangeAcc fChunk 0 numChunks (Array.emptyWithCapacity numChunks)) := by
  unfold runPostorderPar
  dsimp only
  rw [spawnIfPar_get, joinRangeTasks_mapRangeTasks, joinRangeTasks_mapRangeTasks]

/-- Unboxed 32-bit slot hash from bytes `0..3` of a BLAKE3 `Address`. -/
@[inline] def hashAddrSlot (a : @& Address) : UInt32 :=
  let h := a.hash
  if _ : 4 ≤ h.size then
    (h.get 0 (by omega)).toUInt32
    ||| ((h.get 1 (by omega)).toUInt32 <<< 8)
    ||| ((h.get 2 (by omega)).toUInt32 <<< 16)
    ||| ((h.get 3 (by omega)).toUInt32 <<< 24)
  else (hash a).toUInt32

/-- Unboxed 32-bit tag hash from bytes `4..7` of a BLAKE3 `Address`. -/
@[inline] def hashAddrTag (a : @& Address) : UInt32 :=
  let h := a.hash
  if _ : 8 ≤ h.size then
    (h.get 4 (by omega)).toUInt32
    ||| ((h.get 5 (by omega)).toUInt32 <<< 8)
    ||| ((h.get 6 (by omega)).toUInt32 <<< 16)
    ||| ((h.get 7 (by omega)).toUInt32 <<< 24)
  else ((hash a) >>> 32).toUInt32

def insertSlotLoop (slotIds slotTags : Array UInt32) (mask : USize) (id tag : UInt32)
    (slot : USize) : Nat → Array UInt32 × Array UInt32
  | 0 => (slotIds, slotTags)
  | fuel + 1 =>
    let idx := slot.toNat
    if h1 : idx < slotIds.size then
      if slotIds[idx] == 0xFFFFFFFF then
        let slotIds := slotIds.set idx id
        let slotTags := if h2 : idx < slotTags.size then slotTags.set idx tag else slotTags
        (slotIds, slotTags)
      else
        insertSlotLoop slotIds slotTags mask id tag ((slot + 1) &&& mask) fuel
    else (slotIds, slotTags)

def lookupAddrIdLoop (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (tag : UInt32) (a : @& Address) (slot : USize) : Nat → UInt32
  | 0 => 0xFFFFFFFF
  | fuel + 1 =>
    let idx := slot.toNat
    if h1 : idx < slotIds.size then
      let id := slotIds[idx]
      if id == 0xFFFFFFFF then 0xFFFFFFFF
      else if h2 : idx < slotTags.size then
        if slotTags[idx] == tag then
          if h3 : id.toNat < addrs.size then
            if addrs[id.toNat] == a then id
            else lookupAddrIdLoop addrs slotIds slotTags mask tag a ((slot + 1) &&& mask) fuel
          else 0xFFFFFFFF
        else lookupAddrIdLoop addrs slotIds slotTags mask tag a ((slot + 1) &&& mask) fuel
      else 0xFFFFFFFF
    else 0xFFFFFFFF

@[inline] def lookupAddrId (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (a : @& Address) : UInt32 :=
  let slot := (hashAddrSlot a).toUSize &&& mask
  let tag := hashAddrTag a
  lookupAddrIdLoop addrs slotIds slotTags mask tag a slot slotIds.size

@[inline] def isProjConst (c : @& Ixon.Constant) : Bool :=
  match c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ => true
  | _ => false

def pushChunkRefs (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (uid : UInt32)
    (refs : @& Array Address) (j : Nat) (edges : Array UInt32) : Array UInt32 :=
  if hj : j < refs.size then
    let tid := lookupAddrId addrs slotIds slotTags mask refs[j]
    let edges :=
      if tid != 0xFFFFFFFF then
        let tn := tid.toNat
        if ht : tn < ownerOf.size then
          let dep := ownerOf[tn]
          if dep != uid then edges.push dep else edges
        else edges
      else edges
    pushChunkRefs addrs slotIds slotTags mask ownerOf uid refs (j + 1) edges
  else edges
termination_by refs.size - j

def buildChunkCSRLoop (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (i hi : Nat) (offs edges : Array UInt32) : Array UInt32 × Array UInt32 :=
  if hlt : i < hi then
    let offs := offs.push edges.size.toUInt32
    let uid := i.toUInt32
    let edges :=
      if ho : i < ownerOf.size then
        if ownerOf[i] == uid then
          if hc : i < consts.size then
            pushChunkRefs addrs slotIds slotTags mask ownerOf uid consts[i].refs 0 edges
          else edges
        else edges
      else edges
    buildChunkCSRLoop addrs consts slotIds slotTags mask ownerOf (i + 1) hi offs edges
  else
    (offs.push edges.size.toUInt32, edges)
termination_by hi - i

def buildChunkCSR (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (lo hi : Nat) : Array UInt32 × Array UInt32 :=
  let len := hi - lo
  buildChunkCSRLoop addrs consts slotIds slotTags mask ownerOf lo hi
    (Array.emptyWithCapacity (len + 1)) (Array.emptyWithCapacity (len * 32))

def buildRootChunkLoop (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (roots : @& Array Address)
    (i hi : Nat) (acc : Array UInt32) : Array UInt32 :=
  if hlt : i < hi then
    if hr : i < roots.size then
      let id := lookupAddrId addrs slotIds slotTags mask roots[i]
      let rid :=
        if id == 0xFFFFFFFF then 0xFFFFFFFF
        else
          let idn := id.toNat
          if ho : idn < ownerOf.size then ownerOf[idn] else 0xFFFFFFFF
      buildRootChunkLoop addrs slotIds slotTags mask ownerOf roots (i + 1) hi (acc.push rid)
    else acc
  else acc
termination_by hi - i

def arrayHasU32 (xs : @& Array UInt32) (v : UInt32) (i : Nat) : Bool :=
  if h : i < xs.size then
    if xs[i] == v then true else arrayHasU32 xs v (i + 1)
  else false
termination_by xs.size - i

def filterNeqU32 (xs : @& Array UInt32) (v : UInt32) (i : Nat)
    (acc : Array UInt32) : Array UInt32 :=
  if h : i < xs.size then
    let x := xs[i]
    let acc := if x != v then acc.push x else acc
    filterNeqU32 xs v (i + 1) acc
  else acc
termination_by xs.size - i

/-- Tail-recursive zero-allocation inner edge push loop for `postorderDenseCore`. -/
def dfsPushEdges (state : @& ByteArray) (edges : @& Array UInt32)
    (eHi ei : Nat) (stack : Array UInt32) : Array UInt32 :=
  if hlt : ei < eHi then
    if h : ei < edges.size then
      let dep := edges[ei]
      let dn := dep.toNat
      let stack :=
        if hd : dn < state.size then
          if state.get dn hd == 0 then stack.push dep else stack
        else stack
      dfsPushEdges state edges eHi (ei + 1) stack
    else stack
  else stack
termination_by eHi - ei

/-- Tail-recursive zero-allocation iterative DFS stack drainer (eliminates
`repeatM_erased` `ForInStep`/`Prod` boxing on all 5M+ edges and guarantees
in-place exclusive mutation of `state` and `stack`). -/
def dfsDrainStack (addrs : @& Array Address)
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (fuel : Nat) (state : ByteArray) (out : Array Address) (stack : Array UInt32) :
    ByteArray × Array Address × Array UInt32 × Nat :=
  match fuel with
  | 0 => (state, out, stack, 0)
  | fuel' + 1 =>
    let sz := stack.size
    if hsz : 0 < sz then
      let top := stack[sz - 1]'(by omega)
      let stack := stack.pop
      if top >= (0x80000000 : UInt32) then
        let u := (top &&& (0x7FFFFFFF : UInt32)).toNat
        if hu : u < state.size then
          if state.get u hu != 2 then
            let state := state.set u 2 hu
            let out := if ha : u < addrs.size then out.push addrs[u] else out
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
          else
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
      else
        let u := top.toNat
        if hu : u < state.size then
          if state.get u hu == 0 then
            let state := state.set u 1 hu
            let stack := stack.push (top ||| (0x80000000 : UInt32))
            let ci := u >>> 12
            let stack :=
              if hco : ci < chunkOffs.size then
                if hce : ci < chunkEdges.size then
                  let offs := chunkOffs[ci]
                  let edges := chunkEdges[ci]
                  let loc := u &&& 4095
                  if hloc : loc + 1 < offs.size then
                    let eLo := (offs[loc]'(by omega)).toNat
                    let eHi := offs[loc + 1].toNat
                    dfsPushEdges state edges eHi eLo stack
                  else stack
                else stack
              else stack
            let stack :=
              if hasExtra then
                if hex : u < extraAdj.size then
                  let exDeps := extraAdj[u]
                  if exDeps.isEmpty then stack
                  else dfsPushEdges state exDeps exDeps.size 0 stack
                else stack
              else stack
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
          else
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
    else
      (state, out, stack, fuel' + 1)

def dfsRootChunk (addrs : @& Array Address)
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rids : @& Array UInt32) (i : Nat)
    (fuel : Nat) (state : ByteArray) (out : Array Address) (stack : Array UInt32) :
    ByteArray × Array Address × Array UInt32 × Nat :=
  if hi : i < rids.size then
    let root := rids[i]
    if root == 0xFFFFFFFF then
      dfsRootChunk addrs chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
    else
      let rn := root.toNat
      if hr : rn < state.size then
        if state.get rn hr == 2 then
          dfsRootChunk addrs chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
        else
          let (state, out, stack, fuel) :=
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel state out (stack.push root)
          dfsRootChunk addrs chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
      else
        dfsRootChunk addrs chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
  else
    (state, out, stack, fuel)
termination_by rids.size - i

def dfsRootChunks (addrs : @& Array Address)
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rootChunks : @& Array (Array UInt32)) (ci : Nat)
    (fuel : Nat) (state : ByteArray) (out : Array Address) (stack : Array UInt32) :
    Array Address :=
  if hci : ci < rootChunks.size then
    let (state, out, stack, fuel) :=
      dfsRootChunk addrs chunkOffs chunkEdges hasExtra extraAdj rootChunks[ci] 0 fuel state out stack
    dfsRootChunks addrs chunkOffs chunkEdges hasExtra extraAdj rootChunks (ci + 1) fuel state out stack
  else out
termination_by rootChunks.size - ci

/-- HashSet fallback for small `postorder` / `closure` queries or stores with
orphan/chained projection owners. -/
def postorderSmall (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) (cap : Nat) : Array Address := Id.run do
  let mut done : Std.HashSet Address := Std.HashSet.emptyWithCapacity cap
  let mut active : Std.HashSet Address := Std.HashSet.emptyWithCapacity 256
  let mut out : Array Address := Array.mkEmpty cap
  for address in roots do
    let some source := store[address]? | continue
    let root := owner address source
    if done.contains root then continue
    let mut stack : Array (Address × Bool) := #[(root, false)]
    while !stack.isEmpty do
      let (node, expanded) := stack.back!
      stack := stack.pop
      if expanded then
        active := active.erase node
        unless done.contains node do
          done := done.insert node
          out := out.push node
      else unless done.contains node || active.contains node do
        active := active.insert node
        stack := stack.push (node, true)
        let refs := (store[node]?.map (·.refs)).getD #[]
        for ref in refs do
          if let some target := store[ref]? then
            let dependency := owner ref target
            unless dependency == node || done.contains dependency || active.contains dependency do
              stack := stack.push (dependency, false)
        if let some ex := extra[node]? then
          for ref in ex do
            if let some target := store[ref]? then
              let dependency := owner ref target
              unless dependency == node || done.contains dependency || active.contains dependency do
                stack := stack.push (dependency, false)
  return out

def postorderDenseCore
    (par : (Unit → Array (Array UInt32) × Nat) →
      Nat → (Nat → Array UInt32) →
      Nat → (Nat → Array UInt32 × Array UInt32) →
      (Array (Array UInt32) × Nat) × Array (Array UInt32) × Array (Array UInt32 × Array UInt32))
    (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) (cap : Nat) : Array Address := Id.run do
  let n := store.size
  let tableSize := nextPow2AtLeast (n * 2)
  let mask : USize := (tableSize - 1).toUSize
  let mut addrs := Array.emptyWithCapacity n
  let mut consts := Array.emptyWithCapacity (n + 1)
  let mut slotIds := Array.replicate tableSize (0xFFFFFFFF : UInt32)
  let mut slotTags := Array.replicate tableSize (0 : UInt32)
  let mut idx : UInt32 := 0
  for (a, c) in store do
    addrs := addrs.push a
    consts := consts.push c
    let slot := (hashAddrSlot a).toUSize &&& mask
    let tag := hashAddrTag a
    let (sIds, sTags) := insertSlotLoop slotIds slotTags mask idx tag slot tableSize
    slotIds := sIds
    slotTags := sTags
    idx := idx + 1
  let mut ownerOf := Array.emptyWithCapacity n
  let mut hasBadOwner := false
  for i in [0:n] do
    let c := consts[i]!
    if !isProjConst c then
      ownerOf := ownerOf.push i.toUInt32
    else
      let oid := lookupAddrId addrs slotIds slotTags mask (owner addrs[i]! c)
      if oid == 0xFFFFFFFF then
        hasBadOwner := true
        ownerOf := ownerOf.push 0xFFFFFFFF
      else if isProjConst consts[oid.toNat]! then
        hasBadOwner := true
        ownerOf := ownerOf.push 0xFFFFFFFF
      else
        ownerOf := ownerOf.push oid
  if hasBadOwner then
    return postorderSmall store extra roots cap
  let hasExtra := !extra.isEmpty
  let rootChunkSize : Nat := 8192
  let numRootChunks := (roots.size + rootChunkSize - 1) / rootChunkSize
  let numChunks := (n + 4095) / 4096
  let ((extraAdj, totalExtraEdges), rootChunks, chunks) := par
    (fun _ => Id.run do
      if !hasExtra then return ((#[] : Array (Array UInt32)), 0)
      let mut exAdj : Array (Array UInt32) := Array.replicate n #[]
      let mut totalEx : Nat := 0
      -- 2-entry cache for the dominant shared literal target arrays (`natTargets`, `strTargets`).
      let mut c1Key : Array Address := #[]
      let mut c1Ids : Array UInt32 := #[]
      let mut c2Key : Array Address := #[]
      let mut c2Ids : Array UInt32 := #[]
      for (a, ex) in extra do
        let uid := lookupAddrId addrs slotIds slotTags mask a
        if uid != 0xFFFFFFFF then
          let u := uid.toNat
          if ownerOf[u]! == uid && !ex.isEmpty then
            let rawIds : Array UInt32 ← do
              if !c1Key.isEmpty && ex == c1Key then
                pure c1Ids
              else if !c2Key.isEmpty && ex == c2Key then
                pure c2Ids
              else
                let mut resolved := Array.emptyWithCapacity ex.size
                for ref in ex do
                  let tid := lookupAddrId addrs slotIds slotTags mask ref
                  if tid != 0xFFFFFFFF then
                    resolved := resolved.push ownerOf[tid.toNat]!
                c2Key := c1Key; c2Ids := c1Ids
                c1Key := ex; c1Ids := resolved
                pure resolved
            let deps :=
              if arrayHasU32 rawIds uid 0 then
                filterNeqU32 rawIds uid 0 (Array.emptyWithCapacity rawIds.size)
              else rawIds
            if !deps.isEmpty then
              exAdj := exAdj.set! u deps
              totalEx := totalEx + deps.size
      return (exAdj, totalEx))
    numRootChunks
    (fun rc =>
      let lo := rc * rootChunkSize
      let hi := Nat.min roots.size (lo + rootChunkSize)
      buildRootChunkLoop addrs slotIds slotTags mask ownerOf roots lo hi
        (Array.emptyWithCapacity (hi - lo)))
    numChunks
    (fun c =>
      let lo := c * 4096
      let hi := Nat.min n (lo + 4096)
      buildChunkCSR addrs consts slotIds slotTags mask ownerOf lo hi)
  let mut chunkOffs : Array (Array UInt32) := Array.emptyWithCapacity chunks.size
  let mut chunkEdges : Array (Array UInt32) := Array.emptyWithCapacity chunks.size
  let mut totalCsrEdges : Nat := 0
  for (offs, edges) in chunks do
    chunkOffs := chunkOffs.push offs
    chunkEdges := chunkEdges.push edges
    totalCsrEdges := totalCsrEdges + edges.size
  let fuel := roots.size + n + totalCsrEdges + totalExtraEdges + 1
  return dfsRootChunks addrs chunkOffs chunkEdges hasExtra extraAdj rootChunks 0 fuel
    (zeroByteArray n) (Array.emptyWithCapacity cap) (Array.emptyWithCapacity 4096)

/-- Iterative depth-first postorder from `roots` over table references and `extra`
edges, replacing projections with their owners. For whole-store traversals, builds
dense `UInt32` IDs with unboxed `UInt32` hash-tagged open-addressing slots, builds
fixed 4096-node CSR chunks in parallel (overlapped with chunked `rootIds` and
memoized `extraAdj`), and runs a zero-allocation tail-recursive iterative DFS over
an L2-resident `ByteArray` (`0 = unvisited, 1 = active, 2 = done`) and a scalar
`Array UInt32` stack (bit 31 = expanded). -/
def postorderWith (workers : Nat) (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) (cap : Nat) : Array Address :=
  if store.size ≤ 256 || roots.size * 4 < store.size || store.size ≥ (1 <<< 30) then
    postorderSmall store extra roots cap
  else
    postorderDenseCore (runPostorderPar workers) store extra roots cap

/-- Iterative depth-first postorder from `roots` over table references and `extra`
edges, replacing projections with their owners. -/
def postorder (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) (cap : Nat) : Array Address :=
  postorderWith 32 store extra roots cap

theorem postorderWith_eq (workers : Nat) (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) (cap : Nat) :
    postorderWith workers store extra roots cap = postorder store extra roots cap := by
  unfold postorder postorderWith
  split
  · rfl
  · have hPar :
        (runPostorderPar (α := Array UInt32) (β := Array (Array UInt32) × Nat)
          (γ := Array UInt32 × Array UInt32) workers) =
        (runPostorderPar 32) := by
      funext fExtra numRootChunks fRoot numChunks fChunk
      rw [runPostorderPar_eq, runPostorderPar_eq]
    rw [hPar]

def ixonExprHasLetOrPrj (e : @& Ixon.Expr) : Bool :=
  match e with
  | .prj _ _ _ => true
  | .letE _ _ _ _ _ => true
  | .app f a => ixonExprHasLetOrPrj f || ixonExprHasLetOrPrj a
  | .lam ty b => ixonExprHasLetOrPrj ty || ixonExprHasLetOrPrj b
  | .all ty b => ixonExprHasLetOrPrj ty || ixonExprHasLetOrPrj b
  | _ => false

def arrayAnyLetOrPrj (xs : @& Array Ixon.Expr) (i : Nat) : Bool :=
  if h : i < xs.size then
    if ixonExprHasLetOrPrj xs[i] then true else arrayAnyLetOrPrj xs (i + 1)
  else false
termination_by xs.size - i

def mutsHasInd (ms : @& Array Ixon.MutConst) (i : Nat) : Bool :=
  if h : i < ms.size then
    match ms[i] with
    | .indc _ => true
    | _ => mutsHasInd ms (i + 1)
  else false
termination_by ms.size - i

def mutsHasHardDefn (ms : @& Array Ixon.MutConst) (i : Nat) : Bool :=
  if h : i < ms.size then
    match ms[i] with
    | .defn d =>
      if d.kind == .thm then mutsHasHardDefn ms (i + 1)
      else if ixonExprHasLetOrPrj d.value || ixonExprHasLetOrPrj d.typ then true
      else mutsHasHardDefn ms (i + 1)
    | _ => mutsHasHardDefn ms (i + 1)
  else false
termination_by ms.size - i

def mutsHasNonThmDefn (ms : @& Array Ixon.MutConst) (i : Nat) : Bool :=
  if h : i < ms.size then
    match ms[i] with
    | .defn d => if d.kind != .thm then true else mutsHasNonThmDefn ms (i + 1)
    | _ => mutsHasNonThmDefn ms (i + 1)
  else false
termination_by ms.size - i

/-- Per-record difficulty flags for hard-weighted topological level ordering:
bit 0 (`1`) = inductive block (`isInd`),
bit 1 (`2`) = hard declaration (`isHard`: inductive block or `.defn`/`.opaq` with
`.letE`/`.prj`). Theorems return `0` in O(1) without scanning `typ`/`sharing`. -/
@[inline] def constFlags (c : @& Ixon.Constant) : UInt8 :=
  match c.info with
  | .defn d =>
    if d.kind == .thm then 0
    else if ixonExprHasLetOrPrj d.value || ixonExprHasLetOrPrj d.typ ||
        arrayAnyLetOrPrj c.sharing 0 then
      2
    else 0
  | .muts ms =>
    if mutsHasInd ms 0 then 3
    else if mutsHasNonThmDefn ms 0 &&
        (mutsHasHardDefn ms 0 || arrayAnyLetOrPrj c.sharing 0) then 2
    else 0
  | _ => 0

def buildChunkCSRWithFlagsLoop (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (i hi : Nat) (offs edges : Array UInt32) (flags : ByteArray) :
    Array UInt32 × Array UInt32 × ByteArray :=
  if hlt : i < hi then
    let offs := offs.push edges.size.toUInt32
    let uid := i.toUInt32
    if ho : i < ownerOf.size then
      if ownerOf[i] == uid then
        if hc : i < consts.size then
          let c := consts[i]
          let fl := constFlags c
          let edges := pushChunkRefs addrs slotIds slotTags mask ownerOf uid c.refs 0 edges
          buildChunkCSRWithFlagsLoop addrs consts slotIds slotTags mask ownerOf (i + 1) hi
            offs edges (flags.push fl)
        else
          buildChunkCSRWithFlagsLoop addrs consts slotIds slotTags mask ownerOf (i + 1) hi
            offs edges (flags.push 0)
      else
        buildChunkCSRWithFlagsLoop addrs consts slotIds slotTags mask ownerOf (i + 1) hi
          offs edges (flags.push 0)
    else
      buildChunkCSRWithFlagsLoop addrs consts slotIds slotTags mask ownerOf (i + 1) hi
        offs edges (flags.push 0)
  else
    (offs.push edges.size.toUInt32, edges, flags)
termination_by hi - i

def buildChunkCSRWithFlags (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (lo hi : Nat) : Array UInt32 × Array UInt32 × ByteArray :=
  let len := hi - lo
  buildChunkCSRWithFlagsLoop addrs consts slotIds slotTags mask ownerOf lo hi
    (Array.emptyWithCapacity (len + 1)) (Array.emptyWithCapacity (len * 32))
    (ByteArray.emptyWithCapacity len)

/-- Tail-recursive iterative DFS stack drainer emitting dense `UInt32` node IDs. -/
def dfsDrainStackIds
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (fuel : Nat) (state : ByteArray) (out stack : Array UInt32) :
    ByteArray × Array UInt32 × Array UInt32 × Nat :=
  match fuel with
  | 0 => (state, out, stack, 0)
  | fuel' + 1 =>
    let sz := stack.size
    if hsz : 0 < sz then
      let top := stack[sz - 1]'(by omega)
      let stack := stack.pop
      if top >= (0x80000000 : UInt32) then
        let uid := top &&& (0x7FFFFFFF : UInt32)
        let u := uid.toNat
        if hu : u < state.size then
          if state.get u hu != 2 then
            let state := state.set u 2 hu
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state (out.push uid) stack
          else
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
      else
        let u := top.toNat
        if hu : u < state.size then
          if state.get u hu == 0 then
            let state := state.set u 1 hu
            let stack := stack.push (top ||| (0x80000000 : UInt32))
            let ci := u >>> 12
            let stack :=
              if hco : ci < chunkOffs.size then
                if hce : ci < chunkEdges.size then
                  let offs := chunkOffs[ci]
                  let edges := chunkEdges[ci]
                  let loc := u &&& 4095
                  if hloc : loc + 1 < offs.size then
                    let eLo := (offs[loc]'(by omega)).toNat
                    let eHi := offs[loc + 1].toNat
                    dfsPushEdges state edges eHi eLo stack
                  else stack
                else stack
              else stack
            let stack :=
              if hasExtra then
                if hex : u < extraAdj.size then
                  let exDeps := extraAdj[u]
                  if exDeps.isEmpty then stack
                  else dfsPushEdges state exDeps exDeps.size 0 stack
                else stack
              else stack
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
          else
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
    else
      (state, out, stack, fuel' + 1)

def dfsRootChunkIds
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rids : @& Array UInt32) (i : Nat)
    (fuel : Nat) (state : ByteArray) (out stack : Array UInt32) :
    ByteArray × Array UInt32 × Array UInt32 × Nat :=
  if hi : i < rids.size then
    let root := rids[i]
    if root == 0xFFFFFFFF then
      dfsRootChunkIds chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
    else
      let rn := root.toNat
      if hr : rn < state.size then
        if state.get rn hr == 2 then
          dfsRootChunkIds chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
        else
          let (state, out, stack, fuel) :=
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel state out (stack.push root)
          dfsRootChunkIds chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
      else
        dfsRootChunkIds chunkOffs chunkEdges hasExtra extraAdj rids (i + 1) fuel state out stack
  else
    (state, out, stack, fuel)
termination_by rids.size - i

def dfsRootChunksIds
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rootChunks : @& Array (Array UInt32)) (ci : Nat)
    (fuel : Nat) (state : ByteArray) (out stack : Array UInt32) :
    Array UInt32 :=
  if hci : ci < rootChunks.size then
    let (state, out, stack, fuel) :=
      dfsRootChunkIds chunkOffs chunkEdges hasExtra extraAdj rootChunks[ci] 0 fuel state out stack
    dfsRootChunksIds chunkOffs chunkEdges hasExtra extraAdj rootChunks (ci + 1) fuel state out stack
  else out
termination_by rootChunks.size - ci

def maxHardEdges (hLevel : @& Array UInt32) (edges : @& Array UInt32)
    (eHi ei : Nat) (acc : UInt32) : UInt32 :=
  if hlt : ei < eHi then
    if h : ei < edges.size then
      let dn := edges[ei].toNat
      let acc :=
        if hd : dn < hLevel.size then
          let lv := hLevel[dn]
          if lv > acc then lv else acc
        else acc
      maxHardEdges hLevel edges eHi (ei + 1) acc
    else acc
  else acc
termination_by eHi - ei

def maxSoftEdges (hLevel : @& Array UInt32) (flags : @& ByteArray)
    (edges : @& Array UInt32) (eHi ei : Nat) (acc : UInt32) : UInt32 :=
  if hlt : ei < eHi then
    if h : ei < edges.size then
      let dn := edges[ei].toNat
      let acc :=
        if hd : dn < hLevel.size then
          let ind : UInt32 := if hf : dn < flags.size then (flags.get dn hf &&& 1).toUInt32 else 0
          let lv := hLevel[dn] + ind
          if lv > acc then lv else acc
        else acc
      maxSoftEdges hLevel flags edges eHi (ei + 1) acc
    else acc
  else acc
termination_by eHi - ei

def computeHLevelsLoop (dfsIds : @& Array UInt32)
    (chunkOffs chunkEdges : @& Array (Array UInt32)) (flags : @& ByteArray)
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (idx : Nat) (hLevel : Array UInt32) (maxLvl : UInt32) : Array UInt32 × UInt32 :=
  if hi : idx < dfsIds.size then
    let u := dfsIds[idx].toNat
    let fl := if hf : u < flags.size then flags.get u hf else 0
    let ci := u >>> 12
    let lvl : UInt32 :=
      if (fl &&& 2) != 0 then
        let acc :=
          if hco : ci < chunkOffs.size then
            if hce : ci < chunkEdges.size then
              let offs := chunkOffs[ci]
              let edges := chunkEdges[ci]
              let loc := u &&& 4095
              if hloc : loc + 1 < offs.size then
                maxHardEdges hLevel edges offs[loc + 1].toNat (offs[loc]'(by omega)).toNat 0
              else 0
            else 0
          else 0
        let acc :=
          if hasExtra then
            if hex : u < extraAdj.size then
              let exDeps := extraAdj[u]
              if exDeps.isEmpty then acc else maxHardEdges hLevel exDeps exDeps.size 0 acc
            else acc
          else acc
        acc + 1
      else
        let acc :=
          if hco : ci < chunkOffs.size then
            if hce : ci < chunkEdges.size then
              let offs := chunkOffs[ci]
              let edges := chunkEdges[ci]
              let loc := u &&& 4095
              if hloc : loc + 1 < offs.size then
                maxSoftEdges hLevel flags edges offs[loc + 1].toNat (offs[loc]'(by omega)).toNat 0
              else 0
            else 0
          else 0
        let acc :=
          if hasExtra then
            if hex : u < extraAdj.size then
              let exDeps := extraAdj[u]
              if exDeps.isEmpty then acc else maxSoftEdges hLevel flags exDeps exDeps.size 0 acc
            else acc
          else acc
        if acc == 0 then 1 else acc
    let hLevel := if hu : u < hLevel.size then hLevel.set u lvl else hLevel
    let maxLvl := if lvl > maxLvl then lvl else maxLvl
    computeHLevelsLoop dfsIds chunkOffs chunkEdges flags hasExtra extraAdj
      (idx + 1) hLevel maxLvl
  else (hLevel, maxLvl)
termination_by dfsIds.size - idx

def countLevelsLoop (dfsIds hLevel : @& Array UInt32) (idx : Nat)
    (counts : Array UInt32) : Array UInt32 :=
  if hi : idx < dfsIds.size then
    let u := dfsIds[idx].toNat
    let counts :=
      if hu : u < hLevel.size then
        let lv := hLevel[u].toNat
        if hl : lv < counts.size then
          let cur := counts[lv]
          counts.set lv (cur + 1)
        else counts
      else counts
    countLevelsLoop dfsIds hLevel (idx + 1) counts
  else counts
termination_by dfsIds.size - idx

def prefixSumWithWavesLoop (i : Nat) (acc : UInt32) (counts : Array UInt32)
    (waveEnds : Array Nat) : Array UInt32 × Array Nat :=
  if hi : i < counts.size then
    let c := counts[i]
    let nxt := acc + c
    let counts := counts.set i acc
    let waveEnds := if c != 0 then waveEnds.push nxt.toNat else waveEnds
    prefixSumWithWavesLoop (i + 1) nxt counts waveEnds
  else (counts, waveEnds)
termination_by counts.size - i

def scatterLevelsLoop (addrs : @& Array Address) (dfsIds hLevel : @& Array UInt32)
    (idx : Nat) (offsets : Array UInt32) (out : Array Address) : Array Address :=
  if hi : idx < dfsIds.size then
    let u := dfsIds[idx].toNat
    if hu : u < hLevel.size then
      let lv := hLevel[u].toNat
      if hl : lv < offsets.size then
        let cur := offsets[lv]
        let pos := cur.toNat
        let offsets := offsets.set lv (cur + 1)
        let out :=
          if hp : pos < out.size then
            if ha : u < addrs.size then out.set pos addrs[u] else out
          else out
        scatterLevelsLoop addrs dfsIds hLevel (idx + 1) offsets out
      else scatterLevelsLoop addrs dfsIds hLevel (idx + 1) offsets out
    else scatterLevelsLoop addrs dfsIds hLevel (idx + 1) offsets out
  else out
termination_by dfsIds.size - idx

def topoDenseCoreWithWaves
    (par : (Unit → Array (Array UInt32) × Nat) →
      Nat → (Nat → Array UInt32) →
      Nat → (Nat → Array UInt32 × Array UInt32 × ByteArray) →
      (Array (Array UInt32) × Nat) × Array (Array UInt32) ×
        Array (Array UInt32 × Array UInt32 × ByteArray))
    (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (first roots : Array Address) (cap : Nat) : Array Address × Array Nat := Id.run do
  let n := store.size
  let tableSize := nextPow2AtLeast (n * 2)
  let mask : USize := (tableSize - 1).toUSize
  let mut addrs := Array.emptyWithCapacity n
  let mut consts := Array.emptyWithCapacity (n + 1)
  let mut slotIds := Array.replicate tableSize (0xFFFFFFFF : UInt32)
  let mut slotTags := Array.replicate tableSize (0 : UInt32)
  let mut idx : UInt32 := 0
  for (a, c) in store do
    addrs := addrs.push a
    consts := consts.push c
    let slot := (hashAddrSlot a).toUSize &&& mask
    let tag := hashAddrTag a
    let (sIds, sTags) := insertSlotLoop slotIds slotTags mask idx tag slot tableSize
    slotIds := sIds
    slotTags := sTags
    idx := idx + 1
  let mut ownerOf := Array.emptyWithCapacity n
  let mut hasBadOwner := false
  for i in [0:n] do
    let c := consts[i]!
    if !isProjConst c then
      ownerOf := ownerOf.push i.toUInt32
    else
      let oid := lookupAddrId addrs slotIds slotTags mask (owner addrs[i]! c)
      if oid == 0xFFFFFFFF then
        hasBadOwner := true
        ownerOf := ownerOf.push 0xFFFFFFFF
      else if isProjConst consts[oid.toNat]! then
        hasBadOwner := true
        ownerOf := ownerOf.push 0xFFFFFFFF
      else
        ownerOf := ownerOf.push oid
  if hasBadOwner then
    let ord := postorderSmall store extra (first ++ roots) cap
    return (ord, #[ord.size])
  let hasExtra := !extra.isEmpty
  let rootChunkSize : Nat := 8192
  let numRootChunks := (roots.size + rootChunkSize - 1) / rootChunkSize
  let numChunks := (n + 4095) / 4096
  let ((extraAdj, totalExtraEdges), rootChunks, chunks) := par
    (fun _ => Id.run do
      if !hasExtra then return ((#[] : Array (Array UInt32)), 0)
      let mut exAdj : Array (Array UInt32) := Array.replicate n #[]
      let mut totalEx : Nat := 0
      let mut c1Key : Array Address := #[]
      let mut c1Ids : Array UInt32 := #[]
      let mut c2Key : Array Address := #[]
      let mut c2Ids : Array UInt32 := #[]
      for (a, ex) in extra do
        let uid := lookupAddrId addrs slotIds slotTags mask a
        if uid != 0xFFFFFFFF then
          let u := uid.toNat
          if ownerOf[u]! == uid && !ex.isEmpty then
            let rawIds : Array UInt32 ← do
              if !c1Key.isEmpty && ex == c1Key then
                pure c1Ids
              else if !c2Key.isEmpty && ex == c2Key then
                pure c2Ids
              else
                let mut resolved := Array.emptyWithCapacity ex.size
                for ref in ex do
                  let tid := lookupAddrId addrs slotIds slotTags mask ref
                  if tid != 0xFFFFFFFF then
                    resolved := resolved.push ownerOf[tid.toNat]!
                c2Key := c1Key; c2Ids := c1Ids
                c1Key := ex; c1Ids := resolved
                pure resolved
            let deps :=
              if arrayHasU32 rawIds uid 0 then
                filterNeqU32 rawIds uid 0 (Array.emptyWithCapacity rawIds.size)
              else rawIds
            if !deps.isEmpty then
              exAdj := exAdj.set! u deps
              totalEx := totalEx + deps.size
      return (exAdj, totalEx))
    numRootChunks
    (fun rc =>
      let lo := rc * rootChunkSize
      let hi := Nat.min roots.size (lo + rootChunkSize)
      buildRootChunkLoop addrs slotIds slotTags mask ownerOf roots lo hi
        (Array.emptyWithCapacity (hi - lo)))
    numChunks
    (fun c =>
      let lo := c * 4096
      let hi := Nat.min n (lo + 4096)
      buildChunkCSRWithFlags addrs consts slotIds slotTags mask ownerOf lo hi)
  let mut chunkOffs : Array (Array UInt32) := Array.emptyWithCapacity chunks.size
  let mut chunkEdges : Array (Array UInt32) := Array.emptyWithCapacity chunks.size
  let mut flags : ByteArray := ByteArray.emptyWithCapacity n
  let mut totalCsrEdges : Nat := 0
  for (offs, edges, fls) in chunks do
    chunkOffs := chunkOffs.push offs
    chunkEdges := chunkEdges.push edges
    flags := flags ++ fls
    totalCsrEdges := totalCsrEdges + edges.size
  let firstIds :=
    buildRootChunkLoop addrs slotIds slotTags mask ownerOf first 0 first.size
      (Array.emptyWithCapacity first.size)
  let fuel := first.size + roots.size + n + totalCsrEdges + totalExtraEdges + 1
  let (state, dfsPre, stack, fuel) :=
    dfsRootChunkIds chunkOffs chunkEdges hasExtra extraAdj firstIds 0 fuel
      (zeroByteArray n) (Array.emptyWithCapacity cap) (Array.emptyWithCapacity 4096)
  let prefixEnd := dfsPre.size
  let dfsIds :=
    dfsRootChunksIds chunkOffs chunkEdges hasExtra extraAdj rootChunks 0 fuel
      state dfsPre stack
  if dfsIds.isEmpty then
    return (#[], #[])
  let (hLevel, maxLvl) :=
    computeHLevelsLoop dfsIds chunkOffs chunkEdges flags hasExtra extraAdj
      prefixEnd (Array.replicate n 0) 0
  let numLvls := maxLvl.toNat + 1
  let counts := countLevelsLoop dfsIds hLevel 0 (Array.replicate numLvls 0)
  let (offsets, waveEnds) := prefixSumWithWavesLoop 0 0 counts (Array.emptyWithCapacity numLvls)
  let dflt := if h0 : 0 < addrs.size then addrs[0] else default
  let out := scatterLevelsLoop addrs dfsIds hLevel 0 offsets (Array.replicate dfsIds.size dflt)
  return (out, waveEnds)

/-- Hard-weighted topological level order returning BOTH `(order, waveEnds)` in
one pass: `waveEnds` holds the exact cumulative end index of every non-empty
`hLevel` bucket (with Wave 0 = `first`'s dependency closure ending at
`waveEnds[0]`), computed directly from the counting-sort prefix sums in O(L)
with zero `Kernel.Expr` traversal. -/
def topoLevelOrderWithWaves (workers : Nat) (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (first roots : Array Address) (cap : Nat) : Array Address × Array Nat :=
  if store.size ≤ 256 || (first.size + roots.size) * 4 < store.size ||
      store.size ≥ (1 <<< 30) then
    let ord := postorderSmall store extra (first ++ roots) cap
    (ord, #[ord.size])
  else
    topoDenseCoreWithWaves (runPostorderPar workers) store extra first roots cap

/-- Hard-weighted topological level order over table references and `extra`
edges, replacing projections with their owners. `first` (and its dependency
closure) is pinned to level `0`, and non-prefix nodes are stratified by
`hLevel` (separating every inductive and `.letE`/`.prj` definition from all
of its dependencies) with stable counting sort preserving DFS postorder within
each level. -/
def topoLevelOrderWith (workers : Nat) (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (first roots : Array Address) (cap : Nat) : Array Address :=
  (topoLevelOrderWithWaves workers store extra first roots cap).1

/-- Hard-weighted topological level order (canonical 32-worker entry). -/
def topoLevelOrder (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (first roots : Array Address) (cap : Nat) : Array Address :=
  topoLevelOrderWith 32 store extra first roots cap

theorem topoLevelOrderWithWaves_fst (workers : Nat) (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (first roots : Array Address) (cap : Nat) :
    (topoLevelOrderWithWaves workers store extra first roots cap).1 =
      topoLevelOrderWith workers store extra first roots cap := rfl

theorem topoLevelOrderWithWaves_eq (workers : Nat) (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (first roots : Array Address) (cap : Nat) :
    topoLevelOrderWithWaves workers store extra first roots cap =
      topoLevelOrderWithWaves 32 store extra first roots cap := by
  unfold topoLevelOrderWithWaves
  split
  · rfl
  · have hPar :
        (runPostorderPar (α := Array UInt32) (β := Array (Array UInt32) × Nat)
          (γ := Array UInt32 × Array UInt32 × ByteArray) workers) =
        (runPostorderPar 32) := by
      funext fExtra numRootChunks fRoot numChunks fChunk
      rw [runPostorderPar_eq, runPostorderPar_eq]
    rw [hPar]

theorem topoLevelOrderWith_eq (workers : Nat) (store : RecordStore)
    (extra : Std.HashMap Address (Array Address))
    (first roots : Array Address) (cap : Nat) :
    topoLevelOrderWith workers store extra first roots cap =
      topoLevelOrder store extra first roots cap :=
  congrArg Prod.fst (topoLevelOrderWithWaves_eq workers store extra first roots cap)

/-- Wave-0 prefix owners: the prelude's owners followed by the owners of
`strLitSupportNames` (`Nat`, `Nat.zero`, `Nat.succ`, `String`, `String.ofList`,
`List`, `List.nil`, `List.cons`, `Char`, `Char.ofNat`) so both `natLitSupportedF`
and `strLitSupportedF` become `true` right at Wave 0. -/
def firstOwners (pre : Prelude .anon)
    (roles : Std.HashMap (ConstRef Address) (CName .anon))
    (store : RecordStore) : Array Address := Id.run do
  let mut acc := pre.records.foldl (fun acc (a, c) =>
    let o := owner a c
    if acc.contains o then acc else acc.push o) #[]
  let byName : Std.HashMap (CName .anon) Address :=
    roles.fold (fun m r n => m.insert n r.block) {}
  for n in (strLitSupportNames (md := .anon)) do
    if let some a := byName[n]? then
      let o := match store[a]? with | some c => owner a c | none => a
      if !acc.contains o then acc := acc.push o
  return acc

/-- Primary records in dependency order: hard-weighted topological level order
over table references (and the `extra` edges), with projections replaced by
their owners; `first` (and its dependency closure) forms Wave 0. -/
def order (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (first : Array Address) : Array Address := Id.run do
  let mut keys : Array Address := Array.mkEmpty store.size
  for (a, _) in store do keys := keys.push a
  return topoLevelOrder store extra first (sortAddresses keys) store.size

/-- Only the records reachable from `roots` (with projections replaced by
owners), in dependency order. -/
def closure (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) : Array Address :=
  postorder store extra roots (min store.size (max 64 (roots.size * 4)))


/-- The recursor records read with an inductive block. -/
def recursorRecords (index : RecIndex) (block : Address) : Array Address :=
  ((index.blocks[block]?.map (·.recs)).getD #[]).foldl (fun acc r =>
    let a := r.block
    if a == block || acc.contains a then acc else acc.push a) #[]

/-- The record owners a record depends on: its references' owners, its
recursor records' references' owners, and the extra edges. -/
def dependencies (store : RecordStore) (index : RecIndex) (extra : Std.HashMap Address (Array Address))
    (address : Address) (source : Ixon.Constant) : Array Address := Std.HashSet.toArray <| Id.run do
  let recs := recursorRecords index address
  let mut out : Std.HashSet Address := {}
  let addRef (out : Std.HashSet Address) (ref : Address) : Std.HashSet Address :=
    match store[ref]? with
    | some target =>
      let o := owner ref target
      if o == address || recs.contains o then out else out.insert o
    | none => out
  for ref in source.refs do out := addRef out ref
  if let some ex := extra[address]? then
    for ref in ex do out := addRef out ref
  for r in recs do
    let refs := if r == address then source.refs else ((store[r]?.map (·.refs)).getD #[])
    for ref in refs do out := addRef out ref
    if let some ex := extra[r]? then
      for ref in ex do out := addRef out ref
  return out

/-- The certified `Nat` operations' certificate ground as extra edges
(`Frontend/NatOpGround.lean`): an operation's record depends on the records
of the operations its recurrences name. -/
def groundEdges (roles : Std.HashMap (ConstRef Address) (CName .anon)) : Std.HashMap Address (Array Address) :=
  Id.run do
  let byName : Std.HashMap (CName .anon) (ConstRef Address) := roles.fold (fun m r n => m.insert n r) {}
  let mut out : Std.HashMap Address (Array Address) := {}
  for (r, n) in roles.toList do
    if Ix.Kernel.natOpNames.contains n || Ix.Kernel.natDivModNames.contains n then
      for g in Ix.Kernel.natOpDeps n do
        if let some gr := byName[g]? then
          if gr.block != r.block then
            out := out.insert r.block ((out.getD r.block #[]).push gr.block)
  return out

/-- The union of two edge maps. When `b` is larger than `a` (the common case of
merging ~10 `groundEdges` into ~35k `literalEdges`), folds the small map `a`
into `b` in O(|a|) while preserving the exact `a ++ b.filter (!a.contains ·)`
edge ordering and sharing of `b`'s unmodified value arrays. -/
def mergeEdges (a b : Std.HashMap Address (Array Address)) : Std.HashMap Address (Array Address) :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else if b.size > a.size then
    a.fold (fun m k avs =>
      match m[k]? with
      | none => m.insert k avs
      | some bvs => m.insert k (avs ++ bvs.filter (!avs.contains ·))) b
  else
    b.fold (fun m k vs =>
      match m[k]? with
      | none => m.insert k vs
      | some avs => m.insert k (avs ++ vs.filter (!avs.contains ·))) a

/-- **A whole environment's records in check order**, as the environment-check
harness submits the records it selects (`Benchmarks.Kernel.CheckIxeStep.setup`
and `CheckIxeFold.acceptedRecords`, without the reading filter): every primary
record in `order` (the prelude's owners first, then a dependency order over
table references, the certified `Nat` operations' certificate ground and the
literal edges), each followed by its block's recursor records, then every
projection record, by address. The store is backed by the prelude's records
and its evidence, as the entry's reader is. The result holds the addresses of
`constants` only, each once: a prelude record the input lacks is the entry's
own. -/
def wholeEnv (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : Array (Address × Ixon.Constant)) : Array Address := Id.run do
  let input : RecordStore := constants.foldl (fun m (a, c) => m.insert a c) {}
  let mut store := input
  for (a, c) in pre.records do
    unless store.contains a do store := store.insert a c
  let evidence : RecordStore := pre.evidence.foldl
    (fun m (a, c) => if store.contains a then m else m.insert a c) {}
  let records := store.toArray
  let look : Store := fun a => store[a]? <|> evidence[a]?
  let roles : Bindings .anon := bindingsOf look t
  let index := buildIndex look records
  let extra := mergeEdges (groundEdges roles.names) (literalEdges roles.names records)
  let first := firstOwners pre roles.names store
  let mut seen : Std.HashSet Address := Std.HashSet.emptyWithCapacity store.size
  let mut out : Array Address := Array.emptyWithCapacity store.size
  for address in order store extra first do
    if seen.contains address then continue
    seen := seen.insert address
    out := out.push address
    for r in recursorRecords index address do
      unless seen.contains r || !store.contains r do
        seen := seen.insert r
        out := out.push r
  let mut projections : Array Address := Array.emptyWithCapacity (store.size / 3)
  for (a, c) in records do
    let o := owner a c
    if o != a && seen.contains o && !seen.contains a then projections := projections.push a
  projections := sortAddresses projections
  return (out ++ projections).filter input.contains

end Ixon.CheckOrder

end
end
