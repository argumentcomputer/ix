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

def runPostorderPar {α β γ : Type} (workers : Nat) (f1 : Unit → α) (f2 : Unit → β)
    (numChunks : Nat) (fChunk : Nat → γ) : α × β × Array γ :=
  let t1 := spawnIfPar workers f1
  let t2 := spawnIfPar workers f2
  let chunks := mapRangeChunks workers 1 numChunks fChunk
  (t1.get, t2.get, chunks)

private theorem runPostorderPar_eq {α β γ : Type} (workers : Nat) (f1 : Unit → α) (f2 : Unit → β)
    (numChunks : Nat) (fChunk : Nat → γ) :
    runPostorderPar workers f1 f2 numChunks fChunk =
      (f1 (), f2 (), mapRangeAcc fChunk 0 numChunks (Array.emptyWithCapacity numChunks)) := by
  unfold runPostorderPar
  dsimp only
  rw [spawnIfPar_get, spawnIfPar_get, mapRangeChunks_eq]

@[inline] def hashAddrFast (a : @& Address) : UInt64 :=
  let h := a.hash
  if _ : 8 ≤ h.size then
    (h.get 0 (by omega)).toUInt64
    ||| ((h.get 1 (by omega)).toUInt64 <<< 8)
    ||| ((h.get 2 (by omega)).toUInt64 <<< 16)
    ||| ((h.get 3 (by omega)).toUInt64 <<< 24)
    ||| ((h.get 4 (by omega)).toUInt64 <<< 32)
    ||| ((h.get 5 (by omega)).toUInt64 <<< 40)
    ||| ((h.get 6 (by omega)).toUInt64 <<< 48)
    ||| ((h.get 7 (by omega)).toUInt64 <<< 56)
  else hash a

def insertSlotLoop (slots : Array UInt64) (mask : USize) (entry : UInt64)
    (slot : USize) : Nat → Array UInt64
  | 0 => slots
  | fuel + 1 =>
    let idx := slot.toNat
    if h : idx < slots.size then
      if slots[idx] == 0xFFFFFFFFFFFFFFFF then slots.set idx entry
      else insertSlotLoop slots mask entry ((slot + 1) &&& mask) fuel
    else slots

def lookupAddrIdLoop (addrs : @& Array Address) (slots : @& Array UInt64)
    (mask : USize) (tag : UInt64) (a : @& Address) (slot : USize) : Nat → UInt32
  | 0 => 0xFFFFFFFF
  | fuel + 1 =>
    let idx := slot.toNat
    if h : idx < slots.size then
      let v := slots[idx]
      if v == 0xFFFFFFFFFFFFFFFF then 0xFFFFFFFF
      else if (v &&& 0xFFFFFFFF00000000) == tag then
        let id := (v &&& 0xFFFFFFFF).toUInt32
        if h2 : id.toNat < addrs.size then
          if addrs[id.toNat] == a then id
          else lookupAddrIdLoop addrs slots mask tag a ((slot + 1) &&& mask) fuel
        else 0xFFFFFFFF
      else lookupAddrIdLoop addrs slots mask tag a ((slot + 1) &&& mask) fuel
    else 0xFFFFFFFF

@[inline] def lookupAddrId (addrs : @& Array Address) (slots : @& Array UInt64)
    (mask : USize) (a : @& Address) : UInt32 :=
  let hv := hashAddrFast a
  let tag := hv &&& 0xFFFFFFFF00000000
  lookupAddrIdLoop addrs slots mask tag a (hv.toUSize &&& mask) slots.size

@[inline] def isProjConst (c : @& Ixon.Constant) : Bool :=
  match c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ => true
  | _ => false

def buildChunkCSR (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slots : @& Array UInt64) (mask : USize) (ownerOf : @& Array UInt32)
    (lo hi : Nat) : Array UInt32 × Array UInt32 := Id.run do
  let len := hi - lo
  let mut offs := Array.emptyWithCapacity (len + 1)
  let mut edges := Array.emptyWithCapacity (len * 32)
  for d in [0:len] do
    let i := lo + d
    offs := offs.push edges.size.toUInt32
    let uid := i.toUInt32
    if ownerOf[i]! == uid then
      let refs := consts[i]!.refs
      for ref in refs do
        let tid := lookupAddrId addrs slots mask ref
        if tid != 0xFFFFFFFF then
          let dep := ownerOf[tid.toNat]!
          if dep != uid then
            edges := edges.push dep
  offs := offs.push edges.size.toUInt32
  return (offs, edges)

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
    (par : (Unit → Array UInt32) → (Unit → Array (Array UInt32)) →
      Nat → (Nat → Array UInt32 × Array UInt32) →
      Array UInt32 × Array (Array UInt32) × Array (Array UInt32 × Array UInt32))
    (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) (cap : Nat) : Array Address := Id.run do
  let n := store.size
  let tableSize := nextPow2AtLeast (n * 2)
  let mask : USize := (tableSize - 1).toUSize
  let mut addrs := Array.emptyWithCapacity n
  let mut consts := Array.emptyWithCapacity (n + 1)
  let mut slots := Array.replicate tableSize (0xFFFFFFFFFFFFFFFF : UInt64)
  let mut idx : UInt32 := 0
  for (a, c) in store do
    addrs := addrs.push a
    consts := consts.push c
    let hv := hashAddrFast a
    let entry := (hv &&& 0xFFFFFFFF00000000) ||| idx.toUInt64
    slots := insertSlotLoop slots mask entry (hv.toUSize &&& mask) tableSize
    idx := idx + 1
  let mut ownerOf := Array.emptyWithCapacity n
  let mut hasBadOwner := false
  for i in [0:n] do
    let c := consts[i]!
    if !isProjConst c then
      ownerOf := ownerOf.push i.toUInt32
    else
      let oid := lookupAddrId addrs slots mask (owner addrs[i]! c)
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
  let numChunks := (n + 4095) / 4096
  let (rootIds, extraAdj, chunks) := par
    (fun _ => Id.run do
      let mut rids := Array.emptyWithCapacity roots.size
      for r in roots do
        let id := lookupAddrId addrs slots mask r
        rids := rids.push (if id == 0xFFFFFFFF then 0xFFFFFFFF else ownerOf[id.toNat]!)
      return rids)
    (fun _ => Id.run do
      if !hasExtra then return (#[] : Array (Array UInt32))
      let mut exAdj : Array (Array UInt32) := Array.replicate n #[]
      for (a, ex) in extra do
        let uid := lookupAddrId addrs slots mask a
        if uid != 0xFFFFFFFF then
          let u := uid.toNat
          if ownerOf[u]! == uid && !ex.isEmpty then
            let mut deps := Array.emptyWithCapacity ex.size
            for ref in ex do
              let tid := lookupAddrId addrs slots mask ref
              if tid != 0xFFFFFFFF then
                let dep := ownerOf[tid.toNat]!
                if dep != uid then
                  deps := deps.push dep
            if !deps.isEmpty then
              exAdj := exAdj.set! u deps
      return exAdj)
    numChunks
    (fun c =>
      let lo := c * 4096
      let hi := Nat.min n (lo + 4096)
      buildChunkCSR addrs consts slots mask ownerOf lo hi)
  let mut state : ByteArray := zeroByteArray n
  let mut out : Array Address := Array.emptyWithCapacity cap
  let mut stack : Array UInt32 := Array.emptyWithCapacity 4096
  let expBit : UInt32 := 0x80000000
  let idMask : UInt32 := 0x7FFFFFFF
  for root in rootIds do
    if root == 0xFFFFFFFF then continue
    if state.get! root.toNat == 2 then continue
    stack := stack.push root
    while !stack.isEmpty do
      let top := stack.back!
      stack := stack.pop
      if top >= expBit then
        let u := (top &&& idMask).toNat
        if state.get! u != 2 then
          state := state.set! u 2
          out := out.push addrs[u]!
      else
        let u := top.toNat
        if state.get! u == 0 then
          state := state.set! u 1
          stack := stack.push (top ||| expBit)
          let (offs, edges) := chunks[u >>> 12]!
          let loc := u &&& 4095
          let eLo := offs[loc]!.toNat
          let eHi := offs[loc + 1]!.toNat
          let mut ei := eLo
          while ei < eHi do
            let dep := edges[ei]!
            if state.get! dep.toNat == 0 then
              stack := stack.push dep
            ei := ei + 1
          if hasExtra then
            let exDeps := extraAdj[u]!
            for dep in exDeps do
              if state.get! dep.toNat == 0 then
                stack := stack.push dep
  return out

/-- Iterative depth-first postorder from `roots` over table references and `extra`
edges, replacing projections with their owners. For whole-store traversals, builds
dense `UInt32` IDs with 64-bit hash-tagged open-addressing slots, builds fixed
4096-node CSR chunks in parallel (overlapped with `rootIds` and `extraAdj`), and
runs iterative DFS over an L2-resident `ByteArray` (`0 = unvisited, 1 = active,
2 = done`) and a scalar `Array UInt32` stack (bit 31 = expanded). -/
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
        (runPostorderPar (α := Array UInt32) (β := Array (Array UInt32))
          (γ := Array UInt32 × Array UInt32) workers) =
        (runPostorderPar 32) := by
      funext f1 f2 numChunks fChunk
      rw [runPostorderPar_eq, runPostorderPar_eq]
    rw [hPar]

/-- Primary records in dependency order: an iterative depth-first postorder
over table references (and the `extra` edges), with projections replaced by
their owners; `first` comes first, in its own order. -/
def order (store : RecordStore) (extra : Std.HashMap Address (Array Address))
    (first : Array Address) : Array Address := Id.run do
  let mut keys : Array Address := Array.mkEmpty store.size
  for (a, _) in store do keys := keys.push a
  return postorder store extra (first ++ sortAddresses keys) store.size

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

/-- The union of two edge maps. -/
def mergeEdges (a b : Std.HashMap Address (Array Address)) : Std.HashMap Address (Array Address) :=
  b.fold (fun m k vs => m.insert k ((m.getD k #[]) ++ vs.filter (!(m.getD k #[]).contains ·))) a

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
  let first := pre.records.foldl (fun acc (a, c) =>
    let o := owner a c
    if acc.contains o then acc else acc.push o) #[]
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
