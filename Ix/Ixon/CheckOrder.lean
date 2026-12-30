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

private theorem usize_toNat_add_one {a b : USize} (h : a < b) :
    (a + 1).toNat = a.toNat + 1 := by
  have h1 : a.toNat < b.toNat := USize.lt_iff_toNat_lt.mp h
  have h2 : b.toNat < 2 ^ System.Platform.numBits := b.toFin.isLt
  have hPow : 2 ≤ 2 ^ System.Platform.numBits := Nat.le_trans (by omega) USize.le_size
  have hOne : (1 : USize).toNat = 1 := by
    change (1 : Nat) % 2 ^ System.Platform.numBits = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, hOne]
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_toNat_ofNat_lt {n : Nat} (h : n < USize.size) :
    n.toUSize.toNat = n := by
  change n % USize.size = n
  exact Nat.mod_eq_of_lt h

private theorem usize_toNat_lit_lt (k : Nat) (hk : k < 16) :
    (OfNat.ofNat k : USize).toNat = k := by
  change k % USize.size = k
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) USize.le_size)

theorem array_usize_toNat_le {α : Type} (xs : Array α) :
    xs.usize.toNat ≤ xs.size := by
  change xs.size % USize.size ≤ xs.size
  exact Nat.mod_le _ _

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
  if hs : 4 ≤ h.size then
    (h.uget 0 (by rw [usize_toNat_lit_lt 0 (by omega)]; omega)).toUInt32
    ||| ((h.uget 1 (by rw [usize_toNat_lit_lt 1 (by omega)]; omega)).toUInt32 <<< 8)
    ||| ((h.uget 2 (by rw [usize_toNat_lit_lt 2 (by omega)]; omega)).toUInt32 <<< 16)
    ||| ((h.uget 3 (by rw [usize_toNat_lit_lt 3 (by omega)]; omega)).toUInt32 <<< 24)
  else (hash a).toUInt32

/-- Unboxed 32-bit tag hash from bytes `4..7` of a BLAKE3 `Address`. -/
@[inline] def hashAddrTag (a : @& Address) : UInt32 :=
  let h := a.hash
  if hs : 8 ≤ h.size then
    (h.uget 4 (by rw [usize_toNat_lit_lt 4 (by omega)]; omega)).toUInt32
    ||| ((h.uget 5 (by rw [usize_toNat_lit_lt 5 (by omega)]; omega)).toUInt32 <<< 8)
    ||| ((h.uget 6 (by rw [usize_toNat_lit_lt 6 (by omega)]; omega)).toUInt32 <<< 16)
    ||| ((h.uget 7 (by rw [usize_toNat_lit_lt 7 (by omega)]; omega)).toUInt32 <<< 24)
  else ((hash a) >>> 32).toUInt32

/-- Unboxed `USize` empty-slot finder for open-addressing hash table insertion
(zero `Prod` boxing across 130k+ store entries). -/
def findEmptySlot (slotIds : @& Array UInt32) (mask : USize) (slot : USize) : Nat → USize
  | 0 => slot
  | fuel + 1 =>
    if h1 : slot.toNat < slotIds.size then
      if slotIds.uget slot h1 == 0xFFFFFFFF then slot
      else findEmptySlot slotIds mask ((slot + 1) &&& mask) fuel
    else slot

def lookupAddrIdLoop (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (tag : UInt32) (a : @& Address) (slot : USize) : Nat → UInt32
  | 0 => 0xFFFFFFFF
  | fuel + 1 =>
    if h1 : slot.toNat < slotIds.size then
      let id := slotIds.uget slot h1
      if id == 0xFFFFFFFF then 0xFFFFFFFF
      else if h2 : slot.toNat < slotTags.size then
        if slotTags.uget slot h2 == tag then
          let idu := id.toUSize
          if h3 : idu.toNat < addrs.size then
            if addrs.uget idu h3 == a then id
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

def pushChunkRefsU (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (uid : UInt32)
    (refs : @& Array Address) (rHi j : USize) (hHi : rHi.toNat ≤ refs.size)
    (edges : Array UInt32) : Array UInt32 :=
  if hlt : j < rHi then
    have hltN : j.toNat < rHi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let tid := lookupAddrId addrs slotIds slotTags mask (refs.uget j (Nat.lt_of_lt_of_le hltN hHi))
    let edges :=
      if tid != 0xFFFFFFFF then
        let tu := tid.toUSize
        if ht : tu.toNat < ownerOf.size then
          let dep := ownerOf.uget tu ht
          if dep != uid then edges.push dep else edges
        else edges
      else edges
    pushChunkRefsU addrs slotIds slotTags mask ownerOf uid refs rHi (j + 1) hHi edges
  else edges
termination_by rHi.toNat - j.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

@[inline] def pushChunkRefs (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (uid : UInt32)
    (refs : @& Array Address) (edges : Array UInt32) : Array UInt32 :=
  let rHi := refs.usize
  pushChunkRefsU addrs slotIds slotTags mask ownerOf uid refs rHi 0 (array_usize_toNat_le _) edges

def buildChunkCSRLoop (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (i hi : USize) (offs edges : Array UInt32) : Array UInt32 × Array UInt32 :=
  if hlt : i < hi then
    let offs := offs.push edges.size.toUInt32
    let uid := i.toUInt32
    let edges :=
      if ho : i.toNat < ownerOf.size then
        if ownerOf.uget i ho == uid then
          if hc : i.toNat < consts.size then
            pushChunkRefs addrs slotIds slotTags mask ownerOf uid (consts.uget i hc).refs edges
          else edges
        else edges
      else edges
    buildChunkCSRLoop addrs consts slotIds slotTags mask ownerOf (i + 1) hi offs edges
  else
    (offs.push edges.size.toUInt32, edges)
termination_by hi.toNat - i.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

def buildChunkCSR (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (lo hi : Nat) : Array UInt32 × Array UInt32 :=
  let len := hi - lo
  buildChunkCSRLoop addrs consts slotIds slotTags mask ownerOf lo.toUSize hi.toUSize
    (Array.emptyWithCapacity (len + 1)) (Array.emptyWithCapacity (len * 32))

def buildRootChunkLoop (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (roots : @& Array Address)
    (i hi : USize) (hHi : hi.toNat ≤ roots.size) (acc : Array UInt32) : Array UInt32 :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let id := lookupAddrId addrs slotIds slotTags mask (roots.uget i (Nat.lt_of_lt_of_le hltN hHi))
    let rid :=
      if id == 0xFFFFFFFF then 0xFFFFFFFF
      else
        let idu := id.toUSize
        if ho : idu.toNat < ownerOf.size then ownerOf.uget idu ho else 0xFFFFFFFF
    buildRootChunkLoop addrs slotIds slotTags mask ownerOf roots (i + 1) hi hHi (acc.push rid)
  else acc
termination_by hi.toNat - i.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

@[inline] def buildRootChunk (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (roots : @& Array Address)
    (lo hi : Nat) : Array UInt32 :=
  let hi' := Nat.min hi roots.size
  if h : hi' < USize.size then
    buildRootChunkLoop addrs slotIds slotTags mask ownerOf roots lo.toUSize hi'.toUSize
      (by rw [usize_toNat_ofNat_lt h]; exact Nat.min_le_right _ _)
      (Array.emptyWithCapacity (hi' - lo))
  else #[]

def arrayHasU32U (xs : @& Array UInt32) (v : UInt32) (hi i : USize)
    (hHi : hi.toNat ≤ xs.size) : Bool :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    if xs.uget i (Nat.lt_of_lt_of_le hltN hHi) == v then true
    else arrayHasU32U xs v hi (i + 1) hHi
  else false
termination_by hi.toNat - i.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

@[inline] def arrayHasU32 (xs : @& Array UInt32) (v : UInt32) : Bool :=
  arrayHasU32U xs v xs.usize 0 (array_usize_toNat_le _)

def filterNeqU32U (xs : @& Array UInt32) (v : UInt32) (hi i : USize)
    (hHi : hi.toNat ≤ xs.size) (acc : Array UInt32) : Array UInt32 :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let x := xs.uget i (Nat.lt_of_lt_of_le hltN hHi)
    let acc := if x != v then acc.push x else acc
    filterNeqU32U xs v hi (i + 1) hHi acc
  else acc
termination_by hi.toNat - i.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

@[inline] def filterNeqU32 (xs : @& Array UInt32) (v : UInt32) : Array UInt32 :=
  filterNeqU32U xs v xs.usize 0 (array_usize_toNat_le _) (Array.emptyWithCapacity xs.size)

/-- Tight sequential `USize` `uget` owner resolver (~85% non-projection fast path;
zero boxed closures, zero chunk allocations, zero second pass). -/
def buildOwnerOfLoopU (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize)
    (hi i : USize) (hC : hi.toNat ≤ consts.size) (hA : hi.toNat ≤ addrs.size)
    (ownerOf : Array UInt32) : Option (Array UInt32) :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let c := consts.uget i (Nat.lt_of_lt_of_le hltN hC)
    if !isProjConst c then
      buildOwnerOfLoopU addrs consts slotIds slotTags mask hi (i + 1) hC hA
        (ownerOf.push i.toUInt32)
    else
      let oid := lookupAddrId addrs slotIds slotTags mask
        (owner (addrs.uget i (Nat.lt_of_lt_of_le hltN hA)) c)
      if oid == 0xFFFFFFFF then none
      else
        let ou := oid.toUSize
        if ho : ou.toNat < consts.size then
          if isProjConst (consts.uget ou ho) then none
          else
            buildOwnerOfLoopU addrs consts slotIds slotTags mask hi (i + 1) hC hA
              (ownerOf.push oid)
        else none
  else some ownerOf
termination_by hi.toNat - i.toNat
decreasing_by
  all_goals
    rw [usize_toNat_add_one hlt]
    have := USize.lt_iff_toNat_lt.mp hlt
    omega

@[inline] def buildOwnerOf (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (n : Nat) : Option (Array UInt32) :=
  if h1 : n ≤ consts.size then
    if h2 : n ≤ addrs.size then
      if h3 : n < USize.size then
        buildOwnerOfLoopU addrs consts slotIds slotTags mask n.toUSize 0
          (by rw [usize_toNat_ofNat_lt h3]; exact h1)
          (by rw [usize_toNat_ofNat_lt h3]; exact h2)
          (Array.emptyWithCapacity n)
      else none
    else none
  else none

/-- Resolve `extra` edges (`literalEdges` + `groundEdges`) in a single parallel
task overlapping with `buildChunkCSRWithFlags`, also recording:
- `strTargets`: ONLY the ~5 `strLitSupportNames` target owners (resolved arrays
  starting with `Nat ∈ firstMask` and length `≥ 2`), so ONLY `String.ofList` &
  `Char.ofNat` (plus already-inductive `String`/`List`/`Char`) get bit 0 (`fl |= 1`)
  and `strLitSupportedF` is `true` before every string-literal record without
  bumping any `Nat` operation's dependents;
- `divModSources`: ONLY the `natDivModNames` (+ `Nat.pow`) ground-edge sources
  (`deps.size ≥ 2` and `deps[0] ∉ firstMask`), so they get bit 1 ONLY (`fl |= 2`,
  never bit 0!) and all 8 `natDivModNames` run in parallel via `.knotDivMod`. -/
def buildExtraAdjTagged (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (n : Nat)
    (extra : @& Std.HashMap Address (Array Address))
    (firstMask : @& ByteArray) :
    Array (Array UInt32) × Nat × Array UInt32 × Array UInt32 := Id.run do
  if extra.isEmpty then return (#[], 0, #[], #[])
  let mut exAdj : Array (Array UInt32) := Array.replicate n #[]
  let mut totalEx : Nat := 0
  let mut strTargets : Array UInt32 := Array.emptyWithCapacity 16
  let mut divModSources : Array UInt32 := Array.emptyWithCapacity 16
  let mut c1Key : Array Address := #[]
  let mut c1Ids : Array UInt32 := #[]
  let mut c2Key : Array Address := #[]
  let mut c2Ids : Array UInt32 := #[]
  for (a, ex) in extra do
    let uid := lookupAddrId addrs slotIds slotTags mask a
    if uid != 0xFFFFFFFF then
      let uu := uid.toUSize
      if hu : uu.toNat < ownerOf.size then
        if ownerOf.uget uu hu == uid && !ex.isEmpty then
          let rawIds : Array UInt32 ← do
            if ex.size == c1Key.size && ex == c1Key then
              pure c1Ids
            else if ex.size == c2Key.size && ex == c2Key then
              pure c2Ids
            else
              let mut resolved := Array.emptyWithCapacity ex.size
              for ref in ex do
                let tid := lookupAddrId addrs slotIds slotTags mask ref
                if tid != 0xFFFFFFFF then
                  let tu := tid.toUSize
                  if ht : tu.toNat < ownerOf.size then
                    resolved := resolved.push (ownerOf.uget tu ht)
              if hne0 : 0 < resolved.size then
                if resolved.size ≥ 2 then
                  let r0 := (resolved.uget 0 (by rw [usize_toNat_lit_lt 0 (by omega)]; exact hne0)).toUSize
                  if hf0 : r0.toNat < firstMask.size then
                    if firstMask.uget r0 hf0 != 0 then
                      for k in [1:resolved.size] do
                        if hk : k < resolved.size then
                          let dep := resolved[k]
                          if !arrayHasU32 strTargets dep then
                            strTargets := strTargets.push dep
              c2Key := c1Key; c2Ids := c1Ids
              c1Key := ex; c1Ids := resolved
              pure resolved
          let deps :=
            if arrayHasU32 rawIds uid then filterNeqU32 rawIds uid else rawIds
          if hne : 0 < deps.size then
            if deps.size ≥ 2 then
              let d0 := (deps.uget 0 (by rw [usize_toNat_lit_lt 0 (by omega)]; exact hne)).toUSize
              if hf : d0.toNat < firstMask.size then
                if firstMask.uget d0 hf == 0 then
                  divModSources := divModSources.push uid
            if hx : uu.toNat < exAdj.size then
              exAdj := exAdj.uset uu deps hx
              totalEx := totalEx + deps.size
  return (exAdj, totalEx, strTargets, divModSources)

/-- Resolve `extra` edges (`literalEdges` + `groundEdges`) in a single parallel
task overlapping with `buildChunkCSR`, using `USize` `uget`/`uset` and a 2-entry
cache for the dominant shared target arrays (`natTargets`, `strTargets`). -/
def buildExtraAdj (addrs : @& Array Address) (slotIds slotTags : @& Array UInt32)
    (mask : USize) (ownerOf : @& Array UInt32) (n : Nat)
    (extra : @& Std.HashMap Address (Array Address)) : Array (Array UInt32) × Nat := Id.run do
  if extra.isEmpty then return (#[], 0)
  let mut exAdj : Array (Array UInt32) := Array.replicate n #[]
  let mut totalEx : Nat := 0
  let mut c1Key : Array Address := #[]
  let mut c1Ids : Array UInt32 := #[]
  let mut c2Key : Array Address := #[]
  let mut c2Ids : Array UInt32 := #[]
  for (a, ex) in extra do
    let uid := lookupAddrId addrs slotIds slotTags mask a
    if uid != 0xFFFFFFFF then
      let uu := uid.toUSize
      if hu : uu.toNat < ownerOf.size then
        if ownerOf.uget uu hu == uid && !ex.isEmpty then
          let rawIds : Array UInt32 ← do
            if ex.size == c1Key.size && ex == c1Key then
              pure c1Ids
            else if ex.size == c2Key.size && ex == c2Key then
              pure c2Ids
            else
              let mut resolved := Array.emptyWithCapacity ex.size
              for ref in ex do
                let tid := lookupAddrId addrs slotIds slotTags mask ref
                if tid != 0xFFFFFFFF then
                  let tu := tid.toUSize
                  if ht : tu.toNat < ownerOf.size then
                    resolved := resolved.push (ownerOf.uget tu ht)
              c2Key := c1Key; c2Ids := c1Ids
              c1Key := ex; c1Ids := resolved
              pure resolved
          let deps :=
            if arrayHasU32 rawIds uid then filterNeqU32 rawIds uid else rawIds
          if !deps.isEmpty then
            if hx : uu.toNat < exAdj.size then
              exAdj := exAdj.uset uu deps hx
              totalEx := totalEx + deps.size
  return (exAdj, totalEx)

/-- Tail-recursive `USize`-indexed zero-allocation inner edge push loop. -/
def dfsPushEdgesU (state : @& ByteArray) (edges : @& Array UInt32)
    (eHi ei : USize) (hHi : eHi.toNat ≤ edges.size) (stack : Array UInt32) : Array UInt32 :=
  if hlt : ei < eHi then
    have hltN : ei.toNat < eHi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let dep := edges.uget ei (Nat.lt_of_lt_of_le hltN hHi)
    let du := dep.toUSize
    let stack :=
      if hd : du.toNat < state.size then
        if state.uget du hd == 0 then stack.push dep else stack
      else stack
    dfsPushEdgesU state edges eHi (ei + 1) hHi stack
  else stack
termination_by eHi.toNat - ei.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

/-- Tail-recursive zero-allocation iterative DFS stack drainer using `USize`
`uget`/`uset` (zero `Nat` conversions and zero `Inhabited` bounds checks on 5M+ edges). -/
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
        let uu := (top &&& (0x7FFFFFFF : UInt32)).toUSize
        if hu : uu.toNat < state.size then
          if state.uget uu hu != 2 then
            let state := state.uset uu 2 hu
            let out := if ha : uu.toNat < addrs.size then out.push (addrs.uget uu ha) else out
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
          else
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
      else
        let uu := top.toUSize
        if hu : uu.toNat < state.size then
          if state.uget uu hu == 0 then
            let state := state.uset uu 1 hu
            let stack := stack.push (top ||| (0x80000000 : UInt32))
            let ci := uu >>> 12
            let stack :=
              if hco : ci.toNat < chunkOffs.size then
                if hce : ci.toNat < chunkEdges.size then
                  let offs := chunkOffs.uget ci hco
                  let edges := chunkEdges.uget ci hce
                  let loc := uu &&& 4095
                  let loc1 := loc + 1
                  if hloc : loc1.toNat < offs.size then
                    if hloc0 : loc.toNat < offs.size then
                      let eLo := (offs.uget loc hloc0).toUSize
                      let eHi := (offs.uget loc1 hloc).toUSize
                      if hHi : eHi.toNat ≤ edges.size then
                        dfsPushEdgesU state edges eHi eLo hHi stack
                      else stack
                    else stack
                  else stack
                else stack
              else stack
            let stack :=
              if hasExtra then
                if hex : uu.toNat < extraAdj.size then
                  let exDeps := extraAdj.uget uu hex
                  if exDeps.isEmpty then stack
                  else dfsPushEdgesU state exDeps exDeps.usize 0 (array_usize_toNat_le _) stack
                else stack
              else stack
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
          else
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
    else
      (state, out, stack, fuel' + 1)

def dfsRootChunkU (addrs : @& Array Address)
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rids : @& Array UInt32) (hi i : USize) (hHi : hi.toNat ≤ rids.size)
    (fuel : Nat) (state : ByteArray) (out : Array Address) (stack : Array UInt32) :
    ByteArray × Array Address × Array UInt32 × Nat :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let root := rids.uget i (Nat.lt_of_lt_of_le hltN hHi)
    if root == 0xFFFFFFFF then
      dfsRootChunkU addrs chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
    else
      let ru := root.toUSize
      if hr : ru.toNat < state.size then
        if state.uget ru hr == 2 then
          dfsRootChunkU addrs chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
        else
          let (state, out, stack, fuel) :=
            dfsDrainStack addrs chunkOffs chunkEdges hasExtra extraAdj fuel state out (stack.push root)
          dfsRootChunkU addrs chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
      else
        dfsRootChunkU addrs chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
  else
    (state, out, stack, fuel)
termination_by hi.toNat - i.toNat
decreasing_by
  all_goals
    rw [usize_toNat_add_one hlt]
    have := USize.lt_iff_toNat_lt.mp hlt
    omega

def dfsRootChunks (addrs : @& Array Address)
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rootChunks : @& Array (Array UInt32)) (ci : Nat)
    (fuel : Nat) (state : ByteArray) (out : Array Address) (stack : Array UInt32) :
    Array Address :=
  if hci : ci < rootChunks.size then
    let rc := rootChunks[ci]
    let (state, out, stack, fuel) :=
      dfsRootChunkU addrs chunkOffs chunkEdges hasExtra extraAdj rc rc.usize 0 (array_usize_toNat_le _)
        fuel state out stack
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
      (Array (Array UInt32) × Nat) × Array (Array UInt32) ×
        Array (Array UInt32 × Array UInt32))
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
    let es := findEmptySlot slotIds mask slot tableSize
    if h1 : es.toNat < slotIds.size then
      slotIds := slotIds.uset es idx h1
    if h2 : es.toNat < slotTags.size then
      slotTags := slotTags.uset es tag h2
    idx := idx + 1
  let some ownerOf := buildOwnerOf addrs consts slotIds slotTags mask n
    | return postorderSmall store extra roots cap
  let hasExtra := !extra.isEmpty
  let rootChunkSize : Nat := 8192
  let numRootChunks := (roots.size + rootChunkSize - 1) / rootChunkSize
  let numChunks := (n + 4095) / 4096
  let ((extraAdj, totalExtraEdges), rootChunks, chunks) := par
    (fun _ => buildExtraAdj addrs slotIds slotTags mask ownerOf n extra)
    numRootChunks
    (fun rc =>
      let lo := rc * rootChunkSize
      let hi := Nat.min roots.size (lo + rootChunkSize)
      buildRootChunk addrs slotIds slotTags mask ownerOf roots lo hi)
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
memoized `extraAdj`), and runs a zero-allocation `USize` `uget`/`uset` iterative DFS
over an L2-resident `ByteArray` (`0 = unvisited, 1 = active, 2 = done`) and a scalar
`Array UInt32` stack. -/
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

/-- Spine check: is `e` (following `.share` along the application head spine)
a `.lam` or an application of a `.lam`? Zero allocations. -/
def appHeadIsLamOrAppSh (sharing : @& Array Ixon.Expr) : Nat → @& Ixon.Expr → Bool
  | 0, _ => false
  | _, .lam _ _ => true
  | fuel + 1, .app f _ => appHeadIsLamOrAppSh sharing fuel f
  | fuel + 1, .share idx =>
    let iu := idx.toUSize
    if h : iu.toNat < sharing.size then
      appHeadIsLamOrAppSh sharing fuel (sharing.uget iu h)
    else false
  | _, _ => false

/-- Is `e` (following `.share`) an unreduced beta-redex `(.app (.lam ..) _)`? -/
@[inline] def appHeadIsLamSh (sharing : @& Array Ixon.Expr) : Nat → @& Ixon.Expr → Bool
  | 0, _ => false
  | fuel + 1, .app f _ => appHeadIsLamOrAppSh sharing fuel f
  | fuel + 1, .share idx =>
    let iu := idx.toUSize
    if h : iu.toNat < sharing.size then
      appHeadIsLamSh sharing fuel (sharing.uget iu h)
    else false
  | _, _ => false

/-- Does `e` (following `.share` along the `.all` spine) have at least `nArgs`
leading `.all` binders whose residual is `.sort _`? Matches `headTypePWF`'s
`residualPW (peelNeverPis nArgs cv.type)`. Zero allocations. -/
def peelAllNIsSortSh (sharing : @& Array Ixon.Expr) : Nat → Nat → @& Ixon.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, nArgs, .share idx =>
    let iu := idx.toUSize
    if h : iu.toNat < sharing.size then
      peelAllNIsSortSh sharing fuel nArgs (sharing.uget iu h)
    else false
  | _, 0, .sort _ => true
  | fuel + 1, nArgs + 1, .all _ body => peelAllNIsSortSh sharing fuel nArgs body
  | _, _, _ => false

/-- Walk `steps` `.all` binders down from `allRoot` (following `.share`), grab
that binder's domain type `ty`, and test `peelAllNIsSortSh sharing 512 nArgs ty`.
Zero allocations (replaces allocating a binder-type `List`). -/
def allNthBinderIsSortSh (sharing : @& Array Ixon.Expr) :
    Nat → Nat → Nat → @& Ixon.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, steps, nArgs, .share idx =>
    let iu := idx.toUSize
    if h : iu.toNat < sharing.size then
      allNthBinderIsSortSh sharing fuel steps nArgs (sharing.uget iu h)
    else true
  | _, 0, nArgs, .all ty _ => peelAllNIsSortSh sharing 512 nArgs ty
  | fuel + 1, steps + 1, nArgs, .all _ body =>
    allNthBinderIsSortSh sharing fuel steps nArgs body
  | _, _, _, _ => true

/-- Does dense constant `tid` have a syntactic `nArgs`-Pi type ending in `.sort _`?
Matches `headTypePWF` so non-sort-former `.all` leaves (`ite`, `dite`, `cond`,
`match_1`, `casesOn`, `rec`, over-applied type aliases like `Pred Nat x`) are
classified hard (`fl = 2`) with zero false positives on `Eq`/`Nat`/`And`/`List`/`MyProp`. -/
def constTypHasNSortPis (consts : @& Array Ixon.Constant) (ownerOf : @& Array UInt32)
    (tid : UInt32) (nArgs : Nat) : Bool :=
  let tu := tid.toUSize
  if ht : tu.toNat < consts.size then
    let target := consts.uget tu ht
    match target.info with
    | .defn d => peelAllNIsSortSh target.sharing 512 nArgs d.typ
    | .axio a => peelAllNIsSortSh target.sharing 512 nArgs a.typ
    | .quot q => peelAllNIsSortSh target.sharing 512 nArgs q.typ
    | .recr _ | .rPrj _ => false
    | .iPrj p =>
      if ho : tu.toNat < ownerOf.size then
        let ou := (ownerOf.uget tu ho).toUSize
        if hoc : ou.toNat < consts.size then
          let oc := consts.uget ou hoc
          match oc.info with
          | .muts ms =>
            let pi := p.idx.toUSize
            if hp : pi.toNat < ms.size then
              match ms.uget pi hp with
              | .indc ind => peelAllNIsSortSh oc.sharing 512 nArgs ind.typ
              | _ => true
            else true
          | _ => true
        else true
      else true
    | .dPrj p =>
      if ho : tu.toNat < ownerOf.size then
        let ou := (ownerOf.uget tu ho).toUSize
        if hoc : ou.toNat < consts.size then
          let oc := consts.uget ou hoc
          match oc.info with
          | .muts ms =>
            let pi := p.idx.toUSize
            if hp : pi.toNat < ms.size then
              match ms.uget pi hp with
              | .defn d => peelAllNIsSortSh oc.sharing 512 nArgs d.typ
              | _ => true
            else true
          | _ => true
        else true
      else true
    | .muts ms =>
      if h1 : ms.size == 1 then
        match ms.uget 0 (by have := beq_iff_eq.mp h1; rw [usize_toNat_lit_lt 0 (by omega)]; omega) with
        | .indc ind => peelAllNIsSortSh target.sharing 512 nArgs ind.typ
        | .defn d => peelAllNIsSortSh target.sharing 512 nArgs d.typ
        | .recr _ => false
      else true
    | .cPrj _ => true
  else true

/-- Inspect the leaf of an `.all` telescope (peeling `.app` spine and `.share`):
returns `true` iff `typeSortPWF` / `guessHeadTypePWH` will return `none` on this leaf
(`.letE`, `.prj`, beta-redex `.lam`, `.var` whose binder type doesn't end in `.sort`,
or `.ref` whose constant type doesn't have `nArgs` Pis ending in `.sort`). -/
def allLeafIsHardSh (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (refs : @& Array Address) (sharing : @& Array Ixon.Expr)
    (allRoot : @& Ixon.Expr) (depth : Nat) : Nat → Nat → @& Ixon.Expr → Bool
  | 0, _, _ => false
  | _, _, .sort _ => false
  | _, _, .letE _ _ _ _ _ => true
  | _, _, .prj _ _ _ => true
  | _, _, .lam _ _ => true
  | fuel + 1, nArgs, .app f _ =>
    allLeafIsHardSh addrs consts slotIds slotTags mask ownerOf refs sharing
      allRoot depth fuel (nArgs + 1) f
  | fuel + 1, nArgs, .share idx =>
    let iu := idx.toUSize
    if h : iu.toNat < sharing.size then
      allLeafIsHardSh addrs consts slotIds slotTags mask ownerOf refs sharing
        allRoot depth fuel nArgs (sharing.uget iu h)
    else false
  | _, nArgs, .var idx =>
    let v := idx.toNat
    if v < depth then
      !allNthBinderIsSortSh sharing 512 (depth - 1 - v) nArgs allRoot
    else false
  | _, nArgs, .ref rIdx _ =>
    let ru := rIdx.toUSize
    if hr : ru.toNat < refs.size then
      let tid := lookupAddrId addrs slotIds slotTags mask (refs.uget ru hr)
      if tid != 0xFFFFFFFF then
        !constTypHasNSortPis consts ownerOf tid nArgs
      else false
    else false
  | _, _, _ => false

/-- Peel an `.all` telescope (following `.share` along the spine) and test whether
its leaf requires `coreKnotI` (`allLeafIsHardSh`). Runs once per outermost `.all`. -/
def checkAllTelescopeHardSh (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (refs : @& Array Address) (sharing : @& Array Ixon.Expr)
    (allRoot : @& Ixon.Expr) (depth : Nat) : Nat → @& Ixon.Expr → Bool
  | 0, _ => false
  | fuel + 1, .all _ body =>
    checkAllTelescopeHardSh addrs consts slotIds slotTags mask ownerOf refs sharing
      allRoot (depth + 1) fuel body
  | fuel + 1, .share idx =>
    let iu := idx.toUSize
    if h : iu.toNat < sharing.size then
      checkAllTelescopeHardSh addrs consts slotIds slotTags mask ownerOf refs sharing
        allRoot depth fuel (sharing.uget iu h)
    else false
  | fuel + 1, leaf =>
    allLeafIsHardSh addrs consts slotIds slotTags mask ownerOf refs sharing
      allRoot depth (fuel + 1) 0 leaf

/-- Ultra-fast 3-register-arg sharing-aware scanner for `.thm` `d.typ` ONLY
(zero `lookupAddrId`, zero stack spills, never touches `.thm` proof terms).
Returns `0` if `.prj`/`.letE`/beta-redex found or budget `1024` exhausted (only
sets bit 1 `fl = 2`, never bit 0, so giant >1024-node theorem types run via
`tryKnotThm` with zero wave bloat and zero `fbThm` fallbacks). -/
def ixonThmTypHardSh (sharing : @& Array Ixon.Expr) (e : @& Ixon.Expr)
    (budget : UInt32) : UInt32 :=
  if hz : (0 : UInt32) < budget then
    have hPos : 0 < budget.toNat := by simpa using UInt32.lt_iff_toNat_lt.mp hz
    let b := budget - 1
    have hbLt : b.toNat < budget.toNat := by
      change (budget - 1).toNat < budget.toNat
      rw [UInt32.toNat_sub_of_le budget 1 (by change 1 ≤ budget.toNat; omega)]
      change budget.toNat - 1 < budget.toNat
      omega
    match e with
    | .prj _ _ _ | .letE _ _ _ _ _ => 0
    | .share idx =>
      let iu := idx.toUSize
      if h : iu.toNat < sharing.size then
        ixonThmTypHardSh sharing (sharing.uget iu h) b
      else b
    | .app f a | .all f a =>
      match ixonThmTypHardSh sharing f b with
      | b1 =>
        if b1 == 0 then 0
        else if hlt : b1 < budget then
          have _ : b1.toNat < budget.toNat := UInt32.lt_iff_toNat_lt.mp hlt
          ixonThmTypHardSh sharing a b1
        else 0
    | .lam ty body =>
      if appHeadIsLamSh sharing 16 body then 0
      else
        match ixonThmTypHardSh sharing ty b with
        | b1 =>
          if b1 == 0 then 0
          else if hlt : b1 < budget then
            have _ : b1.toNat < budget.toNat := UInt32.lt_iff_toNat_lt.mp hlt
            ixonThmTypHardSh sharing body b1
          else 0
    | _ => b
  else 0
termination_by budget.toNat
decreasing_by
  all_goals omega

/-- Unboxed `UInt32`-budgeted sharing-aware scanner for non-`.thm` declaration
types (`d.typ`, `a.typ`). Returns `0` ONLY if an actual `.prj`/`.letE`/beta-redex/
hard-`.all`-leaf is found, `1` if budget exhausted on a shared DAG (so clean shared
DAGs are never falsely given bit 0!), else `> 1`. -/
def ixonDefTypHardBudget (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (refs : @& Array Address) (sharing : @& Array Ixon.Expr)
    (inAll : Bool) (e : @& Ixon.Expr) (budget : UInt32) : UInt32 :=
  if hz : (1 : UInt32) < budget then
    have hGt1 : 1 < budget.toNat := by simpa using UInt32.lt_iff_toNat_lt.mp hz
    let b := budget - 1
    have hbLt : b.toNat < budget.toNat := by
      change (budget - 1).toNat < budget.toNat
      rw [UInt32.toNat_sub_of_le budget 1 (by change 1 ≤ budget.toNat; omega)]
      change budget.toNat - 1 < budget.toNat
      omega
    match e with
    | .prj _ _ _ | .letE _ _ _ _ _ => 0
    | .share idx =>
      let iu := idx.toUSize
      if h : iu.toNat < sharing.size then
        ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
          inAll (sharing.uget iu h) b
      else b
    | .app f a =>
      match ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
          false f b with
      | b1 =>
        if b1 == 0 then 0
        else if hlt : b1 < budget then
          have _ : b1.toNat < budget.toNat := UInt32.lt_iff_toNat_lt.mp hlt
          ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
            false a b1
        else 1
    | .lam ty body =>
      if appHeadIsLamSh sharing 16 body then 0
      else
        match ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
            false ty b with
        | b1 =>
          if b1 == 0 then 0
          else if hlt : b1 < budget then
            have _ : b1.toNat < budget.toNat := UInt32.lt_iff_toNat_lt.mp hlt
            ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
              false body b1
          else 1
    | .all ty body =>
      if !inAll && checkAllTelescopeHardSh addrs consts slotIds slotTags mask ownerOf
          refs sharing e 0 512 e then 0
      else
        match ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
            false ty b with
        | b1 =>
          if b1 == 0 then 0
          else if hlt : b1 < budget then
            have _ : b1.toNat < budget.toNat := UInt32.lt_iff_toNat_lt.mp hlt
            ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
              true body b1
          else 1
    | _ => b
  else 1
termination_by budget.toNat
decreasing_by
  all_goals omega

/-- Linear-time non-`.share`-recursing scanner for non-`.thm` `d.value` and each
`c.sharing[j]` entry (each shared node visited once; `.all` telescope spine checks
and `.lam` beta-redex checks follow `.share` linearly). Zero allocations. -/
def ixonExprHardDirect (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (refs : @& Array Address) (sharing : @& Array Ixon.Expr)
    (inAll : Bool) (e : @& Ixon.Expr) : Bool :=
  match e with
  | .prj _ _ _ | .letE _ _ _ _ _ => true
  | .app f a =>
    ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing false f ||
    ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing false a
  | .lam ty body =>
    appHeadIsLamSh sharing 16 body ||
    ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing false ty ||
    ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing false body
  | .all ty body =>
    (!inAll && checkAllTelescopeHardSh addrs consts slotIds slotTags mask ownerOf
      refs sharing e 0 512 e) ||
    ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing false ty ||
    ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing true body
  | _ => false

def arrayAnyHardDirectU (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (refs : @& Array Address) (sharing : @& Array Ixon.Expr)
    (hi i : USize) (hHi : hi.toNat ≤ sharing.size) : Bool :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    if ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing false
        (sharing.uget i (Nat.lt_of_lt_of_le hltN hHi)) then true
    else arrayAnyHardDirectU addrs consts slotIds slotTags mask ownerOf refs sharing hi (i + 1) hHi
  else false
termination_by hi.toNat - i.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

def mutsHasIndU (ms : @& Array Ixon.MutConst) (hi i : USize)
    (hHi : hi.toNat ≤ ms.size) : Bool :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    match ms.uget i (Nat.lt_of_lt_of_le hltN hHi) with
    | .indc _ => true
    | _ => mutsHasIndU ms hi (i + 1) hHi
  else false
termination_by hi.toNat - i.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

def mutsDefnFlagsU (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (refs : @& Array Address) (sharing : @& Array Ixon.Expr)
    (ms : @& Array Ixon.MutConst) (hi i : USize) (hHi : hi.toNat ≤ ms.size)
    (acc : UInt8) (hasNonThm : Bool) : UInt8 × Bool :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    match ms.uget i (Nat.lt_of_lt_of_le hltN hHi) with
    | .defn d =>
      if d.kind == .thm then
        let acc :=
          if (acc &&& 2) == 0 && ixonThmTypHardSh sharing d.typ 1024 == 0 then
            acc ||| 2
          else acc
        mutsDefnFlagsU addrs consts slotIds slotTags mask ownerOf refs sharing ms hi (i + 1) hHi
          acc hasNonThm
      else
        if ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf refs sharing
              false d.typ 2048 == 0 then
          (3, true)
        else
          let acc :=
            if (acc &&& 2) == 0 &&
                ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf refs sharing
                  false d.value then
              acc ||| 2
            else acc
          mutsDefnFlagsU addrs consts slotIds slotTags mask ownerOf refs sharing ms hi (i + 1) hHi
            acc true
    | _ =>
      mutsDefnFlagsU addrs consts slotIds slotTags mask ownerOf refs sharing ms hi (i + 1) hHi
        acc hasNonThm
  else (acc, hasNonThm)
termination_by hi.toNat - i.toNat
decreasing_by
  all_goals
    rw [usize_toNat_add_one hlt]
    have := USize.lt_iff_toNat_lt.mp hlt
    omega

/-- Per-record difficulty flags for hard-weighted topological level ordering:
- bit 0 (`1`): separates soft dependents into the next wave (inductive blocks, or
  non-`.thm` `.defn`/`.opaq`/`.axio` whose own `typ` fails `typeSortPWF`).
- bit 1 (`2`): hard declaration (separates this decl from ALL its dependencies so
  `tryKnotThm`/`tryKnotDefn`/`tryBlockInd`/`tryKnotDivMod` fires in parallel). `.thm`
  uses the fast 3-register-arg `ixonThmTypHardSh` on `d.typ` only; non-`.thm`
  `.defn`/`.opaq` checks `.all` telescopes and `.lam` beta-redexes (`d.typ`, `d.value`,
  `c.sharing`). -/
@[inline] def constFlagsWith (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (c : @& Ixon.Constant) : UInt8 :=
  match c.info with
  | .defn d =>
    if d.kind == .thm then
      if ixonThmTypHardSh c.sharing d.typ 1024 == 0 then 2 else 0
    else if ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf c.refs c.sharing
          false d.typ 2048 == 0 then 3
    else if ixonExprHardDirect addrs consts slotIds slotTags mask ownerOf c.refs c.sharing
        false d.value ||
        arrayAnyHardDirectU addrs consts slotIds slotTags mask ownerOf c.refs c.sharing
          c.sharing.usize 0 (array_usize_toNat_le _) then
      2
    else 0
  | .axio a =>
    if ixonDefTypHardBudget addrs consts slotIds slotTags mask ownerOf c.refs c.sharing
          false a.typ 1024 == 0 then 3 else 0
  | .muts ms =>
    if mutsHasIndU ms ms.usize 0 (array_usize_toNat_le _) then 7
    else
      let (acc, hasNonThm) :=
        mutsDefnFlagsU addrs consts slotIds slotTags mask ownerOf c.refs c.sharing
          ms ms.usize 0 (array_usize_toNat_le _) 0 false
      if (acc &&& 1) != 0 then acc
      else if hasNonThm && (acc &&& 2) == 0 &&
          arrayAnyHardDirectU addrs consts slotIds slotTags mask ownerOf c.refs c.sharing
            c.sharing.usize 0 (array_usize_toNat_le _) then
        acc ||| 2
      else acc
  | _ => 0

def buildChunkCSRWithFlagsLoop (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (i hi : USize) (offs edges : Array UInt32) (flags : ByteArray) :
    Array UInt32 × Array UInt32 × ByteArray :=
  if hlt : i < hi then
    let offs := offs.push edges.size.toUInt32
    let uid := i.toUInt32
    if ho : i.toNat < ownerOf.size then
      if ownerOf.uget i ho == uid then
        if hc : i.toNat < consts.size then
          let c := consts.uget i hc
          let fl := constFlagsWith addrs consts slotIds slotTags mask ownerOf c
          let edges := pushChunkRefs addrs slotIds slotTags mask ownerOf uid c.refs edges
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
termination_by hi.toNat - i.toNat
decreasing_by
  all_goals
    rw [usize_toNat_add_one hlt]
    have := USize.lt_iff_toNat_lt.mp hlt
    omega

def buildChunkCSRWithFlags (addrs : @& Array Address) (consts : @& Array Ixon.Constant)
    (slotIds slotTags : @& Array UInt32) (mask : USize) (ownerOf : @& Array UInt32)
    (lo hi : Nat) : Array UInt32 × Array UInt32 × ByteArray :=
  let len := hi - lo
  buildChunkCSRWithFlagsLoop addrs consts slotIds slotTags mask ownerOf lo.toUSize hi.toUSize
    (Array.emptyWithCapacity (len + 1)) (Array.emptyWithCapacity (len * 32))
    (ByteArray.emptyWithCapacity len)

/-- Tail-recursive `USize`-indexed iterative DFS stack drainer emitting dense
`UInt32` node IDs (zero `Nat` conversions on 5M+ edges). -/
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
        let uu := uid.toUSize
        if hu : uu.toNat < state.size then
          if state.uget uu hu != 2 then
            let state := state.uset uu 2 hu
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state (out.push uid) stack
          else
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
      else
        let uu := top.toUSize
        if hu : uu.toNat < state.size then
          if state.uget uu hu == 0 then
            let state := state.uset uu 1 hu
            let stack := stack.push (top ||| (0x80000000 : UInt32))
            let ci := uu >>> 12
            let stack :=
              if hco : ci.toNat < chunkOffs.size then
                if hce : ci.toNat < chunkEdges.size then
                  let offs := chunkOffs.uget ci hco
                  let edges := chunkEdges.uget ci hce
                  let loc := uu &&& 4095
                  let loc1 := loc + 1
                  if hloc : loc1.toNat < offs.size then
                    if hloc0 : loc.toNat < offs.size then
                      let eLo := (offs.uget loc hloc0).toUSize
                      let eHi := (offs.uget loc1 hloc).toUSize
                      if hHi : eHi.toNat ≤ edges.size then
                        dfsPushEdgesU state edges eHi eLo hHi stack
                      else stack
                    else stack
                  else stack
                else stack
              else stack
            let stack :=
              if hasExtra then
                if hex : uu.toNat < extraAdj.size then
                  let exDeps := extraAdj.uget uu hex
                  if exDeps.isEmpty then stack
                  else dfsPushEdgesU state exDeps exDeps.usize 0 (array_usize_toNat_le _) stack
                else stack
              else stack
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
          else
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
        else
          dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel' state out stack
    else
      (state, out, stack, fuel' + 1)

def dfsRootChunkIdsU
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rids : @& Array UInt32) (hi i : USize) (hHi : hi.toNat ≤ rids.size)
    (fuel : Nat) (state : ByteArray) (out stack : Array UInt32) :
    ByteArray × Array UInt32 × Array UInt32 × Nat :=
  if hlt : i < hi then
    have hltN : i.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let root := rids.uget i (Nat.lt_of_lt_of_le hltN hHi)
    if root == 0xFFFFFFFF then
      dfsRootChunkIdsU chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
    else
      let ru := root.toUSize
      if hr : ru.toNat < state.size then
        if state.uget ru hr == 2 then
          dfsRootChunkIdsU chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
        else
          let (state, out, stack, fuel) :=
            dfsDrainStackIds chunkOffs chunkEdges hasExtra extraAdj fuel state out (stack.push root)
          dfsRootChunkIdsU chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
      else
        dfsRootChunkIdsU chunkOffs chunkEdges hasExtra extraAdj rids hi (i + 1) hHi fuel state out stack
  else
    (state, out, stack, fuel)
termination_by hi.toNat - i.toNat
decreasing_by
  all_goals
    rw [usize_toNat_add_one hlt]
    have := USize.lt_iff_toNat_lt.mp hlt
    omega

def dfsRootChunksIds
    (chunkOffs chunkEdges : @& Array (Array UInt32))
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (rootChunks : @& Array (Array UInt32)) (ci : Nat)
    (fuel : Nat) (state : ByteArray) (out stack : Array UInt32) :
    Array UInt32 :=
  if hci : ci < rootChunks.size then
    let rc := rootChunks[ci]
    let (state, out, stack, fuel) :=
      dfsRootChunkIdsU chunkOffs chunkEdges hasExtra extraAdj rc rc.usize 0 (array_usize_toNat_le _)
        fuel state out stack
    dfsRootChunksIds chunkOffs chunkEdges hasExtra extraAdj rootChunks (ci + 1) fuel state out stack
  else out
termination_by rootChunks.size - ci

def maxHardEdgesU (hLevel : @& Array UInt32) (edges : @& Array UInt32)
    (eHi ei : USize) (hHi : eHi.toNat ≤ edges.size) (acc : UInt32) : UInt32 :=
  if hlt : ei < eHi then
    have hltN : ei.toNat < eHi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let du := (edges.uget ei (Nat.lt_of_lt_of_le hltN hHi)).toUSize
    let acc :=
      if hd : du.toNat < hLevel.size then
        let lv := hLevel.uget du hd
        if lv > acc then lv else acc
      else acc
    maxHardEdgesU hLevel edges eHi (ei + 1) hHi acc
  else acc
termination_by eHi.toNat - ei.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

def maxSoftEdgesU (hLevel : @& Array UInt32) (flags : @& ByteArray)
    (hFl : hLevel.size ≤ flags.size) (edges : @& Array UInt32)
    (eHi ei : USize) (hHi : eHi.toNat ≤ edges.size) (acc : UInt32) : UInt32 :=
  if hlt : ei < eHi then
    have hltN : ei.toNat < eHi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let du := (edges.uget ei (Nat.lt_of_lt_of_le hltN hHi)).toUSize
    let acc :=
      if hd : du.toNat < hLevel.size then
        let ind : UInt32 := (flags.uget du (Nat.lt_of_lt_of_le hd hFl) &&& 1).toUInt32
        let lv := hLevel.uget du hd + ind
        if lv > acc then lv else acc
      else acc
    maxSoftEdgesU hLevel flags hFl edges eHi (ei + 1) hHi acc
  else acc
termination_by eHi.toNat - ei.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

def computeHLevelsLoopU (dfsIds : @& Array UInt32)
    (chunkOffs chunkEdges : @& Array (Array UInt32)) (flags : @& ByteArray)
    (hasExtra : Bool) (extraAdj : @& Array (Array UInt32))
    (baseLvl : UInt32) (hi idx : USize) (hHi : hi.toNat ≤ dfsIds.size)
    (hLevel : Array UInt32) (hFl : hLevel.size ≤ flags.size) (maxLvl : UInt32) :
    Array UInt32 × UInt32 :=
  if hlt : idx < hi then
    have hltN : idx.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let uu := (dfsIds.uget idx (Nat.lt_of_lt_of_le hltN hHi)).toUSize
    let fl := if hf : uu.toNat < flags.size then flags.uget uu hf else 0
    let ci := uu >>> 12
    let lvl : UInt32 :=
      if (fl &&& 2) != 0 then
        let acc :=
          if hco : ci.toNat < chunkOffs.size then
            if hce : ci.toNat < chunkEdges.size then
              let offs := chunkOffs.uget ci hco
              let edges := chunkEdges.uget ci hce
              let loc := uu &&& 4095
              let loc1 := loc + 1
              if hloc : loc1.toNat < offs.size then
                if hloc0 : loc.toNat < offs.size then
                  let eLo := (offs.uget loc hloc0).toUSize
                  let eHi := (offs.uget loc1 hloc).toUSize
                  if hE : eHi.toNat ≤ edges.size then
                    maxHardEdgesU hLevel edges eHi eLo hE baseLvl
                  else baseLvl
                else baseLvl
              else baseLvl
            else baseLvl
          else baseLvl
        let acc :=
          if hasExtra then
            if hex : uu.toNat < extraAdj.size then
              let exDeps := extraAdj.uget uu hex
              if exDeps.isEmpty then acc
              else maxHardEdgesU hLevel exDeps exDeps.usize 0 (array_usize_toNat_le _) acc
            else acc
          else acc
        acc + 1
      else
        let minSoft := baseLvl + 1
        let acc :=
          if hco : ci.toNat < chunkOffs.size then
            if hce : ci.toNat < chunkEdges.size then
              let offs := chunkOffs.uget ci hco
              let edges := chunkEdges.uget ci hce
              let loc := uu &&& 4095
              let loc1 := loc + 1
              if hloc : loc1.toNat < offs.size then
                if hloc0 : loc.toNat < offs.size then
                  let eLo := (offs.uget loc hloc0).toUSize
                  let eHi := (offs.uget loc1 hloc).toUSize
                  if hE : eHi.toNat ≤ edges.size then
                    maxSoftEdgesU hLevel flags hFl edges eHi eLo hE minSoft
                  else minSoft
                else minSoft
              else minSoft
            else minSoft
          else minSoft
        let acc :=
          if hasExtra then
            if hex : uu.toNat < extraAdj.size then
              let exDeps := extraAdj.uget uu hex
              if exDeps.isEmpty then acc
              else maxSoftEdgesU hLevel flags hFl exDeps exDeps.usize 0 (array_usize_toNat_le _) acc
            else acc
          else acc
        acc
    let maxLvl := if lvl > maxLvl then lvl else maxLvl
    if hu : uu.toNat < hLevel.size then
      let hLevel' := hLevel.uset uu lvl hu
      have hFl' : hLevel'.size ≤ flags.size := by simpa [hLevel'] using hFl
      computeHLevelsLoopU dfsIds chunkOffs chunkEdges flags hasExtra extraAdj
        baseLvl hi (idx + 1) hHi hLevel' hFl' maxLvl
    else
      computeHLevelsLoopU dfsIds chunkOffs chunkEdges flags hasExtra extraAdj
        baseLvl hi (idx + 1) hHi hLevel hFl maxLvl
  else (hLevel, maxLvl)
termination_by hi.toNat - idx.toNat
decreasing_by
  all_goals
    rw [usize_toNat_add_one hlt]
    have := USize.lt_iff_toNat_lt.mp hlt
    omega

def stripNonIndFlagsLoopU (dfsIds : @& Array UInt32) (hi idx : USize)
    (hHi : hi.toNat ≤ dfsIds.size) (flags : ByteArray) : ByteArray :=
  if hlt : idx < hi then
    have hltN : idx.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let uu := (dfsIds.uget idx (Nat.lt_of_lt_of_le hltN hHi)).toUSize
    let flags :=
      if hf : uu.toNat < flags.size then
        if (flags.uget uu hf &&& 4) == 0 then flags.uset uu 0 hf else flags
      else flags
    stripNonIndFlagsLoopU dfsIds hi (idx + 1) hHi flags
  else flags
termination_by hi.toNat - idx.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

def shiftAfterStrLevelLoopU (dfsIds : @& Array UInt32) (strMaxLvl : UInt32)
    (hi idx : USize) (hHi : hi.toNat ≤ dfsIds.size) (hLevel : Array UInt32) : Array UInt32 :=
  if hlt : idx < hi then
    have hltN : idx.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let uu := (dfsIds.uget idx (Nat.lt_of_lt_of_le hltN hHi)).toUSize
    let hLevel :=
      if hu : uu.toNat < hLevel.size then
        let lv := hLevel.uget uu hu
        if lv > strMaxLvl then hLevel.uset uu (lv + 1) hu else hLevel
      else hLevel
    shiftAfterStrLevelLoopU dfsIds strMaxLvl hi (idx + 1) hHi hLevel
  else hLevel
termination_by hi.toNat - idx.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

def countLevelsLoopU (dfsIds hLevel : @& Array UInt32) (hi idx : USize)
    (hHi : hi.toNat ≤ dfsIds.size) (counts : Array UInt32) : Array UInt32 :=
  if hlt : idx < hi then
    have hltN : idx.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let uu := (dfsIds.uget idx (Nat.lt_of_lt_of_le hltN hHi)).toUSize
    let counts :=
      if hu : uu.toNat < hLevel.size then
        let lvu := (hLevel.uget uu hu).toUSize
        if hl : lvu.toNat < counts.size then
          let cur := counts.uget lvu hl
          counts.uset lvu (cur + 1) hl
        else counts
      else counts
    countLevelsLoopU dfsIds hLevel hi (idx + 1) hHi counts
  else counts
termination_by hi.toNat - idx.toNat
decreasing_by
  rw [usize_toNat_add_one hlt]
  have := USize.lt_iff_toNat_lt.mp hlt
  omega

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

def scatterLevelsLoopU (addrs : @& Array Address) (dfsIds hLevel : @& Array UInt32)
    (hi idx : USize) (hHi : hi.toNat ≤ dfsIds.size)
    (offsets : Array UInt32) (out : Array Address) : Array Address :=
  if hlt : idx < hi then
    have hltN : idx.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
    let uu := (dfsIds.uget idx (Nat.lt_of_lt_of_le hltN hHi)).toUSize
    if hu : uu.toNat < hLevel.size then
      let lvu := (hLevel.uget uu hu).toUSize
      if hl : lvu.toNat < offsets.size then
        let cur := offsets.uget lvu hl
        let posu := cur.toUSize
        let offsets := offsets.uset lvu (cur + 1) hl
        let out :=
          if hp : posu.toNat < out.size then
            if ha : uu.toNat < addrs.size then out.uset posu (addrs.uget uu ha) hp else out
          else out
        scatterLevelsLoopU addrs dfsIds hLevel hi (idx + 1) hHi offsets out
      else scatterLevelsLoopU addrs dfsIds hLevel hi (idx + 1) hHi offsets out
    else scatterLevelsLoopU addrs dfsIds hLevel hi (idx + 1) hHi offsets out
  else out
termination_by hi.toNat - idx.toNat
decreasing_by
  all_goals
    rw [usize_toNat_add_one hlt]
    have := USize.lt_iff_toNat_lt.mp hlt
    omega

def topoDenseCoreWithWaves
    (par : (Unit → Array (Array UInt32) × Nat × Array UInt32 × Array UInt32) →
      Nat → (Nat → Array UInt32) →
      Nat → (Nat → Array UInt32 × Array UInt32 × ByteArray) →
      (Array (Array UInt32) × Nat × Array UInt32 × Array UInt32) × Array (Array UInt32) ×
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
    let es := findEmptySlot slotIds mask slot tableSize
    if h1 : es.toNat < slotIds.size then
      slotIds := slotIds.uset es idx h1
    if h2 : es.toNat < slotTags.size then
      slotTags := slotTags.uset es tag h2
    idx := idx + 1
  let some ownerOf := buildOwnerOf addrs consts slotIds slotTags mask n
    | let ord := postorderSmall store extra (first ++ roots) cap
      return (ord, #[ord.size])
  let firstIds := buildRootChunk addrs slotIds slotTags mask ownerOf first 0 first.size
  let mut firstMask := zeroByteArray n
  for fid in firstIds do
    if fid != 0xFFFFFFFF then
      let fu := fid.toUSize
      if hf : fu.toNat < firstMask.size then
        firstMask := firstMask.uset fu 1 hf
  let hasExtra := !extra.isEmpty
  let rootChunkSize : Nat := 8192
  let numRootChunks := (roots.size + rootChunkSize - 1) / rootChunkSize
  let numChunks := (n + 4095) / 4096
  let ((extraAdj, totalExtraEdges, strTargets, divModSources), rootChunks, chunks) := par
    (fun _ => buildExtraAdjTagged addrs slotIds slotTags mask ownerOf n extra firstMask)
    numRootChunks
    (fun rc =>
      let lo := rc * rootChunkSize
      let hi := Nat.min roots.size (lo + rootChunkSize)
      buildRootChunk addrs slotIds slotTags mask ownerOf roots lo hi)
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
  -- Compressed overlapped hard-weighted topological levels + isolated `strLit` barrier:
  -- 1. DFS visits `firstIds` (`pre.records`, `[0, prefixEnd)`), then `strTargets`
  --    closure (`[prefixEnd, strEnd)`, ~800 decls), then remaining `roots`.
  -- 2. Inside `strClosure` (`[prefixEnd, strEnd)`), strip hard flags from non-inductive
  --    defns (`bit 2 = 0`), keeping ONLY `.indc`s (`fl = 7`), `strTargets` (`fl |= 3`),
  --    and `divModSources` (`fl |= 2`, bit 1 ONLY). This compresses `hLevel[String.ofList]`
  --    from ~11 down to ~6–7 while overlapping `Nat.div/mod` (Level 2) and
  --    `Nat.land/lor/xor/shl/shr/gcd` (Level 3) with ~20K non-string Stage-2 decls
  --    (keeping all 32 cores busy instead of idling 30 cores during Stage 1!).
  -- 3. Isolate the 1–2 top `strTargets` (`hLevel == strMaxLvl`, i.e., `String.ofList`)
  --    into their own tiny inline wave `strMaxLvl + 1` (shifting `hLevel > strMaxLvl`
  --    up by `+1`): flips `strLitSupportedF` from `false → true` in `< 0.1ms` with
  --    ZERO `okLit` invalidations in any parallel wave before or after!
  let fuel := first.size + strTargets.size + roots.size + n + totalCsrEdges + totalExtraEdges + 1
  let (state, dfsPre, stack, fuel) :=
    dfsRootChunkIdsU chunkOffs chunkEdges hasExtra extraAdj firstIds firstIds.usize 0 (array_usize_toNat_le _)
      fuel (zeroByteArray n) (Array.emptyWithCapacity cap) (Array.emptyWithCapacity 4096)
  let prefixEnd := dfsPre.size
  let (state, dfsStr, stack, fuel) :=
    if strTargets.isEmpty then (state, dfsPre, stack, fuel)
    else
      dfsRootChunkIdsU chunkOffs chunkEdges hasExtra extraAdj strTargets strTargets.usize 0
        (array_usize_toNat_le _) fuel state dfsPre stack
  let strEnd := dfsStr.size
  let dfsIds :=
    dfsRootChunksIds chunkOffs chunkEdges hasExtra extraAdj rootChunks 0 fuel
      state dfsStr stack
  if dfsIds.isEmpty then
    return (#[], #[])
  if hStr : strEnd.toUSize.toNat ≤ dfsIds.size then
    flags := stripNonIndFlagsLoopU dfsIds strEnd.toUSize prefixEnd.toUSize hStr flags
  for dep in strTargets do
    let du := dep.toUSize
    if hf : du.toNat < flags.size then
      let cur := flags.uget du hf
      flags := flags.uset du (cur ||| 3) hf
  for src in divModSources do
    let su := src.toUSize
    if hf : su.toNat < flags.size then
      let cur := flags.uget su hf
      if (cur &&& 2) == 0 then
        flags := flags.uset su (cur ||| 2) hf
  let hLevel0 := Array.replicate n (0 : UInt32)
  let (hLevel, maxLvl) :=
    if hFl0 : hLevel0.size ≤ flags.size then
      computeHLevelsLoopU dfsIds chunkOffs chunkEdges flags hasExtra extraAdj
        0 dfsIds.usize prefixEnd.toUSize (array_usize_toNat_le _) hLevel0 hFl0 0
    else (hLevel0, 0)
  let (hLevel, maxLvl) := Id.run do
    if strTargets.isEmpty then return (hLevel, maxLvl)
    let mut strMaxLvl : UInt32 := 0
    for dep in strTargets do
      let du := dep.toUSize
      if hd : du.toNat < hLevel.size then
        let lv := hLevel.uget du hd
        if lv > strMaxLvl then strMaxLvl := lv
    if strMaxLvl == 0 then return (hLevel, maxLvl)
    let mut hLvl :=
      shiftAfterStrLevelLoopU dfsIds strMaxLvl dfsIds.usize prefixEnd.toUSize
        (array_usize_toNat_le _) hLevel
    let isoLvl := strMaxLvl + 1
    for dep in strTargets do
      let du := dep.toUSize
      if hd : du.toNat < hLvl.size then
        if hLvl.uget du hd == strMaxLvl then
          hLvl := hLvl.uset du isoLvl hd
    return (hLvl, maxLvl + 1)
  let numLvls := maxLvl.toNat + 1
  let counts := countLevelsLoopU dfsIds hLevel dfsIds.usize 0 (array_usize_toNat_le _)
    (Array.replicate numLvls 0)
  let (offsets, waveEnds) := prefixSumWithWavesLoop 0 0 counts (Array.emptyWithCapacity numLvls)
  let dflt := if h0 : 0 < addrs.size then addrs[0] else default
  let out := scatterLevelsLoopU addrs dfsIds hLevel dfsIds.usize 0 (array_usize_toNat_le _)
    offsets (Array.replicate dfsIds.size dflt)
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
`hLevel` (separating every inductive and hard declaration from all of its
dependencies) with stable counting sort preserving DFS postorder within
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
        (runPostorderPar (α := Array UInt32)
          (β := Array (Array UInt32) × Nat × Array UInt32 × Array UInt32)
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

/-- Wave-0 prefix owners: ONLY the prelude's owners (`Eq`, `Nat`, `PUnit`,
`Empty`, `False`, `Quot` — ~6–10 records), matching `preparePrelude` so Wave 0
runs inline in `< 1ms` and `natLitSupportedF` becomes `true` immediately.
`String.ofList` and `Char.ofNat` are NOT dumped into Wave 0; instead their
closure (`ByteArray`, `UInt8`, `UInt32`, `Char`, `String`, `Nat.div`/`mod`/
bitwise ops) is fully stratified by `hLevel`, while `extraTargets` bit-0 marking
ensures `strLitSupportedF` is `true` before any string-literal record. -/
def firstOwners (pre : Prelude .anon)
    (_roles : Std.HashMap (ConstRef Address) (CName .anon))
    (_store : RecordStore) : Array Address :=
  pre.records.foldl (fun acc (a, c) =>
    let o := owner a c
    if acc.contains o then acc else acc.push o) #[]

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
