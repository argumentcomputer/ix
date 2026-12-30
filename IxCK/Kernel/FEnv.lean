module

public import IxCK.Kernel.Core
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.AssocList.Basic

@[expose] public section

/-!
# `FEnv`: the environment with a name index

The spec environment together with a name index whose lookup function
agrees with `Env.find?`, built once per top-level entry call, plus the
`Env`-guard twins that read through it (`natLitSupportedF`,
`strLitSupportedF`, `natOpGuardF`, `natOpStoredF`).

**Representation-free.**  Nothing here mentions an expression
representation: `FEnv` indexes `ConstantInfo`s by `Name`, and the four
guards ask only about the constants an environment holds.  Both
executable cores read the environment through it, and the F-mirror
agreement (`IxCK/Kernel/Verify/EnvBound.lean`) is stated about it.

It lived in `IxCK/Kernel/CoreI.lean` until the interned
removal, which is why the `F` suffix on the guards reads as "through
the index" and not as "of the interned core".
-/

namespace Ix.Kernel

/-! ## Frozen SoA lookup table for `.anon` mode -/

private theorem fenv_usize_land_mask_lt {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size) (x : USize) :
    (x &&& (cap - 1).toUSize).toNat < cap := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub : 2 ^ k - 1 < USize.size := by omega
  rw [USize.toNat_and, USize.toNat_ofNat', Nat.mod_eq_of_lt hsub,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x.toNat hpos

private theorem fenv_usize_land_mask_eq_mod {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size) (x : USize) :
    (x &&& (cap - 1).toUSize).toNat = x.toNat % cap := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub : 2 ^ k - 1 < USize.size := by omega
  rw [USize.toNat_and, USize.toNat_ofNat', Nat.mod_eq_of_lt hsub,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem fenv_usize_toNat_sub_one {x : USize} (h : x ≠ 0) :
    (x - 1).toNat = x.toNat - 1 := by
  have hpos : 0 < x.toNat := Nat.pos_of_ne_zero (fun hz => h (USize.toNat_inj.mp hz))
  have hle : (1 : USize) ≤ x := by
    rw [USize.le_iff_toNat_le, USize.toNat_one]; omega
  rw [USize.toNat_sub_of_le _ _ hle, USize.toNat_one]

private theorem fenv_cap128_lt_usize : 128 < USize.size := by
  cases System.Platform.numBits_eq <;> simp [USize.size, *]

theorem fenv_pow30_lt_usize : 2 ^ 30 < USize.size := by
  cases System.Platform.numBits_eq <;> simp [USize.size, *]

/-- Nonzero 32-bit mixed hash tag for open-addressed SoA probing (`0` = empty slot).
Bit 0 is always `1`; shift right by 1 to recover 31 uniform bits for initial slot indexing. -/
@[inline] def flatKeyHash (h : UInt64) : UInt32 :=
  let x := h ^^^ (h >>> 32)
  ((x ^^^ (x >>> 16)).toUInt32) ||| 1

theorem flatKeyHash_ne_zero (h : UInt64) : flatKeyHash h ≠ 0 := by
  unfold flatKeyHash
  intro hz
  have htb : ((((h ^^^ (h >>> 32)) ^^^ ((h ^^^ (h >>> 32)) >>> 16)).toUInt32 ||| 1).toNat).testBit 0 = false := by
    rw [hz]; rfl
  rw [UInt32.toNat_or, Nat.testBit_or] at htb
  simp at htb

/-- Linear-probing lookup in a frozen `.anon` SoA table.
Reads only unboxed `Array UInt32` hashes in the probe loop (`8` per 64-byte cache line);
`keys`, `vis`, and `vals` are touched only on a 32-bit hash match. -/
def probeAnon (hashes : @& Array UInt32) (vis : @& Array Nat)
    (keys : @& Array (Key .anon)) (vals : @& Array (ConstantInfo .anon))
    (hpow : ∃ k, hashes.size = 2 ^ k) (hlt : hashes.size < USize.size)
    (mask : USize) (hmask : mask = (hashes.size - 1).toUSize)
    (hvis : vis.size = hashes.size) (hkeys : keys.size = hashes.size)
    (hvals : vals.size = hashes.size)
    (visBound : @& Nat) (n : @& Key .anon) (fh : UInt32)
    (slot : USize) (hslot : slot.toNat < hashes.size) (fuel : USize) :
    Option (ConstantInfo .anon) :=
  if hf : fuel = 0 then none
  else
    let sh := hashes.uget slot hslot
    if sh == 0 then none
    else if sh == fh && Key.beqPtr (keys.uget slot (hkeys ▸ hslot)) n then
      if vis.uget slot (hvis ▸ hslot) < visBound then
        some (vals.uget slot (hvals ▸ hslot))
      else none
    else
      let next := (slot + 1) &&& mask
      have hnext : next.toNat < hashes.size := by
        dsimp only [next]; rw [hmask]; exact fenv_usize_land_mask_lt hpow hlt (slot + 1)
      probeAnon hashes vis keys vals hpow hlt mask hmask hvis hkeys hvals
        visBound n fh next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [fenv_usize_toNat_sub_one hf]; omega

/-- Frozen Structure-of-Arrays (SoA) lookup table for `.anon` mode:
- Direct 128-slot table for `.role` keys (`roleVis[i] = 0` absent, `c + 1` present with counter `c`).
- Power-of-2 open-addressed linear-probing SoA table for `.id`/`.aux` keys, with unboxed
  `Array UInt32` hashes and unboxed `Array Nat` visibility counters.
Invariant fields are `Prop` (erased at runtime). -/
structure FlatFEnvTable where
  roleVis  : Array Nat
  roleVals : Array (ConstantInfo .anon)
  hashes   : Array UInt32
  vis      : Array Nat
  keys     : Array (Key .anon)
  vals     : Array (ConstantInfo .anon)
  mask     : USize
  hRoleSz  : roleVis.size = 128 ∧ roleVals.size = 128
  hTabSz   : (∃ k, hashes.size = 2 ^ k) ∧ hashes.size < USize.size ∧
             mask = (hashes.size - 1).toUSize ∧
             vis.size = hashes.size ∧ keys.size = hashes.size ∧ vals.size = hashes.size

/-- Lookup in a frozen `.anon` SoA table bounded by `visBound`:
`.role` keys hit the 128-slot direct array in 1 indexed load; `.id`/`.aux`
keys probe the unboxed `UInt32` hash array. -/
@[inline] def FlatFEnvTable.findAnon (tbl : @& FlatFEnvTable) (visBound : @& Nat)
    (n : @& Key .anon) : Option (ConstantInfo .anon) :=
  match n with
  | .role r =>
    let i := r.toIdx
    have hi : i < 128 := r.toIdx_lt
    have hiU : i.toUSize.toNat < 128 := by
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi fenv_cap128_lt_usize)]
      exact hi
    let rv := tbl.roleVis.uget i.toUSize (by rw [tbl.hRoleSz.1]; exact hiU)
    if rv == 0 then none
    else if rv ≤ visBound then
      some (tbl.roleVals.uget i.toUSize (by rw [tbl.hRoleSz.2]; exact hiU))
    else none
  | _ =>
    let fh := flatKeyHash n.hashData
    let slot := (fh >>> 1).toUSize &&& tbl.mask
    have hslot : slot.toNat < tbl.hashes.size := by
      dsimp only [slot]; rw [tbl.hTabSz.2.2.1]
      exact fenv_usize_land_mask_lt tbl.hTabSz.1 tbl.hTabSz.2.1 _
    probeAnon tbl.hashes tbl.vis tbl.keys tbl.vals
      tbl.hTabSz.1 tbl.hTabSz.2.1 tbl.mask tbl.hTabSz.2.2.1
      tbl.hTabSz.2.2.2.1 tbl.hTabSz.2.2.2.2.1 tbl.hTabSz.2.2.2.2.2
      visBound n fh slot hslot tbl.hashes.size.toUSize

/-- Mode-indexed frozen table: `FlatFEnvTable` in `.anon`, `Empty` elsewhere. -/
abbrev FrozenTable : Mode → Type
  | .anon => FlatFEnvTable
  | .meta | .source => Empty

/-- Soundness predicate tying an optional frozen table to `idx` for all
visibility bounds. Independent of `env`, `visibleBelow`, and `overlay`, so
struct updates `{ fe with env := ... }`, `{ fe with visibleBelow := ... }`, and
`{ fe with overlay := ... }` preserve `hFrozen` definitionally. -/
def FrozenOK : (md : Mode) → Std.HashMap (Key md) (Nat × ConstantInfo md) →
    Option (FrozenTable md) → Prop
  | .anon, idx, some tbl =>
    ∀ (vis : Nat) (n : Key .anon),
      tbl.findAnon vis n =
        match idx[n]? with
        | some (c, ci) => if c < vis then some ci else none
        | none => none
  | _, _, _ => True

/-! ## The indexed environment -/

/-- The spec environment together with a name index whose lookup function
agrees with `Env.find?` (built once per top-level entry call).

Every index entry carries its **installation counter** — the number of
constants installed before it, i.e. its position counted from the bottom
of `env.consts` — and the environment carries a **visibility bound**,
`visibleBelow`: `find?` returns `none` for an entry whose counter is at
or above the bound, so a single `FEnv` value answers lookups against any
*prefix* of itself at `O(1)` (task #108; a field comparison on the entry
— never a filtered copy or a second environment value).  `visibleBelow`
doubles as the next counter to hand out, so on the ordinary
install-and-check path it is exactly `env.consts.length` and nothing is
ever hidden (`mkFEnv_find?`); lowering it to `k` is the prefix view of
the first `k` installed constants (`mkFEnv_find?_visibleBelow`,
`IxCK/Kernel/Verify/EnvBound.lean`).

An optional `overlay` map supports zero-copy local pushes (and wave-delta
snapshots) on top of a shared base `idx`: when `overlay = none`, `find?` and
`push` take the direct single-map path; when `overlay = some ov`, `push`
inserts into `ov` without copying `idx`, and `find?` consults `ov` before
falling back to `idx`. -/
structure FEnv (md : Mode) where
  env : Env md
  idx : Std.HashMap (Key md) (Nat × ConstantInfo md)
  /-- Entries with counter `< visibleBelow` are visible; also the next
  counter `push` hands out. -/
  visibleBelow : Nat
  /-- Optional small overlay map for zero-copy pushes on a shared base `idx`. -/
  overlay : Option (Std.HashMap (Key md) (Nat × ConstantInfo md)) := none
  /-- Optional frozen SoA lookup table (`.anon` mode only; `Empty` elsewhere). -/
  frozen : Option (FrozenTable md) := none
  /-- Soundness witness tying `frozen` to `idx` for all visibility bounds (erased at runtime). -/
  hFrozen : FrozenOK md idx frozen := by cases md <;> trivial

/-- The index build, from the back: the newest (front) constant is
inserted last and wins, exactly as `List.find?` takes the first match —
so the agreement with `Env.find?` is unconditional (no freshness
assumption).  The `Nat` component is the running counter, so the build
stays linear (the tail's length is returned, not recomputed). -/
def mkFEnvGo : List (ConstantInfo md) → Nat × Std.HashMap (Key md) (Nat × ConstantInfo md)
  | [] => (0, ∅)
  | ci :: cs =>
    let p := mkFEnvGo cs
    (p.1 + 1, p.2.insert ci.name (p.1, ci))

/-- Monomorphic `.anon` index builder so `Std.HashMap.insert` specializes
without closure allocation or `UInt64` boxing. -/
def mkFEnvGoAnon (cs : List (ConstantInfo .anon)) :
    Nat × Std.HashMap (Key .anon) (Nat × ConstantInfo .anon) :=
  cs.reverse.foldl (fun p ci => (p.1 + 1, p.2.insert ci.name (p.1, ci))) (0, ∅)

/-- Monomorphic `.meta` index builder. -/
def mkFEnvGoMeta (cs : List (ConstantInfo .meta)) :
    Nat × Std.HashMap (Key .meta) (Nat × ConstantInfo .meta) :=
  cs.reverse.foldl (fun p ci => (p.1 + 1, p.2.insert ci.name (p.1, ci))) (0, ∅)

/-- Monomorphic `.source` index builder. -/
def mkFEnvGoSource (cs : List (ConstantInfo .source)) :
    Nat × Std.HashMap (Key .source) (Nat × ConstantInfo .source) :=
  cs.reverse.foldl (fun p ci => (p.1 + 1, p.2.insert ci.name (p.1, ci))) (0, ∅)

/-- `mkFEnvGo`'s executed form: the same inserts in the same order, by a
loop over the reversed list, so the build takes no native stack per
constant (the recursion kept one frame per installed constant, about
170 B: an index of Init+Std's 98,000 constants overflowed a 16 MiB
stack). Swapped in by `@[csimp]`. -/
@[specialize md] def mkFEnvGoFast : {md : Mode} → List (ConstantInfo md) →
    Nat × Std.HashMap (Key md) (Nat × ConstantInfo md)
  | .anon, cs => mkFEnvGoAnon cs
  | .meta, cs => mkFEnvGoMeta cs
  | .source, cs => mkFEnvGoSource cs

theorem mkFEnvGo_eq_foldr : ∀ cs : List (ConstantInfo md),
    mkFEnvGo cs = cs.foldr (fun ci p => (p.1 + 1, p.2.insert ci.name (p.1, ci))) (0, ∅)
  | [] => rfl
  | ci :: cs => by rw [mkFEnvGo, List.foldr_cons, mkFEnvGo_eq_foldr cs]

@[csimp] theorem mkFEnvGo_eq_mkFEnvGoFast : @mkFEnvGo = @mkFEnvGoFast := by
  funext md cs
  cases md
  · rw [mkFEnvGo_eq_foldr, mkFEnvGoFast, mkFEnvGoAnon, List.foldl_reverse]
  · rw [mkFEnvGo_eq_foldr, mkFEnvGoFast, mkFEnvGoMeta, List.foldl_reverse]
  · rw [mkFEnvGo_eq_foldr, mkFEnvGoFast, mkFEnvGoSource, List.foldl_reverse]

/-- Build the index of `env`, with nothing hidden (`visibleBelow` is the
constant count). -/
@[specialize md] def mkFEnv (env : Env md) : FEnv md :=
  let p := mkFEnvGo env.consts
  ⟨env, p.2, p.1, none, none, by cases md <;> trivial⟩

namespace FEnv

/-- Indexed lookup, bounded by the visibility counter (`= Env.find?` for
`mkFEnv`, which hides nothing). When an `overlay` is present, it is consulted
first; an entry found in `overlay` with counter `≥ visibleBelow` hides any
older entry in `idx` (matching single-map overwrite semantics). -/
@[specialize md] def find? (fe : FEnv md) (n : Key md) : Option (ConstantInfo md) :=
  match fe.overlay with
  | none =>
    match fe.idx[n]? with
    | some (c, ci) => if c < fe.visibleBelow then some ci else none
    | none => none
  | some ov =>
    match ov[n]? with
    | some (c, ci) => if c < fe.visibleBelow then some ci else none
    | none =>
      match fe.idx[n]? with
      | some (c, ci) => if c < fe.visibleBelow then some ci else none
      | none => none

/-- Direct borrowed bucket probe for `.anon` mode, fusing `c < vis` into the
hit branch so no intermediate `Option (Nat × ConstantInfo .anon)` is allocated. -/
def findBucketAnon (vis : @& Nat) (n : @& Key .anon) :
    @& Std.DHashMap.Internal.AssocList (Key .anon) (fun _ => Nat × ConstantInfo .anon) →
    Option (ConstantInfo .anon)
  | .nil => none
  | .cons k p t =>
    if Key.beqPtr k n then
      if p.1 < vis then some p.2 else none
    else findBucketAnon vis n t

/-- Direct borrowed bucket probe for `.meta` mode. -/
def findBucketMeta (vis : @& Nat) (n : @& Key .meta) :
    @& Std.DHashMap.Internal.AssocList (Key .meta) (fun _ => Nat × ConstantInfo .meta) →
    Option (ConstantInfo .meta)
  | .nil => none
  | .cons k p t =>
    if Key.beqPtr k n then
      if p.1 < vis then some p.2 else none
    else findBucketMeta vis n t

/-- Direct borrowed bucket probe for `.source` mode. -/
def findBucketSource (vis : @& Nat) (n : @& Key .source) :
    @& Std.DHashMap.Internal.AssocList (Key .source) (fun _ => Nat × ConstantInfo .source) →
    Option (ConstantInfo .source)
  | .nil => none
  | .cons k p t =>
    if Key.beqPtr k n then
      if p.1 < vis then some p.2 else none
    else findBucketSource vis n t

/-- Direct borrowed overlay bucket probe for `.anon` mode: if `n` hits in the
overlay bucket, apply `visibleBelow` directly without falling through; on a
miss, probe `baseIdx` reusing the already-computed unboxed hash `h`. -/
def findBucketOvAnon (vis : @& Nat) (n : @& Key .anon) (h : UInt64)
    (baseIdx : @& Std.HashMap (Key .anon) (Nat × ConstantInfo .anon)) :
    @& Std.DHashMap.Internal.AssocList (Key .anon) (fun _ => Nat × ConstantInfo .anon) →
    Option (ConstantInfo .anon)
  | .nil =>
    let buckets := baseIdx.inner.inner.buckets
    let idx := Std.DHashMap.Internal.mkIdx buckets.size baseIdx.inner.wf.size_buckets_pos h
    findBucketAnon vis n buckets[idx.1]
  | .cons k p t =>
    if Key.beqPtr k n then
      if p.1 < vis then some p.2 else none
    else findBucketOvAnon vis n h baseIdx t

/-- Direct borrowed overlay bucket probe for `.meta` mode. -/
def findBucketOvMeta (vis : @& Nat) (n : @& Key .meta) (h : UInt64)
    (baseIdx : @& Std.HashMap (Key .meta) (Nat × ConstantInfo .meta)) :
    @& Std.DHashMap.Internal.AssocList (Key .meta) (fun _ => Nat × ConstantInfo .meta) →
    Option (ConstantInfo .meta)
  | .nil =>
    let buckets := baseIdx.inner.inner.buckets
    let idx := Std.DHashMap.Internal.mkIdx buckets.size baseIdx.inner.wf.size_buckets_pos h
    findBucketMeta vis n buckets[idx.1]
  | .cons k p t =>
    if Key.beqPtr k n then
      if p.1 < vis then some p.2 else none
    else findBucketOvMeta vis n h baseIdx t

/-- Direct borrowed overlay bucket probe for `.source` mode. -/
def findBucketOvSource (vis : @& Nat) (n : @& Key .source) (h : UInt64)
    (baseIdx : @& Std.HashMap (Key .source) (Nat × ConstantInfo .source)) :
    @& Std.DHashMap.Internal.AssocList (Key .source) (fun _ => Nat × ConstantInfo .source) →
    Option (ConstantInfo .source)
  | .nil =>
    let buckets := baseIdx.inner.inner.buckets
    let idx := Std.DHashMap.Internal.mkIdx buckets.size baseIdx.inner.wf.size_buckets_pos h
    findBucketSource vis n buckets[idx.1]
  | .cons k p t =>
    if Key.beqPtr k n then
      if p.1 < vis then some p.2 else none
    else findBucketOvSource vis n h baseIdx t

private theorem findBucketAnon_eq (vis : Nat) (n : Key .anon)
    (bkt : Std.DHashMap.Internal.AssocList (Key .anon) (fun _ => Nat × ConstantInfo .anon)) :
    findBucketAnon vis n bkt =
      match bkt.get? n with
      | some (c, ci) => if c < vis then some ci else none
      | none => none := by
  induction bkt with
  | nil => rfl
  | cons k p t ih =>
    unfold findBucketAnon Std.DHashMap.Internal.AssocList.get?
    rw [Key.beqPtr_eq]
    have hbeq : (k == n) = decide (k = n) := rfl
    rw [hbeq]
    cases decide (k = n) <;> simp [ih]

private theorem findBucketMeta_eq (vis : Nat) (n : Key .meta)
    (bkt : Std.DHashMap.Internal.AssocList (Key .meta) (fun _ => Nat × ConstantInfo .meta)) :
    findBucketMeta vis n bkt =
      match bkt.get? n with
      | some (c, ci) => if c < vis then some ci else none
      | none => none := by
  induction bkt with
  | nil => rfl
  | cons k p t ih =>
    unfold findBucketMeta Std.DHashMap.Internal.AssocList.get?
    rw [Key.beqPtr_eq]
    have hbeq : (k == n) = decide (k = n) := rfl
    rw [hbeq]
    cases decide (k = n) <;> simp [ih]

private theorem findBucketSource_eq (vis : Nat) (n : Key .source)
    (bkt : Std.DHashMap.Internal.AssocList (Key .source) (fun _ => Nat × ConstantInfo .source)) :
    findBucketSource vis n bkt =
      match bkt.get? n with
      | some (c, ci) => if c < vis then some ci else none
      | none => none := by
  induction bkt with
  | nil => rfl
  | cons k p t ih =>
    unfold findBucketSource Std.DHashMap.Internal.AssocList.get?
    rw [Key.beqPtr_eq]
    have hbeq : (k == n) = decide (k = n) := rfl
    rw [hbeq]
    cases decide (k = n) <;> simp [ih]

private theorem getElem?_eq_assocList_anon (n : Key .anon)
    (m : Std.HashMap (Key .anon) (Nat × ConstantInfo .anon)) :
    m[n]? =
      let buckets := m.inner.inner.buckets
      let idx := Std.DHashMap.Internal.mkIdx buckets.size m.inner.wf.size_buckets_pos n.hashData
      buckets[idx.1].get? n := by
  rcases m with ⟨⟨raw, wf⟩⟩; rfl

private theorem getElem?_eq_assocList_meta (n : Key .meta)
    (m : Std.HashMap (Key .meta) (Nat × ConstantInfo .meta)) :
    m[n]? =
      let buckets := m.inner.inner.buckets
      let idx := Std.DHashMap.Internal.mkIdx buckets.size m.inner.wf.size_buckets_pos n.hashData
      buckets[idx.1].get? n := by
  rcases m with ⟨⟨raw, wf⟩⟩; rfl

private theorem getElem?_eq_assocList_source (n : Key .source)
    (m : Std.HashMap (Key .source) (Nat × ConstantInfo .source)) :
    m[n]? =
      let buckets := m.inner.inner.buckets
      let idx := Std.DHashMap.Internal.mkIdx buckets.size m.inner.wf.size_buckets_pos n.hashData
      buckets[idx.1].get? n := by
  rcases m with ⟨⟨raw, wf⟩⟩; rfl

private theorem findIdxAnon_eq (vis : Nat) (n : Key .anon)
    (m : Std.HashMap (Key .anon) (Nat × ConstantInfo .anon)) :
    (let buckets := m.inner.inner.buckets
     let idx := Std.DHashMap.Internal.mkIdx buckets.size m.inner.wf.size_buckets_pos n.hashData
     findBucketAnon vis n buckets[idx.1]) =
    match m[n]? with
    | some (c, ci) => if c < vis then some ci else none
    | none => none := by
  dsimp only
  rw [findBucketAnon_eq, ← getElem?_eq_assocList_anon]

private theorem findIdxMeta_eq (vis : Nat) (n : Key .meta)
    (m : Std.HashMap (Key .meta) (Nat × ConstantInfo .meta)) :
    (let buckets := m.inner.inner.buckets
     let idx := Std.DHashMap.Internal.mkIdx buckets.size m.inner.wf.size_buckets_pos n.hashData
     findBucketMeta vis n buckets[idx.1]) =
    match m[n]? with
    | some (c, ci) => if c < vis then some ci else none
    | none => none := by
  dsimp only
  rw [findBucketMeta_eq, ← getElem?_eq_assocList_meta]

private theorem findIdxSource_eq (vis : Nat) (n : Key .source)
    (m : Std.HashMap (Key .source) (Nat × ConstantInfo .source)) :
    (let buckets := m.inner.inner.buckets
     let idx := Std.DHashMap.Internal.mkIdx buckets.size m.inner.wf.size_buckets_pos n.hashData
     findBucketSource vis n buckets[idx.1]) =
    match m[n]? with
    | some (c, ci) => if c < vis then some ci else none
    | none => none := by
  dsimp only
  rw [findBucketSource_eq, ← getElem?_eq_assocList_source]

private theorem findBucketOvAnon_eq (vis : Nat) (n : Key .anon)
    (baseIdx : Std.HashMap (Key .anon) (Nat × ConstantInfo .anon))
    (bkt : Std.DHashMap.Internal.AssocList (Key .anon) (fun _ => Nat × ConstantInfo .anon)) :
    findBucketOvAnon vis n n.hashData baseIdx bkt =
      match bkt.get? n with
      | some (c, ci) => if c < vis then some ci else none
      | none =>
        match baseIdx[n]? with
        | some (c, ci) => if c < vis then some ci else none
        | none => none := by
  induction bkt with
  | nil =>
    simpa [findBucketOvAnon, Std.DHashMap.Internal.AssocList.get?] using
      findIdxAnon_eq vis n baseIdx
  | cons k p t ih =>
    unfold findBucketOvAnon Std.DHashMap.Internal.AssocList.get?
    rw [Key.beqPtr_eq]
    have hbeq : (k == n) = decide (k = n) := rfl
    rw [hbeq]
    cases decide (k = n) <;> simp [ih]

private theorem findBucketOvMeta_eq (vis : Nat) (n : Key .meta)
    (baseIdx : Std.HashMap (Key .meta) (Nat × ConstantInfo .meta))
    (bkt : Std.DHashMap.Internal.AssocList (Key .meta) (fun _ => Nat × ConstantInfo .meta)) :
    findBucketOvMeta vis n n.hashData baseIdx bkt =
      match bkt.get? n with
      | some (c, ci) => if c < vis then some ci else none
      | none =>
        match baseIdx[n]? with
        | some (c, ci) => if c < vis then some ci else none
        | none => none := by
  induction bkt with
  | nil =>
    simpa [findBucketOvMeta, Std.DHashMap.Internal.AssocList.get?] using
      findIdxMeta_eq vis n baseIdx
  | cons k p t ih =>
    unfold findBucketOvMeta Std.DHashMap.Internal.AssocList.get?
    rw [Key.beqPtr_eq]
    have hbeq : (k == n) = decide (k = n) := rfl
    rw [hbeq]
    cases decide (k = n) <;> simp [ih]

private theorem findBucketOvSource_eq (vis : Nat) (n : Key .source)
    (baseIdx : Std.HashMap (Key .source) (Nat × ConstantInfo .source))
    (bkt : Std.DHashMap.Internal.AssocList (Key .source) (fun _ => Nat × ConstantInfo .source)) :
    findBucketOvSource vis n n.hashData baseIdx bkt =
      match bkt.get? n with
      | some (c, ci) => if c < vis then some ci else none
      | none =>
        match baseIdx[n]? with
        | some (c, ci) => if c < vis then some ci else none
        | none => none := by
  induction bkt with
  | nil =>
    simpa [findBucketOvSource, Std.DHashMap.Internal.AssocList.get?] using
      findIdxSource_eq vis n baseIdx
  | cons k p t ih =>
    unfold findBucketOvSource Std.DHashMap.Internal.AssocList.get?
    rw [Key.beqPtr_eq]
    have hbeq : (k == n) = decide (k = n) := rfl
    rw [hbeq]
    cases decide (k = n) <;> simp [ih]

/-- Unboxed monomorphic `FEnv.find?` fast path: dispatches on `md` explicitly,
reads `n.hashData` unboxed, checks `fe.overlay` (1 predicted-not-taken scalar
check when `none`), indexes the bucket array directly without closure
allocation, and compares keys with borrowed `Key.beqPtr`. Swapped in for
`FEnv.find?` by `@[csimp]`. -/
@[specialize md] def find?Fast : {md : Mode} → (fe : @& FEnv md) → (n : @& Key md) →
    Option (ConstantInfo md)
  | .anon, fe, n =>
    match fe.overlay with
    | none =>
      match fe.frozen with
      | some tbl => tbl.findAnon fe.visibleBelow n
      | none =>
        let h := n.hashData
        let buckets := fe.idx.inner.inner.buckets
        let idx := Std.DHashMap.Internal.mkIdx buckets.size fe.idx.inner.wf.size_buckets_pos h
        findBucketAnon fe.visibleBelow n buckets[idx.1]
    | some ov =>
      let h := n.hashData
      let ovBuckets := ov.inner.inner.buckets
      let ovIdx := Std.DHashMap.Internal.mkIdx ovBuckets.size ov.inner.wf.size_buckets_pos h
      findBucketOvAnon fe.visibleBelow n h fe.idx ovBuckets[ovIdx.1]
  | .meta, fe, n =>
    let h := n.hashData
    match fe.overlay with
    | none =>
      let buckets := fe.idx.inner.inner.buckets
      let idx := Std.DHashMap.Internal.mkIdx buckets.size fe.idx.inner.wf.size_buckets_pos h
      findBucketMeta fe.visibleBelow n buckets[idx.1]
    | some ov =>
      let ovBuckets := ov.inner.inner.buckets
      let ovIdx := Std.DHashMap.Internal.mkIdx ovBuckets.size ov.inner.wf.size_buckets_pos h
      findBucketOvMeta fe.visibleBelow n h fe.idx ovBuckets[ovIdx.1]
  | .source, fe, n =>
    let h := n.hashData
    match fe.overlay with
    | none =>
      let buckets := fe.idx.inner.inner.buckets
      let idx := Std.DHashMap.Internal.mkIdx buckets.size fe.idx.inner.wf.size_buckets_pos h
      findBucketSource fe.visibleBelow n buckets[idx.1]
    | some ov =>
      let ovBuckets := ov.inner.inner.buckets
      let ovIdx := Std.DHashMap.Internal.mkIdx ovBuckets.size ov.inner.wf.size_buckets_pos h
      findBucketOvSource fe.visibleBelow n h fe.idx ovBuckets[ovIdx.1]

@[csimp] theorem find?_eq_fast : @FEnv.find? = @FEnv.find?Fast := by
  funext md fe n
  rcases fe with ⟨env, baseIdx, vis, ov, froz, hfroz⟩
  cases md with
  | anon =>
    cases ov with
    | none =>
      cases froz with
      | some tbl =>
        dsimp only [FEnv.find?, FEnv.find?Fast]
        have ha := (hfroz vis n).symm
        cases hget : baseIdx[n]? with
        | none => simpa [hget] using ha
        | some p => rcases p with ⟨c, ci⟩; simpa [hget] using ha
      | none =>
        dsimp only [FEnv.find?, FEnv.find?Fast]
        rw [findIdxAnon_eq]; cases baseIdx[n]? <;> rfl
    | some ovMap =>
      dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findBucketOvAnon_eq, ← getElem?_eq_assocList_anon]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl
  | «meta» =>
    cases ov with
    | none =>
      dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findIdxMeta_eq]; cases baseIdx[n]? <;> rfl
    | some ovMap =>
      dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findBucketOvMeta_eq, ← getElem?_eq_assocList_meta]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl
  | source =>
    cases ov with
    | none =>
      dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findIdxSource_eq]; cases baseIdx[n]? <;> rfl
    | some ovMap =>
      dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findBucketOvSource_eq, ← getElem?_eq_assocList_source]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl

/-- Restrict the view to the first `k` installed constants (task #108).
`O(1)`: a field update on the single linearly-threaded index, preserving any
frozen SoA table (`hFrozen` quantifies over all visibility bounds). -/
def restrictTo (fe : FEnv md) (k : Nat) : FEnv md :=
  { fe with visibleBelow := k }

/-- Attach an empty overlay map so subsequent `push` calls mutate the small
overlay in place without copying a shared/persistent `fe.idx`. -/
@[inline] def withEmptyOverlay (fe : FEnv md) (cap : Nat := 32) : FEnv md :=
  { fe with
    overlay := some (Std.HashMap.emptyWithCapacity cap)
    frozen := none
    hFrozen := by cases md <;> trivial }

/-- The index of the cons-extended environment (`mkFEnv_push`:
`FEnv.push (mkFEnv env) ci = mkFEnv ⟨ci :: env.consts⟩`, definitionally).
The new entry gets the next installation counter, and the visibility
bound advances with it — so a push is visible to everything checked
after it and to nothing checked before (task #108).

When `fe.overlay = some ov`, the new entry is inserted into `ov` and `fe.idx`
is left untouched (zero copies of a shared base map). The `env` and
`visibleBelow` fields stay outside the `match` so `(fe.push ci).env` and
`(fe.push ci).visibleBelow` reduce definitionally for any `fe`. -/
@[specialize md] def push (fe : FEnv md) (ci : ConstantInfo md) : FEnv md :=
  ⟨⟨ci :: fe.env.consts⟩,
   match fe.overlay with
   | none => fe.idx.insert ci.name (fe.visibleBelow, ci)
   | some _ => fe.idx,
   fe.visibleBelow + 1,
   match fe.overlay with
   | none => none
   | some ov => some (ov.insert ci.name (fe.visibleBelow, ci)),
   none,
   by cases md <;> trivial⟩

/-- Monomorphic `FEnv.push` fast path: dispatches on `md` explicitly so
`Std.HashMap.insert` specializes with unboxed `Key.hashData` and direct
`Key.beqPtr` instead of allocating two closures per insert. Destructures `fe`
once so whichever map is updated (`idx` or `ov`) stays RC-unique. -/
def pushAnon (fe : FEnv .anon) (ci : ConstantInfo .anon) : FEnv .anon :=
  match fe with
  | ⟨env, idx, vis, none, _, _⟩ =>
    ⟨⟨ci :: env.consts⟩, idx.insert ci.name (vis, ci), vis + 1, none, none, trivial⟩
  | ⟨env, idx, vis, some ov, _, _⟩ =>
    ⟨⟨ci :: env.consts⟩, idx, vis + 1, some (ov.insert ci.name (vis, ci)), none, trivial⟩

def pushMeta (fe : FEnv .meta) (ci : ConstantInfo .meta) : FEnv .meta :=
  match fe with
  | ⟨env, idx, vis, none, _, _⟩ =>
    ⟨⟨ci :: env.consts⟩, idx.insert ci.name (vis, ci), vis + 1, none, none, trivial⟩
  | ⟨env, idx, vis, some ov, _, _⟩ =>
    ⟨⟨ci :: env.consts⟩, idx, vis + 1, some (ov.insert ci.name (vis, ci)), none, trivial⟩

def pushSource (fe : FEnv .source) (ci : ConstantInfo .source) : FEnv .source :=
  match fe with
  | ⟨env, idx, vis, none, _, _⟩ =>
    ⟨⟨ci :: env.consts⟩, idx.insert ci.name (vis, ci), vis + 1, none, none, trivial⟩
  | ⟨env, idx, vis, some ov, _, _⟩ =>
    ⟨⟨ci :: env.consts⟩, idx, vis + 1, some (ov.insert ci.name (vis, ci)), none, trivial⟩

@[specialize md] def pushFast : {md : Mode} → (fe : FEnv md) → (ci : ConstantInfo md) → FEnv md
  | .anon, fe, ci => pushAnon fe ci
  | .meta, fe, ci => pushMeta fe ci
  | .source, fe, ci => pushSource fe ci

@[csimp] theorem push_eq_fast : @FEnv.push = @FEnv.pushFast := by
  funext md fe ci
  rcases fe with ⟨env, idx, vis, ov, froz, hfroz⟩
  cases md <;> cases ov <;> rfl

/-! ### Overlay equivalence and lookup lemmas -/

/-- Effective `(counter, constant)` entry of `fe` at `n`, consulting
`overlay` first and falling back to `idx`. -/
def mergedIdxGet? (fe : FEnv md) (n : Key md) : Option (Nat × ConstantInfo md) :=
  match fe.overlay with
  | none => fe.idx[n]?
  | some ov =>
    match ov[n]? with
    | some p => some p
    | none => fe.idx[n]?

/-- `FEnv.find?` factors unconditionally through `mergedIdxGet?`. -/
theorem find?_eq_mergedIdxGet? (fe : FEnv md) (n : Key md) :
    fe.find? n =
      match fe.mergedIdxGet? n with
      | some (c, ci) => if c < fe.visibleBelow then some ci else none
      | none => none := by
  unfold FEnv.find? FEnv.mergedIdxGet?
  cases fe.overlay with
  | none => rfl
  | some ov =>
    dsimp only
    cases ov[n]? <;> rfl

/-- Attaching an empty overlay to a flat `FEnv` preserves `mergedIdxGet?`. -/
theorem mergedIdxGet?_withEmptyOverlay {fe : FEnv md} (hov : fe.overlay = none)
    (cap : Nat := 32) (n : Key md) :
    (fe.withEmptyOverlay cap).mergedIdxGet? n = fe.mergedIdxGet? n := by
  unfold FEnv.mergedIdxGet? FEnv.withEmptyOverlay
  simp only [hov, Std.HashMap.getElem?_emptyWithCapacity]

/-- Attaching an empty overlay to a flat `FEnv` leaves `find?` unchanged. -/
theorem find?_withEmptyOverlay {fe : FEnv md} (hov : fe.overlay = none) (cap : Nat := 32) :
    (fe.withEmptyOverlay cap).find? = fe.find? := by
  funext n
  rw [find?_eq_mergedIdxGet?, find?_eq_mergedIdxGet?, mergedIdxGet?_withEmptyOverlay hov cap n]
  rfl

/-- Pushing a constant onto any `FEnv` (flat or overlay-backed) updates
`mergedIdxGet?` at `ci.name` to `(fe.visibleBelow, ci)`. -/
theorem mergedIdxGet?_push (fe : FEnv md) (ci : ConstantInfo md) (n : Key md) :
    (fe.push ci).mergedIdxGet? n =
      if ci.name == n then some (fe.visibleBelow, ci) else fe.mergedIdxGet? n := by
  rcases fe with ⟨env, idx, vis, ov, froz, hfroz⟩
  unfold FEnv.mergedIdxGet? FEnv.push
  cases ov with
  | none =>
    simp only [Std.HashMap.getElem?_insert]
  | some ov =>
    dsimp only
    rw [Std.HashMap.getElem?_insert]
    by_cases hn : ci.name == n
    · simp [hn]
    · simp [hn]

/-- Two `FEnv`s represent the exact same logical environment, visibility bound,
and counter-indexed map (e.g. a flat `FEnv` and its overlay-backed twin). -/
def OverlayEquiv (fe₁ fe₂ : FEnv md) : Prop :=
  fe₁.env = fe₂.env ∧ fe₁.visibleBelow = fe₂.visibleBelow ∧
  ∀ n, fe₁.mergedIdxGet? n = fe₂.mergedIdxGet? n

theorem OverlayEquiv.refl (fe : FEnv md) : OverlayEquiv fe fe :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem OverlayEquiv.symm {fe₁ fe₂ : FEnv md} (h : OverlayEquiv fe₁ fe₂) :
    OverlayEquiv fe₂ fe₁ :=
  ⟨h.1.symm, h.2.1.symm, fun n => (h.2.2 n).symm⟩

theorem OverlayEquiv.trans {fe₁ fe₂ fe₃ : FEnv md}
    (h₁ : OverlayEquiv fe₁ fe₂) (h₂ : OverlayEquiv fe₂ fe₃) :
    OverlayEquiv fe₁ fe₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun n => (h₁.2.2 n).trans (h₂.2.2 n)⟩

theorem OverlayEquiv.withEmptyOverlay {fe : FEnv md} (hov : fe.overlay = none)
    (cap : Nat := 32) : OverlayEquiv fe (fe.withEmptyOverlay cap) :=
  ⟨rfl, rfl, fun n => (mergedIdxGet?_withEmptyOverlay hov cap n).symm⟩

theorem OverlayEquiv.find? {fe₁ fe₂ : FEnv md} (h : OverlayEquiv fe₁ fe₂) :
    fe₁.find? = fe₂.find? := by
  funext n
  rw [find?_eq_mergedIdxGet?, find?_eq_mergedIdxGet?, h.2.1, h.2.2 n]

theorem OverlayEquiv.restrictTo {fe₁ fe₂ : FEnv md} (h : OverlayEquiv fe₁ fe₂) (k : Nat) :
    OverlayEquiv (fe₁.restrictTo k) (fe₂.restrictTo k) :=
  ⟨h.1, rfl, h.2.2⟩

theorem OverlayEquiv.push {fe₁ fe₂ : FEnv md} (h : OverlayEquiv fe₁ fe₂)
    (ci : ConstantInfo md) : OverlayEquiv (fe₁.push ci) (fe₂.push ci) := by
  refine ⟨by simp [FEnv.push, h.1], by simp [FEnv.push, h.2.1], fun n => ?_⟩
  rw [mergedIdxGet?_push, mergedIdxGet?_push, h.2.1, h.2.2 n]

/-- Pushing `ci` onto overlay-equivalent `FEnv`s yields identical `find?`. -/
theorem push_overlay_find? {fe₁ fe₂ : FEnv md} (h : OverlayEquiv fe₁ fe₂)
    (ci : ConstantInfo md) :
    (fe₁.push ci).find? = (fe₂.push ci).find? :=
  (h.push ci).find?

/-- Pushing `ci` onto `fe.withEmptyOverlay` yields the same `find?` as pushing
onto `fe` directly (unconditionally, whenever `fe.overlay = none`). -/
theorem push_withEmptyOverlay_find? {fe : FEnv md} (hov : fe.overlay = none)
    (ci : ConstantInfo md) (cap : Nat := 32) :
    ((fe.withEmptyOverlay cap).push ci).find? = (fe.push ci).find? :=
  ((OverlayEquiv.withEmptyOverlay hov cap).push ci).find?.symm

/-- Lookup after `FEnv.push` (flat or overlay-backed) when all stored counters
are strictly below `fe.visibleBelow`. -/
theorem push_find?_of_bounded {fe : FEnv md}
    (hb : ∀ k c ci, fe.mergedIdxGet? k = some (c, ci) → c < fe.visibleBelow)
    (ci : ConstantInfo md) (n : Key md) :
    (fe.push ci).find? n = if ci.name == n then some ci else fe.find? n := by
  rw [find?_eq_mergedIdxGet?, mergedIdxGet?_push, find?_eq_mergedIdxGet?]
  have hvb : (fe.push ci).visibleBelow = fe.visibleBelow + 1 := rfl
  rw [hvb]
  by_cases hn : ci.name == n
  · simp [hn]
  · simp only [hn]
    cases hget : fe.mergedIdxGet? n with
    | none => rfl
    | some p =>
      have hlt : p.1 < fe.visibleBelow := hb n p.1 p.2 hget
      simp [hlt, Nat.lt_succ_of_lt hlt]

/-- Indexed projection-table lookup (`= Env.findProj?` for `mkFEnv`). -/
@[specialize md] def findProj? (fe : FEnv md) (T : Key md) (i : Nat) : Option (ProjEntry md) :=
  match fe.find? (projTableName T) with
  | some (.projInfo tbl) => if i < tbl.numFields then some (tbl.entry i) else none
  | _ => none

/-- `towerSlotsAll` through the index. -/
@[specialize md] def towerSlotsAllF (fe : FEnv md) (T : Key md) (nF : Nat) : Bool :=
  (List.range nF).all fun j => (fe.findProj? T j).isSome

/-- `andRescueSlots` through the index. -/
@[specialize md] def andRescueSlotsF (fe : FEnv md) (ctor : Key md) (nP : Nat) (ust : List Level) : Bool :=
  andRescueSlotsOf fe.findProj? ctor nP ust

/-- `recSlotsAll` through the index. -/
@[specialize md] def recSlotsAllF (fe : FEnv md) (T : Key md) (nF : Nat) : Bool :=
  (List.range nF).all fun j =>
    match fe.find? (projFnName T j) with
    | some (.recInfo _ _ _ _) => true
    | _ => false

/-! ### Freezing `.anon` `FEnv` into a `FlatFEnvTable` -/

def nextPow2Go (target cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 => if target ≤ cur then cur else nextPow2Go target (cur * 2) fuel

theorem nextPow2Go_pow2 (target : Nat) :
    ∀ (fuel cur : Nat), (∃ k, cur = 2 ^ k) → ∃ k, nextPow2Go target cur fuel = 2 ^ k
  | 0, _, h => h
  | fuel + 1, cur, ⟨k, hk⟩ => by
    unfold nextPow2Go
    by_cases hle : target ≤ cur
    · rw [ite_eq_left hle]; exact ⟨k, hk⟩
    · rw [ite_eq_right hle]
      exact nextPow2Go_pow2 target fuel (cur * 2) ⟨k + 1, by rw [hk, Nat.pow_succ]⟩

theorem nextPow2Go_le (target : Nat) :
    ∀ (fuel cur m : Nat), cur ≤ 2 ^ m → nextPow2Go target cur fuel ≤ 2 ^ (m + fuel)
  | 0, cur, m, h => h
  | fuel + 1, cur, m, h => by
    unfold nextPow2Go
    by_cases hle : target ≤ cur
    · rw [ite_eq_left hle]
      exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [ite_eq_right hle]
      have h2 : cur * 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have hrec := nextPow2Go_le target fuel (cur * 2) (m + 1) h2
      rwa [show m + 1 + fuel = m + (fuel + 1) by omega] at hrec

theorem nextPow2Go_ge (target : Nat) :
    ∀ (fuel cur : Nat), target ≤ cur * 2 ^ fuel → target ≤ nextPow2Go target cur fuel
  | 0, cur, h => by simpa [nextPow2Go] using h
  | fuel + 1, cur, h => by
    unfold nextPow2Go
    by_cases hle : target ≤ cur
    · rw [ite_eq_left hle]; exact hle
    · rw [ite_eq_right hle]
      apply nextPow2Go_ge target fuel (cur * 2)
      have heq : cur * 2 * 2 ^ fuel = cur * 2 ^ (fuel + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ fuel) 2]
      rw [heq]; exact h

def dummyKeyAnon : Key .anon := .role .nat
def dummyCIAnon : ConstantInfo .anon := .axiomInfo ⟨.role .nat, [], .sort .zero⟩

private theorem mod_step_eq {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    {slot : USize} (hslot : slot.toNat < cap) :
    ((slot + 1) &&& (cap - 1).toUSize).toNat = (slot.toNat + 1) % cap := by
  have hadd : (slot + 1).toNat = slot.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]
    have hlt2 : slot.toNat + 1 < USize.size := by omega
    exact Nat.mod_eq_of_lt hlt2
  rw [fenv_usize_land_mask_eq_mod hpow hlt, hadd]

private theorem mod_add_step (cap s d : Nat) :
    ((s + 1) % cap + d) % cap = (s + (d + 1)) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + 1 + d = s + (d + 1) by omega]

private theorem mod_dist_add {cap s j : Nat} (hs : s < cap) (hj : j < cap) :
    (s + (j + cap - s) % cap) % cap = j := by
  by_cases h : s ≤ j
  · have h1 : (j + cap - s) % cap = j - s := by
      rw [show j + cap - s = (j - s) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show s + (j - s) = j by omega, Nat.mod_eq_of_lt hj]
  · have h1 : (j + cap - s) % cap = j + cap - s := Nat.mod_eq_of_lt (by omega)
    rw [h1, show s + (j + cap - s) = j + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem mod_dist_eq_of_add {cap s d : Nat} (hs : s < cap) (hd : d < cap) :
    ((s + d) % cap + cap - s) % cap = d := by
  by_cases h : s + d < cap
  · rw [Nat.mod_eq_of_lt h, show s + d + cap - s = d + cap by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hlt : s + d - cap < cap := by omega
    have hmod : (s + d) % cap = s + d - cap := by
      calc (s + d) % cap = ((s + d - cap) + cap) % cap := by congr 1; omega
        _ = (s + d - cap) % cap := Nat.add_mod_right _ _
        _ = s + d - cap := Nat.mod_eq_of_lt hlt
    rw [hmod, show s + d - cap + cap - s = d by omega, Nat.mod_eq_of_lt hd]

private theorem mod_add_ne_of_lt_dist {cap s j d : Nat} (hs : s < cap) (hj : j < cap)
    (hd : d < (j + cap - s) % cap) : (s + d) % cap ≠ j := by
  intro heq
  have hcap : 0 < cap := by omega
  have hdlt : d < cap := Nat.lt_trans hd (Nat.mod_lt _ hcap)
  have h1 := mod_dist_eq_of_add hs hdlt
  rw [heq] at h1
  omega

private theorem mod_dist_step {cap s j : Nat} (hs : s < cap) (hj : j < cap) (hne : s ≠ j) :
    0 < (j + cap - s) % cap ∧
    (j + cap - (s + 1) % cap) % cap + 1 = (j + cap - s) % cap := by
  by_cases h : s < j
  · have h1 : (j + cap - s) % cap = j - s := by
      rw [show j + cap - s = (j - s) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hs1 : (s + 1) % cap = s + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (j + cap - (s + 1)) % cap = j - s - 1 := by
      rw [show j + cap - (s + 1) = (j - s - 1) + cap by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, hs1, h2]; omega
  · have hlt : j < s := by omega
    have h1 : (j + cap - s) % cap = j + cap - s := Nat.mod_eq_of_lt (by omega)
    by_cases hs1 : s + 1 < cap
    · rw [Nat.mod_eq_of_lt hs1, h1, Nat.mod_eq_of_lt (by omega)]; omega
    · have hseq : s + 1 = cap := by omega
      rw [hseq, Nat.mod_self, h1, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]; omega

def findEmptySlot (hashes : @& Array UInt32)
    (hpow : ∃ k, hashes.size = 2 ^ k) (hlt : hashes.size < USize.size)
    (mask : USize) (hmask : mask = (hashes.size - 1).toUSize)
    (slot : USize) (hslot : slot.toNat < hashes.size) (fuel : USize) : USize :=
  if hf : fuel = 0 then hashes.size.toUSize
  else
    if hashes.uget slot hslot == 0 then slot
    else
      let next := (slot + 1) &&& mask
      have hnext : next.toNat < hashes.size := by
        dsimp only [next]; rw [hmask]; exact fenv_usize_land_mask_lt hpow hlt (slot + 1)
      findEmptySlot hashes hpow hlt mask hmask next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [fenv_usize_toNat_sub_one hf]; omega

private theorem findEmptySlot_spec (hashes : Array UInt32)
    (hpow : ∃ k, hashes.size = 2 ^ k) (hlt : hashes.size < USize.size)
    (mask : USize) (hmask : mask = (hashes.size - 1).toUSize) :
    ∀ (fuelN : Nat) (fuel slot : USize) (hslot : slot.toNat < hashes.size),
      fuel.toNat = fuelN →
      (∃ d < fuelN, hashes[(slot.toNat + d) % hashes.size]'(Nat.mod_lt _ (by omega)) = 0) →
      ∃ d₀ < fuelN,
        (findEmptySlot hashes hpow hlt mask hmask slot hslot fuel).toNat =
          (slot.toNat + d₀) % hashes.size ∧
        hashes[(slot.toNat + d₀) % hashes.size]'(Nat.mod_lt _ (by omega)) = 0 ∧
        ∀ d < d₀, hashes[(slot.toNat + d) % hashes.size]'(Nat.mod_lt _ (by omega)) ≠ 0
  | 0, _, _, _, _, ⟨_, hd, _⟩ => by omega
  | fuelN + 1, fuel, slot, hslot, hfn, ⟨d, hd, hzd⟩ => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hfn; simp at hfn
    unfold findEmptySlot
    rw [dite_eq_right hfne]
    by_cases hz : hashes.uget slot hslot = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      refine ⟨0, Nat.zero_lt_succ _, ?_, ?_, fun _ h0 => by omega⟩
      · rw [Nat.add_zero, Nat.mod_eq_of_lt hslot]
      · simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot]
        exact hz
    · have hbeq : (hashes.uget slot hslot == 0) = false := beq_false_of_ne hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hdpos : 0 < d := by
        cases d with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at hzd
          exact absurd hzd hz
        | succ d' => exact Nat.zero_lt_succ d'
      let next := (slot + 1) &&& mask
      have hnextNat : next.toNat = (slot.toNat + 1) % hashes.size := by
        dsimp only [next]; rw [hmask]; exact mod_step_eq hpow hlt hslot
      have hnext : next.toNat < hashes.size := by
        dsimp only [next]; rw [hmask]; exact fenv_usize_land_mask_lt hpow hlt (slot + 1)
      have hfn' : (fuel - 1).toNat = fuelN := by
        rw [fenv_usize_toNat_sub_one hfne, hfn]; omega
      have hex' : ∃ d' < fuelN,
          hashes[(next.toNat + d') % hashes.size]'(Nat.mod_lt _ (by omega)) = 0 := by
        refine ⟨d - 1, by omega, ?_⟩
        have hidx : (next.toNat + (d - 1)) % hashes.size = (slot.toNat + d) % hashes.size := by
          rw [hnextNat, mod_add_step, show d - 1 + 1 = d by omega]
        simpa only [hidx] using hzd
      obtain ⟨d₀', hd₀', hres, hz₀, hnz⟩ :=
        findEmptySlot_spec hashes hpow hlt mask hmask fuelN (fuel - 1) next hnext hfn' hex'
      refine ⟨d₀' + 1, by omega, ?_, ?_, ?_⟩
      · rw [hres, hnextNat, mod_add_step]
      · simpa only [hnextNat, mod_add_step] using hz₀
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot]
          exact hz
        | succ k' =>
          have hidx : (slot.toNat + (k' + 1)) % hashes.size = (next.toNat + k') % hashes.size := by
            rw [hnextNat, mod_add_step]
          simpa only [hidx] using hnz k' (by omega)

private theorem exists_zero_of_countP_lt : ∀ {n : Nat} {p : Nat → Bool},
    (List.range n).countP p < n → ∃ i < n, p i = false
  | 0, _, h => by omega
  | n + 1, p, h => by
    rw [List.range_succ, List.countP_append, List.countP_singleton] at h
    cases hp : p n with
    | false => exact ⟨n, Nat.lt_succ_self n, hp⟩
    | true =>
      simp only [hp, ↓reduceIte] at h
      obtain ⟨i, hi, hpi⟩ := exists_zero_of_countP_lt (n := n) (p := p) (by omega)
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

private theorem countP_range_set_le (p q : Nat → Bool) (s : Nat)
    (hother : ∀ i, i ≠ s → q i = p i) :
    ∀ n, (List.range n).countP q ≤ (List.range n).countP p + 1
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_singleton,
      List.countP_singleton]
    by_cases hns : n = s
    · subst hns
      have hsame : (List.range n).countP q = (List.range n).countP p := by
        apply List.countP_congr
        intro i hi
        have hlt : i < n := List.mem_range.mp hi
        rw [hother i (by omega)]
      rw [hsame]
      cases q n <;> cases p n <;> simp <;> omega
    · rw [hother n hns]
      have ih := countP_range_set_le p q s hother n
      cases p n <;> simp <;> omega

structure FlatBuild (cap : Nat) where
  roleVis  : Array Nat
  roleVals : Array (ConstantInfo .anon)
  hashes   : Array UInt32
  vis      : Array Nat
  keys     : Array (Key .anon)
  vals     : Array (ConstantInfo .anon)
  mask     : USize
  hRole    : roleVis.size = 128 ∧ roleVals.size = 128
  hTab     : hashes.size = cap ∧ vis.size = cap ∧ keys.size = cap ∧ vals.size = cap ∧
             mask = (cap - 1).toUSize

def FlatBuild.empty (cap : Nat) : FlatBuild cap where
  roleVis  := Array.replicate 128 0
  roleVals := Array.replicate 128 dummyCIAnon
  hashes   := Array.replicate cap 0
  vis      := Array.replicate cap 0
  keys     := Array.replicate cap dummyKeyAnon
  vals     := Array.replicate cap dummyCIAnon
  mask     := (cap - 1).toUSize
  hRole    := ⟨Array.size_replicate, Array.size_replicate⟩
  hTab     := ⟨Array.size_replicate, Array.size_replicate, Array.size_replicate,
               Array.size_replicate, rfl⟩

def FlatBuild.insert {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (b : FlatBuild cap) (k : Key .anon) (c : Nat) (ci : ConstantInfo .anon) : FlatBuild cap :=
  let ⟨roleVis, roleVals, hashes, vis, keys, vals, mask, hRole, hTab⟩ := b
  match k with
  | .role r =>
    let i := r.toIdx
    have hi : i < 128 := r.toIdx_lt
    have hiU : i.toUSize.toNat < 128 := by
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi fenv_cap128_lt_usize)]
      exact hi
    let roleVis' := roleVis.uset i.toUSize (c + 1) (by rw [hRole.1]; exact hiU)
    let roleVals' := roleVals.uset i.toUSize ci (by rw [hRole.2]; exact hiU)
    ⟨roleVis', roleVals', hashes, vis, keys, vals, mask,
     ⟨by simp [roleVis', hRole.1], by simp [roleVals', hRole.2]⟩, hTab⟩
  | _ =>
    let fh := flatKeyHash k.hashData
    let slot := (fh >>> 1).toUSize &&& mask
    have hpow' : ∃ m, hashes.size = 2 ^ m := hTab.1.symm ▸ hpow
    have hlt' : hashes.size < USize.size := hTab.1.symm ▸ hlt
    have hmask' : mask = (hashes.size - 1).toUSize := by rw [hTab.1]; exact hTab.2.2.2.2
    have hslot : slot.toNat < hashes.size := by
      dsimp only [slot]; rw [hmask']; exact fenv_usize_land_mask_lt hpow' hlt' _
    let s := findEmptySlot hashes hpow' hlt' mask hmask' slot hslot hashes.size.toUSize
    if hs : s.toNat < hashes.size then
      let hashes' := hashes.uset s fh hs
      let vis' := vis.uset s c (by rw [hTab.2.1, ← hTab.1]; exact hs)
      let keys' := keys.uset s k (by rw [hTab.2.2.1, ← hTab.1]; exact hs)
      let vals' := vals.uset s ci (by rw [hTab.2.2.2.1, ← hTab.1]; exact hs)
      ⟨roleVis, roleVals, hashes', vis', keys', vals', mask, hRole,
       ⟨by simp [hashes', hTab.1], by simp [vis', hTab.2.1],
        by simp [keys', hTab.2.2.1], by simp [vals', hTab.2.2.2.1], hTab.2.2.2.2⟩⟩
    else
      ⟨roleVis, roleVals, hashes, vis, keys, vals, mask, hRole, hTab⟩

def startSlotAnon (cap : Nat) (k : Key .anon) : Nat :=
  ((flatKeyHash k.hashData) >>> 1).toNat % cap

private structure FlatBuildInv (cap : Nat)
    (seen : List (Key .anon × (Nat × ConstantInfo .anon))) (b : FlatBuild cap) : Prop where
  hOcc : (List.range cap).countP (fun j => b.hashes[j]! != 0) ≤ seen.length
  hEntry : ∀ (j : Nat) (hj : j < cap),
    b.hashes[j]'(by rw [b.hTab.1]; exact hj) ≠ 0 →
      b.hashes[j]'(by rw [b.hTab.1]; exact hj) =
        flatKeyHash (b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj)).hashData ∧
      (∀ r, b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj) ≠ .role r) ∧
      (b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj),
        (b.vis[j]'(by rw [b.hTab.2.1]; exact hj),
         b.vals[j]'(by rw [b.hTab.2.2.2.1]; exact hj))) ∈ seen
  hUnique : ∀ (j₁ j₂ : Nat) (h₁ : j₁ < cap) (h₂ : j₂ < cap),
    b.hashes[j₁]'(by rw [b.hTab.1]; exact h₁) ≠ 0 →
    b.hashes[j₂]'(by rw [b.hTab.1]; exact h₂) ≠ 0 →
    b.keys[j₁]'(by rw [b.hTab.2.2.1]; exact h₁) =
      b.keys[j₂]'(by rw [b.hTab.2.2.1]; exact h₂) → j₁ = j₂
  hContig : ∀ (j : Nat) (hj : j < cap),
    b.hashes[j]'(by rw [b.hTab.1]; exact hj) ≠ 0 →
    ∀ d < (j + cap - startSlotAnon cap (b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj))) % cap,
      b.hashes[(startSlotAnon cap (b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj)) + d) % cap]'(
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) b.hTab.1.symm) ≠ 0
  hMemNonRole : ∀ k c ci, (∀ r, k ≠ .role r) → (k, (c, ci)) ∈ seen →
    ∃ (j : Nat) (hj : j < cap),
      b.hashes[j]'(by rw [b.hTab.1]; exact hj) ≠ 0 ∧
      b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj) = k ∧
      b.vis[j]'(by rw [b.hTab.2.1]; exact hj) = c ∧
      b.vals[j]'(by rw [b.hTab.2.2.2.1]; exact hj) = ci
  hRoleAgree : ∀ r : Role,
    (∀ c ci, (.role r, (c, ci)) ∈ seen →
      b.roleVis[r.toIdx]'(by rw [b.hRole.1]; exact r.toIdx_lt) = c + 1 ∧
      b.roleVals[r.toIdx]'(by rw [b.hRole.2]; exact r.toIdx_lt) = ci) ∧
    ((∀ p, (.role r, p) ∉ seen) →
      b.roleVis[r.toIdx]'(by rw [b.hRole.1]; exact r.toIdx_lt) = 0)

private theorem flatBuildInv_empty (cap : Nat) :
    FlatBuildInv cap [] (FlatBuild.empty cap) where
  hOcc := by
    have h0 : (List.range cap).countP (fun j => (Array.replicate cap (0 : UInt32))[j]! != 0) = 0 := by
      rw [List.countP_eq_zero]
      intro j hj
      have hlt : j < cap := List.mem_range.mp hj
      have hget : (Array.replicate cap (0 : UInt32))[j]! = 0 := by
        rw [getElem!_pos _ j (by simp [hlt])]; simp
      simp [hget]
    exact Nat.le_of_eq h0
  hEntry := fun j hj hnz => by
    simp only [FlatBuild.empty, Array.getElem_replicate] at hnz
    exact absurd rfl hnz
  hUnique := fun j₁ _ h₁ _ hnz => by
    simp only [FlatBuild.empty, Array.getElem_replicate] at hnz
    exact absurd rfl hnz
  hContig := fun j hj hnz => by
    simp only [FlatBuild.empty, Array.getElem_replicate] at hnz
    exact absurd rfl hnz
  hMemNonRole := fun _ _ _ _ hmem => nomatch hmem
  hRoleAgree := fun r =>
    ⟨(fun _ _ hmem => nomatch hmem),
     (fun _ => by simp only [FlatBuild.empty, Array.getElem_replicate])⟩

private theorem flatBuildInv_insert_nonRole {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size)
    {seen : List (Key .anon × (Nat × ConstantInfo .anon))}
    {roleVis : Array Nat} {roleVals : Array (ConstantInfo .anon)}
    {hashes : Array UInt32} {vis : Array Nat} {keys : Array (Key .anon)}
    {vals : Array (ConstantInfo .anon)} {mask : USize}
    {hRole : roleVis.size = 128 ∧ roleVals.size = 128}
    {hTab : hashes.size = cap ∧ vis.size = cap ∧ keys.size = cap ∧ vals.size = cap ∧
            mask = (cap - 1).toUSize}
    (hinv : FlatBuildInv cap seen ⟨roleVis, roleVals, hashes, vis, keys, vals, mask, hRole, hTab⟩)
    (hcap : seen.length < cap)
    (k : Key .anon) (hnrk : ∀ r, k ≠ .role r) (c : Nat) (ci : ConstantInfo .anon)
    (hfresh : ∀ p, (k, p) ∉ seen) :
    let fh := flatKeyHash k.hashData
    let slot := (fh >>> 1).toUSize &&& mask
    have hpow' : ∃ m, hashes.size = 2 ^ m := hTab.1.symm ▸ hpow
    have hlt' : hashes.size < USize.size := hTab.1.symm ▸ hlt
    have hmask' : mask = (hashes.size - 1).toUSize := by rw [hTab.1]; exact hTab.2.2.2.2
    have hslot : slot.toNat < hashes.size := by
      dsimp only [slot]; rw [hmask']; exact fenv_usize_land_mask_lt hpow' hlt' _
    let s := findEmptySlot hashes hpow' hlt' mask hmask' slot hslot hashes.size.toUSize
    FlatBuildInv cap ((k, (c, ci)) :: seen)
      (if hs : s.toNat < hashes.size then
        let hashes' := hashes.uset s fh hs
        let vis' := vis.uset s c (by rw [hTab.2.1, ← hTab.1]; exact hs)
        let keys' := keys.uset s k (by rw [hTab.2.2.1, ← hTab.1]; exact hs)
        let vals' := vals.uset s ci (by rw [hTab.2.2.2.1, ← hTab.1]; exact hs)
        ⟨roleVis, roleVals, hashes', vis', keys', vals', mask, hRole,
         ⟨by simp [hashes', hTab.1], by simp [vis', hTab.2.1],
          by simp [keys', hTab.2.2.1], by simp [vals', hTab.2.2.2.1], hTab.2.2.2.2⟩⟩
      else
        ⟨roleVis, roleVals, hashes, vis, keys, vals, mask, hRole, hTab⟩) := by
  intro fh slot hpow' hlt' hmask' hslot s
  have hcapPos : 0 < cap := by omega
  have hslotNat : slot.toNat = startSlotAnon cap k := by
    dsimp only [slot, startSlotAnon, fh]
    rw [hTab.2.2.2.2, fenv_usize_land_mask_eq_mod hpow hlt, UInt32.toNat_toUSize]
  have hex0 : ∃ e < cap, hashes[e]! = 0 := by
    obtain ⟨e, he, hpf⟩ := exists_zero_of_countP_lt (Nat.lt_of_le_of_lt hinv.hOcc hcap)
    exact ⟨e, he, by simpa using hpf⟩
  obtain ⟨e, he, hze⟩ := hex0
  have hze' : hashes[e]'(by rw [hTab.1]; exact he) = 0 := by
    have := getElem!_pos hashes e (by rw [hTab.1]; exact he)
    rw [this] at hze; exact hze
  have hfuelEq : hashes.size.toUSize.toNat = cap := by
    rw [USize.toNat_ofNat', hTab.1, Nat.mod_eq_of_lt hlt]
  have hexDist : ∃ d < cap,
      hashes[(slot.toNat + d) % hashes.size]'(Nat.mod_lt _ (by omega)) = 0 := by
    refine ⟨(e + cap - slot.toNat) % cap, Nat.mod_lt _ hcapPos, ?_⟩
    have hmod : (slot.toNat + (e + cap - slot.toNat) % cap) % hashes.size = e := by
      rw [hTab.1]; exact mod_dist_add (by rw [← hTab.1]; exact hslot) he
    simpa only [hmod] using hze'
  obtain ⟨d₀, hd₀, hsEq, hsZero, hsBefore⟩ :=
    findEmptySlot_spec hashes hpow' hlt' mask hmask' cap hashes.size.toUSize slot hslot hfuelEq hexDist
  have hsLt : s.toNat < hashes.size := by
    dsimp only [s]; rw [hsEq]; exact Nat.mod_lt _ (by omega)
  have hsLtCap : s.toNat < cap := by rw [← hTab.1]; exact hsLt
  have hsZero' : hashes[s.toNat]'hsLt = 0 := by
    simpa only [s, hsEq] using hsZero
  rw [dite_eq_left hsLt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hle := countP_range_set_le
      (fun j => hashes[j]! != 0)
      (fun j => (hashes.uset s fh hsLt)[j]! != 0) s.toNat
      (fun j hne => by
        by_cases hj : j < cap
        · rw [getElem!_pos _ j (by simp [Array.uset, hTab.1, hj]),
              getElem!_pos _ j (by rw [hTab.1]; exact hj)]
          simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hne)]
        · rw [getElem!_neg _ j (by simp [Array.uset, hTab.1, hj]),
              getElem!_neg _ j (by omega)]) cap
    exact Nat.le_trans hle (Nat.succ_le_succ hinv.hOcc)
  · intro j hj hnz
    by_cases hjs : j = s.toNat
    · subst hjs
      simp only [Array.uset, Array.getElem_set, ↓reduceIte]
      exact ⟨rfl, hnrk, List.mem_cons_self ..⟩
    · simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hjs)] at hnz ⊢
      obtain ⟨hh, hnr, hmem⟩ := hinv.hEntry j hj hnz
      exact ⟨hh, hnr, List.mem_cons_of_mem _ hmem⟩
  · intro j₁ j₂ h₁ h₂ hnz₁ hnz₂ hkeq
    by_cases h₁s : j₁ = s.toNat <;> by_cases h₂s : j₂ = s.toNat
    · omega
    · subst h₁s
      simp only [Array.uset, Array.getElem_set, ↓reduceIte, ite_eq_right (Ne.symm h₂s)] at hnz₂ hkeq
      obtain ⟨_, _, hmem⟩ := hinv.hEntry j₂ h₂ hnz₂
      rw [← hkeq] at hmem
      exact absurd hmem (hfresh _)
    · subst h₂s
      simp only [Array.uset, Array.getElem_set, ↓reduceIte, ite_eq_right (Ne.symm h₁s)] at hnz₁ hkeq
      obtain ⟨_, _, hmem⟩ := hinv.hEntry j₁ h₁ hnz₁
      rw [hkeq] at hmem
      exact absurd hmem (hfresh _)
    · simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm h₁s),
        ite_eq_right (Ne.symm h₂s)] at hnz₁ hnz₂ hkeq
      exact hinv.hUnique j₁ j₂ h₁ h₂ hnz₁ hnz₂ hkeq
  · intro j hj hnz d hd
    by_cases hjs : j = s.toNat
    · subst hjs
      simp only [Array.uset, Array.getElem_set, ↓reduceIte] at hd ⊢
      have hdistEq : (s.toNat + cap - startSlotAnon cap k) % cap = d₀ := by
        dsimp only [s]; rw [hsEq, hTab.1, hslotNat]
        exact mod_dist_eq_of_add (Nat.mod_lt _ hcapPos) hd₀
      rw [hdistEq] at hd
      have hne : (startSlotAnon cap k + d) % cap ≠ s.toNat := by
        rw [← hdistEq] at hd
        exact mod_add_ne_of_lt_dist (Nat.mod_lt _ hcapPos) hsLtCap hd
      simp only [ite_eq_right (Ne.symm hne)]
      have hidx : (startSlotAnon cap k + d) % cap = (slot.toNat + d) % hashes.size := by
        rw [hslotNat, hTab.1]
      simpa only [hidx] using hsBefore d hd
    · simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hjs)] at hnz hd ⊢
      by_cases hds : (startSlotAnon cap (keys[j]'(by rw [hTab.2.2.1]; exact hj)) + d) % cap = s.toNat
      · simp only [hds, ↓reduceIte]
        exact flatKeyHash_ne_zero k.hashData
      · simp only [ite_eq_right (Ne.symm hds)]
        exact hinv.hContig j hj hnz d hd
  · intro k' c' ci' hnr hmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      refine ⟨s.toNat, hsLtCap, ?_, ?_, ?_, ?_⟩
      · simp only [Array.uset, Array.getElem_set, ↓reduceIte]; exact flatKeyHash_ne_zero k.hashData
      · simp only [Array.uset, Array.getElem_set, ↓reduceIte]
      · simp only [Array.uset, Array.getElem_set, ↓reduceIte]
      · simp only [Array.uset, Array.getElem_set, ↓reduceIte]
    · obtain ⟨j, hj, hnz, hkj, hvj, hvalj⟩ := hinv.hMemNonRole k' c' ci' hnr hmem'
      have hne : j ≠ s.toNat := fun heq => by
        subst heq; exact hnz hsZero'
      refine ⟨j, hj, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hne)]
      · exact hnz
      · exact hkj
      · exact hvj
      · exact hvalj
  · intro r
    constructor
    · intro c' ci' hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact absurd rfl (hnrk r)
      · exact (hinv.hRoleAgree r).1 c' ci' hmem'
    · intro hnot
      exact (hinv.hRoleAgree r).2 (fun p hp => hnot p (List.mem_cons_of_mem _ hp))

private theorem flatBuildInv_insert {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    {seen : List (Key .anon × (Nat × ConstantInfo .anon))} {b : FlatBuild cap}
    (hinv : FlatBuildInv cap seen b) (hcap : seen.length < cap)
    (k : Key .anon) (c : Nat) (ci : ConstantInfo .anon)
    (hfresh : ∀ p, (k, p) ∉ seen) :
    FlatBuildInv cap ((k, (c, ci)) :: seen) (b.insert hpow hlt k c ci) := by
  rcases b with ⟨roleVis, roleVals, hashes, vis, keys, vals, mask, hRole, hTab⟩
  cases k with
  | role r =>
    unfold FlatBuild.insert
    dsimp only
    have hiU : r.toIdx.toUSize.toNat = r.toIdx := by
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans r.toIdx_lt fenv_cap128_lt_usize)]
    refine ⟨Nat.le_trans hinv.hOcc (Nat.le_succ _), ?_, hinv.hUnique, hinv.hContig, ?_, ?_⟩
    · intro j hj hnz
      obtain ⟨hh, hnr, hmem⟩ := hinv.hEntry j hj hnz
      exact ⟨hh, hnr, List.mem_cons_of_mem _ hmem⟩
    · intro k' c' ci' hnr hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact absurd rfl (hnr r)
      · exact hinv.hMemNonRole k' c' ci' hnr hmem'
    · intro r'
      constructor
      · intro c' ci' hmem
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq
          simp only [Array.uset, hiU, Array.getElem_set_self, and_self]
        · have hne : r'.toIdx ≠ r.toIdx := fun heq =>
            hfresh (c', ci') (by rw [← Role.toIdx_inj heq]; exact hmem')
          simp only [Array.uset, hiU, Array.getElem_set, ite_eq_right (Ne.symm hne)]
          exact (hinv.hRoleAgree r').1 c' ci' hmem'
      · intro hnot
        have hne : r'.toIdx ≠ r.toIdx := fun heq =>
          hnot (c, ci) (by rw [Role.toIdx_inj heq]; exact List.mem_cons_self ..)
        simp only [Array.uset, hiU, Array.getElem_set, ite_eq_right (Ne.symm hne)]
        exact (hinv.hRoleAgree r').2 (fun p hp => hnot p (List.mem_cons_of_mem _ hp))
  | id addr =>
    exact flatBuildInv_insert_nonRole hpow hlt hinv hcap (.id addr) (fun _ h => nomatch h) c ci hfresh
  | aux base drv =>
    exact flatBuildInv_insert_nonRole hpow hlt hinv hcap (.aux base drv) (fun _ h => nomatch h) c ci hfresh

private theorem foldl_flatBuildInv {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) :
    ∀ (rest seen : List (Key .anon × (Nat × ConstantInfo .anon))) (b : FlatBuild cap),
      FlatBuildInv cap seen b →
      ((rest.map Prod.fst) ++ (seen.map Prod.fst)).Nodup →
      rest.length + seen.length < cap →
      FlatBuildInv cap (rest.reverse ++ seen)
        (rest.foldl (fun acc kv => acc.insert hpow hlt kv.1 kv.2.1 kv.2.2) b)
  | [], seen, b, hinv, _, _ => by simpa using hinv
  | (k, (c, ci)) :: rest, seen, b, hinv, hnd, hlen => by
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    simp only [List.map_cons, List.cons_append, List.nodup_cons] at hnd
    have hfresh : ∀ p, (k, p) ∉ seen := fun p hp =>
      hnd.1 (List.mem_append_right _ (List.mem_map.mpr ⟨(k, p), hp, rfl⟩))
    have hinv' := flatBuildInv_insert hpow hlt hinv (by simp at hlen; omega) k c ci hfresh
    have hnd' : ((rest.map Prod.fst) ++ ((k, (c, ci)) :: seen).map Prod.fst).Nodup := by
      rw [List.nodup_append]
      obtain ⟨hndRest, hndSeen, hdisj⟩ := List.nodup_append.mp hnd.2
      refine ⟨hndRest, List.nodup_cons.mpr ⟨fun h => hnd.1 (List.mem_append_right _ h), hndSeen⟩, ?_⟩
      intro x hx y hy
      simp only [List.map_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · intro hxy; subst hxy; exact hnd.1 (List.mem_append_left _ hx)
      · exact hdisj x hx y hy
    exact foldl_flatBuildInv hpow hlt rest ((k, (c, ci)) :: seen) _ hinv' hnd'
      (by simp only [List.length_cons] at hlen ⊢; omega)

private theorem probeAnon_none_of_absent {cap : Nat} {b : FlatBuild cap}
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (visBound : Nat) (n : Key .anon) (fh : UInt32)
    (habs : ∀ (j : Nat) (hj : j < cap), b.hashes[j]'(by rw [b.hTab.1]; exact hj) ≠ 0 →
      b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj) ≠ n) :
    ∀ (fuelN : Nat) (fuel slot : USize) (hslot : slot.toNat < b.hashes.size),
      fuel.toNat = fuelN →
      probeAnon b.hashes b.vis b.keys b.vals (b.hTab.1.symm ▸ hpow) (b.hTab.1.symm ▸ hlt)
        b.mask (by rw [b.hTab.1]; exact b.hTab.2.2.2.2) (by rw [b.hTab.1, b.hTab.2.1])
        (by rw [b.hTab.1, b.hTab.2.2.1]) (by rw [b.hTab.1, b.hTab.2.2.2.1])
        visBound n fh slot hslot fuel = none
  | 0, fuel, slot, hslot, hfn => by
    have hf0 : fuel = 0 := USize.toNat_inj.mp hfn
    unfold probeAnon; rw [dite_eq_left hf0]
  | fuelN + 1, fuel, slot, hslot, hfn => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hfn; simp at hfn
    unfold probeAnon; rw [dite_eq_right hfne]; dsimp only
    by_cases hz : b.hashes.uget slot hslot = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
    · have hbeq0 : (b.hashes.uget slot hslot == 0) = false := beq_false_of_ne hz
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hslotCap : slot.toNat < cap := by rw [← b.hTab.1]; exact hslot
      have hne : b.keys[slot.toNat]'(by rw [b.hTab.2.2.1]; exact hslotCap) ≠ n :=
        habs slot.toNat hslotCap hz
      have hbeqKey : Key.beqPtr (b.keys.uget slot (by rw [b.hTab.2.2.1]; exact hslotCap)) n = false := by
        rw [Key.beqPtr_eq]; exact decide_eq_false hne
      simp only [hbeqKey, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact probeAnon_none_of_absent hpow hlt visBound n fh habs fuelN (fuel - 1) _ _
        (by rw [fenv_usize_toNat_sub_one hfne, hfn]; omega)

private theorem probeAnon_hit_of_dist {cap : Nat} {b : FlatBuild cap}
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (visBound : Nat) (n : Key .anon)
    (j : Nat) (hj : j < cap)
    (hjh : b.hashes[j]'(by rw [b.hTab.1]; exact hj) = flatKeyHash n.hashData)
    (hjk : b.keys[j]'(by rw [b.hTab.2.2.1]; exact hj) = n)
    (hUnique : ∀ (j₁ j₂ : Nat) (h₁ : j₁ < cap) (h₂ : j₂ < cap),
      b.hashes[j₁]'(by rw [b.hTab.1]; exact h₁) ≠ 0 →
      b.hashes[j₂]'(by rw [b.hTab.1]; exact h₂) ≠ 0 →
      b.keys[j₁]'(by rw [b.hTab.2.2.1]; exact h₁) =
        b.keys[j₂]'(by rw [b.hTab.2.2.1]; exact h₂) → j₁ = j₂) :
    ∀ (d : Nat) (slot fuel : USize) (hslot : slot.toNat < b.hashes.size),
      d = (j + cap - slot.toNat) % cap →
      d < fuel.toNat →
      (∀ t < d, b.hashes[(slot.toNat + t) % cap]'(by rw [b.hTab.1]; exact Nat.mod_lt _ (by omega)) ≠ 0) →
      probeAnon b.hashes b.vis b.keys b.vals (b.hTab.1.symm ▸ hpow) (b.hTab.1.symm ▸ hlt)
        b.mask (by rw [b.hTab.1]; exact b.hTab.2.2.2.2) (by rw [b.hTab.1, b.hTab.2.1])
        (by rw [b.hTab.1, b.hTab.2.2.1]) (by rw [b.hTab.1, b.hTab.2.2.2.1])
        visBound n (flatKeyHash n.hashData) slot hslot fuel =
      if b.vis[j]'(by rw [b.hTab.2.1]; exact hj) < visBound then
        some (b.vals[j]'(by rw [b.hTab.2.2.2.1]; exact hj))
      else none
  | 0, slot, fuel, hslot, hd, hltf, _ => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hltf; simp at hltf
    have hslotCap : slot.toNat < cap := by rw [← b.hTab.1]; exact hslot
    have hsj : slot.toNat = j := by
      have h1 := mod_dist_add hslotCap hj
      rw [← hd, Nat.add_zero, Nat.mod_eq_of_lt hslotCap] at h1
      exact h1
    unfold probeAnon; rw [dite_eq_right hfne]; dsimp only
    have hsh : b.hashes.uget slot hslot = flatKeyHash n.hashData := by
      change b.hashes[slot.toNat]'hslot = _
      simpa only [hsj] using hjh
    have hnz : (flatKeyHash n.hashData == 0) = false :=
      beq_false_of_ne (flatKeyHash_ne_zero n.hashData)
    have hkey : Key.beqPtr (b.keys.uget slot (by rw [b.hTab.2.2.1]; exact hslotCap)) n = true := by
      rw [Key.beqPtr_eq]
      change decide (b.keys[slot.toNat]'_ = n) = true
      simp [hsj, hjk]
    simp only [hsh, hnz, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hkey, Bool.and_true]
    simp [Array.uget, hsj]
  | d + 1, slot, fuel, hslot, hd, hltf, hnzAll => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hltf; simp at hltf
    have hslotCap : slot.toNat < cap := by rw [← b.hTab.1]; exact hslot
    have hne : slot.toNat ≠ j := by
      intro heq; rw [heq, show j + cap - j = cap by omega, Nat.mod_self] at hd; omega
    have hnz0 : b.hashes[slot.toNat]'hslot ≠ 0 := by
      have h0 := hnzAll 0 (Nat.zero_lt_succ d)
      simpa only [Nat.add_zero, Nat.mod_eq_of_lt hslotCap] using h0
    have hkeyNe : b.keys[slot.toNat]'(by rw [b.hTab.2.2.1]; exact hslotCap) ≠ n := by
      intro heq
      exact hne (hUnique slot.toNat j hslotCap hj hnz0 (hjh ▸ flatKeyHash_ne_zero n.hashData)
        (heq.trans hjk.symm))
    unfold probeAnon; rw [dite_eq_right hfne]; dsimp only
    have hbeq0 : (b.hashes.uget slot hslot == 0) = false := beq_false_of_ne hnz0
    have hbeqK : Key.beqPtr (b.keys.uget slot (by rw [b.hTab.2.2.1]; exact hslotCap)) n = false := by
      rw [Key.beqPtr_eq]; exact decide_eq_false hkeyNe
    simp only [hbeq0, hbeqK, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    let next := (slot + 1) &&& b.mask
    have hnextNat : next.toNat = (slot.toNat + 1) % cap := by
      dsimp only [next]; rw [b.hTab.2.2.2.2]; exact mod_step_eq hpow hlt hslotCap
    obtain ⟨_, hstepDist⟩ := mod_dist_step hslotCap hj hne
    have hd' : d = (j + cap - next.toNat) % cap := by rw [hnextNat]; omega
    have hltf' : d < (fuel - 1).toNat := by rw [fenv_usize_toNat_sub_one hfne]; omega
    exact probeAnon_hit_of_dist hpow hlt visBound n j hj hjh hjk hUnique d next (fuel - 1) _
      hd' hltf' (fun t ht => by
        have hidx : (next.toNat + t) % cap = (slot.toNat + (t + 1)) % cap := by
          rw [hnextNat, mod_add_step]
        simpa only [hidx] using hnzAll (t + 1) (by omega))

theorem flatBuild_agree {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (idx : Std.HashMap (Key .anon) (Nat × ConstantInfo .anon))
    (hge : 2 * idx.size + 2 ≤ cap) :
    let built := idx.fold (fun b k p => b.insert hpow hlt k p.1 p.2) (FlatBuild.empty cap)
    let tbl : FlatFEnvTable :=
      ⟨built.roleVis, built.roleVals, built.hashes, built.vis, built.keys, built.vals,
       built.mask, built.hRole,
       ⟨built.hTab.1.symm ▸ hpow, built.hTab.1.symm ▸ hlt,
        by rw [built.hTab.1]; exact built.hTab.2.2.2.2,
        by rw [built.hTab.1, built.hTab.2.1],
        by rw [built.hTab.1, built.hTab.2.2.1],
        by rw [built.hTab.1, built.hTab.2.2.2.1]⟩⟩
    ∀ (vis : Nat) (n : Key .anon),
      tbl.findAnon vis n =
        match idx[n]? with
        | some (c, ci) => if c < vis then some ci else none
        | none => none := by
  intro built tbl vis n
  have hinvBuilt : FlatBuildInv cap idx.toList.reverse built := by
    have hfold : built = idx.toList.foldl
        (fun b kv => b.insert hpow hlt kv.1 kv.2.1 kv.2.2) (FlatBuild.empty cap) :=
      Std.HashMap.fold_eq_foldl_toList
    rw [hfold]
    have hnd : ((idx.toList.map Prod.fst) ++ ([] : List (Key .anon))).Nodup := by
      rw [List.append_nil, List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact idx.distinct_keys_toList.imp (fun {a b} h hab => by simp [hab] at h)
    have hlen : idx.toList.length + ([] : List (Key .anon × (Nat × ConstantInfo .anon))).length < cap := by
      rw [Std.HashMap.length_toList, List.length_nil]; omega
    simpa only [List.append_nil] using
      foldl_flatBuildInv hpow hlt idx.toList [] (FlatBuild.empty cap)
        (flatBuildInv_empty cap) hnd hlen
  have hmemIff : ∀ k p, (k, p) ∈ idx.toList.reverse ↔ idx[k]? = some p := fun k p => by
    rw [List.mem_reverse, Std.HashMap.mem_toList_iff_getElem?_eq_some]
  cases n with
  | role r =>
    unfold FlatFEnvTable.findAnon
    dsimp only [tbl]
    have hiU : r.toIdx.toUSize.toNat = r.toIdx := by
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans r.toIdx_lt fenv_cap128_lt_usize)]
    cases hget : idx[(Key.role r : Key .anon)]? with
    | none =>
      have hnot : ∀ p, (Key.role r, p) ∉ idx.toList.reverse := fun p hp => by
        have := (hmemIff _ _).mp hp; rw [hget] at this; exact nomatch this
      have hrv := (hinvBuilt.hRoleAgree r).2 hnot
      simp only [Array.uget, hiU, hrv, beq_self_eq_true, ↓reduceIte]
    | some p =>
      obtain ⟨c, ci⟩ := p
      have hmem : (Key.role r, (c, ci)) ∈ idx.toList.reverse := (hmemIff _ _).mpr hget
      obtain ⟨hrv, hrval⟩ := (hinvBuilt.hRoleAgree r).1 c ci hmem
      simp only [Array.uget, hiU, hrv, hrval, Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte]
      by_cases hltv : c < vis
      · rw [ite_eq_left (by omega), ite_eq_left hltv]
      · rw [ite_eq_right (by omega), ite_eq_right hltv]
  | id addr =>
    let k : Key .anon := .id addr
    have hnr : ∀ r, k ≠ .role r := fun _ h => nomatch h
    unfold FlatFEnvTable.findAnon
    dsimp only [tbl]
    cases hget : idx[k]? with
    | none =>
      have habs : ∀ (j : Nat) (hj : j < cap), built.hashes[j]'(by rw [built.hTab.1]; exact hj) ≠ 0 →
          built.keys[j]'(by rw [built.hTab.2.2.1]; exact hj) ≠ k := by
        intro j hj hnz hkj
        obtain ⟨_, _, hmem⟩ := hinvBuilt.hEntry j hj hnz
        rw [hkj] at hmem
        have := (hmemIff _ _).mp hmem
        rw [hget] at this; exact nomatch this
      exact probeAnon_none_of_absent hpow hlt vis k (flatKeyHash k.hashData) habs
        built.hashes.size.toUSize.toNat _ _ _ rfl
    | some p =>
      obtain ⟨c, ci⟩ := p
      have hmem : (k, (c, ci)) ∈ idx.toList.reverse := (hmemIff _ _).mpr hget
      obtain ⟨j, hj, hnz, hjk, hjv, hjval⟩ := hinvBuilt.hMemNonRole k c ci hnr hmem
      obtain ⟨hjh, _, _⟩ := hinvBuilt.hEntry j hj hnz
      rw [hjk] at hjh
      have hslotNat : ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask).toNat =
          startSlotAnon cap k := by
        rw [built.hTab.2.2.2.2, fenv_usize_land_mask_eq_mod hpow hlt,
          UInt32.toNat_toUSize]; rfl
      have hfuelNat : built.hashes.size.toUSize.toNat = cap := by
        rw [USize.toNat_ofNat', built.hTab.1, Nat.mod_eq_of_lt hlt]
      have hcapPos : 0 < cap := by omega
      have hhit := probeAnon_hit_of_dist hpow hlt vis k j hj hjh hjk hinvBuilt.hUnique
        ((j + cap - startSlotAnon cap k) % cap)
        ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask)
        built.hashes.size.toUSize
        (by rw [hslotNat, built.hTab.1]; exact Nat.mod_lt _ hcapPos)
        (by rw [hslotNat])
        (by rw [hfuelNat]; exact Nat.mod_lt _ hcapPos)
        (fun t ht => by
          rw [hslotNat]
          have hc := hinvBuilt.hContig j hj hnz t (by rw [hjk]; exact ht)
          simpa only [hjk] using hc)
      rw [hjv, hjval] at hhit
      exact hhit
  | aux base drv =>
    let k : Key .anon := .aux base drv
    have hnr : ∀ r, k ≠ .role r := fun _ h => nomatch h
    unfold FlatFEnvTable.findAnon
    dsimp only [tbl]
    cases hget : idx[k]? with
    | none =>
      have habs : ∀ (j : Nat) (hj : j < cap), built.hashes[j]'(by rw [built.hTab.1]; exact hj) ≠ 0 →
          built.keys[j]'(by rw [built.hTab.2.2.1]; exact hj) ≠ k := by
        intro j hj hnz hkj
        obtain ⟨_, _, hmem⟩ := hinvBuilt.hEntry j hj hnz
        rw [hkj] at hmem
        have := (hmemIff _ _).mp hmem
        rw [hget] at this; exact nomatch this
      exact probeAnon_none_of_absent hpow hlt vis k (flatKeyHash k.hashData) habs
        built.hashes.size.toUSize.toNat _ _ _ rfl
    | some p =>
      obtain ⟨c, ci⟩ := p
      have hmem : (k, (c, ci)) ∈ idx.toList.reverse := (hmemIff _ _).mpr hget
      obtain ⟨j, hj, hnz, hjk, hjv, hjval⟩ := hinvBuilt.hMemNonRole k c ci hnr hmem
      obtain ⟨hjh, _, _⟩ := hinvBuilt.hEntry j hj hnz
      rw [hjk] at hjh
      have hslotNat : ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask).toNat =
          startSlotAnon cap k := by
        rw [built.hTab.2.2.2.2, fenv_usize_land_mask_eq_mod hpow hlt,
          UInt32.toNat_toUSize]; rfl
      have hfuelNat : built.hashes.size.toUSize.toNat = cap := by
        rw [USize.toNat_ofNat', built.hTab.1, Nat.mod_eq_of_lt hlt]
      have hcapPos : 0 < cap := by omega
      have hhit := probeAnon_hit_of_dist hpow hlt vis k j hj hjh hjk hinvBuilt.hUnique
        ((j + cap - startSlotAnon cap k) % cap)
        ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask)
        built.hashes.size.toUSize
        (by rw [hslotNat, built.hTab.1]; exact Nat.mod_lt _ hcapPos)
        (by rw [hslotNat])
        (by rw [hfuelNat]; exact Nat.mod_lt _ hcapPos)
        (fun t ht => by
          rw [hslotNat]
          have hc := hinvBuilt.hContig j hj hnz t (by rw [hjk]; exact ht)
          simpa only [hjk] using hc)
      rw [hjv, hjval] at hhit
      exact hhit

/-- Freeze a flat `.anon` environment (`fe.overlay = none`) into a direct 128-slot
`Role` table + open-addressed SoA table (`FlatFEnvTable`), built once via `fe.idx.fold`
(zero list allocation). Preserved across `FEnv.restrictTo` with `O(1)` field update. -/
def freezeAnon (fe : FEnv .anon) : FEnv .anon :=
  match hov : fe.overlay with
  | some _ => fe
  | none =>
    if hsz : fe.idx.size = 0 ∨ 2 ^ 30 < 2 * fe.idx.size + 2 then fe
    else
      let target := 2 * fe.idx.size + 2
      let cap := nextPow2Go target 16 26
      have hpow : ∃ k, cap = 2 ^ k := nextPow2Go_pow2 target 26 16 ⟨4, by decide⟩
      have hle30 : cap ≤ 2 ^ 30 := nextPow2Go_le target 26 16 4 (by decide)
      have hlt : cap < USize.size := Nat.lt_of_le_of_lt hle30 fenv_pow30_lt_usize
      have hge : target ≤ cap := nextPow2Go_ge target 26 16 (by omega)
      let built := fe.idx.fold (fun b k p => b.insert hpow hlt k p.1 p.2) (FlatBuild.empty cap)
      let tbl : FlatFEnvTable :=
        ⟨built.roleVis, built.roleVals, built.hashes, built.vis, built.keys, built.vals,
         built.mask, built.hRole,
         ⟨built.hTab.1.symm ▸ hpow, built.hTab.1.symm ▸ hlt,
          by rw [built.hTab.1]; exact built.hTab.2.2.2.2,
          by rw [built.hTab.1, built.hTab.2.1],
          by rw [built.hTab.1, built.hTab.2.2.1],
          by rw [built.hTab.1, built.hTab.2.2.2.1]⟩⟩
      { fe with
        frozen := some tbl
        hFrozen := flatBuild_agree hpow hlt fe.idx hge }

theorem freezeAnon_idx (fe : FEnv .anon) : (fe.freezeAnon).idx = fe.idx := by
  unfold freezeAnon; split <;> try rfl
  split <;> rfl

theorem freezeAnon_overlay (fe : FEnv .anon) : (fe.freezeAnon).overlay = fe.overlay := by
  unfold freezeAnon; split <;> try rfl
  split <;> rfl

theorem freezeAnon_visibleBelow (fe : FEnv .anon) :
    (fe.freezeAnon).visibleBelow = fe.visibleBelow := by
  unfold freezeAnon; split <;> try rfl
  split <;> rfl

theorem freezeAnon_find? (fe : FEnv .anon) : (fe.freezeAnon).find? = fe.find? := by
  funext n
  rw [find?_eq_mergedIdxGet?, find?_eq_mergedIdxGet?]
  unfold mergedIdxGet?
  rw [freezeAnon_idx, freezeAnon_overlay, freezeAnon_visibleBelow]

theorem freezeAnon_restrictTo_find? (fe : FEnv .anon) (v : Nat) :
    ((fe.freezeAnon).restrictTo v).find? = (fe.restrictTo v).find? := by
  funext n
  rw [find?_eq_mergedIdxGet?, find?_eq_mergedIdxGet?]
  unfold mergedIdxGet? restrictTo
  simp only [freezeAnon_idx, freezeAnon_overlay]

end FEnv

/-! ### Indexed guard twins (same result as the `Env` versions) -/

/-- `natLitSupported` through the index. -/
@[specialize md] def natLitSupportedF (fe : FEnv md) : Bool :=
  natIndOk (fe.find? natName) && natZeroOk (fe.find? natZeroName) &&
    natSuccOk (fe.find? natSuccName)

/-- `strLitSupported` through the index. -/
@[specialize md] def strLitSupportedF (fe : FEnv md) : Bool :=
  natLitSupportedF fe &&
    stringTyOk (fe.find? stringName) &&
    stringOfListTyOk (fe.find? stringOfListName) &&
    listTyOk (fe.find? listName) &&
    listNilTyOk (fe.find? listNilName) &&
    listConsTyOk (fe.find? listConsName) &&
    charTyOk (fe.find? charName) &&
    charOfNatTyOk (fe.find? charOfNatName)

/-- `natOpGuard` through the index. -/
@[specialize md] def natOpGuardF (fe : FEnv md) (c : Key md) : Bool :=
  natLitSupportedF fe &&
  (natOpDeps c).all (fun n => match fe.find? n with
    | some (.defnInfo cv _ _) => cv.levelParams.isEmpty
    | _ => false) &&
  (if c = natBeqName || c = natBleName || natDivModNames.contains c then
    (match fe.find? boolTrueName with
      | some ci => ci.toConstantVal.levelParams.isEmpty
      | none => false) &&
    (match fe.find? boolFalseName with
      | some ci => ci.toConstantVal.levelParams.isEmpty
      | none => false)
   else true)

/-- `natOpStored` through the index (task #161 item B3). -/
@[specialize md] def natOpStoredF (fe : FEnv md) (c : Key md) : Bool :=
  match fe.find? c with
  | some (.defnInfo _ _ _) => true
  | _ => false
end Ix.Kernel
