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
  ⟨env, p.2, p.1, none⟩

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
    let h := n.hashData
    match fe.overlay with
    | none =>
      let buckets := fe.idx.inner.inner.buckets
      let idx := Std.DHashMap.Internal.mkIdx buckets.size fe.idx.inner.wf.size_buckets_pos h
      findBucketAnon fe.visibleBelow n buckets[idx.1]
    | some ov =>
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
  rcases fe with ⟨env, baseIdx, vis, ov⟩
  cases ov with
  | none =>
    cases md
    · dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findIdxAnon_eq]; cases baseIdx[n]? <;> rfl
    · dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findIdxMeta_eq]; cases baseIdx[n]? <;> rfl
    · dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findIdxSource_eq]; cases baseIdx[n]? <;> rfl
  | some ovMap =>
    cases md
    · dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findBucketOvAnon_eq, ← getElem?_eq_assocList_anon]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl
    · dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findBucketOvMeta_eq, ← getElem?_eq_assocList_meta]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl
    · dsimp only [FEnv.find?, FEnv.find?Fast]
      rw [findBucketOvSource_eq, ← getElem?_eq_assocList_source]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl

/-- Restrict the view to the first `k` installed constants (task #108).
`O(1)`: a field update on the single linearly-threaded index. -/
def restrictTo (fe : FEnv md) (k : Nat) : FEnv md :=
  { fe with visibleBelow := k }

/-- Attach an empty overlay map so subsequent `push` calls mutate the small
overlay in place without copying a shared/persistent `fe.idx`. -/
@[inline] def withEmptyOverlay (fe : FEnv md) (cap : Nat := 32) : FEnv md :=
  { fe with overlay := some (Std.HashMap.emptyWithCapacity cap) }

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
   | some ov => some (ov.insert ci.name (fe.visibleBelow, ci))⟩

/-- Monomorphic `FEnv.push` fast path: dispatches on `md` explicitly so
`Std.HashMap.insert` specializes with unboxed `Key.hashData` and direct
`Key.beqPtr` instead of allocating two closures per insert. Destructures `fe`
once so whichever map is updated (`idx` or `ov`) stays RC-unique. -/
def pushAnon (fe : FEnv .anon) (ci : ConstantInfo .anon) : FEnv .anon :=
  match fe with
  | ⟨env, idx, vis, none⟩ =>
    ⟨⟨ci :: env.consts⟩, idx.insert ci.name (vis, ci), vis + 1, none⟩
  | ⟨env, idx, vis, some ov⟩ =>
    ⟨⟨ci :: env.consts⟩, idx, vis + 1, some (ov.insert ci.name (vis, ci))⟩

def pushMeta (fe : FEnv .meta) (ci : ConstantInfo .meta) : FEnv .meta :=
  match fe with
  | ⟨env, idx, vis, none⟩ =>
    ⟨⟨ci :: env.consts⟩, idx.insert ci.name (vis, ci), vis + 1, none⟩
  | ⟨env, idx, vis, some ov⟩ =>
    ⟨⟨ci :: env.consts⟩, idx, vis + 1, some (ov.insert ci.name (vis, ci))⟩

def pushSource (fe : FEnv .source) (ci : ConstantInfo .source) : FEnv .source :=
  match fe with
  | ⟨env, idx, vis, none⟩ =>
    ⟨⟨ci :: env.consts⟩, idx.insert ci.name (vis, ci), vis + 1, none⟩
  | ⟨env, idx, vis, some ov⟩ =>
    ⟨⟨ci :: env.consts⟩, idx, vis + 1, some (ov.insert ci.name (vis, ci))⟩

@[specialize md] def pushFast : {md : Mode} → (fe : FEnv md) → (ci : ConstantInfo md) → FEnv md
  | .anon, fe, ci => pushAnon fe ci
  | .meta, fe, ci => pushMeta fe ci
  | .source, fe, ci => pushSource fe ci

@[csimp] theorem push_eq_fast : @FEnv.push = @FEnv.pushFast := by
  funext md fe ci
  rcases fe with ⟨env, idx, vis, ov⟩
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
  unfold FEnv.mergedIdxGet? FEnv.push
  cases hov : fe.overlay with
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
