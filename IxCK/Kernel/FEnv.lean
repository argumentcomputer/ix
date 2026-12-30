module

public import IxCK.Kernel.Core
import all Init.Util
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

/-- One slot in a frozen `.anon` open-addressed table:
`empty` is an unboxed scalar (`lean_box(0)`, zero dereference on empty slots);
`entry` packs `key`, `val`, 32-bit `hash`, and unboxed `UInt32` `vis` into a
single 32-byte object (one cache line on hit). -/
inductive FlatSlot where
  | empty
  | entry (key : Key .anon) (val : ConstantInfo .anon) (hash : UInt32) (vis : UInt32)

@[inline] def FlatSlot.isOccupied : FlatSlot → Bool
  | .empty => false
  | .entry _ _ _ _ => true

/-- Clamp a visibility counter bound `visBound : Nat` to `UInt32` (`≤ 2^31`).
When every stored installation counter satisfies `c < 2^31 - 1`, both
`c.toUInt32 < visBoundToUInt32 visBound` and `(c + 1).toUInt32 ≤ visBoundToUInt32 visBound`
agree with `c < visBound` for all `visBound : Nat`. -/
@[inline] def visBoundToUInt32 (visBound : @& Nat) : UInt32 :=
  if visBound < 2147483647 then visBound.toUInt32 else (2147483647 : UInt32)

private theorem fhVis_hi (fh vis32 : UInt32) :
    (((fh.toUInt64 <<< 32) ||| vis32.toUInt64) >>> 32).toUInt32 = fh := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
      Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
      Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hlt : vis32.toNat < 2 ^ 32 := vis32.toNat_lt
    have hv0 : vis32.toNat.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hlt64 : 32 + i < 64 := by omega
    simp [hv0, hlt64, show 32 + i - 32 = i by omega]
  · have h1 : ((((fh.toUInt64 <<< 32) ||| vis32.toUInt64) >>> 32).toUInt32).toNat < 2 ^ 32 :=
      UInt32.toNat_lt _
    have h2 : fh.toNat < 2 ^ 32 := fh.toNat_lt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem fhVis_lo (fh vis32 : UInt32) :
    ((fh.toUInt64 <<< 32) ||| vis32.toUInt64).toUInt32 = vis32 := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · simp only [UInt64.toNat_toUInt32, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      UInt32.toNat_toUInt64, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
      Nat.testBit_or, Nat.testBit_shiftLeft]
    have hge : ¬ (32 ≤ i) := by omega
    simp [hge]
  · have h1 : (((fh.toUInt64 <<< 32) ||| vis32.toUInt64).toUInt32).toNat < 2 ^ 32 :=
      UInt32.toNat_lt _
    have h2 : vis32.toNat < 2 ^ 32 := vis32.toNat_lt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem nat_toUInt32_toNat {n : Nat} (h : n < 4294967296) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem vis32_lt_iff {c visBound : Nat} (hc : c < 2147483646) :
    (c.toUInt32 < visBoundToUInt32 visBound) ↔ c < visBound := by
  unfold visBoundToUInt32
  have hcU : c.toUInt32.toNat = c := nat_toUInt32_toNat (by omega)
  by_cases hv : visBound < 2147483647
  · rw [ite_eq_left hv, UInt32.lt_iff_toNat_lt, hcU, nat_toUInt32_toNat (by omega)]
  · rw [ite_eq_right hv, UInt32.lt_iff_toNat_lt, hcU]
    have h231 : (2147483647 : UInt32).toNat = 2147483647 := by decide
    rw [h231]; omega

private theorem roleVis32_le_iff {c visBound : Nat} (hc : c < 2147483646) :
    ((c + 1).toUInt32 ≤ visBoundToUInt32 visBound) ↔ c < visBound := by
  unfold visBoundToUInt32
  have hcU : (c + 1).toUInt32.toNat = c + 1 := nat_toUInt32_toNat (by omega)
  by_cases hv : visBound < 2147483647
  · rw [ite_eq_left hv, UInt32.le_iff_toNat_le, hcU, nat_toUInt32_toNat (by omega)]
    omega
  · rw [ite_eq_right hv, UInt32.le_iff_toNat_le, hcU]
    have h231 : (2147483647 : UInt32).toNat = 2147483647 := by decide
    rw [h231]; omega

private theorem roleVis32_ne_zero {c : Nat} (hc : c < 2147483646) :
    (c + 1).toUInt32 ≠ 0 := by
  intro hz
  have h := congrArg UInt32.toNat hz
  rw [nat_toUInt32_toNat (by omega), UInt32.toNat_zero] at h
  omega

/-- Non-inline structural fallback for `.anon` key equality, keeping the hot
`FEnv.find?Anon` / `probeAnon` / `FEnv.withFind?` L1i footprint compact while
preserving 1-instruction `withPtrEq` hits inline. -/
@[noinline] def keyBeqAnonSlow (k n : @& Key .anon) : Bool :=
  Key.beqPtr k n

theorem keyBeqAnonSlow_eq (k n : Key .anon) :
    keyBeqAnonSlow k n = decide (k = n) :=
  Key.beqPtr_eq k n

/-- Pointer-first `.anon` key equality: inlines only a single pointer compare
and delegates non-pointer-equal hash hits to `@[noinline] keyBeqAnonSlow`. -/
@[inline] def keyBeqAnonPtr (k n : @& Key .anon) : Bool :=
  withPtrEq k n (fun _ => keyBeqAnonSlow k n) (fun h => by
    subst h; rw [keyBeqAnonSlow_eq]; exact decide_eq_true rfl)

theorem keyBeqAnonPtr_eq (k n : Key .anon) :
    keyBeqAnonPtr k n = decide (k = n) :=
  Key.beqPtr_eq k n

/-- Linear-probing collision loop in a frozen `.anon` table.
Takes exactly 6 runtime register arguments (`slots`, `mask`, `fhVis`, `n`,
`slot`, `fuel` — zero stack spills on x86-64). Each occupied slot is a single
32-byte `FlatSlot.entry` holding `key`, `val`, `hash`, and unboxed `UInt32` `vis`
in one cache line; empty slots are unboxed `lean_box(0)`. -/
def probeAnon (slots : @& Array FlatSlot)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (fhVis : UInt64) (n : @& Key .anon)
    (slot : USize) (hslot : slot.toNat < slots.size) (fuel : USize) :
    Option (ConstantInfo .anon) :=
  if hf : fuel = 0 then none
  else
    match slots.uget slot hslot with
    | .empty => none
    | .entry k v sh sv =>
      if sh == (fhVis >>> 32).toUInt32 && keyBeqAnonPtr k n then
        if sv < fhVis.toUInt32 then some v else none
      else
        let next := (slot + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact fenv_usize_land_mask_lt hpow hlt (slot + 1)
        probeAnon slots hpow hlt mask hmask fhVis n next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [fenv_usize_toNat_sub_one hf]; omega

/-- Frozen 2-cache-line lookup table for `.anon` mode:
- Direct 128-slot table for `.role` keys with unboxed `Array UInt32` visibility
  counters (`0` = absent, `c + 1` = present with counter `c < 2^31 - 1`).
- Single power-of-2 open-addressed `Array FlatSlot` for `.id`/`.aux` keys:
  empty slots are unboxed `lean_box(0)` and occupied slots are 32-byte
  `FlatSlot.entry` objects packing `key`, `val`, `hash : UInt32`, and
  `vis : UInt32` in one cache line.
Invariant fields are `Prop` (erased at runtime). -/
structure FlatFEnvTable where
  roleVis  : Array UInt32
  roleVals : Array (ConstantInfo .anon)
  slots    : Array FlatSlot
  mask     : USize
  hRoleSz  : roleVis.size = 128 ∧ roleVals.size = 128
  hTabSz   : (∃ k, slots.size = 2 ^ k) ∧ slots.size < USize.size ∧
             mask = (slots.size - 1).toUSize

/-- Cold 5-register collision entry from probe 0 into 6-register `probeAnon`,
keeping `FlatFEnvTable.findAnon`, `FEnv.find?Anon`, and every inlined
`FEnv.withFind?` call site free of `next`/`fhVis` packing code and live
registers on the hot probe-0 path. -/
@[noinline] def probeAnonFrom (tbl : @& FlatFEnvTable) (vis32 fh : UInt32)
    (n : @& Key .anon) (slot : USize) : Option (ConstantInfo .anon) :=
  let next := (slot + 1) &&& tbl.mask
  have hnext : next.toNat < tbl.slots.size := by
    dsimp only [next]; rw [tbl.hTabSz.2.2]
    exact fenv_usize_land_mask_lt tbl.hTabSz.1 tbl.hTabSz.2.1 (slot + 1)
  let fhVis := (fh.toUInt64 <<< 32) ||| vis32.toUInt64
  probeAnon tbl.slots tbl.hTabSz.1 tbl.hTabSz.2.1 tbl.mask tbl.hTabSz.2.2
    fhVis n next hnext tbl.mask

/-- Probe-0 inline helper for non-role (`.id`/`.aux`) keys in a frozen `.anon`
table, taking the pre-read `h = n.hashData` so `findAnon` executes only a single
3-way switch on `n`. Defers `visBoundToUInt32` until after `.empty` is rejected. -/
@[inline] def FlatFEnvTable.findAnonNonRole (tbl : @& FlatFEnvTable) (visBound : @& Nat)
    (n : @& Key .anon) (h : UInt64) : Option (ConstantInfo .anon) :=
  let fh := flatKeyHash h
  let slot := (fh >>> 1).toUSize &&& tbl.mask
  have hslot : slot.toNat < tbl.slots.size := by
    dsimp only [slot]; rw [tbl.hTabSz.2.2]
    exact fenv_usize_land_mask_lt tbl.hTabSz.1 tbl.hTabSz.2.1 _
  match tbl.slots.uget slot hslot with
  | .empty => none
  | .entry k v sh sv =>
    let vis32 := visBoundToUInt32 visBound
    if sh == fh && keyBeqAnonPtr k n then
      if sv < vis32 then some v else none
    else
      probeAnonFrom tbl vis32 fh n slot

/-- Lookup in a frozen `.anon` table bounded by `visBound`:
`.role` keys hit the 128-slot unboxed `UInt32` direct array in L1; `.id`/`.aux`
keys unroll probe 0 inline (2 cache lines, single 3-way switch on `n`, zero
function call on ~68% of hits and ~62% of misses), defer `visBoundToUInt32`
until after `.empty`/`rv == 0` misses are rejected, and dispatch collisions to
6-register `probeAnon`. -/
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
    else if rv ≤ visBoundToUInt32 visBound then
      some (tbl.roleVals.uget i.toUSize (by rw [tbl.hRoleSz.2]; exact hiU))
    else none
  | .id _ => tbl.findAnonNonRole visBound n n.hashData
  | .aux _ _ => tbl.findAnonNonRole visBound n n.hashData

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

/-- Outlined cold `.anon` lookup path (`overlay = some` or unfrozen `frozen = none`),
keeping `find?Anon` and `withFind?` compact and L1i-resident. -/
@[noinline] def find?AnonCold (fe : @& FEnv .anon) (n : @& Key .anon) :
    Option (ConstantInfo .anon) :=
  match fe.overlay with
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

/-- Outlined `.meta` lookup path. -/
@[noinline] def find?Meta (fe : @& FEnv .meta) (n : @& Key .meta) :
    Option (ConstantInfo .meta) :=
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

/-- Outlined `.source` lookup path. -/
@[noinline] def find?Source (fe : @& FEnv .source) (n : @& Key .source) :
    Option (ConstantInfo .source) :=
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

/-- Compact L1i-resident `.anon` lookup: fast-paths `overlay = none` +
`frozen = some tbl` via `FlatFEnvTable.findAnon` and outlines cold paths to
`@[noinline] find?AnonCold`. -/
def find?Anon (fe : @& FEnv .anon) (n : @& Key .anon) :
    Option (ConstantInfo .anon) :=
  match fe.overlay, fe.frozen with
  | none, some tbl => tbl.findAnon fe.visibleBelow n
  | _, _ => find?AnonCold fe n

/-- Unboxed monomorphic `FEnv.find?` fast path: dispatches on `md` explicitly
to compact `find?Anon` or outlined `find?Meta`/`find?Source`. Swapped in for
`FEnv.find?` by `@[csimp]`. -/
@[specialize md] def find?Fast : {md : Mode} → (fe : @& FEnv md) → (n : @& Key md) →
    Option (ConstantInfo md)
  | .anon, fe, n => find?Anon fe n
  | .meta, fe, n => find?Meta fe n
  | .source, fe, n => find?Source fe n

@[csimp] theorem find?_eq_fast : @FEnv.find? = @FEnv.find?Fast := by
  funext md fe n
  rcases fe with ⟨env, baseIdx, vis, ov, froz, hfroz⟩
  cases md with
  | anon =>
    cases ov with
    | none =>
      cases froz with
      | some tbl =>
        dsimp only [FEnv.find?, FEnv.find?Fast, FEnv.find?Anon]
        have ha := (hfroz vis n).symm
        cases hget : baseIdx[n]? with
        | none => simpa [hget] using ha
        | some p => rcases p with ⟨c, ci⟩; simpa [hget] using ha
      | none =>
        dsimp only [FEnv.find?, FEnv.find?Fast, FEnv.find?Anon, FEnv.find?AnonCold]
        rw [findIdxAnon_eq]; cases baseIdx[n]? <;> rfl
    | some ovMap =>
      dsimp only [FEnv.find?, FEnv.find?Fast, FEnv.find?Anon, FEnv.find?AnonCold]
      rw [findBucketOvAnon_eq, ← getElem?_eq_assocList_anon]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl
  | «meta» =>
    cases ov with
    | none =>
      dsimp only [FEnv.find?, FEnv.find?Fast, FEnv.find?Meta]
      rw [findIdxMeta_eq]; cases baseIdx[n]? <;> rfl
    | some ovMap =>
      dsimp only [FEnv.find?, FEnv.find?Fast, FEnv.find?Meta]
      rw [findBucketOvMeta_eq, ← getElem?_eq_assocList_meta]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl
  | source =>
    cases ov with
    | none =>
      dsimp only [FEnv.find?, FEnv.find?Fast, FEnv.find?Source]
      rw [findIdxSource_eq]; cases baseIdx[n]? <;> rfl
    | some ovMap =>
      dsimp only [FEnv.find?, FEnv.find?Fast, FEnv.find?Source]
      rw [findBucketOvSource_eq, ← getElem?_eq_assocList_source]
      cases ovMap[n]? <;> cases baseIdx[n]? <;> rfl

/-- Probe-0 inline CPS helper for non-role (`.id`/`.aux`) keys, taking pre-read
`h = n.hashData` so `withFind?` executes a single 3-way switch on `n`. -/
@[inline] def withFindNonRoleAnon {α : Type} (tbl : @& FlatFEnvTable) (visBound : @& Nat)
    (n : @& Key .anon) (h : UInt64)
    (onNone : Unit → α) (onSome : (@& ConstantInfo .anon) → α) : α :=
  let fh := flatKeyHash h
  let slot := (fh >>> 1).toUSize &&& tbl.mask
  have hslot : slot.toNat < tbl.slots.size := by
    dsimp only [slot]; rw [tbl.hTabSz.2.2]
    exact fenv_usize_land_mask_lt tbl.hTabSz.1 tbl.hTabSz.2.1 _
  match tbl.slots.uget slot hslot with
  | .empty => onNone ()
  | .entry k v sh sv =>
    let vis32 := visBoundToUInt32 visBound
    if sh == fh && keyBeqAnonPtr k n then
      if sv < vis32 then onSome v else onNone ()
    else
      match probeAnonFrom tbl vis32 fh n slot with
      | none => onNone ()
      | some ci => onSome ci

/-- Zero-`Option` CPS lookup on `FEnv`: semantically identical to
`match fe.find? n with | none => onNone () | some ci => onSome ci`
(`FEnv.withFind?_eq`). When inlined into callers at `.anon`, `overlay = none`,
`frozen = some tbl`, `.role` hits and probe-0 `.id`/`.aux` hits pass the
borrowed `ConstantInfo` directly to `onSome` with zero `Option.some` heap
allocation, while probe-0 collisions and cold paths delegate to non-inline
helpers (`probeAnon`, `find?AnonCold`, `find?Meta`, `find?Source`). -/
@[inline, specialize md] def withFind? {md : Mode} {α : Type}
    (fe : @& FEnv md) (n : @& Key md)
    (onNone : Unit → α) (onSome : (@& ConstantInfo md) → α) : α :=
  match md, fe, n with
  | .anon, fe, n =>
    match fe.overlay, fe.frozen with
    | none, some tbl =>
      match n with
      | .role r =>
        let i := r.toIdx
        have hi : i < 128 := r.toIdx_lt
        have hiU : i.toUSize.toNat < 128 := by
          rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi fenv_cap128_lt_usize)]
          exact hi
        let rv := tbl.roleVis.uget i.toUSize (by rw [tbl.hRoleSz.1]; exact hiU)
        if rv == 0 then onNone ()
        else if rv ≤ visBoundToUInt32 fe.visibleBelow then
          onSome (tbl.roleVals.uget i.toUSize (by rw [tbl.hRoleSz.2]; exact hiU))
        else onNone ()
      | .id _ => withFindNonRoleAnon tbl fe.visibleBelow n n.hashData onNone onSome
      | .aux _ _ => withFindNonRoleAnon tbl fe.visibleBelow n n.hashData onNone onSome
    | _, _ =>
      match find?AnonCold fe n with
      | none => onNone ()
      | some ci => onSome ci
  | .meta, fe, n =>
    match find?Meta fe n with
    | none => onNone ()
    | some ci => onSome ci
  | .source, fe, n =>
    match find?Source fe n with
    | none => onNone ()
    | some ci => onSome ci

theorem withFind?_eq {md : Mode} {α : Type} (fe : FEnv md) (n : Key md)
    (onNone : Unit → α) (onSome : ConstantInfo md → α) :
    fe.withFind? n onNone onSome =
      match fe.find? n with
      | none => onNone ()
      | some ci => onSome ci := by
  have hfast : fe.find? n = fe.find?Fast n :=
    congrFun (congrFun (congrFun find?_eq_fast md) fe) n
  rw [hfast]
  rcases fe with ⟨env, idx, vis, ov, froz, hfroz⟩
  cases md with
  | «meta» =>
    dsimp only [withFind?, find?Fast]
    cases find?Meta _ n <;> rfl
  | source =>
    dsimp only [withFind?, find?Fast]
    cases find?Source _ n <;> rfl
  | anon =>
    cases ov with
    | some ovMap =>
      dsimp only [withFind?, find?Fast, find?Anon]
      cases find?AnonCold _ n <;> rfl
    | none =>
      cases froz with
      | none =>
        dsimp only [withFind?, find?Fast, find?Anon]
        cases find?AnonCold _ n <;> rfl
      | some tbl =>
        cases n with
        | role r =>
          dsimp only [withFind?, find?Fast, find?Anon, FlatFEnvTable.findAnon]
          split
          · rfl
          · split <;> rfl
        | id addr =>
          dsimp only [withFind?, withFindNonRoleAnon, find?Fast, find?Anon,
            FlatFEnvTable.findAnon, FlatFEnvTable.findAnonNonRole]
          cases tbl.slots.uget _ _ with
          | empty => rfl
          | entry k v sh sv =>
            dsimp only
            split
            · split <;> rfl
            · cases probeAnonFrom _ _ _ _ _ <;> rfl
        | aux base drv =>
          dsimp only [withFind?, withFindNonRoleAnon, find?Fast, find?Anon,
            FlatFEnvTable.findAnon, FlatFEnvTable.findAnonNonRole]
          cases tbl.slots.uget _ _ with
          | empty => rfl
          | entry k v sh sv =>
            dsimp only
            split
            · split <;> rfl
            · cases probeAnonFrom _ _ _ _ _ <;> rfl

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

def findEmptySlot (slots : @& Array FlatSlot)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (slot : USize) (hslot : slot.toNat < slots.size) (fuel : USize) : USize :=
  if hf : fuel = 0 then slots.size.toUSize
  else
    match slots.uget slot hslot with
    | .empty => slot
    | .entry _ _ _ _ =>
      let next := (slot + 1) &&& mask
      have hnext : next.toNat < slots.size := by
        dsimp only [next]; rw [hmask]; exact fenv_usize_land_mask_lt hpow hlt (slot + 1)
      findEmptySlot slots hpow hlt mask hmask next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [fenv_usize_toNat_sub_one hf]; omega

private theorem findEmptySlot_spec (slots : Array FlatSlot)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize) :
    ∀ (fuelN : Nat) (fuel slot : USize) (hslot : slot.toNat < slots.size),
      fuel.toNat = fuelN →
      (∃ d < fuelN, slots[(slot.toNat + d) % slots.size]'(Nat.mod_lt _ (by omega)) = .empty) →
      ∃ d₀ < fuelN,
        (findEmptySlot slots hpow hlt mask hmask slot hslot fuel).toNat =
          (slot.toNat + d₀) % slots.size ∧
        slots[(slot.toNat + d₀) % slots.size]'(Nat.mod_lt _ (by omega)) = .empty ∧
        ∀ d < d₀, slots[(slot.toNat + d) % slots.size]'(Nat.mod_lt _ (by omega)) ≠ .empty
  | 0, _, _, _, _, ⟨_, hd, _⟩ => by omega
  | fuelN + 1, fuel, slot, hslot, hfn, ⟨d, hd, hzd⟩ => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hfn; simp at hfn
    unfold findEmptySlot
    rw [dite_eq_right hfne]
    cases hs : slots.uget slot hslot with
    | empty =>
      dsimp only
      refine ⟨0, Nat.zero_lt_succ _, ?_, ?_, fun _ h0 => by omega⟩
      · rw [Nat.add_zero, Nat.mod_eq_of_lt hslot]
      · simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot]
        exact hs
    | entry k v sh sv =>
      dsimp only
      have hnzSlot : slots[slot.toNat]'hslot ≠ .empty := by
        change slots.uget slot hslot ≠ .empty
        rw [hs]; intro h; cases h
      have hdpos : 0 < d := by
        cases d with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at hzd
          exact absurd hzd hnzSlot
        | succ d' => exact Nat.zero_lt_succ d'
      let next := (slot + 1) &&& mask
      have hnextNat : next.toNat = (slot.toNat + 1) % slots.size := by
        dsimp only [next]; rw [hmask]; exact mod_step_eq hpow hlt hslot
      have hnext : next.toNat < slots.size := by
        dsimp only [next]; rw [hmask]; exact fenv_usize_land_mask_lt hpow hlt (slot + 1)
      have hfn' : (fuel - 1).toNat = fuelN := by
        rw [fenv_usize_toNat_sub_one hfne, hfn]; omega
      have hex' : ∃ d' < fuelN,
          slots[(next.toNat + d') % slots.size]'(Nat.mod_lt _ (by omega)) = .empty := by
        refine ⟨d - 1, by omega, ?_⟩
        have hidx : (next.toNat + (d - 1)) % slots.size = (slot.toNat + d) % slots.size := by
          rw [hnextNat, mod_add_step, show d - 1 + 1 = d by omega]
        simpa only [hidx] using hzd
      obtain ⟨d₀', hd₀', hres, hz₀, hnz⟩ :=
        findEmptySlot_spec slots hpow hlt mask hmask fuelN (fuel - 1) next hnext hfn' hex'
      refine ⟨d₀' + 1, by omega, ?_, ?_, ?_⟩
      · rw [hres, hnextNat, mod_add_step]
      · simpa only [hnextNat, mod_add_step] using hz₀
      · intro k' hk'
        cases k' with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot]
          exact hnzSlot
        | succ k'' =>
          have hidx : (slot.toNat + (k'' + 1)) % slots.size = (next.toNat + k'') % slots.size := by
            rw [hnextNat, mod_add_step]
          simpa only [hidx] using hnz k'' (by omega)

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
  roleVis  : Array UInt32
  roleVals : Array (ConstantInfo .anon)
  slots    : Array FlatSlot
  mask     : USize
  overflow : Bool
  hRole    : roleVis.size = 128 ∧ roleVals.size = 128
  hTab     : slots.size = cap ∧ mask = (cap - 1).toUSize

def FlatBuild.empty (cap : Nat) : FlatBuild cap where
  roleVis  := Array.replicate 128 0
  roleVals := Array.replicate 128 dummyCIAnon
  slots    := Array.replicate cap .empty
  mask     := (cap - 1).toUSize
  overflow := false
  hRole    := ⟨Array.size_replicate, Array.size_replicate⟩
  hTab     := ⟨Array.size_replicate, rfl⟩

def FlatBuild.insert {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (b : FlatBuild cap) (k : Key .anon) (c : Nat) (ci : ConstantInfo .anon) : FlatBuild cap :=
  let ⟨roleVis, roleVals, slots, mask, overflow, hRole, hTab⟩ := b
  if overflow || 2147483646 ≤ c then
    ⟨roleVis, roleVals, slots, mask, true, hRole, hTab⟩
  else
    match k with
    | .role r =>
      let i := r.toIdx
      have hi : i < 128 := r.toIdx_lt
      have hiU : i.toUSize.toNat < 128 := by
        rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi fenv_cap128_lt_usize)]
        exact hi
      let roleVis' := roleVis.uset i.toUSize (c + 1).toUInt32 (by rw [hRole.1]; exact hiU)
      let roleVals' := roleVals.uset i.toUSize ci (by rw [hRole.2]; exact hiU)
      ⟨roleVis', roleVals', slots, mask, false,
       ⟨by simp [roleVis', hRole.1], by simp [roleVals', hRole.2]⟩, hTab⟩
    | _ =>
      let fh := flatKeyHash k.hashData
      let slot := (fh >>> 1).toUSize &&& mask
      have hpow' : ∃ m, slots.size = 2 ^ m := hTab.1.symm ▸ hpow
      have hlt' : slots.size < USize.size := hTab.1.symm ▸ hlt
      have hmask' : mask = (slots.size - 1).toUSize := by rw [hTab.1]; exact hTab.2
      have hslot : slot.toNat < slots.size := by
        dsimp only [slot]; rw [hmask']; exact fenv_usize_land_mask_lt hpow' hlt' _
      let s := findEmptySlot slots hpow' hlt' mask hmask' slot hslot slots.size.toUSize
      if hs : s.toNat < slots.size then
        let slots' := slots.uset s (.entry k ci fh c.toUInt32) hs
        ⟨roleVis, roleVals, slots', mask, false, hRole,
         ⟨by simp [slots', hTab.1], hTab.2⟩⟩
      else
        ⟨roleVis, roleVals, slots, mask, false, hRole, hTab⟩

def startSlotAnon (cap : Nat) (k : Key .anon) : Nat :=
  ((flatKeyHash k.hashData) >>> 1).toNat % cap

private structure FlatBuildInv (cap : Nat)
    (seen : List (Key .anon × (Nat × ConstantInfo .anon))) (b : FlatBuild cap) : Prop where
  hOcc : (List.range cap).countP
    (fun j => if hj : j < cap then (b.slots[j]'(by rw [b.hTab.1]; exact hj)).isOccupied else false) ≤
    seen.length
  hEntry : ∀ (j : Nat) (hj : j < cap) (k : Key .anon) (v : ConstantInfo .anon) (sh sv : UInt32),
    b.slots[j]'(by rw [b.hTab.1]; exact hj) = .entry k v sh sv →
      sh = flatKeyHash k.hashData ∧
      (∀ r, k ≠ .role r) ∧
      ∃ c : Nat, c < 2147483646 ∧ sv = c.toUInt32 ∧ (k, (c, v)) ∈ seen
  hUnique : ∀ (j₁ j₂ : Nat) (h₁ : j₁ < cap) (h₂ : j₂ < cap)
      (k₁ k₂ : Key .anon) (v₁ v₂ : ConstantInfo .anon) (sh₁ sh₂ sv₁ sv₂ : UInt32),
    b.slots[j₁]'(by rw [b.hTab.1]; exact h₁) = .entry k₁ v₁ sh₁ sv₁ →
    b.slots[j₂]'(by rw [b.hTab.1]; exact h₂) = .entry k₂ v₂ sh₂ sv₂ →
    k₁ = k₂ → j₁ = j₂
  hContig : ∀ (j : Nat) (hj : j < cap) (k : Key .anon) (v : ConstantInfo .anon) (sh sv : UInt32),
    b.slots[j]'(by rw [b.hTab.1]; exact hj) = .entry k v sh sv →
    ∀ d < (j + cap - startSlotAnon cap k) % cap,
      b.slots[(startSlotAnon cap k + d) % cap]'(
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) b.hTab.1.symm) ≠ .empty
  hMemNonRole : ∀ k c ci, (∀ r, k ≠ .role r) → (k, (c, ci)) ∈ seen →
    c < 2147483646 ∧
    ∃ (j : Nat) (hj : j < cap),
      b.slots[j]'(by rw [b.hTab.1]; exact hj) = .entry k ci (flatKeyHash k.hashData) c.toUInt32
  hRoleAgree : ∀ r : Role,
    (∀ c ci, (.role r, (c, ci)) ∈ seen →
      c < 2147483646 ∧
      b.roleVis[r.toIdx]'(by rw [b.hRole.1]; exact r.toIdx_lt) = (c + 1).toUInt32 ∧
      b.roleVals[r.toIdx]'(by rw [b.hRole.2]; exact r.toIdx_lt) = ci) ∧
    ((∀ p, (.role r, p) ∉ seen) →
      b.roleVis[r.toIdx]'(by rw [b.hRole.1]; exact r.toIdx_lt) = 0)

private theorem flatBuildInv_empty (cap : Nat) :
    FlatBuildInv cap [] (FlatBuild.empty cap) where
  hOcc := by
    have h0 : (List.range cap).countP
        (fun j => if hj : j < cap then
          ((FlatBuild.empty cap).slots[j]'(by rw [(FlatBuild.empty cap).hTab.1]; exact hj)).isOccupied
        else false) = 0 := by
      rw [List.countP_eq_zero]
      intro j hj
      have hlt : j < cap := List.mem_range.mp hj
      simp [FlatBuild.empty, hlt, FlatSlot.isOccupied]
    exact Nat.le_of_eq h0
  hEntry := fun j hj _ _ _ _ he => by
    simp only [FlatBuild.empty, Array.getElem_replicate] at he
    cases he
  hUnique := fun j₁ _ h₁ _ _ _ _ _ _ _ _ _ he₁ => by
    simp only [FlatBuild.empty, Array.getElem_replicate] at he₁
    cases he₁
  hContig := fun j hj _ _ _ _ he => by
    simp only [FlatBuild.empty, Array.getElem_replicate] at he
    cases he
  hMemNonRole := fun _ _ _ _ hmem => nomatch hmem
  hRoleAgree := fun r =>
    ⟨(fun _ _ hmem => nomatch hmem),
     (fun _ => by simp only [FlatBuild.empty, Array.getElem_replicate])⟩

private theorem flatBuildInv_insert_nonRole {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size)
    {seen : List (Key .anon × (Nat × ConstantInfo .anon))}
    {roleVis : Array UInt32} {roleVals : Array (ConstantInfo .anon)}
    {slots : Array FlatSlot} {mask : USize}
    {hRole : roleVis.size = 128 ∧ roleVals.size = 128}
    {hTab : slots.size = cap ∧ mask = (cap - 1).toUSize}
    (hinv : FlatBuildInv cap seen ⟨roleVis, roleVals, slots, mask, false, hRole, hTab⟩)
    (hcap : seen.length < cap)
    (k : Key .anon) (hnrk : ∀ r, k ≠ .role r) (c : Nat) (hc : c < 2147483646)
    (ci : ConstantInfo .anon) (hfresh : ∀ p, (k, p) ∉ seen) :
    let fh := flatKeyHash k.hashData
    let slot := (fh >>> 1).toUSize &&& mask
    have hpow' : ∃ m, slots.size = 2 ^ m := hTab.1.symm ▸ hpow
    have hlt' : slots.size < USize.size := hTab.1.symm ▸ hlt
    have hmask' : mask = (slots.size - 1).toUSize := by rw [hTab.1]; exact hTab.2
    have hslot : slot.toNat < slots.size := by
      dsimp only [slot]; rw [hmask']; exact fenv_usize_land_mask_lt hpow' hlt' _
    let s := findEmptySlot slots hpow' hlt' mask hmask' slot hslot slots.size.toUSize
    FlatBuildInv cap ((k, (c, ci)) :: seen)
      (if hs : s.toNat < slots.size then
        let slots' := slots.uset s (.entry k ci fh c.toUInt32) hs
        ⟨roleVis, roleVals, slots', mask, false, hRole,
         ⟨by simp [slots', hTab.1], hTab.2⟩⟩
      else
        ⟨roleVis, roleVals, slots, mask, false, hRole, hTab⟩) := by
  intro fh slot hpow' hlt' hmask' hslot s
  have hcapPos : 0 < cap := by omega
  have hslotNat : slot.toNat = startSlotAnon cap k := by
    dsimp only [slot, startSlotAnon, fh]
    rw [hTab.2, fenv_usize_land_mask_eq_mod hpow hlt, UInt32.toNat_toUSize]
  have hex0 : ∃ (e : Nat) (he : e < cap), slots[e]'(by rw [hTab.1]; exact he) = .empty := by
    obtain ⟨e, he, hpf⟩ := exists_zero_of_countP_lt (Nat.lt_of_le_of_lt hinv.hOcc hcap)
    refine ⟨e, he, ?_⟩
    rw [dite_eq_left he] at hpf
    cases hse : slots[e]'(by rw [hTab.1]; exact he) with
    | empty => rfl
    | entry _ _ _ _ => simp [hse, FlatSlot.isOccupied] at hpf
  obtain ⟨e, he, hze⟩ := hex0
  have hfuelEq : slots.size.toUSize.toNat = cap := by
    rw [USize.toNat_ofNat', hTab.1, Nat.mod_eq_of_lt hlt]
  have hexDist : ∃ d < cap,
      slots[(slot.toNat + d) % slots.size]'(Nat.mod_lt _ (by omega)) = .empty := by
    refine ⟨(e + cap - slot.toNat) % cap, Nat.mod_lt _ hcapPos, ?_⟩
    have hmod : (slot.toNat + (e + cap - slot.toNat) % cap) % slots.size = e := by
      rw [hTab.1]; exact mod_dist_add (by rw [← hTab.1]; exact hslot) he
    simpa only [hmod] using hze
  obtain ⟨d₀, hd₀, hsEq, hsEmpty, hsBefore⟩ :=
    findEmptySlot_spec slots hpow' hlt' mask hmask' cap slots.size.toUSize slot hslot hfuelEq hexDist
  have hsLt : s.toNat < slots.size := by
    dsimp only [s]; rw [hsEq]; exact Nat.mod_lt _ (by omega)
  have hsLtCap : s.toNat < cap := by rw [← hTab.1]; exact hsLt
  have hsEmpty' : slots[s.toNat]'hsLt = .empty := by
    simpa only [s, hsEq] using hsEmpty
  rw [dite_eq_left hsLt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hle := countP_range_set_le
      (fun j => if hj : j < cap then (slots[j]'(by rw [hTab.1]; exact hj)).isOccupied else false)
      (fun j => if hj : j < cap then
        ((slots.uset s (.entry k ci fh c.toUInt32) hsLt)[j]'(by simp [Array.uset, hTab.1, hj])).isOccupied
      else false) s.toNat
      (fun j hne => by
        by_cases hj : j < cap
        · rw [dite_eq_left hj, dite_eq_left hj]
          simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hne)]
        · rw [dite_eq_right hj, dite_eq_right hj]) cap
    exact Nat.le_trans hle (Nat.succ_le_succ hinv.hOcc)
  · intro j hj k' v' sh' sv' hget
    by_cases hjs : j = s.toNat
    · subst hjs
      simp only [Array.uset, Array.getElem_set, ↓reduceIte] at hget
      cases hget
      exact ⟨rfl, hnrk, c, hc, rfl, List.mem_cons_self ..⟩
    · simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hjs)] at hget
      obtain ⟨hh, hnr, c', hc', hsv', hmem⟩ := hinv.hEntry j hj k' v' sh' sv' hget
      exact ⟨hh, hnr, c', hc', hsv', List.mem_cons_of_mem _ hmem⟩
  · intro j₁ j₂ h₁ h₂ k₁ k₂ v₁ v₂ sh₁ sh₂ sv₁ sv₂ hget₁ hget₂ hkeq
    by_cases h₁s : j₁ = s.toNat <;> by_cases h₂s : j₂ = s.toNat
    · omega
    · subst h₁s
      simp only [Array.uset, Array.getElem_set, ↓reduceIte, ite_eq_right (Ne.symm h₂s)] at hget₁ hget₂
      cases hget₁
      obtain ⟨_, _, c₂, _, _, hmem⟩ := hinv.hEntry j₂ h₂ k₂ v₂ sh₂ sv₂ hget₂
      rw [← hkeq] at hmem
      exact absurd hmem (hfresh _)
    · subst h₂s
      simp only [Array.uset, Array.getElem_set, ↓reduceIte, ite_eq_right (Ne.symm h₁s)] at hget₁ hget₂
      cases hget₂
      obtain ⟨_, _, c₁, _, _, hmem⟩ := hinv.hEntry j₁ h₁ k₁ v₁ sh₁ sv₁ hget₁
      rw [hkeq] at hmem
      exact absurd hmem (hfresh _)
    · simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm h₁s),
        ite_eq_right (Ne.symm h₂s)] at hget₁ hget₂
      exact hinv.hUnique j₁ j₂ h₁ h₂ k₁ k₂ v₁ v₂ sh₁ sh₂ sv₁ sv₂ hget₁ hget₂ hkeq
  · intro j hj k' v' sh' sv' hget d hd
    by_cases hjs : j = s.toNat
    · subst hjs
      simp only [Array.uset, Array.getElem_set, ↓reduceIte] at hget
      cases hget
      have hdistEq : (s.toNat + cap - startSlotAnon cap k) % cap = d₀ := by
        dsimp only [s]; rw [hsEq, hTab.1, hslotNat]
        exact mod_dist_eq_of_add (Nat.mod_lt _ hcapPos) hd₀
      rw [hdistEq] at hd
      have hne : (startSlotAnon cap k + d) % cap ≠ s.toNat := by
        rw [← hdistEq] at hd
        exact mod_add_ne_of_lt_dist (Nat.mod_lt _ hcapPos) hsLtCap hd
      simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hne)]
      have hidx : (startSlotAnon cap k + d) % cap = (slot.toNat + d) % slots.size := by
        rw [hslotNat, hTab.1]
      simpa only [hidx] using hsBefore d hd
    · simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hjs)] at hget
      by_cases hds : (startSlotAnon cap k' + d) % cap = s.toNat
      · simp only [Array.uset, Array.getElem_set, hds, ↓reduceIte]
        intro h; cases h
      · simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hds)]
        exact hinv.hContig j hj k' v' sh' sv' hget d hd
  · intro k' c' ci' hnr hmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      refine ⟨hc, s.toNat, hsLtCap, ?_⟩
      simp only [Array.uset, Array.getElem_set, ↓reduceIte]; rfl
    · obtain ⟨hc', j, hj, hget⟩ := hinv.hMemNonRole k' c' ci' hnr hmem'
      have hne : j ≠ s.toNat := fun heq => by
        subst heq; rw [hsEmpty'] at hget; cases hget
      refine ⟨hc', j, hj, ?_⟩
      simp only [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hne)]
      exact hget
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
    (hinv : b.overflow = false → FlatBuildInv cap seen b) (hcap : seen.length < cap)
    (k : Key .anon) (c : Nat) (ci : ConstantInfo .anon)
    (hfresh : ∀ p, (k, p) ∉ seen) :
    (b.insert hpow hlt k c ci).overflow = false →
    FlatBuildInv cap ((k, (c, ci)) :: seen) (b.insert hpow hlt k c ci) := by
  rcases b with ⟨roleVis, roleVals, slots, mask, ovf, hRole, hTab⟩
  intro hovf'
  unfold FlatBuild.insert at hovf' ⊢
  dsimp only at hovf' ⊢
  by_cases hbad : (ovf || decide (2147483646 ≤ c)) = true
  · rw [ite_eq_left hbad] at hovf'
    cases hovf'
  · rw [ite_eq_right hbad]
    have hovf0 : ovf = false := by
      cases ovf with
      | false => rfl
      | true => simp at hbad
    have hc : c < 2147483646 := by
      have hnot : ¬ (2147483646 ≤ c) := fun hge => hbad (by simp [hge])
      omega
    subst hovf0
    have hinv0 := hinv rfl
    cases k with
    | role r =>
      dsimp only
      have hiU : r.toIdx.toUSize.toNat = r.toIdx := by
        rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans r.toIdx_lt fenv_cap128_lt_usize)]
      refine ⟨Nat.le_trans hinv0.hOcc (Nat.le_succ _), ?_, hinv0.hUnique, hinv0.hContig, ?_, ?_⟩
      · intro j hj k' v' sh' sv' hget
        obtain ⟨hh, hnr, c', hc', hsv', hmem⟩ := hinv0.hEntry j hj k' v' sh' sv' hget
        exact ⟨hh, hnr, c', hc', hsv', List.mem_cons_of_mem _ hmem⟩
      · intro k' c' ci' hnr hmem
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq; exact absurd rfl (hnr r)
        · exact hinv0.hMemNonRole k' c' ci' hnr hmem'
      · intro r'
        constructor
        · intro c' ci' hmem
          rcases List.mem_cons.mp hmem with heq | hmem'
          · cases heq
            exact ⟨hc, by simp [Array.uset, hiU], by simp [Array.uset, hiU]⟩
          · have hne : r'.toIdx ≠ r.toIdx := fun heq =>
              hfresh (c', ci') (by rw [← Role.toIdx_inj heq]; exact hmem')
            simp only [Array.uset, hiU, Array.getElem_set, ite_eq_right (Ne.symm hne)]
            exact (hinv0.hRoleAgree r').1 c' ci' hmem'
        · intro hnot
          have hne : r'.toIdx ≠ r.toIdx := fun heq =>
            hnot (c, ci) (by rw [Role.toIdx_inj heq]; exact List.mem_cons_self ..)
          simp only [Array.uset, hiU, Array.getElem_set, ite_eq_right (Ne.symm hne)]
          exact (hinv0.hRoleAgree r').2 (fun p hp => hnot p (List.mem_cons_of_mem _ hp))
    | id addr =>
      exact flatBuildInv_insert_nonRole hpow hlt hinv0 hcap (.id addr) (fun _ h => nomatch h) c hc ci hfresh
    | aux base drv =>
      exact flatBuildInv_insert_nonRole hpow hlt hinv0 hcap (.aux base drv) (fun _ h => nomatch h) c hc ci hfresh

private theorem foldl_flatBuildInv {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) :
    ∀ (rest seen : List (Key .anon × (Nat × ConstantInfo .anon))) (b : FlatBuild cap),
      (b.overflow = false → FlatBuildInv cap seen b) →
      ((rest.map Prod.fst) ++ (seen.map Prod.fst)).Nodup →
      rest.length + seen.length < cap →
      (rest.foldl (fun acc kv => acc.insert hpow hlt kv.1 kv.2.1 kv.2.2) b).overflow = false →
      FlatBuildInv cap (rest.reverse ++ seen)
        (rest.foldl (fun acc kv => acc.insert hpow hlt kv.1 kv.2.1 kv.2.2) b)
  | [], seen, b, hinv, _, _, hovf => by simpa using hinv hovf
  | (k, (c, ci)) :: rest, seen, b, hinv, hnd, hlen, hovf => by
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hovf ⊢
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
      (by simp only [List.length_cons] at hlen ⊢; omega) hovf

private theorem probeAnon_none_of_absent {cap : Nat} {b : FlatBuild cap}
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (fh vis32 : UInt32) (n : Key .anon)
    (habs : ∀ (j : Nat) (hj : j < cap) (k : Key .anon) (v : ConstantInfo .anon) (sh sv : UInt32),
      b.slots[j]'(by rw [b.hTab.1]; exact hj) = .entry k v sh sv → k ≠ n) :
    ∀ (fuelN : Nat) (fuel slot : USize) (hslot : slot.toNat < b.slots.size),
      fuel.toNat = fuelN →
      probeAnon b.slots (b.hTab.1.symm ▸ hpow) (b.hTab.1.symm ▸ hlt)
        b.mask (by rw [b.hTab.1]; exact b.hTab.2)
        ((fh.toUInt64 <<< 32) ||| vis32.toUInt64) n slot hslot fuel = none
  | 0, fuel, slot, hslot, hfn => by
    have hf0 : fuel = 0 := USize.toNat_inj.mp hfn
    unfold probeAnon; rw [dite_eq_left hf0]
  | fuelN + 1, fuel, slot, hslot, hfn => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hfn; simp at hfn
    unfold probeAnon; rw [dite_eq_right hfne]; dsimp only
    cases hs : b.slots.uget slot hslot with
    | empty => rfl
    | entry k v sh sv =>
      dsimp only
      have hslotCap : slot.toNat < cap := by rw [← b.hTab.1]; exact hslot
      have hne : k ≠ n := habs slot.toNat hslotCap k v sh sv hs
      have hbeqKey : keyBeqAnonPtr k n = false := by
        rw [keyBeqAnonPtr_eq]; exact decide_eq_false hne
      simp only [hbeqKey, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact probeAnon_none_of_absent hpow hlt fh vis32 n habs fuelN (fuel - 1) _ _
        (by rw [fenv_usize_toNat_sub_one hfne, hfn]; omega)

private theorem probeAnon_hit_of_dist {cap : Nat} {b : FlatBuild cap}
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (vis32 : UInt32) (n : Key .anon)
    (j : Nat) (hj : j < cap) (v : ConstantInfo .anon) (sv : UInt32)
    (hjEnt : b.slots[j]'(by rw [b.hTab.1]; exact hj) = .entry n v (flatKeyHash n.hashData) sv)
    (hUnique : ∀ (j₁ j₂ : Nat) (h₁ : j₁ < cap) (h₂ : j₂ < cap)
        (k₁ k₂ : Key .anon) (v₁ v₂ : ConstantInfo .anon) (sh₁ sh₂ sv₁ sv₂ : UInt32),
      b.slots[j₁]'(by rw [b.hTab.1]; exact h₁) = .entry k₁ v₁ sh₁ sv₁ →
      b.slots[j₂]'(by rw [b.hTab.1]; exact h₂) = .entry k₂ v₂ sh₂ sv₂ →
      k₁ = k₂ → j₁ = j₂) :
    ∀ (d : Nat) (slot fuel : USize) (hslot : slot.toNat < b.slots.size),
      d = (j + cap - slot.toNat) % cap →
      d < fuel.toNat →
      (∀ t < d, b.slots[(slot.toNat + t) % cap]'(by rw [b.hTab.1]; exact Nat.mod_lt _ (by omega)) ≠ .empty) →
      probeAnon b.slots (b.hTab.1.symm ▸ hpow) (b.hTab.1.symm ▸ hlt)
        b.mask (by rw [b.hTab.1]; exact b.hTab.2)
        (((flatKeyHash n.hashData).toUInt64 <<< 32) ||| vis32.toUInt64) n slot hslot fuel =
      if sv < vis32 then some v else none
  | 0, slot, fuel, hslot, hd, hltf, _ => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hltf; simp at hltf
    have hslotCap : slot.toNat < cap := by rw [← b.hTab.1]; exact hslot
    have hsj : slot.toNat = j := by
      have h1 := mod_dist_add hslotCap hj
      rw [← hd, Nat.add_zero, Nat.mod_eq_of_lt hslotCap] at h1
      exact h1
    unfold probeAnon; rw [dite_eq_right hfne]; dsimp only
    have hsEnt : b.slots.uget slot hslot = .entry n v (flatKeyHash n.hashData) sv := by
      change b.slots[slot.toNat]'hslot = _
      simpa only [hsj] using hjEnt
    rw [hsEnt]
    dsimp only
    rw [fhVis_hi, fhVis_lo, keyBeqAnonPtr_eq]
    simp
  | d + 1, slot, fuel, hslot, hd, hltf, hnzAll => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hltf; simp at hltf
    have hslotCap : slot.toNat < cap := by rw [← b.hTab.1]; exact hslot
    have hne : slot.toNat ≠ j := by
      intro heq; rw [heq, show j + cap - j = cap by omega, Nat.mod_self] at hd; omega
    have hnz0 : b.slots[slot.toNat]'hslot ≠ .empty := by
      have h0 := hnzAll 0 (Nat.zero_lt_succ d)
      simpa only [Nat.add_zero, Nat.mod_eq_of_lt hslotCap] using h0
    unfold probeAnon; rw [dite_eq_right hfne]; dsimp only
    cases hs : b.slots.uget slot hslot with
    | empty => exact absurd hs hnz0
    | entry k' v' sh' sv' =>
      dsimp only
      have hkeyNe : k' ≠ n := fun heq =>
        hne (hUnique slot.toNat j hslotCap hj k' n v' v sh' (flatKeyHash n.hashData) sv' sv hs hjEnt heq)
      have hbeqK : keyBeqAnonPtr k' n = false := by
        rw [keyBeqAnonPtr_eq]; exact decide_eq_false hkeyNe
      simp only [hbeqK, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      let next := (slot + 1) &&& b.mask
      have hnextNat : next.toNat = (slot.toNat + 1) % cap := by
        dsimp only [next]; rw [b.hTab.2]; exact mod_step_eq hpow hlt hslotCap
      obtain ⟨_, hstepDist⟩ := mod_dist_step hslotCap hj hne
      have hd' : d = (j + cap - next.toNat) % cap := by rw [hnextNat]; omega
      have hltf' : d < (fuel - 1).toNat := by rw [fenv_usize_toNat_sub_one hfne]; omega
      exact probeAnon_hit_of_dist hpow hlt vis32 n j hj v sv hjEnt hUnique d next (fuel - 1) _
        hd' hltf' (fun t ht => by
          have hidx : (next.toNat + t) % cap = (slot.toNat + (t + 1)) % cap := by
            rw [hnextNat, mod_add_step]
          simpa only [hidx] using hnzAll (t + 1) (by omega))

private theorem findAnon_nonRole_eq_probeAnon (tbl : FlatFEnvTable) (visBound : Nat)
    (n : Key .anon) (hnr : ∀ r, n ≠ .role r) :
    let fh := flatKeyHash n.hashData
    let vis32 := visBoundToUInt32 visBound
    let slot := (fh >>> 1).toUSize &&& tbl.mask
    have hslot : slot.toNat < tbl.slots.size := by
      dsimp only [slot]; rw [tbl.hTabSz.2.2]
      exact fenv_usize_land_mask_lt tbl.hTabSz.1 tbl.hTabSz.2.1 _
    tbl.findAnon visBound n =
      probeAnon tbl.slots tbl.hTabSz.1 tbl.hTabSz.2.1 tbl.mask tbl.hTabSz.2.2
        ((fh.toUInt64 <<< 32) ||| vis32.toUInt64) n slot hslot tbl.slots.size.toUSize := by
  intro fh vis32 slot hslot
  obtain ⟨k, hpowk⟩ := tbl.hTabSz.1
  have hpos : 0 < tbl.slots.size := by rw [hpowk]; exact Nat.two_pow_pos k
  have hszLt : tbl.slots.size < USize.size := tbl.hTabSz.2.1
  have hszNe0 : tbl.slots.size.toUSize ≠ 0 := by
    intro hz
    have h := congrArg USize.toNat hz
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hszLt, USize.toNat_zero] at h
    omega
  have hfuelSub : tbl.slots.size.toUSize - 1 = tbl.mask := by
    apply USize.toNat_inj.mp
    rw [fenv_usize_toNat_sub_one hszNe0, tbl.hTabSz.2.2,
      USize.toNat_ofNat', Nat.mod_eq_of_lt hszLt,
      USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hszLt)]
  cases n with
  | role r => exact absurd rfl (hnr r)
  | id addr =>
    symm
    unfold probeAnon
    rw [dite_eq_right hszNe0]
    dsimp only
    unfold FlatFEnvTable.findAnon FlatFEnvTable.findAnonNonRole probeAnonFrom
    dsimp only
    cases tbl.slots.uget slot hslot with
    | empty => rfl
    | entry k' v' sh' sv' =>
      dsimp only
      rw [fhVis_hi, fhVis_lo, hfuelSub]
  | aux base drv =>
    symm
    unfold probeAnon
    rw [dite_eq_right hszNe0]
    dsimp only
    unfold FlatFEnvTable.findAnon FlatFEnvTable.findAnonNonRole probeAnonFrom
    dsimp only
    cases tbl.slots.uget slot hslot with
    | empty => rfl
    | entry k' v' sh' sv' =>
      dsimp only
      rw [fhVis_hi, fhVis_lo, hfuelSub]

theorem flatBuild_agree {cap : Nat} (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size)
    (idx : Std.HashMap (Key .anon) (Nat × ConstantInfo .anon))
    (hge : 2 * idx.size + 2 ≤ cap)
    (hovf : (idx.fold (fun b k p => b.insert hpow hlt k p.1 p.2) (FlatBuild.empty cap)).overflow = false) :
    let built := idx.fold (fun b k p => b.insert hpow hlt k p.1 p.2) (FlatBuild.empty cap)
    let tbl : FlatFEnvTable :=
      ⟨built.roleVis, built.roleVals, built.slots, built.mask, built.hRole,
       ⟨built.hTab.1.symm ▸ hpow, built.hTab.1.symm ▸ hlt,
        by rw [built.hTab.1]; exact built.hTab.2⟩⟩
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
    have hovf' : (idx.toList.foldl (fun b kv => b.insert hpow hlt kv.1 kv.2.1 kv.2.2)
        (FlatBuild.empty cap)).overflow = false := by
      rwa [← hfold]
    simpa only [List.append_nil] using
      foldl_flatBuildInv hpow hlt idx.toList [] (FlatBuild.empty cap)
        (fun _ => flatBuildInv_empty cap) hnd hlen hovf'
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
      obtain ⟨hc, hrv, hrval⟩ := (hinvBuilt.hRoleAgree r).1 c ci hmem
      have hne0 : ((c + 1).toUInt32 == 0) = false := beq_false_of_ne (roleVis32_ne_zero hc)
      simp only [Array.uget, hiU, hrv, hrval, hne0, Bool.false_eq_true, ↓reduceIte]
      by_cases hltv : c < vis
      · rw [ite_eq_left ((roleVis32_le_iff hc).mpr hltv), ite_eq_left hltv]
      · rw [ite_eq_right (fun h => hltv ((roleVis32_le_iff hc).mp h)), ite_eq_right hltv]
  | id addr =>
    let k : Key .anon := .id addr
    have hnr : ∀ r, k ≠ .role r := fun _ h => nomatch h
    rw [findAnon_nonRole_eq_probeAnon tbl vis k hnr]
    dsimp only [tbl]
    cases hget : idx[k]? with
    | none =>
      have habs : ∀ (j : Nat) (hj : j < cap) (k' : Key .anon) (v' : ConstantInfo .anon)
          (sh' sv' : UInt32),
          built.slots[j]'(by rw [built.hTab.1]; exact hj) = .entry k' v' sh' sv' → k' ≠ k := by
        intro j hj k' v' sh' sv' hslotEnt hkj
        obtain ⟨_, _, c', _, _, hmem⟩ := hinvBuilt.hEntry j hj k' v' sh' sv' hslotEnt
        rw [hkj] at hmem
        have := (hmemIff _ _).mp hmem
        rw [hget] at this; exact nomatch this
      exact probeAnon_none_of_absent hpow hlt (flatKeyHash k.hashData) (visBoundToUInt32 vis) k habs
        built.slots.size.toUSize.toNat _ _ _ rfl
    | some p =>
      obtain ⟨c, ci⟩ := p
      have hmem : (k, (c, ci)) ∈ idx.toList.reverse := (hmemIff _ _).mpr hget
      obtain ⟨hc, j, hj, hjEnt⟩ := hinvBuilt.hMemNonRole k c ci hnr hmem
      have hslotNat : ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask).toNat =
          startSlotAnon cap k := by
        rw [built.hTab.2, fenv_usize_land_mask_eq_mod hpow hlt,
          UInt32.toNat_toUSize]; rfl
      have hfuelNat : built.slots.size.toUSize.toNat = cap := by
        rw [USize.toNat_ofNat', built.hTab.1, Nat.mod_eq_of_lt hlt]
      have hcapPos : 0 < cap := by omega
      have hhit := probeAnon_hit_of_dist hpow hlt (visBoundToUInt32 vis) k j hj ci c.toUInt32
        hjEnt hinvBuilt.hUnique
        ((j + cap - startSlotAnon cap k) % cap)
        ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask)
        built.slots.size.toUSize
        (by rw [hslotNat, built.hTab.1]; exact Nat.mod_lt _ hcapPos)
        (by rw [hslotNat])
        (by rw [hfuelNat]; exact Nat.mod_lt _ hcapPos)
        (fun t ht => by
          rw [hslotNat]
          exact hinvBuilt.hContig j hj k ci (flatKeyHash k.hashData) c.toUInt32 hjEnt t ht)
      rw [hhit]; dsimp only
      by_cases hltv : c < vis
      · rw [ite_eq_left ((vis32_lt_iff hc).mpr hltv), ite_eq_left hltv]
      · rw [ite_eq_right (fun h => hltv ((vis32_lt_iff hc).mp h)), ite_eq_right hltv]
  | aux base drv =>
    let k : Key .anon := .aux base drv
    have hnr : ∀ r, k ≠ .role r := fun _ h => nomatch h
    rw [findAnon_nonRole_eq_probeAnon tbl vis k hnr]
    dsimp only [tbl]
    cases hget : idx[k]? with
    | none =>
      have habs : ∀ (j : Nat) (hj : j < cap) (k' : Key .anon) (v' : ConstantInfo .anon)
          (sh' sv' : UInt32),
          built.slots[j]'(by rw [built.hTab.1]; exact hj) = .entry k' v' sh' sv' → k' ≠ k := by
        intro j hj k' v' sh' sv' hslotEnt hkj
        obtain ⟨_, _, c', _, _, hmem⟩ := hinvBuilt.hEntry j hj k' v' sh' sv' hslotEnt
        rw [hkj] at hmem
        have := (hmemIff _ _).mp hmem
        rw [hget] at this; exact nomatch this
      exact probeAnon_none_of_absent hpow hlt (flatKeyHash k.hashData) (visBoundToUInt32 vis) k habs
        built.slots.size.toUSize.toNat _ _ _ rfl
    | some p =>
      obtain ⟨c, ci⟩ := p
      have hmem : (k, (c, ci)) ∈ idx.toList.reverse := (hmemIff _ _).mpr hget
      obtain ⟨hc, j, hj, hjEnt⟩ := hinvBuilt.hMemNonRole k c ci hnr hmem
      have hslotNat : ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask).toNat =
          startSlotAnon cap k := by
        rw [built.hTab.2, fenv_usize_land_mask_eq_mod hpow hlt,
          UInt32.toNat_toUSize]; rfl
      have hfuelNat : built.slots.size.toUSize.toNat = cap := by
        rw [USize.toNat_ofNat', built.hTab.1, Nat.mod_eq_of_lt hlt]
      have hcapPos : 0 < cap := by omega
      have hhit := probeAnon_hit_of_dist hpow hlt (visBoundToUInt32 vis) k j hj ci c.toUInt32
        hjEnt hinvBuilt.hUnique
        ((j + cap - startSlotAnon cap k) % cap)
        ((flatKeyHash k.hashData >>> 1).toUSize &&& built.mask)
        built.slots.size.toUSize
        (by rw [hslotNat, built.hTab.1]; exact Nat.mod_lt _ hcapPos)
        (by rw [hslotNat])
        (by rw [hfuelNat]; exact Nat.mod_lt _ hcapPos)
        (fun t ht => by
          rw [hslotNat]
          exact hinvBuilt.hContig j hj k ci (flatKeyHash k.hashData) c.toUInt32 hjEnt t ht)
      rw [hhit]; dsimp only
      by_cases hltv : c < vis
      · rw [ite_eq_left ((vis32_lt_iff hc).mpr hltv), ite_eq_left hltv]
      · rw [ite_eq_right (fun h => hltv ((vis32_lt_iff hc).mp h)), ite_eq_right hltv]

/-- Freeze a flat `.anon` environment (`fe.overlay = none`) into a direct 128-slot
`Role` table + 2-cache-line open-addressed `Array FlatSlot` table (`FlatFEnvTable`),
built once via `fe.idx.fold` (zero list allocation). Preserved across `FEnv.restrictTo`
with `O(1)` field update. -/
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
      if hovf : built.overflow then fe
      else
        let tbl : FlatFEnvTable :=
          ⟨built.roleVis, built.roleVals, built.slots, built.mask, built.hRole,
           ⟨built.hTab.1.symm ▸ hpow, built.hTab.1.symm ▸ hlt,
            by rw [built.hTab.1]; exact built.hTab.2⟩⟩
        { fe with
          frozen := some tbl
          hFrozen := flatBuild_agree hpow hlt fe.idx hge (Bool.eq_false_iff.mpr hovf) }

theorem freezeAnon_idx (fe : FEnv .anon) : (fe.freezeAnon).idx = fe.idx := by
  unfold freezeAnon; split <;> try rfl
  split <;> try rfl
  dsimp only; split <;> rfl

theorem freezeAnon_overlay (fe : FEnv .anon) : (fe.freezeAnon).overlay = fe.overlay := by
  unfold freezeAnon; split <;> try rfl
  split <;> try rfl
  dsimp only; split <;> rfl

theorem freezeAnon_visibleBelow (fe : FEnv .anon) :
    (fe.freezeAnon).visibleBelow = fe.visibleBelow := by
  unfold freezeAnon; split <;> try rfl
  split <;> try rfl
  dsimp only; split <;> rfl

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
