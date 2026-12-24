module

public import IxCK.Experimental.X86.Wire

@[expose] public section

/-!
# Pure Arena-Indexed, `Array`-Cached Kernel Checker (`IxCK.Experimental.X86.Checker`)

Complete Option-A `IxCK-x86` kernel engine designed to compile through
`ixcc compile --rc on --opt --nat-cells` into a certified x86-64 `.o` linked
into a thin C/pthread harness:

* **Per-decl open-addressed `Array` memo caches:** `whnfCoreC`, `whnfC`, `inferC`,
  `inferIOC`, `defeqC`, `lvlLeqC` backed by packed `.w32` / `.w64` arrays (`Table.lean`).
* **O(1) hash-consed identity:** `a == b` on `ExprId`/`LevelId` (`UInt32`) replaces
  host `IxCK`'s `unsafe` `ptrEq`, and `metaW` replaces `exprMetaFO`'s tree walks.
* **Zero shared-memory writes in Phase B:** reads global constants/terms from
  immortalized `EnvX` (`mprotect(PROT_READ)` in the C harness) and allocates
  strictly into thread-local `DualArena` + `CheckState`.
* **Arbitrary-precision `Nat` reduction:** all 15 native `Nat` operations
  (`succ`, `add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `beq`, `ble`,
  `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`) run on Lean's exact `Nat`,
  backed natively by `--nat-cells` (`IxCC.BigNat`) for `Nat ≥ 2^63`.
* **Zero `Std.HashMap`, zero `USize`, zero `String` literals, zero `unsafe`,
  zero `partial`, zero `WellFounded.fix`:** every recursive function is
  structurally terminating on explicit `Nat` fuel.
-/

set_option autoImplicit false

namespace Ix.Experimental.X86

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Per-Declaration Checker State -/

structure CheckCaches where
  whnfCoreC : Map32
  whnfC     : Map32
  inferC    : Map32
  inferIOC  : Map32
  defeqC    : Map64
  lvlLeqC   : Map64
  instLvlC  : Map64
  deriving Inhabited

structure CheckState where
  arena  : DualArena
  caches : CheckCaches
  deriving Inhabited

def CheckState.ofEnv (env : EnvX) : CheckState :=
  { arena  := DualArena.ofEnv env
    caches :=
      { whnfCoreC := Map32.empty 512
        whnfC     := Map32.empty 512
        inferC    := Map32.empty 512
        inferIOC  := Map32.empty 512
        defeqC    := Map64.empty 512
        lvlLeqC   := Map64.empty 128
        instLvlC  := Map64.empty 512 } }

def CheckState.ofDual (d : DualArena) : CheckState :=
  { arena  := d
    caches :=
      { whnfCoreC := Map32.empty 128
        whnfC     := Map32.empty 128
        inferC    := Map32.empty 128
        inferIOC  := Map32.empty 128
        defeqC    := Map64.empty 128
        lvlLeqC   := Map64.empty 64
        instLvlC  := Map64.empty 64 } }

@[inline] def CheckState.insertWhnfCore (st : CheckState) (k v : UInt32) : CheckState :=
  let ⟨a, ⟨wc, w, ic, ioc, de, ll, il⟩⟩ := st
  ⟨a, ⟨wc.insert k v, w, ic, ioc, de, ll, il⟩⟩

@[inline] def CheckState.insertWhnf (st : CheckState) (k v : UInt32) : CheckState :=
  let ⟨a, ⟨wc, w, ic, ioc, de, ll, il⟩⟩ := st
  ⟨a, ⟨wc, w.insert k v, ic, ioc, de, ll, il⟩⟩

@[inline] def CheckState.insertInfer (st : CheckState) (k v : UInt32) : CheckState :=
  let ⟨a, ⟨wc, w, ic, ioc, de, ll, il⟩⟩ := st
  ⟨a, ⟨wc, w, ic.insert k v, ioc, de, ll, il⟩⟩

@[inline] def CheckState.insertInferIO (st : CheckState) (k v : UInt32) : CheckState :=
  let ⟨a, ⟨wc, w, ic, ioc, de, ll, il⟩⟩ := st
  ⟨a, ⟨wc, w, ic, ioc.insert k v, de, ll, il⟩⟩

@[inline] def CheckState.insertDefEq (st : CheckState) (k : UInt64) (v : UInt32) : CheckState :=
  let ⟨a, ⟨wc, w, ic, ioc, de, ll, il⟩⟩ := st
  ⟨a, ⟨wc, w, ic, ioc, de.insert k v, ll, il⟩⟩

@[inline] def CheckState.insertLvlLeq (st : CheckState) (k : UInt64) (v : UInt32) : CheckState :=
  let ⟨a, ⟨wc, w, ic, ioc, de, ll, il⟩⟩ := st
  ⟨a, ⟨wc, w, ic, ioc, de, ll.insert k v, il⟩⟩

@[inline] def CheckState.insertInstLvl (st : CheckState) (k : UInt64) (v : UInt32) : CheckState :=
  let ⟨a, ⟨wc, w, ic, ioc, de, ll, il⟩⟩ := st
  ⟨a, ⟨wc, w, ic, ioc, de, ll, il.insert k v⟩⟩

/-- Extract `st.arena` with `rc == 1` by unwrapping the 2-field `CheckState` (zero placeholder,
zero heap allocations!). -/
@[inline] def CheckState.takeArena (st : CheckState) : DualArena × CheckCaches :=
  let ⟨a, c⟩ := st
  (a, c)

/-- Re-wrap updated `d` back with `c` after `takeArena`. -/
@[inline] def CheckCaches.withArena (c : CheckCaches) (d : DualArena) : CheckState :=
  ⟨d, c⟩

/-! ## Universe Level Operations -/

def peelSuccLoop (d : DualArena) : Nat → LevelId → Nat → LevelId × Nat
  | 0, u, acc => (u, acc)
  | fuel + 1, u, acc =>
    if d.lvlTag u == ltagSucc then peelSuccLoop d fuel (d.lvlArg0 u) (acc + 1)
    else (u, acc)

@[inline] def peelSucc (d : DualArena) (u : LevelId) : LevelId × Nat :=
  peelSuccLoop d (16 + (d.lvlBase + d.locLevels.size)) u 0

@[inline] def levelIsAlwaysZero (d : DualArena) (_fuel : Nat) (u : LevelId) : Bool :=
  d.lvlIsAlwaysZero u

@[inline] def levelIsNeverZero (d : DualArena) (_fuel : Nat) (u : LevelId) : Bool :=
  d.lvlIsNeverZero u

def levelInstGo (us : Array LevelId) :
    Nat → DualArena → Map32 → LevelId → DualArena × Map32 × LevelId
  | 0, d, m, u => (d, m, u)
  | fuel + 1, d, m, u =>
    if !d.lvlHasParam u then (d, m, u)
    else
      let t := d.lvlTag u
      if t == ltagParam then
        let idx := (d.lvlArg0 u).toNat
        if Nat.blt idx us.size then (d, m, us.getD idx 0) else (d, m, u)
      else
        let hit := m.getRaw u
        if hit != notFound32 then (d, m, hit)
        else
          let (d', m', out) :=
            if t == ltagSucc then
              let u0 := d.lvlArg0 u
              let (d1, m1, inner) := levelInstGo us fuel d m u0
              let (d2, r) := d1.mkLvlSucc inner
              (d2, m1, r)
            else if t == ltagMax then
              let u0 := d.lvlArg0 u
              let u1 := d.lvlArg1 u
              let (d1, m1, a) := levelInstGo us fuel d m u0
              let (d2, m2, b) := levelInstGo us fuel d1 m1 u1
              let (d3, r) := d2.mkLvlMax a b
              (d3, m2, r)
            else if t == ltagIMax then
              let u0 := d.lvlArg0 u
              let u1 := d.lvlArg1 u
              let (d1, m1, a) := levelInstGo us fuel d m u0
              let (d2, m2, b) := levelInstGo us fuel d1 m1 u1
              let (d3, r) := d2.mkLvlIMax a b
              (d3, m2, r)
            else (d, m, u)
          (d', m'.insert u out, out)

def levelInst (us : Array LevelId) (fuel : Nat) (d : DualArena) (u : LevelId) :
    DualArena × LevelId :=
  if us.size == 0 || !d.lvlHasParam u then (d, u)
  else
    let t := d.lvlTag u
    if t == ltagParam then
      let idx := (d.lvlArg0 u).toNat
      if Nat.blt idx us.size then (d, us.getD idx 0) else (d, u)
    else if t == ltagSucc then
      let u0 := d.lvlArg0 u
      if d.lvlTag u0 == ltagParam then
        let idx := (d.lvlArg0 u0).toNat
        if Nat.blt idx us.size then d.mkLvlSucc (us.getD idx 0) else (d, u)
      else
        let (d', _, r) := levelInstGo us fuel d (Map32.empty 16) u
        (d', r)
    else
      let (d', _, r) := levelInstGo us fuel d (Map32.empty 16) u
      (d', r)

def levelSubstParamGo (p : UInt32) (rep : LevelId) :
    Nat → DualArena → Map32 → LevelId → DualArena × Map32 × LevelId
  | 0, d, m, u => (d, m, u)
  | fuel + 1, d, m, u =>
    if !d.lvlHasParam u then (d, m, u)
    else
      let t := d.lvlTag u
      if t == ltagParam then
        if d.lvlArg0 u == p then (d, m, rep) else (d, m, u)
      else
        let hit := m.getRaw u
        if hit != notFound32 then (d, m, hit)
        else
          let (d', m', out) :=
            if t == ltagSucc then
              let u0 := d.lvlArg0 u
              let (d1, m1, a) := levelSubstParamGo p rep fuel d m u0
              let (d2, r) := d1.mkLvlSucc a
              (d2, m1, r)
            else if t == ltagMax then
              let u0 := d.lvlArg0 u
              let u1 := d.lvlArg1 u
              let (d1, m1, a) := levelSubstParamGo p rep fuel d m u0
              let (d2, m2, b) := levelSubstParamGo p rep fuel d1 m1 u1
              let (d3, r) := d2.mkLvlMax a b
              (d3, m2, r)
            else if t == ltagIMax then
              let u0 := d.lvlArg0 u
              let u1 := d.lvlArg1 u
              let (d1, m1, a) := levelSubstParamGo p rep fuel d m u0
              let (d2, m2, b) := levelSubstParamGo p rep fuel d1 m1 u1
              let (d3, r) := d2.mkLvlIMax a b
              (d3, m2, r)
            else (d, m, u)
          (d', m'.insert u out, out)

def levelSubstParam (p : UInt32) (rep : LevelId) (fuel : Nat) (d : DualArena) (u : LevelId) :
    DualArena × LevelId :=
  if !d.lvlHasParam u then (d, u)
  else if d.lvlTag u == ltagParam then
    if d.lvlArg0 u == p then (d, rep) else (d, u)
  else
    let (d', _, r) := levelSubstParamGo p rep fuel d (Map32.empty 16) u
    (d', r)

/-- Find a parameter `p` whose replacement by `succ p` forces `u` to become `neverZero`
(walks `max` both sides, `imax` RHS only — guarantees strictly eliminating an `imax` on split). -/
def firstNeverZeroTrigger (d : DualArena) : Nat → LevelId → UInt32
  | 0, _ => notFound32
  | fuel + 1, u =>
    if !d.lvlHasParam u then notFound32
    else
      let t := d.lvlTag u
      if t == ltagParam then d.lvlArg0 u
      else if t == ltagMax then
        let p0 := firstNeverZeroTrigger d fuel (d.lvlArg0 u)
        if p0 != notFound32 then p0 else firstNeverZeroTrigger d fuel (d.lvlArg1 u)
      else if t == ltagIMax then
        firstNeverZeroTrigger d fuel (d.lvlArg1 u)
      else notFound32

/-- Find a parameter `p` governing an `imax` inside `u` (`notFound32` if none). -/
def findIMaxParam (d : DualArena) : Nat → LevelId → UInt32
  | 0, _ => notFound32
  | fuel + 1, u =>
    if !d.lvlHasParam u then notFound32
    else
      let t := d.lvlTag u
      if t == ltagIMax then
        firstNeverZeroTrigger d fuel (d.lvlArg1 u)
      else if t == ltagSucc then findIMaxParam d fuel (d.lvlArg0 u)
      else if t == ltagMax then
        let p0 := findIMaxParam d fuel (d.lvlArg0 u)
        if p0 != notFound32 then p0 else findIMaxParam d fuel (d.lvlArg1 u)
      else notFound32

/-! Memoized universe level comparison `u + kuIn ≤ v + kvIn` (exact symmetric
offset tracking, DAG-memoized in `st.lvlLeqC` on every recursive subcall,
O(1) `alwaysZero`/`neverZero`, sound `imax` param-split rules, zero `Int`).
Split into shallow mutual helpers so `getUnfoldEqnFor?` stays well under default `maxRecDepth`. -/
mutual

def levelLeqSplitParam : Nat → CheckState → UInt32 → LevelId → Nat → LevelId → Nat → CheckState × Bool
  | 0, st, _, _, _, _, _ => (st, false)
  | fuel + 1, st, p, u, ku, v, kv =>
    let (d0, stb) := st.takeArena
    let (d1, lz) := d0.mkLvlZero
    let (d2, uz) := levelSubstParam p lz fuel d1 u
    let (d3, vz) := levelSubstParam p lz fuel d2 v
    let (st1, okZ) := levelLeqCore fuel (stb.withArena d3) uz ku vz kv
    if !okZ then (st1, false)
    else
      let (d3b, st1b) := st1.takeArena
      let (d4, lp) := d3b.mkLvlParam p
      let (d5, lps) := d4.mkLvlSucc lp
      let (d6, us) := levelSubstParam p lps fuel d5 u
      let (d7, vs) := levelSubstParam p lps fuel d6 v
      levelLeqCore fuel (st1b.withArena d7) us ku vs kv
termination_by structural fuel => fuel

def levelLeqUIMax : Nat → CheckState → LevelId → Nat → LevelId → Nat → CheckState × Bool
  | 0, st, _, _, _, _ => (st, false)
  | fuel + 1, st, u, ku, v, kv =>
    let d := st.arena
    let u1 := d.lvlArg0 u
    let u2 := d.lvlArg1 u
    if d.lvlIsAlwaysZero u2 then
      let (d0, stb) := st.takeArena
      let (d1, lz) := d0.mkLvlZero
      levelLeqCore fuel (stb.withArena d1) lz ku v kv
    else if d.lvlIsNeverZero u2 then
      let (st1, ok1) := levelLeqCore fuel st u1 ku v kv
      if !ok1 then (st1, false)
      else levelLeqCore fuel st1 u2 ku v kv
    else if d.lvlTag u2 == ltagParam then
      levelLeqSplitParam fuel st (d.lvlArg0 u2) u ku v kv
    else if d.lvlTag u2 == ltagMax then
      let u2a := d.lvlArg0 u2
      let u2b := d.lvlArg1 u2
      let (d0, stb) := st.takeArena
      let (d1, ia) := d0.mkLvlIMax u1 u2a
      let (d2, ib) := d1.mkLvlIMax u1 u2b
      let (st1, ok1) := levelLeqCore fuel (stb.withArena d2) ia ku v kv
      if !ok1 then (st1, false)
      else levelLeqCore fuel st1 ib ku v kv
    else if d.lvlTag u2 == ltagIMax then
      let u2b := d.lvlArg1 u2
      let (d0, stb) := st.takeArena
      let (d1, ia) := d0.mkLvlIMax u1 u2b
      let (st1, ok1) := levelLeqCore fuel (stb.withArena d1) ia ku v kv
      if !ok1 then (st1, false)
      else levelLeqCore fuel st1 u2 ku v kv
    else (st, false)
termination_by structural fuel => fuel

def levelLeqVMax : Nat → CheckState → LevelId → Nat → LevelId → Nat → CheckState × Bool
  | 0, st, _, _, _, _ => (st, false)
  | fuel + 1, st, u, ku, v, kv =>
    let d := st.arena
    let v0 := d.lvlArg0 v
    let v1 := d.lvlArg1 v
    let (st1, ok1) := levelLeqCore fuel st u ku v0 kv
    if ok1 then (st1, true)
    else
      let (st2, ok2) := levelLeqCore fuel st1 u ku v1 kv
      if ok2 then (st2, true)
      else
        let p := findIMaxParam st2.arena fuel v
        if p == notFound32 then (st2, false)
        else levelLeqSplitParam fuel st2 p u ku v kv
termination_by structural fuel => fuel

def levelLeqVIMax : Nat → CheckState → LevelId → Nat → LevelId → Nat → CheckState × Bool
  | 0, st, _, _, _, _ => (st, false)
  | fuel + 1, st, u, ku, v, kv =>
    let d := st.arena
    let v1 := d.lvlArg0 v
    let v2 := d.lvlArg1 v
    if d.lvlIsAlwaysZero v2 then
      let (d0, stb) := st.takeArena
      let (d1, lz) := d0.mkLvlZero
      levelLeqCore fuel (stb.withArena d1) u ku lz kv
    else if d.lvlIsNeverZero v2 then
      let (st1, ok1) := levelLeqCore fuel st u ku v1 kv
      if ok1 then (st1, true)
      else levelLeqCore fuel st1 u ku v2 kv
    else if d.lvlTag v2 == ltagParam then
      levelLeqSplitParam fuel st (d.lvlArg0 v2) u ku v kv
    else if d.lvlTag v2 == ltagMax then
      let v2a := d.lvlArg0 v2
      let v2b := d.lvlArg1 v2
      let (d0, stb) := st.takeArena
      let (d1, ia) := d0.mkLvlIMax v1 v2a
      let (d2, ib) := d1.mkLvlIMax v1 v2b
      let (st1, ok1) := levelLeqCore fuel (stb.withArena d2) u ku ia kv
      if ok1 then (st1, true)
      else levelLeqCore fuel st1 u ku ib kv
    else if d.lvlTag v2 == ltagIMax then
      let v2b := d.lvlArg1 v2
      let (d0, stb) := st.takeArena
      let (d1, ia) := d0.mkLvlIMax v1 v2b
      let (st1, ok1) := levelLeqCore fuel (stb.withArena d1) u ku ia kv
      if ok1 then (st1, true)
      else levelLeqCore fuel st1 u ku v2 kv
    else (st, false)
termination_by structural fuel => fuel

def levelLeqUncached : Nat → CheckState → LevelId → Nat → LevelId → Nat → CheckState × Bool
  | 0, st, _, _, _, _ => (st, false)
  | fuel + 1, st, u, ku, v, kv =>
    let d := st.arena
    if d.lvlTag u == ltagMax then
      let u0 := d.lvlArg0 u
      let u1 := d.lvlArg1 u
      let (st1, ok1) := levelLeqCore fuel st u0 ku v kv
      if !ok1 then (st1, false)
      else levelLeqCore fuel st1 u1 ku v kv
    else if d.lvlTag u == ltagIMax then
      levelLeqUIMax fuel st u ku v kv
    else if d.lvlTag v == ltagMax then
      levelLeqVMax fuel st u ku v kv
    else if d.lvlTag v == ltagIMax then
      levelLeqVIMax fuel st u ku v kv
    else if d.lvlIsAlwaysZero u then
      (st, Nat.ble ku kv)
    else
      (st, false)
termination_by structural fuel => fuel

def levelLeqCheckCache : Nat → CheckState → LevelId → Nat → LevelId → Nat → CheckState × Bool
  | 0, st, _, _, _, _ => (st, false)
  | fuel + 1, st, u, ku, v, kv =>
    if Nat.blt u.toNat 33554432 && Nat.blt v.toNat 33554432 &&
        Nat.blt ku 1024 && Nat.blt kv 1024 then
      let diffCode : UInt64 := UInt64.ofNat (1024 + kv - ku)
      let key : UInt64 := (u.toUInt64 <<< (36 : UInt64)) ||| (v.toUInt64 <<< (11 : UInt64)) ||| diffCode
      let hit := st.caches.lvlLeqC.getRaw key
      if hit != notFound32 then (st, hit == 1)
      else
        let (stOut, ok) := levelLeqUncached fuel st u ku v kv
        (stOut.insertLvlLeq key (if ok then 1 else 2), ok)
    else levelLeqUncached fuel st u ku v kv
termination_by structural fuel => fuel

def levelLeqCore : Nat → CheckState → LevelId → Nat → LevelId → Nat → CheckState × Bool
  | 0, st, _, _, _, _ => (st, false)
  | fuel + 1, st, u0, kuIn, v0, kvIn =>
    let d := st.arena
    let (u, ku0) := peelSucc d u0
    let (v, kv0) := peelSucc d v0
    let kuTotal := kuIn + ku0
    let kvTotal := kvIn + kv0
    let cancel := if Nat.ble kuTotal kvTotal then kuTotal else kvTotal
    let ku := kuTotal - cancel
    let kv := kvTotal - cancel
    if u == v then
      (st, Nat.ble ku kv)
    else if ku == 0 && d.lvlIsAlwaysZero u then
      (st, true)
    else if kv == 0 && ku != 0 && d.lvlIsAlwaysZero v then
      (st, false)
    else levelLeqCheckCache fuel st u ku v kv
termination_by structural fuel => fuel

end

def levelLeq (st : CheckState) (fuel : Nat) (u v : LevelId) : CheckState × Bool :=
  if u == v then (st, true)
  else levelLeqCore fuel st u 0 v 0

def levelIsEquiv (st : CheckState) (fuel : Nat) (u v : LevelId) : CheckState × Bool :=
  if u == v then (st, true)
  else
    let (st1, ok1) := levelLeq st fuel u v
    if !ok1 then (st1, false)
    else levelLeq st1 fuel v u

def levelSlicesEquivLoop (fuel : Nat) (s1 s2 len : Nat) :
    Nat → Nat → CheckState → CheckState × Bool
  | 0, _, st => (st, true)
  | rem + 1, i, st =>
    if Nat.ble len i then (st, true)
    else
      let u1 := st.arena.lvlSliceAt (s1 + i)
      let u2 := st.arena.lvlSliceAt (s2 + i)
      let (st1, ok) := levelIsEquiv st fuel u1 u2
      if !ok then (st1, false)
      else levelSlicesEquivLoop fuel s1 s2 len rem (i + 1) st1

def levelSlicesEquiv (st : CheckState) (fuel : Nat) (sl1 sl2 : UInt32) : CheckState × Bool :=
  if sl1 == sl2 then (st, true)
  else
    let len1 := sliceLen sl1
    let len2 := sliceLen sl2
    if len1 != len2 then (st, false)
    else levelSlicesEquivLoop fuel (sliceStart sl1) (sliceStart sl2) len1 len1 0 st

/-- Compare universe level argument lists of two `.const` (`etagConst` or `etagConst1`) expressions. -/
def levelSlicesEquivExpr (st : CheckState) (fuel : Nat) (ea eb : ExprId) : CheckState × Bool :=
  let d := st.arena
  let ta := d.exprTag ea
  let tb := d.exprTag eb
  if ta == etagConst1 && tb == etagConst1 then
    levelIsEquiv st fuel (d.exprArg1 ea) (d.exprArg1 eb)
  else if ta == etagConst && tb == etagConst then
    levelSlicesEquiv st fuel (d.exprArg1 ea) (d.exprArg1 eb)
  else (st, false)

/-! ## Guarded DAG-Memoized Substitution, Lifting, Abstraction & Level Instantiation -/

def instLevelSliceLoop (us : Array LevelId) (start len fuel : Nat) :
    Nat → Nat → DualArena → Array LevelId → DualArena × Array LevelId
  | 0, _, d, acc => (d, acc)
  | rem + 1, i, d, acc =>
    if Nat.ble len i then (d, acc)
    else
      let u := d.lvlSliceAt (start + i)
      let (d1, u') := levelInst us fuel d u
      instLevelSliceLoop us start len fuel rem (i + 1) d1 (acc.push (u' ||| (0 : UInt32)))

mutual

/-- DAG-memoized universe level instantiation on `ExprId` (O(1) skip when `!hasLP`). -/
def exprInstLevelsStep : Array LevelId → Nat → DualArena → Map32 → UInt8 → ExprId →
    DualArena × Map32 × ExprId
  | _, 0, d, m, _, e => (d, m, e)
  | us, fuel + 1, d, m, t, e =>
    if t == etagApp then
      let fn0 := d.exprArg0 e
      let arg0 := d.exprArg1 e
      let r1 := exprInstLevelsGo us fuel d m fn0
      let r2 := exprInstLevelsGo us fuel r1.1 r1.2.1 arg0
      let p := r2.1.mkApp r1.2.2 r2.2.2
      (p.1, r2.2.1, p.2)
    else if isBinderTag t then
      let ty0 := d.exprArg0 e
      let b0 := d.exprArg1 e
      let r1 := exprInstLevelsGo us fuel d m ty0
      let r2 := exprInstLevelsGo us fuel r1.1 r1.2.1 b0
      let p := r2.1.mkBinder t r1.2.2 r2.2.2
      (p.1, r2.2.1, p.2)
    else if t == etagFVar then
      let fvl := d.exprArg0 e
      let ty0 := d.exprArg1 e
      let r1 := exprInstLevelsGo us fuel d m ty0
      let p := r1.1.mkFVar fvl r1.2.2
      (p.1, r1.2.1, p.2)
    else if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let ty0 := d.exprArg0 e
      let v0 := d.extra0At ex
      let b0 := d.extra1At ex
      let r1 := exprInstLevelsGo us fuel d m ty0
      let r2 := exprInstLevelsGo us fuel r1.1 r1.2.1 v0
      let r3 := exprInstLevelsGo us fuel r2.1 r2.2.1 b0
      let p := r3.1.mkLetE r1.2.2 r2.2.2 r3.2.2
      (p.1, r3.2.1, p.2)
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := d.extra0At ex
      let sub0 := d.extra1At ex
      let r1 := exprInstLevelsGo us fuel d m sub0
      let p := r1.1.mkProj scid fidx r1.2.2
      (p.1, r1.2.1, p.2)
    else (d, m, e)
termination_by structural _ fuel _ _ _ _ => fuel

def exprInstLevelsGo : Array LevelId → Nat → DualArena → Map32 → ExprId →
    DualArena × Map32 × ExprId
  | _, 0, d, m, e => (d, m, e)
  | us, fuel + 1, d, m, e =>
    if !d.exprHasLP e then (d, m, e)
    else
      let t := d.exprTag e
      if t == etagSort then
        let u0 := d.exprArg0 e
        let q := levelInst us fuel d u0
        let p := q.1.mkSort q.2
        (p.1, m, p.2)
      else if t == etagConst1 then
        let cid := d.exprArg0 e
        let u0 := d.exprArg1 e
        let q := levelInst us fuel d u0
        let p := q.1.mkConst1 cid q.2
        (p.1, m, p.2)
      else if t == etagConst then
        let cid := d.exprArg0 e
        let sl := d.exprArg1 e
        let len := sliceLen sl
        let q := instLevelSliceLoop us (sliceStart sl) len fuel len 0 d (emptyU32 len)
        let p := q.1.mkConst cid q.2
        (p.1, m, p.2)
      else
        let hit := m.getRaw e
        if hit != notFound32 then (d, m, hit)
        else
          let res := exprInstLevelsStep us fuel d m t e
          (res.1, res.2.1.insert e res.2.2, res.2.2)
termination_by structural _ fuel _ _ _ => fuel

end

def exprInstLevels (d : DualArena) (fuel : Nat) (e : ExprId) (us : Array LevelId) :
    DualArena × ExprId :=
  if us.size == 0 || !d.exprHasLP e then (d, e)
  else
    let t := d.exprTag e
    if t == etagSort then
      let u0 := d.exprArg0 e
      let (d1, u') := levelInst us fuel d u0
      d1.mkSort u'
    else if t == etagConst1 then
      let cid := d.exprArg0 e
      let u0 := d.exprArg1 e
      let (d1, u') := levelInst us fuel d u0
      d1.mkConst1 cid u'
    else if t == etagConst then
      let cid := d.exprArg0 e
      let sl := d.exprArg1 e
      let len := sliceLen sl
      let (d1, us') := instLevelSliceLoop us (sliceStart sl) len fuel len 0 d
        (emptyU32 len)
      d1.mkConst cid us'
    else
      let (d', _, r) := exprInstLevelsGo us fuel d (Map32.empty 64) e
      (d', r)

/-- Compute collision-free `instLvlC` lookup key for `(e, constExpr)`, returning `emptyKey64`
when uncacheable. Zero `Array` allocation on cache hits! -/
def instConstLevelKey (d : DualArena) (e constExpr : ExprId) : UInt64 :=
  if d.exprTag constExpr == etagConst1 then
    let u0 := d.exprArg1 constExpr
    if ((e &&& (0xC0000000 : UInt32)) ||| (u0 &&& (0x80000000 : UInt32))) == (0 : UInt32) then
      (e.toUInt64 <<< (31 : UInt64)) ||| u0.toUInt64
    else emptyKey64
  else
    let sl := d.exprArg1 constExpr
    let len := sliceLen sl
    if len == 1 then
      let u0 := d.lvlSliceAt (sliceStart sl)
      if ((e &&& (0xC0000000 : UInt32)) ||| (u0 &&& (0x80000000 : UInt32))) == (0 : UInt32) then
        (e.toUInt64 <<< (31 : UInt64)) ||| u0.toUInt64
      else emptyKey64
    else if len == 2 then
      let start := sliceStart sl
      let u0 := d.lvlSliceAt start
      let u1 := d.lvlSliceAt (start + 1)
      if ((e &&& (0xF0000000 : UInt32)) ||| ((u0 ||| u1) &&& (0xFFFF0000 : UInt32))) == (0 : UInt32) then
        (0x2000000000000000 : UInt64) ||| (e.toUInt64 <<< (32 : UInt64)) |||
        (u0.toUInt64 <<< (16 : UInt64)) ||| u1.toUInt64
      else emptyKey64
    else if len == 3 then
      let start := sliceStart sl
      let u0 := d.lvlSliceAt start
      let u1 := d.lvlSliceAt (start + 1)
      let u2 := d.lvlSliceAt (start + 2)
      if ((e &&& (0xF0000000 : UInt32)) ||| ((u0 ||| u1 ||| u2) &&& (0xFFFFF800 : UInt32))) == (0 : UInt32) then
        (0x4000000000000000 : UInt64) ||| (e.toUInt64 <<< (33 : UInt64)) |||
        (u0.toUInt64 <<< (22 : UInt64)) ||| (u1.toUInt64 <<< (11 : UInt64)) ||| u2.toUInt64
      else if ((e ||| constExpr) &&& (0xC0000000 : UInt32)) == (0 : UInt32) then
        (0x6000000000000000 : UInt64) ||| (e.toUInt64 <<< (30 : UInt64)) ||| constExpr.toUInt64
      else emptyKey64
    else if ((e ||| constExpr) &&& (0xC0000000 : UInt32)) == (0 : UInt32) then
      (0x6000000000000000 : UInt64) ||| (e.toUInt64 <<< (30 : UInt64)) ||| constExpr.toUInt64
    else emptyKey64

/-- Exact collision-free universe-level instantiation cache over `CheckState.instLvlC`
for ALL arities (`len = 1, 2, 3`, plus exact `(e, constExpr)` for `len ≥ 3` / large levels!),
taking the level arguments directly off a `.const` expression `constExpr` with ZERO `Array`
allocation on cache hits! -/
def CheckState.instConstLevels (st : CheckState) (fuel : Nat) (e constExpr : ExprId) :
    CheckState × ExprId :=
  let e := e ||| (0 : UInt32)
  if !st.arena.exprHasLP e || st.arena.constNumLvls constExpr == 0 then (st, e)
  else
    let key := instConstLevelKey st.arena e constExpr
    let hit := if key != emptyKey64 then st.caches.instLvlC.getRaw key else notFound32
    if hit != notFound32 then (st, hit)
    else
      let us := st.arena.constLevels constExpr
      let (d0, stb) := st.takeArena
      let (d1, r) := exprInstLevels d0 fuel e us
      let st1 := stb.withArena d1
      if key != emptyKey64 then (st1.insertInstLvl key r, r) else (st1, r)

mutual

def inst1ClosedStep : ExprId → Nat → DualArena → Map64 → Nat → UInt8 → ExprId →
    DualArena × Map64 × ExprId
  | _, 0, d, m, _, _, e => (d, m, e)
  | rep, fuel + 1, d, m, depth, t, e =>
    if t == etagApp then
      let fn0 := d.exprArg0 e
      let arg0 := d.exprArg1 e
      let r1 := inst1ClosedGo rep fuel d m depth fn0
      let r2 := inst1ClosedGo rep fuel r1.1 r1.2.1 depth arg0
      if ((r1.2.2 ^^^ fn0) ||| (r2.2.2 ^^^ arg0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkApp r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if isBinderTag t then
      let ty0 := d.exprArg0 e
      let b0 := d.exprArg1 e
      let r1 := inst1ClosedGo rep fuel d m depth ty0
      let r2 := inst1ClosedGo rep fuel r1.1 r1.2.1 (depth + 1) b0
      if ((r1.2.2 ^^^ ty0) ||| (r2.2.2 ^^^ b0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkBinder t r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let ty0 := d.exprArg0 e
      let v0 := d.extra0At ex
      let b0 := d.extra1At ex
      let r1 := inst1ClosedGo rep fuel d m depth ty0
      let r2 := inst1ClosedGo rep fuel r1.1 r1.2.1 depth v0
      let r3 := inst1ClosedGo rep fuel r2.1 r2.2.1 (depth + 1) b0
      let p := r3.1.mkLetE r1.2.2 r2.2.2 r3.2.2
      (p.1, r3.2.1, p.2)
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := d.extra0At ex
      let sub0 := d.extra1At ex
      let r1 := inst1ClosedGo rep fuel d m depth sub0
      if r1.2.2 == sub0 then (r1.1, r1.2.1, e)
      else
        let p := r1.1.mkProj scid fidx r1.2.2
        (p.1, r1.2.1, p.2)
    else (d, m, e)
termination_by structural _ fuel _ _ _ _ _ => fuel

/-- DAG-memoized `instantiate1` replacing `bvar depth` with closed `rep`
(O(1) skip when `bvarBound ≤ depth`). -/
def inst1ClosedGo : ExprId → Nat → DualArena → Map64 → Nat → ExprId →
    DualArena × Map64 × ExprId
  | _, 0, d, m, _, e => (d, m, e)
  | rep, fuel + 1, d, m, depth, e =>
    let bb := d.exprBVarBound e
    if Nat.ble bb depth && Nat.blt bb boundClamp then (d, m, e)
    else
      let t := d.exprTag e
      if t == etagBVar then
        let idx := (d.exprArg0 e).toNat
        if idx == depth then (d, m, rep)
        else if Nat.blt depth idx then
          let p := d.mkBVar (UInt32.ofNat (idx - 1))
          (p.1, m, p.2)
        else (d, m, e)
      else if ((e &&& (0x80000000 : UInt32)) == (0 : UInt32)) && Nat.blt depth 0x100000000 then
        let key := packPair32 e (UInt32.ofNat depth)
        let hit := m.getRaw key
        if hit != notFound32 then (d, m, hit)
        else
          let res := inst1ClosedStep rep fuel d m depth t e
          (res.1, res.2.1.insert key res.2.2, res.2.2)
      else inst1ClosedStep rep fuel d m depth t e
termination_by structural _ fuel _ _ _ _ => fuel

end

mutual

def inst1BudgetRare : ExprId → Nat → Nat → DualArena → Nat → UInt8 → ExprId →
    DualArena × Nat × ExprId
  | _, 0, _, d, _, _, e => (d, 0, e)
  | rep, fuel + 1, b1, d, depth, t, e =>
    if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let ty0 := d.exprArg0 e
      let v0 := d.extra0At ex
      let b0 := d.extra1At ex
      let r1 := inst1Budget rep fuel b1 d depth ty0
      if r1.2.1 == 0 then (r1.1, 0, e)
      else
        let r2 := inst1Budget rep fuel r1.2.1 r1.1 depth v0
        if r2.2.1 == 0 then (r2.1, 0, e)
        else
          let r3 := inst1Budget rep fuel r2.2.1 r2.1 (depth + 1) b0
          if r3.2.1 == 0 then (r3.1, 0, e)
          else
            let p := r3.1.mkLetE r1.2.2 r2.2.2 r3.2.2
            (p.1, r3.2.1, p.2)
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := d.extra0At ex
      let sub0 := d.extra1At ex
      let r1 := inst1Budget rep fuel b1 d depth sub0
      if r1.2.1 == 0 then (r1.1, 0, e)
      else if r1.2.2 == sub0 then (r1.1, r1.2.1, e)
      else
        let p := r1.1.mkProj scid fidx r1.2.2
        (p.1, r1.2.1, p.2)
    else (d, b1, e)
termination_by structural _ fuel _ _ _ _ _ => fuel

/-- Zero-alloc bounded tree walker for `inst1Closed` (up to `budget` interior nodes before
falling back to DAG-memoized `inst1ClosedGo`, eliminating `Map64.empty` on small terms!). -/
def inst1Budget : ExprId → Nat → Nat → DualArena → Nat → ExprId → DualArena × Nat × ExprId
  | _, 0, _, d, _, e => (d, 0, e)
  | rep, fuel + 1, budget, d, depth, e =>
    if budget == 0 then (d, 0, e)
    else
      let bb := d.exprBVarBound e
      if Nat.ble bb depth && Nat.blt bb boundClamp then (d, budget, e)
      else
        let t := d.exprTag e
        if t == etagBVar then
          let idx := (d.exprArg0 e).toNat
          if idx == depth then (d, budget, rep)
          else if Nat.blt depth idx then
            let p := d.mkBVar (UInt32.ofNat (idx - 1))
            (p.1, budget, p.2)
          else (d, budget, e)
        else
          let b1 := budget - 1
          if t == etagApp then
            let fn0 := d.exprArg0 e
            let arg0 := d.exprArg1 e
            let r1 := inst1Budget rep fuel b1 d depth fn0
            if r1.2.1 == 0 then (r1.1, 0, e)
            else
              let r2 := inst1Budget rep fuel r1.2.1 r1.1 depth arg0
              if r2.2.1 == 0 then (r2.1, 0, e)
              else if ((r1.2.2 ^^^ fn0) ||| (r2.2.2 ^^^ arg0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
              else
                let p := r2.1.mkApp r1.2.2 r2.2.2
                (p.1, r2.2.1, p.2)
          else if isBinderTag t then
            let ty0 := d.exprArg0 e
            let b0 := d.exprArg1 e
            let r1 := inst1Budget rep fuel b1 d depth ty0
            if r1.2.1 == 0 then (r1.1, 0, e)
            else
              let r2 := inst1Budget rep fuel r1.2.1 r1.1 (depth + 1) b0
              if r2.2.1 == 0 then (r2.1, 0, e)
              else if ((r1.2.2 ^^^ ty0) ||| (r2.2.2 ^^^ b0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
              else
                let p := r2.1.mkBinder t r1.2.2 r2.2.2
                (p.1, r2.2.1, p.2)
          else inst1BudgetRare rep fuel b1 d depth t e
termination_by structural _ fuel _ _ _ _ => fuel

end

def inst1ClosedSlow (d : DualArena) (fuel : Nat) (e rep : ExprId) : DualArena × ExprId :=
  if d.exprTag e == etagBVar then
    let idx := (d.exprArg0 e).toNat
    if idx == 0 then (d, rep) else d.mkBVar (UInt32.ofNat (idx - 1))
  else
    let (d1, bRem, r) := inst1Budget rep fuel 64 d 0 e
    if bRem != 0 then (d1, r)
    else
      let (d2, _, r2) := inst1ClosedGo rep fuel d1 (Map64.empty 256) 0 e
      (d2, r2)

@[inline] def inst1Closed (d : DualArena) (fuel : Nat) (e rep : ExprId) : DualArena × ExprId :=
  if d.exprBVarBound e == 0 then (d, e) else inst1ClosedSlow d fuel e rep

mutual

def instBulkClosedStep : Array ExprId → Nat → DualArena → Map64 → Nat → UInt8 → ExprId →
    DualArena × Map64 × ExprId
  | _, 0, d, m, _, _, e => (d, m, e)
  | subs, fuel + 1, d, m, depth, t, e =>
    if t == etagApp then
      let fn0 := d.exprArg0 e
      let arg0 := d.exprArg1 e
      let r1 := instBulkClosedGo subs fuel d m depth fn0
      let r2 := instBulkClosedGo subs fuel r1.1 r1.2.1 depth arg0
      if ((r1.2.2 ^^^ fn0) ||| (r2.2.2 ^^^ arg0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkApp r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if isBinderTag t then
      let ty0 := d.exprArg0 e
      let b0 := d.exprArg1 e
      let r1 := instBulkClosedGo subs fuel d m depth ty0
      let r2 := instBulkClosedGo subs fuel r1.1 r1.2.1 (depth + 1) b0
      if ((r1.2.2 ^^^ ty0) ||| (r2.2.2 ^^^ b0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkBinder t r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let ty0 := d.exprArg0 e
      let v0 := d.extra0At ex
      let b0 := d.extra1At ex
      let r1 := instBulkClosedGo subs fuel d m depth ty0
      let r2 := instBulkClosedGo subs fuel r1.1 r1.2.1 depth v0
      let r3 := instBulkClosedGo subs fuel r2.1 r2.2.1 (depth + 1) b0
      let p := r3.1.mkLetE r1.2.2 r2.2.2 r3.2.2
      (p.1, r3.2.1, p.2)
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := d.extra0At ex
      let sub0 := d.extra1At ex
      let r1 := instBulkClosedGo subs fuel d m depth sub0
      if r1.2.2 == sub0 then (r1.1, r1.2.1, e)
      else
        let p := r1.1.mkProj scid fidx r1.2.2
        (p.1, r1.2.1, p.2)
    else (d, m, e)
termination_by structural _ fuel _ _ _ _ _ => fuel

/-- Bulk DAG-memoized substitution of `subs` in **outermost-first** order (`subs[subs.size - 1]` =
innermost `bvar 0`, `subs[0]` = outermost `bvar (k-1)`), eliminating `O(k²)` reversals in
binder telescopes and application spines! All entries of `subs` are bvar-closed. -/
def instBulkClosedGo : Array ExprId → Nat → DualArena → Map64 → Nat → ExprId →
    DualArena × Map64 × ExprId
  | _, 0, d, m, _, e => (d, m, e)
  | subs, fuel + 1, d, m, depth, e =>
    let bb := d.exprBVarBound e
    if Nat.ble bb depth && Nat.blt bb boundClamp then (d, m, e)
    else
      let t := d.exprTag e
      if t == etagBVar then
        let idx := (d.exprArg0 e).toNat
        if Nat.blt idx depth then (d, m, e)
        else
          let rel := idx - depth
          if Nat.blt rel subs.size then (d, m, (subs.getD (subs.size - 1 - rel) 0) ||| (0 : UInt32))
          else
            let p := d.mkBVar (UInt32.ofNat (idx - subs.size))
            (p.1, m, p.2)
      else if ((e &&& (0x80000000 : UInt32)) == (0 : UInt32)) && Nat.blt depth 0x100000000 then
        let key := packPair32 e (UInt32.ofNat depth)
        let hit := m.getRaw key
        if hit != notFound32 then (d, m, hit)
        else
          let res := instBulkClosedStep subs fuel d m depth t e
          (res.1, res.2.1.insert key res.2.2, res.2.2)
      else instBulkClosedStep subs fuel d m depth t e
termination_by structural _ fuel _ _ _ _ => fuel

end

mutual

def instBulkBudgetRare : Array ExprId → Nat → Nat → DualArena → Nat → UInt8 → ExprId →
    DualArena × Nat × ExprId
  | _, 0, _, d, _, _, e => (d, 0, e)
  | subs, fuel + 1, b1, d, depth, t, e =>
    if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let ty0 := d.exprArg0 e
      let v0 := d.extra0At ex
      let b0 := d.extra1At ex
      let r1 := instBulkBudget subs fuel b1 d depth ty0
      if r1.2.1 == 0 then (r1.1, 0, e)
      else
        let r2 := instBulkBudget subs fuel r1.2.1 r1.1 depth v0
        if r2.2.1 == 0 then (r2.1, 0, e)
        else
          let r3 := instBulkBudget subs fuel r2.2.1 r2.1 (depth + 1) b0
          if r3.2.1 == 0 then (r3.1, 0, e)
          else
            let p := r3.1.mkLetE r1.2.2 r2.2.2 r3.2.2
            (p.1, r3.2.1, p.2)
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := d.extra0At ex
      let sub0 := d.extra1At ex
      let r1 := instBulkBudget subs fuel b1 d depth sub0
      if r1.2.1 == 0 then (r1.1, 0, e)
      else if r1.2.2 == sub0 then (r1.1, r1.2.1, e)
      else
        let p := r1.1.mkProj scid fidx r1.2.2
        (p.1, r1.2.1, p.2)
    else (d, b1, e)
termination_by structural _ fuel _ _ _ _ _ => fuel

/-- Zero-alloc bounded tree walker for `instBulkClosed` (up to `budget` interior nodes before
falling back to DAG-memoized `instBulkClosedGo`). -/
def instBulkBudget : Array ExprId → Nat → Nat → DualArena → Nat → ExprId →
    DualArena × Nat × ExprId
  | _, 0, _, d, _, e => (d, 0, e)
  | subs, fuel + 1, budget, d, depth, e =>
    if budget == 0 then (d, 0, e)
    else
      let bb := d.exprBVarBound e
      if Nat.ble bb depth && Nat.blt bb boundClamp then (d, budget, e)
      else
        let t := d.exprTag e
        if t == etagBVar then
          let idx := (d.exprArg0 e).toNat
          if Nat.blt idx depth then (d, budget, e)
          else
            let rel := idx - depth
            if Nat.blt rel subs.size then (d, budget, (subs.getD (subs.size - 1 - rel) 0) ||| (0 : UInt32))
            else
              let p := d.mkBVar (UInt32.ofNat (idx - subs.size))
              (p.1, budget, p.2)
        else
          let b1 := budget - 1
          if t == etagApp then
            let fn0 := d.exprArg0 e
            let arg0 := d.exprArg1 e
            let r1 := instBulkBudget subs fuel b1 d depth fn0
            if r1.2.1 == 0 then (r1.1, 0, e)
            else
              let r2 := instBulkBudget subs fuel r1.2.1 r1.1 depth arg0
              if r2.2.1 == 0 then (r2.1, 0, e)
              else if ((r1.2.2 ^^^ fn0) ||| (r2.2.2 ^^^ arg0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
              else
                let p := r2.1.mkApp r1.2.2 r2.2.2
                (p.1, r2.2.1, p.2)
          else if isBinderTag t then
            let ty0 := d.exprArg0 e
            let b0 := d.exprArg1 e
            let r1 := instBulkBudget subs fuel b1 d depth ty0
            if r1.2.1 == 0 then (r1.1, 0, e)
            else
              let r2 := instBulkBudget subs fuel r1.2.1 r1.1 (depth + 1) b0
              if r2.2.1 == 0 then (r2.1, 0, e)
              else if ((r1.2.2 ^^^ ty0) ||| (r2.2.2 ^^^ b0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
              else
                let p := r2.1.mkBinder t r1.2.2 r2.2.2
                (p.1, r2.2.1, p.2)
          else instBulkBudgetRare subs fuel b1 d depth t e
termination_by structural _ fuel _ _ _ _ => fuel

end

def instBulkClosed (d : DualArena) (fuel : Nat) (e : ExprId) (subs : Array ExprId) :
    DualArena × ExprId :=
  if subs.size == 0 || d.exprBVarBound e == 0 then (d, e)
  else if d.exprTag e == etagBVar then
    let idx := (d.exprArg0 e).toNat
    if Nat.blt idx subs.size then (d, (subs.getD (subs.size - 1 - idx) 0) ||| (0 : UInt32))
    else d.mkBVar (UInt32.ofNat (idx - subs.size))
  else if subs.size == 1 then inst1Closed d fuel e (subs.getD 0 0)
  else
    let (d1, bRem, r) := instBulkBudget subs fuel 64 d 0 e
    if bRem != 0 then (d1, r)
    else
      let (d2, _, r2) := instBulkClosedGo subs fuel d1 (Map64.empty 256) 0 e
      (d2, r2)

mutual

def abstract1Step : UInt32 → Nat → DualArena → Map64 → Nat → UInt8 → ExprId →
    DualArena × Map64 × ExprId
  | _, 0, d, m, _, _, e => (d, m, e)
  | fvarLvl, fuel + 1, d, m, depth, t, e =>
    if t == etagApp then
      let fn0 := d.exprArg0 e
      let arg0 := d.exprArg1 e
      let r1 := abstract1Go fvarLvl fuel d m depth fn0
      let r2 := abstract1Go fvarLvl fuel r1.1 r1.2.1 depth arg0
      if ((r1.2.2 ^^^ fn0) ||| (r2.2.2 ^^^ arg0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkApp r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if isBinderTag t then
      let ty0 := d.exprArg0 e
      let b0 := d.exprArg1 e
      let r1 := abstract1Go fvarLvl fuel d m depth ty0
      let r2 := abstract1Go fvarLvl fuel r1.1 r1.2.1 (depth + 1) b0
      if ((r1.2.2 ^^^ ty0) ||| (r2.2.2 ^^^ b0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkBinder t r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let ty0 := d.exprArg0 e
      let v0 := d.extra0At ex
      let b0 := d.extra1At ex
      let r1 := abstract1Go fvarLvl fuel d m depth ty0
      let r2 := abstract1Go fvarLvl fuel r1.1 r1.2.1 depth v0
      let r3 := abstract1Go fvarLvl fuel r2.1 r2.2.1 (depth + 1) b0
      let p := r3.1.mkLetE r1.2.2 r2.2.2 r3.2.2
      (p.1, r3.2.1, p.2)
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := d.extra0At ex
      let sub0 := d.extra1At ex
      let r1 := abstract1Go fvarLvl fuel d m depth sub0
      if r1.2.2 == sub0 then (r1.1, r1.2.1, e)
      else
        let p := r1.1.mkProj scid fidx r1.2.2
        (p.1, r1.2.1, p.2)
    else (d, m, e)
termination_by structural _ fuel _ _ _ _ _ => fuel

/-- DAG-memoized `abstract1` replacing `fvar fvarLvl` with `bvar depth`
(O(1) skip when `fvarBound ≤ fvarLvl`). -/
def abstract1Go : UInt32 → Nat → DualArena → Map64 → Nat → ExprId →
    DualArena × Map64 × ExprId
  | _, 0, d, m, _, e => (d, m, e)
  | fvarLvl, fuel + 1, d, m, depth, e =>
    let fb := metaFVarBound (d.exprMeta e)
    if Nat.ble fb fvarLvl.toNat && Nat.blt fb boundClamp then (d, m, e)
    else
      let t := d.exprTag e
      if t == etagFVar then
        if d.exprArg0 e == fvarLvl then
          let p := d.mkBVar (UInt32.ofNat depth)
          (p.1, m, p.2)
        else (d, m, e)
      else if ((e &&& (0x80000000 : UInt32)) == (0 : UInt32)) && Nat.blt depth 0x100000000 then
        let key := packPair32 e (UInt32.ofNat depth)
        let hit := m.getRaw key
        if hit != notFound32 then (d, m, hit)
        else
          let res := abstract1Step fvarLvl fuel d m depth t e
          (res.1, res.2.1.insert key res.2.2, res.2.2)
      else abstract1Step fvarLvl fuel d m depth t e
termination_by structural _ fuel _ _ _ _ => fuel

end

def abstract1 (d : DualArena) (fuel : Nat) (e : ExprId) (fvarLvl : UInt32) : DualArena × ExprId :=
  let fb := metaFVarBound (d.exprMeta e)
  if Nat.ble fb fvarLvl.toNat && Nat.blt fb boundClamp then (d, e)
  else if d.exprTag e == etagFVar then
    if d.exprArg0 e == fvarLvl then d.mkBVar 0 else (d, e)
  else
    let (d', _, r) := abstract1Go fvarLvl fuel d (Map64.empty 16) 0 e
    (d', r)

mutual

def abstractBulkStep : Nat → Nat → Nat → DualArena → Map64 → Nat → UInt8 → ExprId →
    DualArena × Map64 × ExprId
  | _, _, 0, d, m, _, _, e => (d, m, e)
  | baseDepth, count, fuel + 1, d, m, depth, t, e =>
    if t == etagApp then
      let fn0 := d.exprArg0 e
      let arg0 := d.exprArg1 e
      let r1 := abstractBulkGo baseDepth count fuel d m depth fn0
      let r2 := abstractBulkGo baseDepth count fuel r1.1 r1.2.1 depth arg0
      if ((r1.2.2 ^^^ fn0) ||| (r2.2.2 ^^^ arg0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkApp r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if isBinderTag t then
      let ty0 := d.exprArg0 e
      let b0 := d.exprArg1 e
      let r1 := abstractBulkGo baseDepth count fuel d m depth ty0
      let r2 := abstractBulkGo baseDepth count fuel r1.1 r1.2.1 (depth + 1) b0
      if ((r1.2.2 ^^^ ty0) ||| (r2.2.2 ^^^ b0)) == (0 : UInt32) then (r2.1, r2.2.1, e)
      else
        let p := r2.1.mkBinder t r1.2.2 r2.2.2
        (p.1, r2.2.1, p.2)
    else if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let ty0 := d.exprArg0 e
      let v0 := d.extra0At ex
      let b0 := d.extra1At ex
      let r1 := abstractBulkGo baseDepth count fuel d m depth ty0
      let r2 := abstractBulkGo baseDepth count fuel r1.1 r1.2.1 depth v0
      let r3 := abstractBulkGo baseDepth count fuel r2.1 r2.2.1 (depth + 1) b0
      let p := r3.1.mkLetE r1.2.2 r2.2.2 r3.2.2
      (p.1, r3.2.1, p.2)
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := d.extra0At ex
      let sub0 := d.extra1At ex
      let r1 := abstractBulkGo baseDepth count fuel d m depth sub0
      if r1.2.2 == sub0 then (r1.1, r1.2.1, e)
      else
        let p := r1.1.mkProj scid fidx r1.2.2
        (p.1, r1.2.1, p.2)
    else (d, m, e)
termination_by structural _ _ fuel _ _ _ _ _ => fuel

/-- Bulk DAG-memoized abstraction replacing `fvar (baseDepth + j)` (`0 ≤ j < count`)
with `bvar (depth + count - 1 - j)` in a single pass (telescope batching!). -/
def abstractBulkGo : Nat → Nat → Nat → DualArena → Map64 → Nat → ExprId →
    DualArena × Map64 × ExprId
  | _, _, 0, d, m, _, e => (d, m, e)
  | baseDepth, count, fuel + 1, d, m, depth, e =>
    let fb := metaFVarBound (d.exprMeta e)
    if Nat.ble fb baseDepth && Nat.blt fb boundClamp then (d, m, e)
    else
      let t := d.exprTag e
      if t == etagFVar then
        let fvl := (d.exprArg0 e).toNat
        if Nat.ble baseDepth fvl && Nat.blt fvl (baseDepth + count) then
          let bv := depth + (baseDepth + count - 1 - fvl)
          let p := d.mkBVar (UInt32.ofNat bv)
          (p.1, m, p.2)
        else (d, m, e)
      else if ((e &&& (0x80000000 : UInt32)) == (0 : UInt32)) && Nat.blt depth 0x100000000 then
        let key := packPair32 e (UInt32.ofNat depth)
        let hit := m.getRaw key
        if hit != notFound32 then (d, m, hit)
        else
          let res := abstractBulkStep baseDepth count fuel d m depth t e
          (res.1, res.2.1.insert key res.2.2, res.2.2)
      else abstractBulkStep baseDepth count fuel d m depth t e
termination_by structural _ _ fuel _ _ _ _ => fuel

end

def abstractBulk (d : DualArena) (fuel : Nat) (e : ExprId) (baseDepth count : Nat) :
    DualArena × ExprId :=
  let fb := metaFVarBound (d.exprMeta e)
  if count == 0 || (Nat.ble fb baseDepth && Nat.blt fb boundClamp) then (d, e)
  else if count == 1 then
    abstract1 d fuel e (UInt32.ofNat baseDepth)
  else
    let r := abstractBulkGo baseDepth count fuel d (Map64.empty 16) 0 e
    (r.1, r.2.2)

def wrapForallLoop (tys : Array ExprId) : Nat → Nat → DualArena → ExprId → DualArena × ExprId
  | 0, _, d, body => (d, body)
  | rem + 1, idx, d, body =>
    let (d1, pi) := d.mkForallE ((tys.getD idx 0) ||| (0 : UInt32)) body
    wrapForallLoop tys rem (idx - 1) d1 pi

def foldIMaxLoop (us : Array LevelId) : Nat → Nat → DualArena → LevelId → DualArena × LevelId
  | 0, _, d, acc => (d, acc)
  | rem + 1, idx, d, acc =>
    let (d1, im) := d.mkLvlIMax ((us.getD idx 0) ||| (0 : UInt32)) acc
    foldIMaxLoop us rem (idx - 1) d1 im

/-! ## Application Spine & Native `Nat` Reduction Helpers -/

def getAppFnLoop (d : DualArena) : Nat → ExprId → ExprId
  | 0, e => e
  | fuel + 1, e =>
    if d.exprTag e == etagApp then getAppFnLoop d fuel (d.exprArg0 e)
    else e

/-- Walk application heads with zero heap allocation. -/
@[inline] def getAppFn (d : DualArena) (e : ExprId) : ExprId :=
  if d.exprTag e == etagApp then
    getAppFnLoop d (16 + (d.exprBase + d.locExprs.size)) (d.exprArg0 e)
  else e

def collectSpineRevLoop (d : DualArena) : Nat → ExprId → Array ExprId → ExprId × Array ExprId
  | 0, e, acc => (e ||| (0 : UInt32), acc)
  | fuel + 1, e, acc =>
    if d.exprTag e == etagApp then
      collectSpineRevLoop d fuel (d.exprArg0 e) (acc.push ((d.exprArg1 e) ||| (0 : UInt32)))
    else (e ||| (0 : UInt32), acc)

/-- Collect `(head, argsRev)` where `argsRev[argsRev.size - 1]` is the first argument
and `argsRev[0]` is the last argument. -/
def collectSpineRev (d : DualArena) (e : ExprId) : ExprId × Array ExprId :=
  collectSpineRevLoop d (16 + (d.exprBase + d.locExprs.size)) e (emptyU32 8)

/-- Apply `argsRev[lo ..< hi]` (reversed order: `hi - 1` applied first down to `lo`). -/
def mkAppRevRangeLoop (argsRev : Array ExprId) : Nat → Nat → DualArena → ExprId → DualArena × ExprId
  | 0, _, d, fn => (d, fn)
  | count + 1, idx, d, fn =>
    let (d1, fn1) := d.mkApp fn ((argsRev.getD idx 0) ||| (0 : UInt32))
    mkAppRevRangeLoop argsRev count (idx - 1) d1 fn1

def mkAppRev (d : DualArena) (fn : ExprId) (argsRev : Array ExprId) (count : Nat) :
    DualArena × ExprId :=
  if count == 0 then (d, fn)
  else mkAppRevRangeLoop argsRev count (count - 1) d fn

/-- Peel up to `avail` leading `.lam` binders off `fn` against `argsRev`, collecting
substitutions in outermost-first order (`subs[subs.size - 1]` = last peeled arg) for `instBulkClosed`. -/
def peelBetaLoop (d : DualArena) (argsRev : Array ExprId) :
    Nat → Nat → ExprId → Array ExprId → ExprId × Array ExprId × Nat
  | 0, rem, fn, subs => (fn, subs, rem)
  | fuel + 1, rem, fn, subs =>
    if rem == 0 then (fn, subs, 0)
    else if d.exprTag fn == etagLam then
      let arg := (argsRev.getD (rem - 1) 0) ||| (0 : UInt32)
      peelBetaLoop d argsRev fuel (rem - 1) (d.exprArg1 fn) (subs.push arg)
    else (fn, subs, rem)

/-- Push `count` elements from `xs` starting at `idx` downwards (`idx, idx-1, ...`) onto `acc`. -/
def pushRevRangeLoop (xs : Array ExprId) : Nat → Nat → Array ExprId → Array ExprId
  | 0, _, acc => acc
  | k + 1, idx, acc => pushRevRangeLoop xs k (idx - 1) (acc.push ((xs.getD idx 0) ||| (0 : UInt32)))

/-- Peel up to `k` leading `.lam` binders off `e`, returning `(body, peeledCount)`. -/
def peelLamNLoop (d : DualArena) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, acc => (e, acc)
  | k + 1, e, acc =>
    if d.exprTag e == etagLam then peelLamNLoop d k (d.exprArg1 e) (acc + 1)
    else (e, acc)

/-- Peel `rem` leading `ForallE` binders and substitute `subsParams[pIdx ..< pIdx + rem]`,
returning `notFound32` if a binder is not syntactically `ForallE` (kept outside the checker
`mutual` block to keep `anf.closures` compact!). -/
def substParamsForGuard (subsParams : Array ExprId) :
    Nat → Nat → DualArena → Nat → ExprId → DualArena × ExprId
  | 0, _, d, _, curTy => (d, curTy)
  | rem + 1, fuel, d, pIdx, curTy =>
    if d.exprTag curTy != etagForallE then (d, notFound32)
    else
      let body := d.exprArg1 curTy
      if d.exprBVarBound body != 0 then
        let (d1, body') := inst1Closed d fuel body ((subsParams.getD pIdx 0) ||| (0 : UInt32))
        substParamsForGuard subsParams rem fuel d1 (pIdx + 1) body'
      else
        substParamsForGuard subsParams rem fuel d (pIdx + 1) body

def getAppFnCountLoop (d : DualArena) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    if d.exprTag e == etagApp then getAppFnCountLoop d fuel (d.exprArg0 e) (n + 1)
    else (e, n)

/-- Extract a raw `Nat` value from a `.natLit` or `Nat.zero` expression. -/
@[inline] def rawNatVal? (d : DualArena) (e : ExprId) : Option Nat :=
  let t := d.exprTag e
  if t == etagNatLit then some (d.natAt (d.exprArg0 e).toNat)
  else if t == etagConst && d.exprArg0 e == cidNatZero && sliceLen (d.exprArg1 e) == 0 then
    some 0
  else none

@[inline] def isNatBinCid (cid : ConstId) : Bool :=
  Nat.ble cidNatAdd.toNat cid.toNat && Nat.ble cid.toNat cidNatShiftRight.toNat

@[inline] def natRedNone : ExprId := 0xFFFFFFFE
@[inline] def triErr : UInt8 := 0
@[inline] def triFalse : UInt8 := 1
@[inline] def triTrue : UInt8 := 2
@[inline] def triCont : UInt8 := 3

/-- Fuel-bounded exact Euclidean `Nat.gcd` over arbitrary-precision `Nat.mod`,
returning `Nat.gcd a b + 1` on termination or `0` on fuel exhaustion (fail-closed;
handles all inputs up to `F_65536 > 2^45000`, avoids pulling `IxCC.BigNat.Lehmer`
into the `--nat-cells` library closure, and never touches `DualArena`). -/
def natGcdLoop1 : Nat → Nat → Nat → Nat
  | 0, a, b => if Nat.beq b 0 then Nat.add a 1 else 0
  | fuel + 1, a, b =>
    if Nat.beq b 0 then Nat.add a 1
    else natGcdLoop1 fuel b (Nat.mod a b)

def evalNatArith1 (cid : ConstId) (n1 n2 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if k != 0 then evalNatArith1 cid n1 n2 k
    else if cid == cidNatAdd then Nat.add (Nat.add n1 n2) 1
    else if cid == cidNatSub then Nat.add (Nat.sub n1 n2) 1
    else if cid == cidNatMul then Nat.add (Nat.mul n1 n2) 1
    else if cid == cidNatDiv then Nat.add (Nat.div n1 n2) 1
    else if cid == cidNatMod then Nat.add (Nat.mod n1 n2) 1
    else if cid == cidNatPow then
      if Nat.ble n2 16777216 then Nat.add (Nat.pow n1 n2) 1 else 0
    else if cid == cidNatGcd then natGcdLoop1 65536 n1 n2
    else if cid == cidNatLand then Nat.add (Nat.land n1 n2) 1
    else if cid == cidNatLor then Nat.add (Nat.lor n1 n2) 1
    else if cid == cidNatXor then Nat.add (Nat.xor n1 n2) 1
    else if cid == cidNatShiftLeft then
      if Nat.ble n2 16777216 then Nat.add (Nat.shiftLeft n1 n2) 1 else 0
    else if cid == cidNatShiftRight then Nat.add (Nat.shiftRight n1 n2) 1
    else 0

/-- Execute any of the 14 binary `Nat` operations natively (exact arbitrary-precision
under `ixcc --nat-cells`!), threading `DualArena` linearly with zero copies!
Returns `notFound32` if unreduced. -/
def evalNatBinOp (d : DualArena) (cid : ConstId) (n1 n2 : Nat) : DualArena × ExprId :=
  if cid == cidNatBeq then
    let c := if Nat.beq n1 n2 then cidBoolTrue else cidBoolFalse
    let (d1, r) := d.mkConst0 c
    (d1, r ||| (0 : UInt32))
  else if cid == cidNatBle then
    let c := if Nat.ble n1 n2 then cidBoolTrue else cidBoolFalse
    let (d1, r) := d.mkConst0 c
    (d1, r ||| (0 : UInt32))
  else
    let res1 := evalNatArith1 cid n1 n2 1
    if Nat.beq res1 0 then (d, notFound32)
    else
      let (d1, r) := d.mkNatLit (Nat.sub res1 1)
      (d1, r ||| (0 : UInt32))

/-- Convert a `.natLit n` to `Nat.zero` or `Nat.succ (n - 1)` for recursor / defeq matching. -/
def natLitToCtor (d : DualArena) (n : Nat) : DualArena × ExprId :=
  if n == 0 then d.mkConst0 cidNatZero
  else
    let (d1, predE) := d.mkNatLit (n - 1)
    let (d2, succC) := d1.mkConst0 cidNatSucc
    d2.mkApp succC predE

/-- Pure-`Nat` UTF-8 decoder directly over `DualArena.strByteAt` (matching `Utf8Nat.lean`),
decoding `len` bytes starting at `off` into Unicode scalar codepoints (`Array Nat`). -/
def utf8DecodeStrLitLoop (d : DualArena) (off len : Nat) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if Nat.ble len i then acc
    else
      let n0 := (d.strByteAt (off + i)).toNat
      if Nat.blt n0 128 then
        utf8DecodeStrLitLoop d off len fuel (i + 1) (acc.push n0)
      else if Nat.blt n0 224 then
        if Nat.ble len (i + 1) then acc
        else
          let n1 := (d.strByteAt (off + i + 1)).toNat
          let cp := (n0 - 192) * 64 + (n1 - 128)
          utf8DecodeStrLitLoop d off len fuel (i + 2) (acc.push cp)
      else if Nat.blt n0 240 then
        if Nat.ble len (i + 2) then acc
        else
          let n1 := (d.strByteAt (off + i + 1)).toNat
          let n2 := (d.strByteAt (off + i + 2)).toNat
          let cp := (n0 - 224) * 4096 + (n1 - 128) * 64 + (n2 - 128)
          utf8DecodeStrLitLoop d off len fuel (i + 3) (acc.push cp)
      else
        if Nat.ble len (i + 3) then acc
        else
          let n1 := (d.strByteAt (off + i + 1)).toNat
          let n2 := (d.strByteAt (off + i + 2)).toNat
          let n3 := (d.strByteAt (off + i + 3)).toNat
          let cp := (n0 - 240) * 262144 + (n1 - 128) * 4096 + (n2 - 128) * 64 + (n3 - 128)
          utf8DecodeStrLitLoop d off len fuel (i + 4) (acc.push cp)

/-- Fold codepoints in reverse (`cps.size - 1` down to `0`) into
`List.cons.{0} Char (Char.ofNat cp) (... (List.nil.{0} Char))`. -/
def buildCharListLoop (consChar charOfNat : ExprId) (cps : Array Nat) :
    Nat → Nat → DualArena → ExprId → DualArena × ExprId
  | 0, _, d, acc => (d, acc)
  | rem + 1, idx, d, acc =>
    let cp := Nat.add (cps.getD idx 0) 0
    let (d1, litCp) := d.mkNatLit cp
    let (d2, chE) := d1.mkApp charOfNat litCp
    let (d3, c1) := d2.mkApp consChar chE
    let (d4, c2) := d3.mkApp c1 acc
    buildCharListLoop consChar charOfNat cps rem (idx - 1) d4 c2

/-- Expand a `.strLit` expression `e` to its Lean 4 constructor form:
`String.ofList (List.cons.{0} Char (Char.ofNat c₀) (... (List.nil.{0} Char)))`. -/
def strLitToCtor (d : DualArena) (e : ExprId) : DualArena × ExprId :=
  let off := (d.strOffAt (d.exprArg0 e).toNat).toNat
  let len := (d.exprArg1 e).toNat
  let cps := utf8DecodeStrLitLoop d off len len 0 (emptyNat (len + 7) len)
  let (d1, l0) := d.mkLvlZero
  let (d2, charTy) := d1.mkConst0 cidChar
  let (d3, nilC) := d2.mkConst1 cidListNil l0
  let (d4, nilChar) := d3.mkApp nilC charTy
  let (d5, consC) := d4.mkConst1 cidListCons l0
  let (d6, consChar) := d5.mkApp consC charTy
  let (d7, charOfNat) := d6.mkConst0 cidCharOfNat
  let (d8, listE) :=
    if cps.size == 0 then (d7, nilChar)
    else buildCharListLoop consChar charOfNat cps cps.size (cps.size - 1) d7 nilChar
  let (d9, ofListC) := d8.mkConst0 cidStringOfList
  d9.mkApp ofListC listE

/-- Find a matching recursor rule for constructor `ctorCid`. -/
def findRecRuleLoop (rules : Array RecRuleX) (ctorCid : ConstId) :
    Nat → Nat → Option RecRuleX
  | 0, _ => none
  | rem + 1, i =>
    if Nat.ble rules.size i then none
    else
      let rl := rules.getD i { ctorCid := 0, nfields := 0, rhs := 0 }
      if rl.ctorCid == ctorCid then some rl
      else findRecRuleLoop rules ctorCid rem (i + 1)

/-- Collect the first `k` arguments from `argsRev` (outermost first) applied onto `fn`. -/
def applyPrefixArgsLoop (argsRev : Array ExprId) (total : Nat) :
    Nat → Nat → DualArena → ExprId → DualArena × ExprId
  | 0, _, d, fn => (d, fn)
  | rem + 1, i, d, fn =>
    let arg := (argsRev.getD (total - 1 - i) 0) ||| (0 : UInt32)
    let (d1, fn1) := d.mkApp fn arg
    applyPrefixArgsLoop argsRev total rem (i + 1) d1 fn1

/-- Apply tail arguments `argsRev[0 ..< extra]` (`extra - 1` down to `0`) onto `fn`. -/
def applyExtraArgs (d : DualArena) (fn : ExprId) (argsRev : Array ExprId) (extra : Nat) :
    DualArena × ExprId :=
  mkAppRev d fn argsRev extra

/-- Generalized closed non-Prop non-eta non-Nat constructor target (`con-leche` `#592`):
returns the constructor's `ConstId` (`||| 0`), or `notFound32` if not a qualifying ctor. -/
def ctorTargetCid (env : EnvX) (d : DualArena) (e : ExprId) : ConstId :=
  if metaFVarBound (d.exprMeta e) != 0 then notFound32
  else
    let (fn, nargs) := getAppFnCountLoop d (16 + (d.exprBase + d.locExprs.size)) e 0
    if isConstTag (d.exprTag fn) then
      let ccid := d.exprArg0 fn
      match env.find? ccid with
      | some ctorCe =>
        if ctorCe.kind == ckindCtor && ctorCe.etaCtor != 0 && ctorCe.etaCtor != cidNat &&
            nargs == ctorCe.numParams.toNat + ctorCe.numFields.toNat then
          match env.find? ctorCe.etaCtor with
          | some indCe =>
            if indCe.kind == ckindInd && (indCe.propFlags &&& pflagTypeNeverZero) != 0 &&
                !indCe.isEta then ccid ||| (0 : UInt32)
            else notFound32
          | none => notFound32
        else notFound32
      | none => notFound32
    else notFound32

/-- Check WHNF head of `w` against ctor `tc` (`con-leche` `#592`):
`1` = same ctor `tc`, `2` = different ctor, `0` = not a ctor. -/
def ctorHeadAgainst (env : EnvX) (d : DualArena) (tc : ConstId) (w : ExprId) : UInt8 :=
  let fn := getAppFn d w
  if isConstTag (d.exprTag fn) then
    let ccid := d.exprArg0 fn
    if ccid == tc then 1
    else
      match env.find? ccid with
      | some ce => if ce.kind == ckindCtor then 2 else 0
      | none => 0
  else 0

/-- Is `e` a constructor application? -/
@[inline] def isCtorAppX (env : EnvX) (d : DualArena) (e : ExprId) : Bool :=
  let fn := getAppFn d e
  if isConstTag (d.exprTag fn) then
    match env.find? (d.exprArg0 fn) with
    | some ce => ce.kind == ckindCtor
    | none => false
  else false

/-- Is the application-spine head of `e` a `.proj`? (O(1) `getAppFn`) -/
@[inline] def headIsProj (d : DualArena) (e : ExprId) : Bool :=
  d.exprTag (getAppFn d e) == etagProj

/-- Is `e` syntactically `Nat.zero` or `.natLit 0`? -/
@[inline] def isNatZeroRaw (d : DualArena) (e : ExprId) : Bool :=
  let t := d.exprTag e
  if t == etagNatLit then Nat.beq (d.natAt (d.exprArg0 e).toNat) 0
  else isConstTag t && d.exprArg0 e == cidNatZero && d.constNumLvls e == 0

/-- Does `e` have a syntactic `Nat` predecessor (`Nat.succ x` or `.natLit (n + 1)`)? -/
@[inline] def hasNatPredRaw (d : DualArena) (e : ExprId) : Bool :=
  let t := d.exprTag e
  if t == etagNatLit then !Nat.beq (d.natAt (d.exprArg0 e).toNat) 0
  else if t == etagApp then
    let f := d.exprArg0 e
    isConstTag (d.exprTag f) && d.exprArg0 f == cidNatSucc && d.constNumLvls f == 0
  else false

/-- Extract syntactic predecessor of `e` (assuming `hasNatPredRaw d e == true`). -/
def natPredRaw (d : DualArena) (e : ExprId) : DualArena × ExprId :=
  let t := d.exprTag e
  if t == etagNatLit then
    let n := d.natAt (d.exprArg0 e).toNat
    if Nat.beq n 0 then (d, notFound32)
    else d.mkNatLit (Nat.sub n 1)
  else if t == etagApp then
    (d, (d.exprArg1 e) ||| (0 : UInt32))
  else (d, notFound32)

/-- Two-constructor static `DataDecl` for single-lookup lazy-delta classification
(100% `.packed`-safe, zero `Option` / nested `Prod`). -/
inductive UnfoldInfoRes where
  | hit (fn : ExprId) (ce : ConstEntry)
  | miss (dummy : UInt32)
  deriving Inhabited

/-- Single-lookup unfoldable-head classifier (1 `getAppFn` + 1 `env.find?`). -/
def findUnfoldInfo (env : EnvX) (d : DualArena) (e : ExprId) : UnfoldInfoRes :=
  let fn := getAppFn d e
  if isConstTag (d.exprTag fn) then
    match env.find? (d.exprArg0 fn) with
    | some ce =>
      if ce.kind == ckindDefn && d.constNumLvls fn == ce.numLvls.toNat then
        .hit (fn ||| (0 : UInt32)) ce
      else .miss 0
    | none => .miss 0
  else .miss 0

/-- Is `e` headed by an unfoldable `ckindDefn` with matching level count? (O(1) `getAppFn`) -/
@[inline] def unfoldableHead (env : EnvX) (d : DualArena) (e : ExprId) : Bool :=
  match findUnfoldInfo env d e with
  | .hit _ _ => true
  | .miss _ => false

/-- Return `(hintKind, hintHeight)` of the head definition of `e`. (O(1) `getAppFn`) -/
@[inline] def headHint (env : EnvX) (d : DualArena) (e : ExprId) : UInt8 × UInt32 :=
  let fn := getAppFn d e
  if isConstTag (d.exprTag fn) then
    match env.find? (d.exprArg0 fn) with
    | some ce => (ce.hintKind ||| (0 : UInt8), ce.hintHeight ||| (0 : UInt32))
    | none => (hintOpaque, 0)
  else (hintOpaque, 0)

/-- `hintLt h1 h2`: `h1` is strictly less eager to unfold than `h2`
(`hintOpaque < hintRegular h < hintAbbrev`, matching `ReducibilityHint.lt`). -/
@[inline] def hintLt (k1 : UInt8) (h1 : UInt32) (k2 : UInt8) (h2 : UInt32) : Bool :=
  if k2 == hintOpaque then false
  else if k1 == hintAbbrev then false
  else if k1 == hintOpaque then true
  else if k2 == hintAbbrev then true
  else u32Lt h1 h2

/-- Both hints are `hintRegular` with equal height (`ReducibilityHint.sameRegular`). -/
@[inline] def sameRegularHint (k1 : UInt8) (h1 : UInt32) (k2 : UInt8) (h2 : UInt32) : Bool :=
  k1 == hintRegular && k2 == hintRegular && h1 == h2

def peelForallBodyLoop (d : DualArena) : Nat → ExprId → ExprId
  | 0, e => e
  | fuel + 1, e =>
    if d.exprTag e == etagForallE then peelForallBodyLoop d fuel (d.exprArg1 e)
    else e

/-- O(1) syntactic sort-of-type classifier:
`0` = unknown, `1` = definitely NOT `Prop`, `2` = definitely `Prop`. -/
def typeSortFast (env : EnvX) (d : DualArena) (ty : ExprId) : UInt8 :=
  let body := peelForallBodyLoop d 256 ty
  let bt := d.exprTag body
  if bt == etagSort then 1
  else
    let (h, nArgs) := getAppFnCountLoop d 256 body 0
    if isConstTag (d.exprTag h) then
      match env.find? (d.exprArg0 h) with
      | some hce =>
        if hce.typeArity != notFound32 && nArgs == hce.typeArity.toNat &&
            d.constNumLvls h == hce.numLvls.toNat then
          if (hce.propFlags &&& pflagTypeAlwaysZero) != 0 then 2
          else if (hce.propFlags &&& pflagTypeNeverZero) != 0 then 1
          else 0
        else 0
      | none => 0
    else 0

def proofFastHeadLoop (d : DualArena) : Nat → ExprId → ExprId
  | 0, e => e
  | fuel + 1, e =>
    let t := d.exprTag e
    if t == etagApp then proofFastHeadLoop d fuel (d.exprArg0 e)
    else if t == etagLam then proofFastHeadLoop d fuel (d.exprArg1 e)
    else if t == etagLetE then proofFastHeadLoop d fuel (d.extra1At (d.exprArg1 e).toNat)
    else e

/-- Sound O(1) syntactic proof classifier (`0` = unknown, `1` = definitely NOT a proof,
`2` = definitely a proof at every level valuation). -/
def proofFast (env : EnvX) (d : DualArena) (e : ExprId) : UInt8 :=
  let fn := proofFastHeadLoop d 256 e
  let ft := d.exprTag fn
  if ft == etagSort || ft == etagForallE || ft == etagNatLit || ft == etagStrLit then 1
  else if isConstTag ft then
    match env.find? (d.exprArg0 fn) with
    | some ce =>
      if d.constNumLvls fn == ce.numLvls.toNat then
        if (ce.propFlags &&& pflagAlwaysProp) != 0 then 2
        else if (ce.propFlags &&& pflagNeverProp) != 0 then 1
        else 0
      else 0
    | none => 0
  else if ft == etagFVar then
    typeSortFast env d (d.exprArg1 fn)
  else 0

@[inline] def notProofFast (env : EnvX) (d : DualArena) (e : ExprId) : Bool :=
  proofFast env d e == 1

/-- Fused single-lookup delta unfolding + β-peel directly over `argsRev` (zero transient
`mkApp`s when the unfolded body is a `.lam`, zero second `env.find?`!). -/
def unfoldDeltaBetaWith (fuel : Nat) (st : CheckState) (e fn : ExprId) (ce : ConstEntry) :
    CheckState × ExprId :=
  let d := st.arena
  if d.exprTag e != etagApp then
    let (st1, body) := st.instConstLevels fuel ce.valueId fn
    (st1, body ||| (0 : UInt32))
  else
    let (_, argsRev) := collectSpineRev d e
    let closed := d.exprBVarBound e == 0
    let (st1, body) := st.instConstLevels fuel ce.valueId fn
    let (d0, st1b) := st1.takeArena
    let nArgs := argsRev.size
    if closed && d0.exprTag body == etagLam then
      let (bPeeled, subs, rem) := peelBetaLoop d0 argsRev nArgs nArgs body (emptyU32 nArgs)
      let (d1, bInst) := instBulkClosed d0 fuel bPeeled subs
      let (d2, out) := mkAppRev d1 bInst argsRev rem
      (st1b.withArena d2, out ||| (0 : UInt32))
    else
      let (d2, out) := mkAppRev d0 body argsRev nArgs
      (st1b.withArena d2, out ||| (0 : UInt32))

/-- Unfold a single delta-reducible definition head on `e`, memoizing level instantiation in `st`.
Returns `notFound32` if `e` cannot be delta-unfolded. -/
def unfoldDeltaOne (env : EnvX) (fuel : Nat) (st : CheckState) (e : ExprId) :
    CheckState × ExprId :=
  match findUnfoldInfo env st.arena e with
  | .miss _ => (st, notFound32)
  | .hit fn ce => unfoldDeltaBetaWith fuel st e fn ce

/-- Two-constructor static `DataDecl` for `isDefEqLazyStep` (shared between
`isDefEqLazyLoop` and `isDefEqLazyProjLoop`, keeping `CheckState` 100% `.packed`). -/
inductive LazyStepRes where
  | cont (st : CheckState) (a b : ExprId)
  | stop (st : CheckState) (code : UInt8)
  deriving Inhabited

def iotaReduceStepCore (fuel : Nat) (st1 : CheckState) (fn : ExprId)
    (argsRev : Array ExprId) (ce : ConstEntry) (majW : ExprId) : Nat → CheckState × ExprId
  | 0 => (st1, notFound32)
  | k + 1 =>
    if k != 0 then iotaReduceStepCore fuel st1 fn argsRev ce majW k
    else
      let d1 := st1.arena
      let (mfn, margs) := collectSpineRev d1 majW
      if !isConstTag (d1.exprTag mfn) then (st1, notFound32)
      else
        let mcid := d1.exprArg0 mfn
        match findRecRuleLoop ce.rules mcid ce.rules.size 0 with
        | none => (st1, notFound32)
        | some rl =>
          let rPref := ce.rulePrefix.toNat
          let nArgs := argsRev.size
          let nf := rl.nfields.toNat
          let expectedMargs := rl.ctorParams.toNat + nf
          let margsOk :=
            if rl.ctorParams == 0 then Nat.ble nf margs.size
            else margs.size == expectedMargs
          if !Nat.ble rPref nArgs || !margsOk then (st1, notFound32)
          else
            let (st2, rhsI) := st1.instConstLevels fuel rl.rhs fn
            let (d2, st2b) := st2.takeArena
            let total := rPref + nf
            let (body, peeled) := peelLamNLoop d2 total rhsI 0
            let extra := nArgs - (ce.numFields.toNat + 1)
            if peeled == total then
              -- Fast pre-peeled β-instantiation (`con-leche` `#585`): zero transient `mkApp`s!
              let subs1 :=
                if rPref == 0 then emptyU32 total
                else pushRevRangeLoop argsRev rPref (nArgs - 1) (emptyU32 total)
              let subs :=
                if nf == 0 then subs1
                else pushRevRangeLoop margs nf (nf - 1) subs1
              let (d3, r2) := instBulkClosed d2 fuel body subs
              let (d4, res) := applyExtraArgs d3 r2 argsRev extra
              (st2b.withArena d4, res ||| (0 : UInt32))
            else
              let (d3, r1) := applyPrefixArgsLoop argsRev nArgs rPref 0 d2 rhsI
              let (d4, r2) := applyPrefixArgsLoop margs margs.size nf (margs.size - nf) d3 r1
              let (d5, res) := applyExtraArgs d4 r2 argsRev extra
              (st2b.withArena d5, res ||| (0 : UInt32))

/-- Non-recursive iota-reduction step after reducing the major premise to `majW0`, memoizing
recursor RHS level instantiation in `st`. Returns `notFound32` if stuck. -/
def iotaReduceStep (env : EnvX) (fuel : Nat) (st0 : CheckState) (fn : ExprId)
    (argsRev : Array ExprId) (ce : ConstEntry) (majW0 : ExprId) : CheckState × ExprId :=
  if env.hasNat && st0.arena.exprTag majW0 == etagNatLit then
    let n := st0.arena.natAt (st0.arena.exprArg0 majW0).toNat
    let (d0, st0b) := st0.takeArena
    let (d1, c) := natLitToCtor d0 n
    iotaReduceStepCore fuel (st0b.withArena d1) fn argsRev ce c 1
  else iotaReduceStepCore fuel st0 fn argsRev ce majW0 1

/-- Append all elements of `hargs` onto `subs` (top-level helper outside `mutual`). -/
def appendExprArrayLoop (src : Array ExprId) : Nat → Nat → Array ExprId → Array ExprId
  | 0, _, acc => acc
  | k + 1, i, acc =>
    if Nat.ble src.size i then acc
    else appendExprArrayLoop src k (i + 1) (acc.push ((src.getD i 0) ||| (0 : UInt32)))

/-- Apply `nFields` structure projections `(proj structCid 0 major) ... (proj structCid (nFields-1) major)`
onto `fn`. -/
def applyProjFieldsLoop (structCid : ConstId) (major : ExprId) :
    Nat → Nat → DualArena → ExprId → DualArena × ExprId
  | 0, _, d, fn => (d, fn)
  | rem + 1, j, d, fn =>
    let p1 := d.mkProj structCid (UInt32.ofNat j) major
    let p2 := p1.1.mkApp fn p1.2
    applyProjFieldsLoop structCid major rem (j + 1) p2.1 p2.2

/-- Build the 0-field K-rule constructor application `C_ctor.{us_T} p_0 ... p_{np-1}`
from the major premise's WHNF type `tmaj` (linear `DualArena`). Returns `notFound32` if N/A. -/
def mkKFab (env : EnvX) (d : DualArena) (ce : ConstEntry) (tmaj : ExprId) :
    DualArena × ExprId :=
  if !ce.isK || ce.rules.size != 1 then (d, notFound32)
  else
    let rl := ce.rules.getD 0 { ctorCid := 0, nfields := 0, rhs := 0 }
    if !rl.isK || rl.nfields != 0 then (d, notFound32)
    else
      match env.find? rl.ctorCid with
      | none => (d, notFound32)
      | some ctorCe =>
        let (tfn, targsRev) := collectSpineRev d tmaj
        if !isConstTag (d.exprTag tfn) then (d, notFound32)
        else
          let tcid := d.exprArg0 tfn
          if ctorCe.etaCtor != 0 && tcid != ctorCe.etaCtor then (d, notFound32)
          else
            let nUs := d.constNumLvls tfn
            let np := ctorCe.numParams.toNat
            if nUs != ctorCe.numLvls.toNat || !Nat.ble np targsRev.size then (d, notFound32)
            else
              let us := d.constLevels tfn
              let (d1, cHead) := d.mkConst rl.ctorCid us
              let (d2, fab) := applyPrefixArgsLoop targsRev targsRev.size np 0 d1 cHead
              (d2, fab ||| (0 : UInt32))

def buildFabApp (d : DualArena) (ctorCid tcid major tfn : ExprId) (targsRev : Array ExprId)
    (np nf : Nat) : Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then buildFabApp d ctorCid tcid major tfn targsRev np nf k
    else
      let us := d.constLevels tfn
      let (d1, cHead) := d.mkConst ctorCid us
      let (d2, cParams) := applyPrefixArgsLoop targsRev targsRev.size np 0 d1 cHead
      let (d3, fab) := applyProjFieldsLoop tcid major nf 0 d2 cParams
      (d3, fab ||| (0 : UInt32))

def mkEtaOrAndFabInner (env : EnvX) (fuel : Nat) (d : DualArena) (rl : RecRuleX)
    (ctorCe indCe : ConstEntry) (major tfn : ExprId) (targsRev : Array ExprId) :
    Nat → DualArena × ExprId × Bool
  | 0 => (d, notFound32, false)
  | k + 1 =>
    if k != 0 then mkEtaOrAndFabInner env fuel d rl ctorCe indCe major tfn targsRev k
    else
      let tcid := d.exprArg0 tfn
      let nUs := d.constNumLvls tfn
      let np := ctorCe.numParams.toNat
      let nf := rl.nfields.toNat
      if nUs != ctorCe.numLvls.toNat || targsRev.size != np then (d, notFound32, false)
      else if rl.isEta then
        if indCe.isEta && indCe.etaCtor == rl.ctorCid then
          let us := d.constLevels tfn
          let (d0, sortInst) := levelInst us fuel d (indCe.resSort ||| (0 : UInt32))
          if !levelIsNeverZero d0 fuel sortInst then (d0, notFound32, false)
          else if nf != 0 && indCe.proj.isNone then (d0, notFound32, false)
          else
            let (d3, fab) := buildFabApp d0 rl.ctorCid tcid major tfn targsRev np nf 1
            (d3, fab, false)
        else (d, notFound32, false)
      else if env.hasAnd && tcid == cidAnd && nf == 2 && indCe.proj.isSome then
        let (d3, fab) := buildFabApp d rl.ctorCid tcid major tfn targsRev np 2 1
        (d3, fab, true)
      else (d, notFound32, false)

/-- Build the structure-η (or `And`-only) stuck-major constructor fabrication (linear `DualArena`).
Returns `(d, notFound32, false)` if N/A. -/
def mkEtaOrAndFab (env : EnvX) (fuel : Nat) (d : DualArena) (ce : ConstEntry)
    (major tmaj : ExprId) : DualArena × ExprId × Bool :=
  if ce.rules.size != 1 then (d, notFound32, false)
  else
    let rl := ce.rules.getD 0 { ctorCid := 0, nfields := 0, rhs := 0 }
    match env.find? rl.ctorCid with
    | none => (d, notFound32, false)
    | some ctorCe =>
      let (tfn, targsRev) := collectSpineRev d tmaj
      if !isConstTag (d.exprTag tfn) then (d, notFound32, false)
      else
        let tcid := d.exprArg0 tfn
        if ctorCe.etaCtor != 0 && tcid != ctorCe.etaCtor then (d, notFound32, false)
        else
          match env.find? tcid with
          | none => (d, notFound32, false)
          | some indCe => mkEtaOrAndFabInner env fuel d rl ctorCe indCe major tfn targsRev 1

/-- Two-constructor static `DataDecl` for `etaCtorTarget` so packed `argsA : Array ExprId`
never sits in a right-nested `Prod` next to `ConstEntry`. -/
inductive EtaCtorRes where
  | hit (fa : ExprId) (argsA : Array ExprId) (tcid : ConstId) (indCe : ConstEntry)
  | miss (dummy : UInt32)
  deriving Inhabited

/-- Check whether `a` has constructor shape for a structure-η capable inductive `T`
(syntactic O(1) `getAppFn` gate before allocating `collectSpineRev`; monovariant static
`EtaCtorRes` keeps `argsA` 100% packed). -/
def etaCtorTarget (env : EnvX) (d : DualArena) (a : ExprId) : EtaCtorRes :=
  let fa0 := getAppFn d a
  if !isConstTag (d.exprTag fa0) then .miss 0
  else
    let ccid := d.exprArg0 fa0
    match env.find? ccid with
    | none => .miss 0
    | some ctorCe =>
      if ctorCe.kind != ckindCtor || ctorCe.etaCtor == 0 then .miss 0
      else
        match env.find? ctorCe.etaCtor with
        | none => .miss 0
        | some indCe =>
          if indCe.kind == ckindInd && indCe.isEta && indCe.etaCtor == ccid &&
              (ctorCe.numFields == 0 || indCe.proj.isSome) then
            let (fa, argsA) := collectSpineRev d a
            if argsA.size == ctorCe.numParams.toNat + ctorCe.numFields.toNat then
              .hit (fa ||| (0 : UInt32)) argsA (ctorCe.etaCtor ||| (0 : UInt32)) indCe
            else .miss 0
          else .miss 0

/-- Collect an application spine for `inferType`, stopping early at any prefix already
cached in `inferC` (or `inferIOC` when `inferOnly`) so DAG-shared partial apps hit cache! -/
def collectInferSpineLoop (st : CheckState) (inferOnly : Bool) :
    Nat → ExprId → Array ExprId → ExprId × Array ExprId
  | 0, e, acc => (e ||| (0 : UInt32), acc)
  | rem + 1, e, acc =>
    if st.arena.exprTag e == etagApp then
      let fn := st.arena.exprArg0 e
      let arg := st.arena.exprArg1 e
      let acc' := acc.push (arg ||| (0 : UInt32))
      let fnHit :=
        if inferOnly then
          st.caches.inferIOC.getRaw fn != notFound32 || st.caches.inferC.getRaw fn != notFound32
        else st.caches.inferC.getRaw fn != notFound32
      if fnHit then (fn ||| (0 : UInt32), acc')
      else collectInferSpineLoop st inferOnly rem fn acc'
    else (e ||| (0 : UInt32), acc)

@[inline] def asSortRaw (d : DualArena) (w : ExprId) : LevelId :=
  if w != notFound32 && d.exprTag w == etagSort then (d.exprArg0 w) ||| (0 : UInt32)
  else notFound32

/-- Given reduced projection scrutinee `subW`, return the projected field `ExprId` if `subW`
is the structure's constructor applied to the right number of args, else `notFound32`. -/
def finishProjCtorRaw (env : EnvX) (d : DualArena) (scid : ConstId) (fidx : Nat) (subW : ExprId) :
    ExprId :=
  let (ctorFn, ctorArgs) := collectSpineRev d subW
  if isConstTag (d.exprTag ctorFn) then
    match env.find? scid with
    | some sce =>
      match sce.proj with
      | some pe =>
        if d.exprArg0 ctorFn == pe.ctorCid &&
            ctorArgs.size == pe.numParams.toNat + pe.numFields.toNat &&
            Nat.blt fidx pe.numFields.toNat then
          let argPos := ctorArgs.size - 1 - (pe.numParams.toNat + fidx)
          (ctorArgs.getD argPos 0) ||| (0 : UInt32)
        else notFound32
      | none => notFound32
    | none => notFound32
  else notFound32

/-- Build `(fieldsA, projsB)` pairs for structure-η comparison in field order `0 .. nf - 1`. -/
def mkEtaFieldPairsLoop (argsA : Array ExprId) (scid : ConstId) (b : ExprId) (nf : Nat) :
    Nat → Nat → DualArena → Array ExprId → Array ExprId →
    DualArena × Array ExprId × Array ExprId
  | 0, _, d, fsA, psB => (d, fsA, psB)
  | rem + 1, j, d, fsA, psB =>
    let fieldA := (argsA.getD (nf - 1 - j) 0) ||| (0 : UInt32)
    let p := d.mkProj scid (UInt32.ofNat j) b
    mkEtaFieldPairsLoop argsA scid b nf rem (j + 1) p.1 (fsA.push fieldA) (psB.push (p.2 ||| (0 : UInt32)))

/-! ## Core Mutual Kernel Engine (`whnfAux`, `whnfCore`, `inferType`, `isDefEqCore`) -/

@[inline] def whnfCoreCacheStore (cheap : Bool) (stOut : CheckState) (e r : ExprId) :
    CheckState × ExprId :=
  if r == notFound32 then (stOut, notFound32)
  else if r == e then (stOut, r)
  else if cheap then
    if headIsProj stOut.arena r then (stOut, r)
    else (stOut.insertWhnfCore e r, r)
  else (stOut.insertWhnfCore e r, r)

mutual

def whnfAuxStep : Nat → EnvX → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, st, depth, e =>
    match whnfCore fuel env false true st depth e with
    | (st1, w) =>
      if w == notFound32 then (st1, notFound32)
      else
        match reduceNatOpt fuel env st1 depth w with
        | (st2, nr) =>
          if nr == notFound32 then (st2, notFound32)
          else if nr != natRedNone then (st2, nr)
          else
            match unfoldDeltaOne env fuel st2 w with
            | (st3, u) =>
              if u != notFound32 then whnfAux fuel env false st3 depth u
              else (st3, w)
termination_by structural fuel => fuel

/-- Full WHNF (`whnfCore` → `reduceNatOpt` → `unfoldDeltaOne` → repeat).
Never inserts unchanged `e ↦ e` into `whnfC`, and always enables `whnfCoreC` on inner
head normalizations. Returns `notFound32` on fuel exhaustion/error. -/
def whnfAux : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, useCache, st, depth, e =>
    let t := st.arena.exprTag e
    if !tagInMask t maskWhnfAuxTag then (st, e ||| (0 : UInt32))
    else if !useCache then
      whnfAuxStep fuel env st depth e
    else
      let hit := st.caches.whnfC.getRaw e
      if hit != notFound32 then (st, hit ||| (0 : UInt32))
      else
        match whnfAuxStep fuel env st depth e with
        | (stOut, res) =>
          if res != notFound32 && res != e then (stOut.insertWhnf e res, res)
          else (stOut, res)
termination_by structural fuel => fuel

/-- Head normalization without delta (`cheap = true` leaves `.proj` scrutinees in cheap
`whnfCore` mode; `cheap = false` reduces them with full `whnfAux`).
Probes full `whnfCoreC` first even in cheap mode (100% sound under `Red`), skips memo on
stuck `.app`s and ι-redexes, and inserts `e ↦ r` iff `r != e && (!cheap || !headIsProj r)`. -/
def whnfCore : Nat → EnvX → Bool → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, cheap, useCache, st, depth, e =>
    let d := st.arena
    let t := d.exprTag e
    if !tagInMask t maskWhnfCoreTag then (st, e ||| (0 : UInt32))
    else if t == etagApp then
      let fn0 := getAppFn d e
      let ft := d.exprTag fn0
      if !tagInMask ft maskWhnfHeadTag then
        if isConstTag ft then whnfCoreApp fuel env cheap st depth e
        else (st, e ||| (0 : UInt32))
      else if !useCache then
        whnfCoreApp fuel env cheap st depth e
      else
        let hit := st.caches.whnfCoreC.getRaw e
        if hit != notFound32 then (st, hit ||| (0 : UInt32))
        else
          match whnfCoreApp fuel env cheap st depth e with
          | (stOut, r) => whnfCoreCacheStore cheap stOut e r
    else if !useCache then
      whnfCoreStep fuel env cheap st depth e
    else
      let hit := st.caches.whnfCoreC.getRaw e
      if hit != notFound32 then (st, hit ||| (0 : UInt32))
      else
        match whnfCoreStep fuel env cheap st depth e with
        | (stOut, r) => whnfCoreCacheStore cheap stOut e r
termination_by structural fuel => fuel

def whnfCoreQuotLift : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, cheap, st, depth, e =>
    let d := st.arena
    let (_, argsRev) := collectSpineRev d e
    let nArgs := argsRev.size
    if Nat.ble 6 nArgs then
      let major := argsRev.getD (nArgs - 6) 0
      match whnfAux fuel env true st depth major with
      | (st1, majW) =>
        if majW == notFound32 then (st1, notFound32)
        else
          let (mfn, margs) := collectSpineRev st1.arena majW
          if isConstTag (st1.arena.exprTag mfn) &&
              st1.arena.exprArg0 mfn == cidQuotMk && margs.size == 3 then
            let f := argsRev.getD (nArgs - 4) 0
            let a := margs.getD 0 0
            let (d0, st1b) := st1.takeArena
            let (d2, fa) := d0.mkApp f a
            let (d3, e1) := applyExtraArgs d2 fa argsRev (nArgs - 6)
            whnfCore fuel env cheap false (st1b.withArena d3) depth e1
          else (st1, e ||| (0 : UInt32))
    else (st, e ||| (0 : UInt32))
termination_by structural fuel => fuel

def whnfCoreAppBeta : Nat → EnvX → Bool → CheckState → Nat → ExprId → UInt8 → CheckState × ExprId
  | 0, _, _, st, _, _, _ => (st, notFound32)
  | fuel + 1, env, cheap, st, depth, e, ft =>
    let d := st.arena
    let (fn, argsRev) := collectSpineRev d e
    let nArgs := argsRev.size
    if ft == etagLam then
      let (body, peeled, rem) := peelBetaLoop d argsRev nArgs nArgs fn (emptyU32 nArgs)
      let (d0, stb) := st.takeArena
      let (d1, body') := instBulkClosed d0 fuel body peeled
      let (d2, e1) := mkAppRev d1 body' argsRev rem
      whnfCore fuel env cheap false (stb.withArena d2) depth e1
    else
      match whnfCore fuel env cheap true st depth fn with
      | (st1, fn') =>
        if fn' == notFound32 then (st1, notFound32)
        else if fn' != fn then
          let (d0, st1b) := st1.takeArena
          let (d1, e1) := mkAppRev d0 fn' argsRev nArgs
          whnfCore fuel env cheap false (st1b.withArena d1) depth e1
        else (st1, e ||| (0 : UInt32))
termination_by structural fuel => fuel

def whnfCoreApp : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, cheap, st, depth, e =>
    let d := st.arena
    let fn0 := getAppFn d e
    let ft := d.exprTag fn0
    if !tagInMask ft maskWhnfAppTag then
      (st, e ||| (0 : UInt32))
    else if isConstTag ft then
      let cid := d.exprArg0 fn0
      if cid == cidQuotLift then
        if env.hasQuot then whnfCoreQuotLift fuel env cheap st depth e
        else (st, e ||| (0 : UInt32))
      else
        match env.find? cid with
        | some ce =>
          if ce.kind == ckindRec && d.constNumLvls fn0 == ce.numLvls.toNat then
            let (fn, argsRev) := collectSpineRev d e
            if Nat.ble (ce.numFields.toNat + 1) argsRev.size then
              whnfReduceIotaCore fuel env cheap st depth e fn argsRev ce
            else (st, e ||| (0 : UInt32))
          else (st, e ||| (0 : UInt32))
        | none => (st, e ||| (0 : UInt32))
    else whnfCoreAppBeta fuel env cheap st depth e ft
termination_by structural fuel => fuel

def whnfCoreStep : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, cheap, st, depth, e =>
    let d := st.arena
    let t := d.exprTag e
    if t == etagLetE then
      let ex := (d.exprArg1 e).toNat
      let val := d.extra0At ex
      let body := d.extra1At ex
      let (d0, stb) := st.takeArena
      let (d1, e1) := inst1Closed d0 fuel body val
      whnfCore fuel env cheap false (stb.withArena d1) depth e1
    else if t == etagApp then
      whnfCoreApp fuel env cheap st depth e
    else if t == etagProj then
      let scid := d.exprArg0 e
      let ex := (d.exprArg1 e).toNat
      let fidx := (d.extra0At ex).toNat
      let sub := d.extra1At ex
      match
        if cheap then whnfCore fuel env true true st depth sub
        else whnfAux fuel env true st depth sub
      with
      | (st1, subW0) =>
        if subW0 == notFound32 then (st1, notFound32)
        else if env.hasStr && st1.arena.exprTag subW0 == etagStrLit then
          let (d0, st1c) := st1.takeArena
          let (dS, sCtor) := strLitToCtor d0 subW0
          match whnfAux fuel env true (st1c.withArena dS) depth sCtor with
          | (st2, subW) =>
            if subW == notFound32 then (st2, notFound32)
            else
              let fieldE := finishProjCtorRaw env st2.arena scid fidx subW
              if fieldE != notFound32 then whnfCore fuel env cheap false st2 depth fieldE
              else (st2, e ||| (0 : UInt32))
        else
          let fieldE := finishProjCtorRaw env st1.arena scid fidx subW0
          if fieldE != notFound32 then whnfCore fuel env cheap false st1 depth fieldE
          else (st1, e ||| (0 : UInt32))
    else (st, e ||| (0 : UInt32))
termination_by structural fuel => fuel

def inferType : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, e =>
    if st.arena.exprTag e == etagFVar then
      if Nat.blt (st.arena.exprArg0 e).toNat depth then (st, (st.arena.exprArg1 e) ||| (0 : UInt32))
      else (st, notFound32)
    else
      let hit :=
        if inferOnly then
          let h1 := st.caches.inferIOC.getRaw e
          if h1 != notFound32 then h1 else st.caches.inferC.getRaw e
        else st.caches.inferC.getRaw e
      if hit != notFound32 then (st, hit ||| (0 : UInt32))
      else
        match inferTypeStep fuel env inferOnly st depth e with
        | (stOut, r) =>
          if r == notFound32 then (stOut, notFound32)
          else
            let st' :=
              if inferOnly then stOut.insertInferIO e r
              else stOut.insertInfer e r
            (st', r)
termination_by structural fuel => fuel

def inferTypeStep : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, e =>
    let d := st.arena
    let t := d.exprTag e
    if t == etagBVar then (st, notFound32)
    else if t == etagFVar then
      if Nat.blt (d.exprArg0 e).toNat depth then (st, (d.exprArg1 e) ||| (0 : UInt32))
      else (st, notFound32)
    else if t == etagSort then
      let u0 := d.exprArg0 e
      let (d0, stb) := st.takeArena
      let (d1, u1) := d0.mkLvlSucc u0
      let (d2, s1) := d1.mkSort u1
      (stb.withArena d2, s1 ||| (0 : UInt32))
    else if isConstTag t then
      let cid := d.exprArg0 e
      let nUs := d.constNumLvls e
      match env.find? cid with
      | none => (st, notFound32)
      | some ce =>
        if nUs != ce.numLvls.toNat then (st, notFound32)
        else
          match st.instConstLevels fuel ce.typeId e with
          | (st1, ty') => (st1, ty' ||| (0 : UInt32))
    else if t == etagNatLit then
      if env.hasNat then
        let (d0, stb) := st.takeArena
        let (d1, nt) := d0.mkConst0 cidNat
        (stb.withArena d1, nt ||| (0 : UInt32))
      else (st, notFound32)
    else if t == etagStrLit then
      if env.hasStr then
        let (d0, stb) := st.takeArena
        let (d1, stTy) := d0.mkConst0 cidString
        (stb.withArena d1, stTy ||| (0 : UInt32))
      else (st, notFound32)
    else if t == etagApp then
      inferApp fuel env inferOnly st depth e
    else if t == etagLam then
      inferLam fuel env inferOnly st depth e
    else if t == etagForallE then
      inferForall fuel env inferOnly st depth e
    else if t == etagLetE then
      inferLet fuel env inferOnly st depth e
    else if t == etagProj then
      inferProj fuel env inferOnly st depth e
    else (st, notFound32)
termination_by structural fuel => fuel

def inferLamBody : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, ty, body =>
    let fvl := UInt32.ofNat depth
    let (d0, stb) := st.takeArena
    let (d1, fv) := d0.mkFVar fvl ty
    let (d2, bodyOpen) := inst1Closed d1 fuel body fv
    match inferType fuel env inferOnly (stb.withArena d2) (depth + 1) bodyOpen with
    | (st2, bodyTy) =>
      if bodyTy == notFound32 then (st2, notFound32)
      else
        let (d2b, st2b) := st2.takeArena
        let (d3, bodyTyAbs) := abstract1 d2b fuel bodyTy fvl
        let (d4, piTy) := d3.mkForallE ty bodyTyAbs
        (st2b.withArena d4, piTy ||| (0 : UInt32))
termination_by structural fuel => fuel

def inferLetBody : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, val, body =>
    let (d0, stb) := st.takeArena
    let (d1, bodySub) := inst1Closed d0 fuel body val
    inferType fuel env inferOnly (stb.withArena d1) depth bodySub
termination_by structural fuel => fuel

def inferLam : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, e =>
    let d := st.arena
    let ty := d.exprArg0 e
    let body := d.exprArg1 e
    if d.exprTag body == etagLam then
      inferLamTel fuel env inferOnly st depth e (emptyU32 8) (emptyU32 8)
    else if inferOnly then
      inferLamBody fuel env true st depth ty body
    else
      match inferType fuel env false st depth ty with
      | (s1, sty) =>
        if sty == notFound32 then (s1, notFound32)
        else
          match whnfAux fuel env true s1 depth sty with
          | (s2, w) =>
            if asSortRaw s2.arena w == notFound32 then (s2, notFound32)
            else inferLamBody fuel env false s2 depth ty body
termination_by structural fuel => fuel

def inferForall : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, e =>
    let d := st.arena
    let ty := d.exprArg0 e
    let body := d.exprArg1 e
    if d.exprTag body == etagForallE then
      inferForallTel fuel env inferOnly st depth e (emptyU32 8) (emptyU32 8)
    else
      match inferType fuel env inferOnly st depth ty with
      | (st1, sty) =>
        if sty == notFound32 then (st1, notFound32)
        else
          match whnfAux fuel env true st1 depth sty with
          | (st2, w) =>
            let u := asSortRaw st2.arena w
            if u == notFound32 then (st2, notFound32)
            else
              let fvl := UInt32.ofNat depth
              let (d0, st2b) := st2.takeArena
              let (d2, fv) := d0.mkFVar fvl ty
              let (d3, bodyOpen) := inst1Closed d2 fuel body fv
              match inferType fuel env inferOnly (st2b.withArena d3) (depth + 1) bodyOpen with
              | (st3, sbody) =>
                if sbody == notFound32 then (st3, notFound32)
                else
                  match whnfAux fuel env true st3 (depth + 1) sbody with
                  | (st4, w2) =>
                    let v := asSortRaw st4.arena w2
                    if v == notFound32 then (st4, notFound32)
                    else
                      let (d3b, st4b) := st4.takeArena
                      let (d4, im) := d3b.mkLvlIMax u v
                      let (d5, res) := d4.mkSort im
                      (st4b.withArena d5, res ||| (0 : UInt32))
termination_by structural fuel => fuel

def inferLet : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, e =>
    let d := st.arena
    let ex := (d.exprArg1 e).toNat
    let ty := d.exprArg0 e
    let val := d.extra0At ex
    let body := d.extra1At ex
    if inferOnly then
      inferLetBody fuel env true st depth val body
    else
      match inferType fuel env false st depth ty with
      | (s1, sty) =>
        if sty == notFound32 then (s1, notFound32)
        else
          match whnfAux fuel env true s1 depth sty with
          | (s2, w) =>
            if asSortRaw s2.arena w == notFound32 then (s2, notFound32)
            else
              match inferType fuel env false s2 depth val with
              | (s3, vty) =>
                if vty == notFound32 then (s3, notFound32)
                else
                  match isDefEqCore fuel env s3 depth vty ty with
                  | (s4, eqR) =>
                    if eqR == triTrue then inferLetBody fuel env false s4 depth val body
                    else (s4, notFound32)
termination_by structural fuel => fuel

def inferAppOne : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, fn, arg =>
    match inferType fuel env inferOnly st depth fn with
    | (st1, fnTy) =>
      if fnTy == notFound32 then (st1, notFound32)
      else
        match whnfAux fuel env true st1 depth fnTy with
        | (st2, fnTyW) =>
          if fnTyW == notFound32 || st2.arena.exprTag fnTyW != etagForallE then (st2, notFound32)
          else
            let dom := st2.arena.exprArg0 fnTyW
            let body := st2.arena.exprArg1 fnTyW
            if inferOnly then
              let (d0, st2b) := st2.takeArena
              let (d3, resTy) := inst1Closed d0 fuel body arg
              (st2b.withArena d3, resTy ||| (0 : UInt32))
            else
              match inferType fuel env false st2 depth arg with
              | (st3, argTy) =>
                if argTy == notFound32 then (st3, notFound32)
                else
                  match isDefEqCore fuel env st3 depth argTy dom with
                  | (st4, eqR) =>
                    if eqR == triTrue then
                      let (d0, st4b) := st4.takeArena
                      let (d4, resTy) := inst1Closed d0 fuel body arg
                      (st4b.withArena d4, resTy ||| (0 : UInt32))
                    else (st4, notFound32)
termination_by structural fuel => fuel

def inferAppSpineStart : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId →
    CheckState × ExprId
  | 0, _, _, st, _, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, fn, arg =>
    let d := st.arena
    let (head, argsRev) := collectInferSpineLoop st inferOnly
      (16 + (d.exprBase + d.locExprs.size)) fn
      ((emptyU32 8).push (arg ||| (0 : UInt32)))
    match inferType fuel env inferOnly st depth head with
    | (st1, headTy) =>
      if headTy == notFound32 then (st1, notFound32)
      else if inferOnly then
        inferAppSpineLoop fuel env st1 depth argsRev argsRev.size headTy
          (emptyU32 argsRev.size)
      else
        inferAppSpineCheckLoop fuel env st1 depth argsRev argsRev.size headTy
          (emptyU32 argsRev.size)
termination_by structural fuel => fuel

def inferApp : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, e =>
    let d := st.arena
    let fn := d.exprArg0 e
    let arg := d.exprArg1 e
    if d.exprTag fn != etagApp then
      inferAppOne fuel env inferOnly st depth fn arg
    else if inferOnly then
      if st.caches.inferIOC.getRaw fn != notFound32 then
        inferAppOne fuel env true st depth fn arg
      else if st.caches.inferC.getRaw fn != notFound32 then
        inferAppOne fuel env true st depth fn arg
      else inferAppSpineStart fuel env true st depth fn arg
    else if st.caches.inferC.getRaw fn != notFound32 then
      inferAppOne fuel env false st depth fn arg
    else inferAppSpineStart fuel env false st depth fn arg
termination_by structural fuel => fuel

/-- Check `Prop`-structure projection guard (`con-leche` `#492` / Lean 4 `infer_proj`):
for projected field `rem == 0`, its domain must inhabit `Prop`; for every earlier field
`rem > 0`, if `body` uses `bvar 0` (`exprBVarBound body != 0`) then its domain must ALSO
inhabit `Prop` and `bvar 0` is instantiated with `.proj scid (fidx - rem) sub`.
`depthFidx` packs `(depth, fidx)` and `scidSub` packs `(scid, sub)` to keep `mutual` arity minimal. -/
def checkProjPropGuard : Nat → EnvX → CheckState → Nat → UInt64 → UInt64 → ExprId → CheckState × Bool
  | 0, _, st, _, _, _, _ => (st, false)
  | fuel + 1, env, st, rem, depthFidx, scidSub, curTy =>
    let depth := (depthFidx >>> (32 : UInt64)).toUInt32.toNat
    let fidx := depthFidx.toUInt32.toNat
    let scid := (scidSub >>> (32 : UInt64)).toUInt32
    let sub := scidSub.toUInt32
    let r1 :=
      if st.arena.exprTag curTy == etagForallE then (st, curTy)
      else whnfAux fuel env true st depth curTy
    let st1 := r1.1
    let curW := r1.2
    if curW == notFound32 || st1.arena.exprTag curW != etagForallE then (st1, false)
    else
      let dom := st1.arena.exprArg0 curW
      let body := st1.arena.exprArg1 curW
      if rem == 0 then
        isPropType fuel env st1 depth dom
      else if st1.arena.exprBVarBound body != 0 then
        let r2 := isPropType fuel env st1 depth dom
        if !r2.2 then (r2.1, false)
        else
          let ta := r2.1.takeArena
          let p1 := ta.1.mkProj scid (UInt32.ofNat (fidx - rem)) sub
          let p2 := inst1Closed p1.1 fuel body p1.2
          checkProjPropGuard fuel env (ta.2.withArena p2.1) (rem - 1) depthFidx scidSub p2.2
      else
        checkProjPropGuard fuel env st1 (rem - 1) depthFidx scidSub body
termination_by structural fuel => fuel

def inferProjCheckProp : Nat → EnvX → CheckState → UInt64 → UInt64 → ProjEntryX → ExprId →
    Array ExprId → CheckState × Bool
  | 0, _, st, _, _, _, _, _ => (st, false)
  | fuel + 1, env, st3, depthFidx, scidSub, pe, hfn, subsAll =>
    let fidx := depthFidx.toUInt32.toNat
    match env.find? pe.ctorCid with
    | none => (st3, false)
    | some ctorCe =>
      match st3.instConstLevels fuel ctorCe.typeId hfn with
      | (st4, ctorTyI) =>
        let (d4b, st4b) := st4.takeArena
        let (d5b, fieldsTy) :=
          substParamsForGuard subsAll pe.numParams.toNat fuel d4b 0 ctorTyI
        let st5 := st4b.withArena d5b
        if fieldsTy == notFound32 then (st5, false)
        else checkProjPropGuard fuel env st5 fidx depthFidx scidSub fieldsTy
termination_by structural fuel => fuel

def inferProj : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, depth, e =>
    let d := st.arena
    let scid := d.exprArg0 e
    let ex := (d.exprArg1 e).toNat
    let fidx := (d.extra0At ex).toNat
    let sub := d.extra1At ex
    match inferType fuel env inferOnly st depth sub with
    | (st1, subTy) =>
      if subTy == notFound32 then (st1, notFound32)
      else
        match whnfAux fuel env true st1 depth subTy with
        | (st2, subTyW) =>
          if subTyW == notFound32 then (st2, notFound32)
          else
            let (hfn, hargs) := collectSpineRev st2.arena subTyW
            if !isConstTag (st2.arena.exprTag hfn) || st2.arena.exprArg0 hfn != scid then
              (st2, notFound32)
            else
              match env.find? scid with
              | none => (st2, notFound32)
              | some sce =>
                match sce.proj with
                | none => (st2, notFound32)
                | some pe =>
                  if hargs.size != pe.numParams.toNat || !Nat.blt fidx pe.numFields.toNat then
                    (st2, notFound32)
                  else
                    let ftyRaw := (UInt32.ofNat (pe.fieldTypes.getD fidx 0)) ||| (0 : UInt32)
                    match st2.instConstLevels fuel ftyRaw hfn with
                    | (st2a, ftyL) =>
                      let sSort := pe.structSort ||| (0 : UInt32)
                      if sSort == notFound32 || !Nat.blt depth 0x80000000 ||
                          !Nat.blt fidx 0x80000000 || !u32Lt scid 0x80000000 then
                        (st2a, notFound32)
                      else
                        let us := st2a.arena.constLevels hfn
                        let (d0, st2b) := st2a.takeArena
                        -- Outermost-first `[param_0, ..., param_{np-1}, sub]` for `instBulkClosed`
                        let subsParams :=
                          if hargs.size == 0 then emptyU32 1
                          else pushRevRangeLoop hargs hargs.size (hargs.size - 1) (emptyU32 (hargs.size + 1))
                        let subsAll := subsParams.push (sub ||| (0 : UInt32))
                        let (d4, fty) := instBulkClosed d0 fuel ftyL subsAll
                        let (d5, sSortInst) := levelInst us fuel d4 sSort
                        let st3 := st2b.withArena d5
                        if sSortInst == notFound32 then (st3, notFound32)
                        else if levelIsAlwaysZero st3.arena fuel sSortInst then
                          let depthFidx := packPair32 (UInt32.ofNat depth) (UInt32.ofNat fidx)
                          let scidSub := packPair32 scid sub
                          match inferProjCheckProp fuel env st3 depthFidx scidSub pe hfn subsAll with
                          | (st6, okGuard) =>
                            if okGuard then (st6, fty ||| (0 : UInt32)) else (st6, notFound32)
                        else (st3, fty ||| (0 : UInt32))
termination_by structural fuel => fuel

/-- Definitional equality engine (cached top-level entry with `defeqC`).
Returns `triErr = 0`, `triFalse = 1`, `triTrue = 2`. -/
def isDefEqCore : Nat → EnvX → CheckState → Nat → ExprId → ExprId →
    CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    if a == b then (st, triTrue)
    else if ((a ||| b) &&& (0x80000000 : UInt32)) != (0 : UInt32) then
      isDefEqBody fuel env true st depth a b
    else
      let key := if Nat.ble a.toNat b.toNat then packPair32 a b else packPair32 b a
      let hit := st.caches.defeqC.getRaw key
      if hit == 1 then (st, triTrue)
      else if hit == 2 then (st, triFalse)
      else
        match isDefEqBody fuel env true st depth a b with
        | (stOut, res) =>
          if res == triErr then (stOut, triErr)
          else (stOut.insertDefEq key (if res == triTrue then 1 else 2), res)
termination_by structural fuel => fuel

def isDefEqBinderTel : Nat → EnvX → UInt8 → CheckState → Nat → ExprId → ExprId →
    Array ExprId → CheckState × UInt8
  | 0, _, _, st, _, _, _, _ => (st, triErr)
  | fuel + 1, env, tag, st, baseDepth, a, b, fvs =>
    let d := st.arena
    if d.exprTag a == tag && d.exprTag b == tag then
      let rawTyA := d.exprArg0 a
      let rawTyB := d.exprArg0 b
      let bodyA := d.exprArg1 a
      let bodyB := d.exprArg1 b
      let curDepth := baseDepth + fvs.size
      if rawTyA == rawTyB then
        let r0 :=
          if fvs.size == 0 || d.exprBVarBound rawTyB == 0 then (st, rawTyB)
          else
            let (d0, stb) := st.takeArena
            let (d1, tb') := instBulkClosed d0 fuel rawTyB fvs
            (stb.withArena d1, tb')
        let (d0, st0b) := r0.1.takeArena
        let (d1, fv) := d0.mkFVar (UInt32.ofNat curDepth) r0.2
        isDefEqBinderTel fuel env tag (st0b.withArena d1) baseDepth bodyA bodyB (fvs.push (fv ||| (0 : UInt32)))
      else
        let r0 :=
          if fvs.size == 0 then (st, rawTyA, rawTyB)
          else
            let needA := d.exprBVarBound rawTyA != 0
            let needB := d.exprBVarBound rawTyB != 0
            if !needA && !needB then (st, rawTyA, rawTyB)
            else
              let (d0, stb) := st.takeArena
              let (d1, ta') := if needA then instBulkClosed d0 fuel rawTyA fvs else (d0, rawTyA)
              let (d2, tb') := if needB then instBulkClosed d1 fuel rawTyB fvs else (d1, rawTyB)
              (stb.withArena d2, ta', tb')
        match isDefEqCore fuel env r0.1 curDepth r0.2.1 r0.2.2 with
        | (st1, eqR) =>
          if eqR == triTrue then
            let (d0, st1b) := st1.takeArena
            let (d1, fv) := d0.mkFVar (UInt32.ofNat curDepth) r0.2.2
            isDefEqBinderTel fuel env tag (st1b.withArena d1) baseDepth bodyA bodyB (fvs.push (fv ||| (0 : UInt32)))
          else (st1, eqR)
    else
      let (d0, stb) := st.takeArena
      let (d1, ba) := instBulkClosed d0 fuel a fvs
      let (d2, bb) := instBulkClosed d1 fuel b fvs
      isDefEqCore fuel env (stb.withArena d2) (baseDepth + fvs.size) ba bb
termination_by structural fuel => fuel

def isDefEqBinder1 : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    let d := st.arena
    let tyA := d.exprArg0 a
    let tyB := d.exprArg0 b
    let bodyA := d.exprArg1 a
    let bodyB := d.exprArg1 b
    match isDefEqCore fuel env st depth tyA tyB with
    | (st1, eqR) =>
      if eqR == triTrue then
        let fvl := UInt32.ofNat depth
        let (d0, st1b) := st1.takeArena
        let (d1, fv) := d0.mkFVar fvl tyB
        let (d2, ba) := inst1Closed d1 fuel bodyA fv
        let (d3, bb) := inst1Closed d2 fuel bodyB fv
        isDefEqCore fuel env (st1b.withArena d3) (depth + 1) ba bb
      else (st1, eqR)
termination_by structural fuel => fuel

/-- Quick structural pair check (`Sort`, `NatLit`, `StrLit`, `Lam`, `ForallE`).
Returns `triTrue`, `triFalse`, `triErr`, or `triCont` (not a quick pair). -/
def isDefEqQuick : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    if a == b then (st, triTrue)
    else
      let d := st.arena
      let ta := d.exprTag a
      let tb := d.exprTag b
      if ta != tb then (st, triCont)
      else if ta == etagSort then
        match levelIsEquiv st fuel (d.exprArg0 a) (d.exprArg0 b) with
        | (st1, ok) => (st1, if ok then triTrue else triFalse)
      else if ta == etagNatLit then
        let na := d.natAt (d.exprArg0 a).toNat
        let nb := d.natAt (d.exprArg0 b).toNat
        (st, if Nat.beq na nb then triTrue else triFalse)
      else if ta == etagStrLit then
        (st, if d.strLitEq a b then triTrue else triFalse)
      else if isBinderTag ta then
        let bodyA := d.exprArg1 a
        let bodyB := d.exprArg1 b
        if d.exprTag bodyA == ta && d.exprTag bodyB == ta then
          isDefEqBinderTel fuel env ta st depth a b (emptyU32 8)
        else isDefEqBinder1 fuel env st depth a b
      else (st, triCont)
termination_by structural fuel => fuel

def isDefEqBodyMain : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    -- 2. Quick structural pairs on unreduced sides
    match isDefEqQuick fuel env st depth a b with
    | (stQ0, q0) =>
      if q0 != triCont then (stQ0, q0)
      else
        -- 3. Hoisted proof irrelevance on unreduced sides (proofs are never reduced!)
        match checkProofIrrel fuel env stQ0 depth a b with
        | (stPi, piOk) =>
          if piOk then (stPi, triTrue)
          else
            -- 4. Cheap head-normalization of both sides with `whnfCoreC` enabled
            match whnfCore fuel env true true stPi depth a with
            | (st1, a1) =>
              if a1 == notFound32 then (st1, triErr)
              else
                match whnfCore fuel env true true st1 depth b with
                | (st2, b1) =>
                  if b1 == notFound32 then (st2, triErr)
                  else
                    match isDefEqQuick fuel env st2 depth a1 b1 with
                    | (st3, q1) =>
                      if q1 != triCont then (st3, q1)
                      else isDefEqLazyLoop fuel env st3 depth a1 b1
termination_by structural fuel => fuel

/-- `isDefEqBody`: closed ctor shortcut (`doCtor = true`) → `isDefEqBodyMain`. -/
def isDefEqBody : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, doCtor, st, depth, a, b =>
    if doCtor && metaFVarBound (st.arena.exprMeta a) == 0 && metaFVarBound (st.arena.exprMeta b) == 0 then
      let tcB := ctorTargetCid env st.arena b
      if tcB != notFound32 then
        let hA0 := ctorHeadAgainst env st.arena tcB a
        if hA0 == 1 then isDefEqBodyMain fuel env st depth a b
        else if hA0 == 2 then (st, triFalse)
        else
          match whnfAux fuel env true st depth a with
          | (s1, wa) =>
            if wa == notFound32 then isDefEqBodyMain fuel env s1 depth a b
            else if wa == b then (s1, triTrue)
            else
              let hA := ctorHeadAgainst env s1.arena tcB wa
              if hA == 1 then isDefEqBodyMain fuel env s1 depth wa b
              else if hA == 2 then (s1, triFalse)
              else isDefEqBodyMain fuel env s1 depth a b
      else
        let tcA := ctorTargetCid env st.arena a
        if tcA != notFound32 then
          let hB0 := ctorHeadAgainst env st.arena tcA b
          if hB0 == 1 then isDefEqBodyMain fuel env st depth a b
          else if hB0 == 2 then (st, triFalse)
          else
            match whnfAux fuel env true st depth b with
            | (s1, wb) =>
              if wb == notFound32 then isDefEqBodyMain fuel env s1 depth a b
              else if wb == a then (s1, triTrue)
              else
                let hB := ctorHeadAgainst env s1.arena tcA wb
                if hB == 1 then isDefEqBodyMain fuel env s1 depth a wb
                else if hB == 2 then (s1, triFalse)
                else isDefEqBodyMain fuel env s1 depth a b
        else isDefEqBodyMain fuel env st depth a b
    else isDefEqBodyMain fuel env st depth a b
termination_by structural fuel => fuel

def isDefEqLazyStepOnly : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    match isDefEqLazyStep fuel env true st depth a b with
    | .cont st3 a' b' => isDefEqLazyLoop fuel env st3 depth a' b'
    | .stop st3 code =>
      if code == triCont then isDefEqAfterLazy fuel env true st3 depth a b
      else (st3, code)
termination_by structural fuel => fuel

def isDefEqLazyNatB : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    if metaFVarBound (st.arena.exprMeta b) == 0 then
      match reduceNatOpt fuel env st depth b with
      | (st2, b2) =>
        if b2 == notFound32 then (st2, triErr)
        else if b2 != natRedNone then isDefEqCore fuel env st2 depth a b2
        else isDefEqLazyStepOnly fuel env st2 depth a b
    else isDefEqLazyStepOnly fuel env st depth a b
termination_by structural fuel => fuel

def isDefEqLazyNatA : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    if metaFVarBound (st.arena.exprMeta a) == 0 then
      match reduceNatOpt fuel env st depth a with
      | (st1, a2) =>
        if a2 == notFound32 then (st1, triErr)
        else if a2 != natRedNone then isDefEqCore fuel env st1 depth a2 b
        else isDefEqLazyNatB fuel env st1 depth a b
    else isDefEqLazyNatB fuel env st depth a b
termination_by structural fuel => fuel

/-- Lazy-delta reduction loop: offset check → closed `reduceNatOpt` → single-lookup
`isDefEqLazyStep` (with `whnfCoreC` enabled on ONLY the unfolded side!) → `isDefEqAfterLazy`. -/
def isDefEqLazyLoop : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    if env.hasNat then
      let d := st.arena
      if isNatZeroRaw d a && isNatZeroRaw d b then (st, triTrue)
      else if !(d.exprTag a == etagNatLit && d.exprTag b == etagNatLit) &&
          hasNatPredRaw d a && hasNatPredRaw d b then
        let (d0, stb) := st.takeArena
        let (d1, pa) := natPredRaw d0 a
        let (d2, pb) := natPredRaw d1 b
        isDefEqCore fuel env (stb.withArena d2) depth pa pb
      else isDefEqLazyNatA fuel env st depth a b
    else isDefEqLazyStepOnly fuel env st depth a b
termination_by structural fuel => fuel

/-- `lazyDeltaProjReduction` for `a.i =?= b.i` on scrutinees `(a, b)`: runs lazy-delta steps
on `(a, b)`; when stuck (or `.diff`), compares projected fields via `finishProjCtorRaw`,
falling back to `isDefEqCore a b`. `scidFidx` packs `(scid, fidx)`. -/
def isDefEqLazyProjLoop : Nat → EnvX → CheckState → Nat → UInt64 → ExprId → ExprId →
    CheckState × UInt8
  | 0, _, st, _, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, scidFidx, a, b =>
    if a == b then (st, triTrue)
    else
      match isDefEqLazyStep fuel env true st depth a b with
      | .cont st1 a' b' => isDefEqLazyProjLoop fuel env st1 depth scidFidx a' b'
      | .stop st1 code =>
        if code == triTrue || code == triErr then (st1, code)
        else
          let scid := (scidFidx >>> (32 : UInt64)).toUInt32
          let fidx := scidFidx.toUInt32.toNat
          let fx := finishProjCtorRaw env st1.arena scid fidx a
          if fx != notFound32 then
            let fy := finishProjCtorRaw env st1.arena scid fidx b
            if fy != notFound32 then isDefEqCore fuel env st1 depth fx fy
            else isDefEqCore fuel env st1 depth a b
          else isDefEqCore fuel env st1 depth a b
termination_by structural fuel => fuel

def isDefEqAfterLazyRestart : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a1, b1 =>
    match whnfCore fuel env false true st depth a1 with
    | (st2, a2) =>
      if a2 == notFound32 then (st2, triErr)
      else
        match whnfCore fuel env false true st2 depth b1 with
        | (st3, b2) =>
          if b2 == notFound32 then (st3, triErr)
          else if ((a2 ^^^ a1) ||| (b2 ^^^ b1)) == (0 : UInt32) then
            isDefEqStuck fuel env st3 depth a1 b1
          else isDefEqCore fuel env st3 depth a2 b2
termination_by structural fuel => fuel

def isDefEqAfterLazyProj : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a1, b1 =>
    let d := st.arena
    let ta := d.exprTag a1
    let tb := d.exprTag b1
    if ta != tb then isDefEqAfterLazyRestart fuel env st depth a1 b1
    else if ta == etagProj then
      let scidA := d.exprArg0 a1
      let exA := (d.exprArg1 a1).toNat
      let exB := (d.exprArg1 b1).toNat
      let fidxA := d.extra0At exA
      if scidA == d.exprArg0 b1 && fidxA == d.extra0At exB &&
          u32Lt scidA 0x80000000 && u32Lt fidxA 0x80000000 then
        match isDefEqLazyProjLoop fuel env st depth (packPair32 scidA fidxA)
            (d.extra1At exA) (d.extra1At exB) with
        | (st1, projR) =>
          if projR == triTrue || projR == triErr then (st1, projR)
          else isDefEqAfterLazyRestart fuel env st1 depth a1 b1
      else isDefEqAfterLazyRestart fuel env st depth a1 b1
    else if ta == etagApp then
      let fa0 := getAppFn d a1
      let fb0 := getAppFn d b1
      if d.exprTag fa0 == etagProj && d.exprTag fb0 == etagProj then
        let scidA := d.exprArg0 fa0
        let exA := (d.exprArg1 fa0).toNat
        let exB := (d.exprArg1 fb0).toNat
        let fidxA := d.extra0At exA
        if scidA == d.exprArg0 fb0 && fidxA == d.extra0At exB &&
            u32Lt scidA 0x80000000 && u32Lt fidxA 0x80000000 then
          let (_, argsA) := collectSpineRev d a1
          let (_, argsB) := collectSpineRev d b1
          if argsA.size == argsB.size then
            match isDefEqLazyProjLoop fuel env st depth (packPair32 scidA fidxA)
                (d.extra1At exA) (d.extra1At exB) with
            | (stP, pR) =>
              if pR == triTrue then
                match isDefEqArgs fuel env stP depth argsA argsB 0 0 with
                | (stA, aR) =>
                  if aR == triTrue || aR == triErr then (stA, aR)
                  else isDefEqAfterLazyRestart fuel env stA depth a1 b1
              else if pR == triErr then (stP, triErr)
              else isDefEqAfterLazyRestart fuel env stP depth a1 b1
          else isDefEqAfterLazyRestart fuel env st depth a1 b1
        else isDefEqAfterLazyRestart fuel env st depth a1 b1
      else isDefEqAfterLazyRestart fuel env st depth a1 b1
    else isDefEqAfterLazyRestart fuel env st depth a1 b1
termination_by structural fuel => fuel

/-- Post-lazy-delta phase: same-slot `.proj`/`.proj` (both bare and applied, `tryProjPair = true`),
then full `whnfCore false` restart ONLY when `headIsProj a1 || headIsProj b1`, else `isDefEqStuck`. -/
def isDefEqAfterLazy : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, tryProjPair, st, depth, a1, b1 =>
    let d := st.arena
    if headIsProj d a1 then
      if tryProjPair then isDefEqAfterLazyProj fuel env st depth a1 b1
      else isDefEqAfterLazyRestart fuel env st depth a1 b1
    else if headIsProj d b1 then
      if tryProjPair then isDefEqAfterLazyProj fuel env st depth a1 b1
      else isDefEqAfterLazyRestart fuel env st depth a1 b1
    else isDefEqStuck fuel env st depth a1 b1
termination_by structural fuel => fuel

/-- Compare `as1[off1 + idx ..< off1 + as2.size]` against `as2[idx ..< as2.size]`. -/
def isDefEqArgs : Nat → EnvX → CheckState → Nat → Array ExprId → Array ExprId → Nat → Nat →
    CheckState × UInt8
  | 0, _, st, _, _, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, as1, as2, off1, idx =>
    if Nat.ble as2.size idx then (st, triTrue)
    else
      let xa := as1.getD (off1 + idx) 0
      let xb := as2.getD idx 0
      if xa == xb then isDefEqArgs fuel env st depth as1 as2 off1 (idx + 1)
      else
        match isDefEqCore fuel env st depth xa xb with
        | (st1, eqR) =>
          if eqR == triTrue then isDefEqArgs fuel env st1 depth as1 as2 off1 (idx + 1)
          else (st1, eqR)
termination_by structural fuel => fuel

/-- Check whether type `ty` inhabits `Prop` (`Sort 0`). -/
def isPropType : Nat → EnvX → CheckState → Nat → ExprId → CheckState × Bool
  | 0, _, st, _, _ => (st, false)
  | fuel + 1, env, st, depth, ty =>
    if st.arena.exprTag ty == etagSort then (st, false)
    else
      match inferType fuel env true st depth ty with
      | (st1, sty) =>
        if sty == notFound32 then (st1, false)
        else
          match whnfAux fuel env true st1 depth sty with
          | (st2, w) =>
            let u := asSortRaw st2.arena w
            if u != notFound32 then (st2, levelIsAlwaysZero st2.arena fuel u)
            else (st2, false)
termination_by structural fuel => fuel

/-- Fallback for structurally distinct stuck terms: structure η (both sides) and unit-like
structures (proof irrelevance was already checked for the exact `(a, b)` in `isDefEqUnfold`). -/
def stuckIrrel : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    match checkStructEta fuel env st depth a b with
    | (st1, r1) =>
      if r1 != triFalse then (st1, r1)
      else
        match checkStructEta fuel env st1 depth b a with
        | (st2, r2) =>
          if r2 != triFalse then (st2, r2)
          else
            -- Unit-like structure collapse (0-field unit-like type `T us targs`)
            match inferType fuel env true st2 depth a with
            | (s1, ta) =>
              if ta == notFound32 then (s1, triFalse)
              else
                match whnfAux fuel env true s1 depth ta with
                | (s2, wta) =>
                  if wta == notFound32 then (s2, triErr)
                  else
                    let (tfn, targs) := collectSpineRev s2.arena wta
                    if !isConstTag (s2.arena.exprTag tfn) then (s2, triFalse)
                    else
                      match env.find? (s2.arena.exprArg0 tfn) with
                      | none => (s2, triFalse)
                      | some indCe =>
                        if indCe.kind == ckindInd && indCe.isUnitLike &&
                            targs.size == indCe.numParams.toNat then
                          match inferType fuel env true s2 depth b with
                          | (s3, tb) =>
                            if tb == notFound32 then (s3, triFalse)
                            else
                              match whnfAux fuel env true s3 depth tb with
                              | (s4, wtb) =>
                                if wtb == notFound32 then (s4, triErr)
                                else isDefEqCore fuel env s4 depth wta wtb
                        else (s2, triFalse)
termination_by structural fuel => fuel

def reduceNatBinOpt : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × ExprId
  | 0, _, st, _, _, _ => (st, notFound32)
  | fuel + 1, env, st, depth, f1, w =>
    let d := st.arena
    let f2 := d.exprArg0 f1
    if d.exprTag f2 == etagConst && sliceLen (d.exprArg1 f2) == 0 then
      let cid := d.exprArg0 f2
      if env.hasNatOps && isNatBinCid cid then
        let arg1 := d.exprArg1 f1
        let arg2 := d.exprArg1 w
        match whnfAux fuel env true st depth arg1 with
        | (st1, w1) =>
          if w1 == notFound32 then (st1, notFound32)
          else
            match rawNatVal? st1.arena w1 with
            | none => (st1, natRedNone)
            | some n1 =>
              match whnfAux fuel env true st1 depth arg2 with
              | (st2, w2) =>
                if w2 == notFound32 then (st2, notFound32)
                else
                  match rawNatVal? st2.arena w2 with
                  | none => (st2, natRedNone)
                  | some n2 =>
                    let (d0, st2b) := st2.takeArena
                    let (d3, r) := evalNatBinOp d0 cid n1 n2
                    if r != notFound32 then (st2b.withArena d3, r)
                    else (st2b.withArena d3, natRedNone)
      else (st, natRedNone)
    else (st, natRedNone)
termination_by structural fuel => fuel

/-- Native `Nat` literal acceleration (`Nat.succ`, `Nat.pred`, 14 binary `Nat` ops)
without unfolding. Zero-allocation O(1) gate for non-Nat terms.
Returns `notFound32` on fuel error, `natRedNone` when unreduced, else reduced `ExprId`. -/
def reduceNatOpt : Nat → EnvX → CheckState → Nat → ExprId → CheckState × ExprId
  | 0, _, st, _, _ => (st, notFound32)
  | fuel + 1, env, st, depth, w =>
    let d := st.arena
    if d.exprTag w != etagApp then (st, natRedNone)
    else
      let f1 := d.exprArg0 w
      let t1 := d.exprTag f1
      if t1 == etagConst then
        if sliceLen (d.exprArg1 f1) != 0 then (st, natRedNone)
        else
          let cid := d.exprArg0 f1
          if cid == cidNatSucc then
            if env.hasNat then
              let arg := d.exprArg1 w
              match whnfAux fuel env true st depth arg with
              | (st1, argW) =>
                if argW == notFound32 then (st1, notFound32)
                else
                  match rawNatVal? st1.arena argW with
                  | some n =>
                    let (d0, st1b) := st1.takeArena
                    let (d2, r) := d0.mkNatLit (n + 1)
                    (st1b.withArena d2, r ||| (0 : UInt32))
                  | none => (st1, natRedNone)
            else (st, natRedNone)
          else if cid == cidNatPred then
            if env.hasNatOps then
              let arg := d.exprArg1 w
              match whnfAux fuel env true st depth arg with
              | (st1, argW) =>
                if argW == notFound32 then (st1, notFound32)
                else
                  match rawNatVal? st1.arena argW with
                  | some n =>
                    let (d0, st1b) := st1.takeArena
                    let (d2, r) := d0.mkNatLit (Nat.sub n 1)
                    (st1b.withArena d2, r ||| (0 : UInt32))
                  | none => (st1, natRedNone)
            else (st, natRedNone)
          else (st, natRedNone)
      else if t1 == etagApp then
        reduceNatBinOpt fuel env st depth f1 w
      else (st, natRedNone)
termination_by structural fuel => fuel

/-- Official `prepareMajor` + `iotaReduceStep` inside `whnfCore`. -/
def whnfReduceIotaCore : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId → Array ExprId →
    ConstEntry → CheckState × ExprId
  | 0, _, _, st, _, _, _, _, _ => (st, notFound32)
  | fuel + 1, env, cheap, st, depth, w, fn, argsRev, ce =>
    let nArgs := argsRev.size
    let majorIdx := ce.numFields.toNat
    let majorRaw := argsRev.getD (nArgs - 1 - majorIdx) 0
    if ce.isK then
      -- K-rescue on raw major, NEVER `whnf` proof major after!
      match whnfTryMajorRescue fuel env true st depth ce majorRaw with
      | (st1, majK) =>
        if majK == notFound32 then (st1, notFound32)
        else
          match iotaReduceStep env fuel st1 fn argsRev ce majK with
          | (st3, r3) =>
            if r3 != notFound32 then whnfCore fuel env cheap false st3 depth r3
            else (st3, w ||| (0 : UInt32))
    else
      match whnfAux fuel env true st depth majorRaw with
      | (st1, majW0) =>
        if majW0 == notFound32 then (st1, notFound32)
        else if env.hasStr && st1.arena.exprTag majW0 == etagStrLit then
          let (d0, st1b) := st1.takeArena
          let (dS, sCtor) := strLitToCtor d0 majW0
          match whnfAux fuel env true (st1b.withArena dS) depth sCtor with
          | (st2, majW1) =>
            if majW1 == notFound32 then (st2, notFound32)
            else
              match iotaReduceStep env fuel st2 fn argsRev ce majW1 with
              | (st2b, r3) =>
                if r3 != notFound32 then whnfCore fuel env cheap false st2b depth r3
                else (st2b, w ||| (0 : UInt32))
        else
          match iotaReduceStep env fuel st1 fn argsRev ce majW0 with
          | (st2b, r3) =>
            if r3 != notFound32 then whnfCore fuel env cheap false st2b depth r3
            else
              match whnfTryMajorRescue fuel env false st2b depth ce majW0 with
              | (st3, majE) =>
                if majE == notFound32 then (st3, notFound32)
                else if majE == majW0 then (st3, w ||| (0 : UInt32))
                else
                  match iotaReduceStep env fuel st3 fn argsRev ce majE with
                  | (st4, r4) =>
                    if r4 != notFound32 then whnfCore fuel env cheap false st4 depth r4
                    else (st4, w ||| (0 : UInt32))
termination_by structural fuel => fuel

/-- Unified stuck-major rescue: K-rule (`isK == true`, on raw major before `whnf`) or
structure-η / pinned `And` (`isK == false`, on reduced major). -/
def whnfTryMajorRescue : Nat → EnvX → Bool → CheckState → Nat → ConstEntry → ExprId →
    CheckState × ExprId
  | 0, _, _, st, _, _, _ => (st, notFound32)
  | fuel + 1, env, isK, st, depth, ce, maj =>
    let skip :=
      if isK then !ce.isK || isCtorAppX env st.arena maj
      else if ce.rules.size != 1 || isCtorAppX env st.arena maj then true
      else
        let rl := ce.rules.getD 0 { ctorCid := 0, nfields := 0, rhs := 0 }
        !rl.isEta && !(env.hasAnd && rl.ctorCid == cidAndIntro)
    if skip then (st, maj ||| (0 : UInt32))
    else
      match inferType fuel env true st depth maj with
      | (st1, tm) =>
        if tm == notFound32 then (st1, maj ||| (0 : UInt32))
        else
          match whnfAux fuel env true st1 depth tm with
          | (st2, tmaj) =>
            if tmaj == notFound32 then (st2, maj ||| (0 : UInt32))
            else
              let (d0, st2b) := st2.takeArena
              let (d1, fab, needsPropCheck) :=
                if isK then
                  let (da, f) := mkKFab env d0 ce tmaj
                  (da, f, true)
                else mkEtaOrAndFab env fuel d0 ce maj tmaj
              if fab == notFound32 then (st2b.withArena d1, maj ||| (0 : UInt32))
              else if !needsPropCheck then (st2b.withArena d1, fab)
              else
                match inferType fuel env true (st2b.withArena d1) depth fab with
                | (st3, tf) =>
                  if tf == notFound32 then (st3, maj ||| (0 : UInt32))
                  else
                    match isDefEqCore fuel env st3 depth tmaj tf with
                    | (st4, eqR) =>
                      if eqR == triTrue then
                        match isPropType fuel env st4 depth tmaj with
                        | (st5, okProp) =>
                          if okProp then (st5, fab) else (st5, maj ||| (0 : UInt32))
                      else (st4, maj ||| (0 : UInt32))
termination_by structural fuel => fuel

/-- Spine-batched `inferOnly` application inference: walks `k`-ary `f a₁ ... aₖ` in `O(k)`
and flushes the accumulated substitutions into the return type once via `instBulkClosed`. -/
def inferAppSpineLoop : Nat → EnvX → CheckState → Nat →
    Array ExprId → Nat → ExprId → Array ExprId → CheckState × ExprId
  | 0, _, st, _, _, _, _, _ => (st, notFound32)
  | fuel + 1, env, st, depth, argsRev, rem, curTy, subs =>
    if rem == 0 then
      if subs.size == 0 then (st, curTy ||| (0 : UInt32))
      else
        let (d0, stb) := st.takeArena
        let (d1, resTy) := instBulkClosed d0 fuel curTy subs
        (stb.withArena d1, resTy ||| (0 : UInt32))
    else
      let arg := (argsRev.getD (rem - 1) 0) ||| (0 : UInt32)
      match
        if st.arena.exprTag curTy == etagForallE then (st, curTy ||| (0 : UInt32), subs)
        else
          match
            if subs.size == 0 then (st, curTy)
            else
              let (d0, stb) := st.takeArena
              let (d1, t1) := instBulkClosed d0 fuel curTy subs
              (stb.withArena d1, t1)
          with
          | (stA, curTyFlushed) =>
            match whnfAux fuel env true stA depth curTyFlushed with
            | (stB, w) =>
              if w != notFound32 && stB.arena.exprTag w == etagForallE then (stB, w, emptyLvlArr)
              else (stB, notFound32, emptyLvlArr)
      with
      | (st1, piTy, subs1) =>
        if piTy == notFound32 then (st1, notFound32)
        else
          let body := st1.arena.exprArg1 piTy
          inferAppSpineLoop fuel env st1 depth argsRev (rem - 1) body (subs1.push arg)
termination_by structural fuel => fuel

def inferAppSpineCheckArg : Nat → EnvX → CheckState → Nat →
    Array ExprId → Nat → UInt64 → Array ExprId → CheckState × ExprId
  | 0, _, st, _, _, _, _, _ => (st, notFound32)
  | fuel + 1, env, st, depth, argsRev, rem, bodyDom, subs =>
    let body := (bodyDom >>> (32 : UInt64)).toUInt32
    let dom := bodyDom.toUInt32
    let arg := (argsRev.getD (rem - 1) 0) ||| (0 : UInt32)
    match inferType fuel env false st depth arg with
    | (st3, argTy) =>
      if argTy == notFound32 then (st3, notFound32)
      else if argTy == dom then
        inferAppSpineCheckLoop fuel env st3 depth argsRev (rem - 1) body (subs.push arg)
      else
        match isDefEqCore fuel env st3 depth argTy dom with
        | (st4, eqR) =>
          if eqR == triTrue then
            inferAppSpineCheckLoop fuel env st4 depth argsRev (rem - 1) body (subs.push arg)
          else (st4, notFound32)
termination_by structural fuel => fuel

def inferAppSpineCheckDom : Nat → EnvX → CheckState → Nat →
    Array ExprId → Nat → ExprId → Array ExprId → CheckState × ExprId
  | 0, _, st, _, _, _, _, _ => (st, notFound32)
  | fuel + 1, env, st, depth, argsRev, rem, piTy, subs =>
    let d := st.arena
    let rawDom := d.exprArg0 piTy
    let body := d.exprArg1 piTy
    if subs.size == 0 then
      inferAppSpineCheckArg fuel env st depth argsRev rem (packPair32 body rawDom) subs
    else if d.exprBVarBound rawDom == 0 then
      inferAppSpineCheckArg fuel env st depth argsRev rem (packPair32 body rawDom) subs
    else if d.exprTag rawDom == etagBVar && Nat.blt (d.exprArg0 rawDom).toNat subs.size then
      let idx := (d.exprArg0 rawDom).toNat
      let dom := (subs.getD (subs.size - 1 - idx) 0) ||| (0 : UInt32)
      inferAppSpineCheckArg fuel env st depth argsRev rem (packPair32 body dom) subs
    else
      let (d0, stb) := st.takeArena
      let (d1, dom') := instBulkClosed d0 fuel rawDom subs
      inferAppSpineCheckArg fuel env (stb.withArena d1) depth argsRev rem (packPair32 body dom') subs
termination_by structural fuel => fuel

/-- Spine-batched full-checking (`inferOnly == false`) application inference: walks
`k`-ary `f a₁ ... aₖ` in `O(k)`, instantiating only each binder domain `dom` on demand
and flushing the accumulated substitution into the return type once via `instBulkClosed`! -/
def inferAppSpineCheckLoop : Nat → EnvX → CheckState → Nat →
    Array ExprId → Nat → ExprId → Array ExprId → CheckState × ExprId
  | 0, _, st, _, _, _, _, _ => (st, notFound32)
  | fuel + 1, env, st, depth, argsRev, rem, curTy, subs =>
    if rem == 0 then
      if subs.size == 0 then (st, curTy ||| (0 : UInt32))
      else
        let (d0, stb) := st.takeArena
        let (d1, resTy) := instBulkClosed d0 fuel curTy subs
        (stb.withArena d1, resTy ||| (0 : UInt32))
    else if st.arena.exprTag curTy == etagForallE then
      inferAppSpineCheckDom fuel env st depth argsRev rem curTy subs
    else if subs.size == 0 then
      match whnfAux fuel env true st depth curTy with
      | (stB, w) =>
        if w != notFound32 && stB.arena.exprTag w == etagForallE then
          inferAppSpineCheckDom fuel env stB depth argsRev rem w emptyLvlArr
        else (stB, notFound32)
    else
      let (d0, stb) := st.takeArena
      let (d1, t1) := instBulkClosed d0 fuel curTy subs
      match whnfAux fuel env true (stb.withArena d1) depth t1 with
      | (stB, w) =>
        if w != notFound32 && stB.arena.exprTag w == etagForallE then
          inferAppSpineCheckDom fuel env stB depth argsRev rem w emptyLvlArr
        else (stB, notFound32)
termination_by structural fuel => fuel

/-- Batched lambda telescope inference. -/
def inferLamTel : Nat → EnvX → Bool → CheckState → Nat → ExprId →
    Array ExprId → Array ExprId → CheckState × ExprId
  | 0, _, _, st, _, _, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, baseDepth, e, rawTys, fvs =>
    let d := st.arena
    if d.exprTag e == etagLam then
      let rawTy := d.exprArg0 e
      let body := d.exprArg1 e
      let curDepth := baseDepth + fvs.size
      let r0 :=
        if fvs.size == 0 || d.exprBVarBound rawTy == 0 then (st, rawTy)
        else
          let (d0, stb) := st.takeArena
          let (d1, t1) := instBulkClosed d0 fuel rawTy fvs
          (stb.withArena d1, t1)
      let st0 := r0.1
      let tyOpen := r0.2
      let r1 :=
        if inferOnly then (st0, true)
        else
          match inferType fuel env false st0 curDepth tyOpen with
          | (s1, sty) =>
            if sty == notFound32 then (s1, false)
            else
              match whnfAux fuel env true s1 curDepth sty with
              | (s2, w) => (s2, asSortRaw s2.arena w != notFound32)
      let st1 := r1.1
      if !r1.2 then (st1, notFound32)
      else
        let (d0, st1b) := st1.takeArena
        let (d1, fv) := d0.mkFVar (UInt32.ofNat curDepth) tyOpen
        inferLamTel fuel env inferOnly (st1b.withArena d1) baseDepth body
          (rawTys.push (rawTy ||| (0 : UInt32))) (fvs.push (fv ||| (0 : UInt32)))
    else
      let (d0, stb) := st.takeArena
      let (d1, bodyOpen) := instBulkClosed d0 fuel e fvs
      match inferType fuel env inferOnly (stb.withArena d1) (baseDepth + fvs.size) bodyOpen with
      | (st2, bodyTy) =>
        if bodyTy == notFound32 then (st2, notFound32)
        else
          let (d2b, st2b) := st2.takeArena
          let (d3, bodyTyAbs) := abstractBulk d2b fuel bodyTy baseDepth fvs.size
          let (d4, piTy) :=
            if rawTys.size == 0 then (d3, bodyTyAbs)
            else wrapForallLoop rawTys rawTys.size (rawTys.size - 1) d3 bodyTyAbs
          (st2b.withArena d4, piTy ||| (0 : UInt32))
termination_by structural fuel => fuel

/-- Batched `∀` telescope inference. -/
def inferForallTel : Nat → EnvX → Bool → CheckState → Nat → ExprId →
    Array LevelId → Array ExprId → CheckState × ExprId
  | 0, _, _, st, _, _, _, _ => (st, notFound32)
  | fuel + 1, env, inferOnly, st, baseDepth, e, sorts, fvs =>
    let d := st.arena
    if d.exprTag e == etagForallE then
      let rawTy := d.exprArg0 e
      let body := d.exprArg1 e
      let curDepth := baseDepth + fvs.size
      let r0 :=
        if fvs.size == 0 || d.exprBVarBound rawTy == 0 then (st, rawTy)
        else
          let (d0, stb) := st.takeArena
          let (d1, t1) := instBulkClosed d0 fuel rawTy fvs
          (stb.withArena d1, t1)
      let st0 := r0.1
      let tyOpen := r0.2
      match inferType fuel env inferOnly st0 curDepth tyOpen with
      | (st1, sty) =>
        if sty == notFound32 then (st1, notFound32)
        else
          match whnfAux fuel env true st1 curDepth sty with
          | (st2, w) =>
            let u := asSortRaw st2.arena w
            if u == notFound32 then (st2, notFound32)
            else
              let (d0, st2b) := st2.takeArena
              let (d1, fv) := d0.mkFVar (UInt32.ofNat curDepth) tyOpen
              inferForallTel fuel env inferOnly (st2b.withArena d1) baseDepth body
                (sorts.push (u ||| (0 : UInt32))) (fvs.push (fv ||| (0 : UInt32)))
    else
      let (d0, stb) := st.takeArena
      let (d1, bodyOpen) := instBulkClosed d0 fuel e fvs
      match inferType fuel env inferOnly (stb.withArena d1) (baseDepth + fvs.size) bodyOpen with
      | (st2, sbody) =>
        if sbody == notFound32 then (st2, notFound32)
        else
          match whnfAux fuel env true st2 (baseDepth + fvs.size) sbody with
          | (st3, w) =>
            let v := asSortRaw st3.arena w
            if v == notFound32 then (st3, notFound32)
            else
              let (d3b, st3b) := st3.takeArena
              let (d4, im) :=
                if sorts.size == 0 then (d3b, v)
                else foldIMaxLoop sorts sorts.size (sorts.size - 1) d3b v
              let (d5, res) := d4.mkSort im
              (st3b.withArena d5, res ||| (0 : UInt32))
termination_by structural fuel => fuel

def checkProofIrrelB : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × Bool
  | 0, _, st, _, _, _ => (st, false)
  | fuel + 1, env, st, depth, tyA, b =>
    match inferType fuel env true st depth b with
    | (stB, tyB) =>
      if tyB == notFound32 then (stB, false)
      else if tyA != notFound32 && tyA == tyB then (stB, true)
      else
        let tsb := typeSortFast env stB.arena tyB
        if tsb == 1 then (stB, false)
        else if tsb == 2 then (stB, true)
        else isPropType fuel env stB depth tyB
termination_by structural fuel => fuel

/-- Hoisted proof-irrelevance test (`Rules.DefEq.proofFast` + `Rules.DefEq.proofIrrel`):
O(1) `proofFast` fast-NO and fast-YES arms, O(1) `typeSortFast` early reject/accept on
inferred types, and `isPropType tyA && isPropType tyB` (matching `Native` and ZFC
`Rules.DefEq.proofIrrel`: never runs a full `isDefEqCore tyA tyB` tree!). -/
def checkProofIrrel : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × Bool
  | 0, _, st, _, _, _ => (st, false)
  | fuel + 1, env, st, depth, a, b =>
    let fa := proofFast env st.arena a
    if fa == 1 then (st, false)
    else
      let fb := proofFast env st.arena b
      if fb == 1 then (st, false)
      else if fa == 2 then
        if fb == 2 then (st, true)
        else checkProofIrrelB fuel env st depth notFound32 b
      else
        match inferType fuel env true st depth a with
        | (st1, tyA) =>
          if tyA == notFound32 then (st1, false)
          else
            let tsa := typeSortFast env st1.arena tyA
            if tsa == 1 then (st1, false)
            else if tsa == 2 then
              if fb == 2 then (st1, true)
              else checkProofIrrelB fuel env st1 depth tyA b
            else
              match isPropType fuel env st1 depth tyA with
              | (st2, pA) =>
                if !pA then (st2, false)
                else if fb == 2 then (st2, true)
                else checkProofIrrelB fuel env st2 depth tyA b
termination_by structural fuel => fuel

/-- Structural eta: `a = Ctor p⃗ f⃗` against stuck `b : T us' targs`. -/
def checkStructEta : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, a, b =>
    match etaCtorTarget env st.arena a with
    | .miss _ => (st, triFalse)
    | .hit fa argsA tcid indCe =>
      match inferType fuel env true st depth b with
      | (st1, tb) =>
        if tb == notFound32 then (st1, triFalse)
        else
          match whnfAux fuel env true st1 depth tb with
          | (st2, wtb) =>
            if wtb == notFound32 then (st2, triErr)
            else
              let (tfn, targs) := collectSpineRev st2.arena wtb
              let np := indCe.numParams.toNat
              let nf := indCe.numFields.toNat
              if !isConstTag (st2.arena.exprTag tfn) || st2.arena.exprArg0 tfn != tcid ||
                  targs.size != np then
                (st2, triFalse)
              else
                match levelSlicesEquivExpr st2 fuel fa tfn with
                | (st3, lvOk) =>
                  if !lvOk then (st3, triFalse)
                  else
                    match isDefEqArgs fuel env st3 depth argsA targs nf 0 with
                    | (st4, argR) =>
                      if argR == triTrue then
                        let (d0, st4b) := st4.takeArena
                        let (d1, fsA, psB) := mkEtaFieldPairsLoop argsA tcid b nf nf 0 d0
                          (emptyU32 nf) (emptyU32 nf)
                        isDefEqArgs fuel env (st4b.withArena d1) depth fsA psB 0 0
                      else (st4, argR)
termination_by structural fuel => fuel

/-- Helper for `isDefEqLazyStep`: single-side unfold (`modeDepth = depth * 4 + mode`, where
`mode` bit 0 = `rightSide`, bit 1 = `tryOther`). Keeps arity `≤ 8` like all other mutual defs. -/
def lazyUnfoldOne : Nat → EnvX → CheckState → Nat → ExprId → ExprId → ConstEntry → ExprId →
    LazyStepRes
  | 0, _, st, _, _, _, _, _ => .stop st triErr
  | fuel + 1, env, st, modeDepth, uE, fnU, ceU, otherE =>
    let mode := modeDepth &&& 3
    let depth := modeDepth >>> 2
    let rightSide := (mode &&& 1) != 0
    let tryOther := (mode &&& 2) != 0
    let d := st.arena
    if tryOther && env.hasStr && d.exprTag otherE == etagStrLit && d.exprTag uE == etagApp &&
        d.exprArg0 fnU == cidStringOfList && d.constNumLvls fnU == 0 then
      let (d0, stb) := st.takeArena
      let (d1, o2) := strLitToCtor d0 otherE
      let a' := if rightSide then o2 else uE
      let b' := if rightSide then uE else o2
      match isDefEqQuick fuel env (stb.withArena d1) depth a' b' with
      | (st2, q) => if q == triCont then .cont st2 a' b' else .stop st2 q
    else if tryOther && headIsProj d otherE then
      match whnfCore fuel env false true st depth otherE with
      | (st1, o2) =>
        if o2 == notFound32 then .stop st1 triErr
        else if o2 != otherE then
          let a' := if rightSide then o2 else uE
          let b' := if rightSide then uE else o2
          match isDefEqQuick fuel env st1 depth a' b' with
          | (st2, q) => if q == triCont then .cont st2 a' b' else .stop st2 q
        else
          lazyUnfoldOne fuel env st1 ((depth <<< 2) ||| (mode &&& 1)) uE fnU ceU otherE
    else
      match unfoldDeltaBetaWith fuel st uE fnU ceU with
      | (st1, u2) =>
        match whnfCore fuel env true true st1 depth u2 with
        | (st2, u3) =>
          if u3 == notFound32 then .stop st2 triErr
          else
            let a' := if rightSide then otherE else u3
            let b' := if rightSide then u3 else otherE
            match isDefEqQuick fuel env st2 depth a' b' with
            | (st3, q) => if q == triCont then .cont st3 a' b' else .stop st3 q
termination_by structural fuel => fuel

def lazyUnfoldBoth : Nat → EnvX → CheckState → Nat → UInt64 → ConstEntry → UInt64 → ConstEntry →
    LazyStepRes
  | 0, _, st, _, _, _, _, _ => .stop st triErr
  | fuel + 1, env, st, depth, aFnA, ceA, bFnB, ceB =>
    let a := (aFnA >>> (32 : UInt64)).toUInt32
    let fnA := aFnA.toUInt32
    let b := (bFnB >>> (32 : UInt64)).toUInt32
    let fnB := bFnB.toUInt32
    match unfoldDeltaBetaWith fuel st a fnA ceA with
    | (s1, a2) =>
      match unfoldDeltaBetaWith fuel s1 b fnB ceB with
      | (s2, b2) =>
        match whnfCore fuel env true true s2 depth a2 with
        | (s3, a3) =>
          if a3 == notFound32 then .stop s3 triErr
          else
            match whnfCore fuel env true true s3 depth b2 with
            | (s4, b3) =>
              if b3 == notFound32 then .stop s4 triErr
              else
                match isDefEqQuick fuel env s4 depth a3 b3 with
                | (s5, q) =>
                  if q == triCont then .cont s5 a3 b3 else .stop s5 q
termination_by structural fuel => fuel

def isDefEqLazySameHead : Nat → EnvX → CheckState → Nat → UInt64 → UInt64 → LazyStepRes
  | 0, _, st, _, _, _ => .stop st triErr
  | fuel + 1, env, st, depth, aFnA, bFnB =>
    let a := (aFnA >>> (32 : UInt64)).toUInt32
    let fnA := aFnA.toUInt32
    let b := (bFnB >>> (32 : UInt64)).toUInt32
    let fnB := bFnB.toUInt32
    let d := st.arena
    if a == fnA && b == fnB then
      match levelSlicesEquivExpr st fuel fnA fnB with
      | (s1, lvOk) =>
        if lvOk then .stop s1 triTrue
        else isDefEqLazyStep fuel env false s1 depth a b
    else if d.exprTag a == etagApp && d.exprTag b == etagApp then
      let (fa, argsA) := collectSpineRev d a
      let (fb, argsB) := collectSpineRev d b
      if argsA.size == argsB.size then
        match levelSlicesEquivExpr st fuel fa fb with
        | (s1, lvOk) =>
          if lvOk then
            match isDefEqArgs fuel env s1 depth argsA argsB 0 0 with
            | (s2, argR) =>
              if argR != triFalse then .stop s2 argR
              else isDefEqLazyStep fuel env false s2 depth a b
          else isDefEqLazyStep fuel env false s1 depth a b
      else isDefEqLazyStep fuel env false st depth a b
    else isDefEqLazyStep fuel env false st depth a b
termination_by structural fuel => fuel

/-- Single lazy-delta step (`classifyLazyDelta` + `strOfListExpand` + `tryUnfoldProjApp` +
fused `unfoldDeltaBetaWith` + single-side cheap `whnfCore` with `whnfCoreC` enabled +
`isDefEqQuick`), shared by `isDefEqLazyLoop` and `isDefEqLazyProjLoop`. -/
def isDefEqLazyStep : Nat → EnvX → Bool → CheckState → Nat → ExprId → ExprId → LazyStepRes
  | 0, _, _, st, _, _, _ => .stop st triErr
  | fuel + 1, env, trySameHead, st, depth, a, b =>
    let d := st.arena
    match findUnfoldInfo env d a with
    | .hit fnA ceA =>
      match findUnfoldInfo env d b with
      | .hit fnB ceB =>
        let ka := ceA.hintKind
        let ha := ceA.hintHeight
        let kb := ceB.hintKind
        let hb := ceB.hintHeight
        if hintLt kb hb ka ha then
          lazyUnfoldOne fuel env st (depth <<< 2) a fnA ceA b
        else if hintLt ka ha kb hb then
          lazyUnfoldOne fuel env st ((depth <<< 2) ||| 1) b fnB ceB a
        else if trySameHead && sameRegularHint ka ha kb hb && d.exprArg0 fnA == d.exprArg0 fnB then
          isDefEqLazySameHead fuel env st depth (packPair32 a fnA) (packPair32 b fnB)
        else
          lazyUnfoldBoth fuel env st depth (packPair32 a fnA) ceA (packPair32 b fnB) ceB
      | .miss _ => lazyUnfoldOne fuel env st ((depth <<< 2) ||| 2) a fnA ceA b
    | .miss _ =>
      match findUnfoldInfo env d b with
      | .hit fnB ceB => lazyUnfoldOne fuel env st ((depth <<< 2) ||| 3) b fnB ceB a
      | .miss _ => .stop st triCont
termination_by structural fuel => fuel

/-- Symmetric Nat/String literal vs constructor stuck comparison. -/
def isDefEqStuckLit : Nat → EnvX → CheckState → Nat → ExprId → ExprId →
    CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, litE, otherE =>
    let d := st.arena
    let tLit := d.exprTag litE
    let tOth := d.exprTag otherE
    if tLit == etagNatLit then
      let n := d.natAt (d.exprArg0 litE).toNat
      if tOth == etagConst then
        if d.exprArg0 otherE == cidNatZero && sliceLen (d.exprArg1 otherE) == 0 then
          (st, if n == 0 then triTrue else triFalse)
        else stuckIrrel fuel env st depth litE otherE
      else if tOth == etagApp then
        if n != 0 then
          let f := d.exprArg0 otherE
          let x := d.exprArg1 otherE
          if d.exprTag f == etagConst && d.exprArg0 f == cidNatSucc && sliceLen (d.exprArg1 f) == 0 then
            let (d0, stb) := st.takeArena
            let (d1, litPred) := d0.mkNatLit (n - 1)
            isDefEqCore fuel env (stb.withArena d1) depth litPred x
          else stuckIrrel fuel env st depth litE otherE
        else stuckIrrel fuel env st depth litE otherE
      else stuckIrrel fuel env st depth litE otherE
    else
      -- String literal vs `String.ofList x` (`tryStringLitExpansion`, Core.lean:1769)
      let f := d.exprArg0 otherE
      if d.exprTag f == etagConst && d.exprArg0 f == cidStringOfList && sliceLen (d.exprArg1 f) == 0 then
        let (d0, stb) := st.takeArena
        let (d1, sa) := strLitToCtor d0 litE
        isDefEqCore fuel env (stb.withArena d1) depth sa otherE
      else stuckIrrel fuel env st depth litE otherE
termination_by structural fuel => fuel

def isDefEqStuckAppHead : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, fa, fb =>
    if fa == fb then (st, triTrue)
    else
      let d := st.arena
      let tfa := d.exprTag fa
      let tfb := d.exprTag fb
      if tfa == etagFVar then
        if tfb == etagFVar then
          (st, if d.exprArg0 fa == d.exprArg0 fb then triTrue else triFalse)
        else isDefEqCore fuel env st depth fa fb
      else if isConstTag tfa then
        if isConstTag tfb then
          if d.exprArg0 fa == d.exprArg0 fb then
            match levelSlicesEquivExpr st fuel fa fb with
            | (s1, lvOk) => (s1, if lvOk then triTrue else triFalse)
          else (st, triFalse)
        else isDefEqCore fuel env st depth fa fb
      else if tfa == etagProj then
        if tfb == etagProj then
          let exA := (d.exprArg1 fa).toNat
          let exB := (d.exprArg1 fb).toNat
          if d.exprArg0 fa == d.exprArg0 fb && d.extra0At exA == d.extra0At exB then
            isDefEqCore fuel env st depth (d.extra1At exA) (d.extra1At exB)
          else (st, triFalse)
        else isDefEqCore fuel env st depth fa fb
      else isDefEqCore fuel env st depth fa fb
termination_by structural fuel => fuel

def isDefEqStuckAppMatch : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, wa, wb =>
    let d := st.arena
    let (fa, argsA) := collectSpineRev d wa
    let (fb, argsB) := collectSpineRev d wb
    if argsA.size != argsB.size then stuckIrrel fuel env st depth wa wb
    else
      match isDefEqStuckAppHead fuel env st depth fa fb with
      | (st1, headOk) =>
        if headOk == triTrue then
          match isDefEqArgs fuel env st1 depth argsA argsB 0 0 with
          | (st2, argR) =>
            if argR == triFalse then stuckIrrel fuel env st2 depth wa wb
            else (st2, argR)
        else if headOk == triErr then (st1, triErr)
        else stuckIrrel fuel env st1 depth wa wb
termination_by structural fuel => fuel

/-- App/App stuck spine congruence with `stuckIrrel` fallback. -/
def isDefEqStuckApp : Nat → EnvX → CheckState → Nat → ExprId → ExprId →
    CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, wa, wb =>
    let d := st.arena
    let fa0 := getAppFn d wa
    let fb0 := getAppFn d wb
    let tfa := d.exprTag fa0
    let tfb := d.exprTag fb0
    if isConstTag tfa && isConstTag tfb && d.exprArg0 fa0 != d.exprArg0 fb0 then
      stuckIrrel fuel env st depth wa wb
    else if tfa == etagFVar && tfb == etagFVar && d.exprArg0 fa0 != d.exprArg0 fb0 then
      stuckIrrel fuel env st depth wa wb
    else isDefEqStuckAppMatch fuel env st depth wa wb
termination_by structural fuel => fuel

/-- Symmetric one-sided lambda-η check (`lamE =?= otherE`), falling back to `stuckIrrel`. -/
def isDefEqStuckLamEta : Nat → EnvX → CheckState → Nat → ExprId → ExprId →
    CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, lamE, otherE =>
    match inferType fuel env true st depth otherE with
    | (s1, gTy) =>
      if gTy == notFound32 then stuckIrrel fuel env s1 depth lamE otherE
      else
        match whnfAux fuel env true s1 depth gTy with
        | (s2, gTyW) =>
          if gTyW == notFound32 then (s2, triErr)
          else if s2.arena.exprTag gTyW == etagForallE then
            let ty := s2.arena.exprArg0 lamE
            match isDefEqCore fuel env s2 depth (s2.arena.exprArg0 gTyW) ty with
            | (s3, domR) =>
              if domR == triTrue then
                let fvl := UInt32.ofNat depth
                let bodyL := s3.arena.exprArg1 lamE
                let (d0, s3b) := s3.takeArena
                let (d1, fv) := d0.mkFVar fvl ty
                let (d2, bOpen) := inst1Closed d1 fuel bodyL fv
                let (d3, gApp) := d2.mkApp otherE fv
                match isDefEqCore fuel env (s3b.withArena d3) (depth + 1) bOpen gApp with
                | (s4, bodyR) =>
                  if bodyR == triFalse then stuckIrrel fuel env s4 depth lamE otherE
                  else (s4, bodyR)
              else if domR == triErr then (s3, triErr)
              else stuckIrrel fuel env s3 depth lamE otherE
          else stuckIrrel fuel env s2 depth lamE otherE
termination_by structural fuel => fuel

/-- Stuck-term comparison (`Core.lean:1739-1858`): neither head is unfoldable. -/
def isDefEqStuck : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × UInt8
  | 0, _, st, _, _, _ => (st, triErr)
  | fuel + 1, env, st, depth, wa, wb =>
    let d := st.arena
    let ta0 := d.exprTag wa
    let tb0 := d.exprTag wb
    let ta := if ta0 == etagConst1 then etagConst else ta0
    let tb := if tb0 == etagConst1 then etagConst else tb0
    if ta == tb then
      if ta == etagApp then
        isDefEqStuckApp fuel env st depth wa wb
      else if ta == etagConst then
        if d.exprArg0 wa == d.exprArg0 wb then
          match levelSlicesEquivExpr st fuel wa wb with
          | (st1, lvOk) =>
            if lvOk then (st1, triTrue)
            else stuckIrrel fuel env st1 depth wa wb
        else stuckIrrel fuel env st depth wa wb
      else if ta == etagFVar then
        if d.exprArg0 wa == d.exprArg0 wb then (st, triTrue)
        else stuckIrrel fuel env st depth wa wb
      else if ta == etagProj then
        let exA := (d.exprArg1 wa).toNat
        let exB := (d.exprArg1 wb).toNat
        if d.exprArg0 wa == d.exprArg0 wb && d.extra0At exA == d.extra0At exB then
          match isDefEqCore fuel env st depth (d.extra1At exA) (d.extra1At exB) with
          | (st1, subR) =>
            if subR == triFalse then stuckIrrel fuel env st1 depth wa wb
            else (st1, subR)
        else stuckIrrel fuel env st depth wa wb
      else stuckIrrel fuel env st depth wa wb
    else if ta == etagNatLit then
      if env.hasNat then isDefEqStuckLit fuel env st depth wa wb
      else stuckIrrel fuel env st depth wa wb
    else if tb == etagNatLit then
      if env.hasNat then isDefEqStuckLit fuel env st depth wb wa
      else stuckIrrel fuel env st depth wa wb
    else if ta == etagStrLit then
      if env.hasStr && tb == etagApp then isDefEqStuckLit fuel env st depth wa wb
      else stuckIrrel fuel env st depth wa wb
    else if tb == etagStrLit then
      if env.hasStr && ta == etagApp then isDefEqStuckLit fuel env st depth wb wa
      else stuckIrrel fuel env st depth wa wb
    else if ta == etagLam then
      isDefEqStuckLamEta fuel env st depth wa wb
    else if tb == etagLam then
      isDefEqStuckLamEta fuel env st depth wb wa
    else
      stuckIrrel fuel env st depth wa wb
termination_by structural fuel => fuel

end

@[inline] def whnf (fuel : Nat) (env : EnvX) (st : CheckState) (depth : Nat) (e : ExprId) :
    CheckState × Option ExprId :=
  let (st1, r) := whnfAux fuel env true st depth e
  (st1, if r != notFound32 then some r else none)

@[inline] def ensureSort (fuel : Nat) (env : EnvX) (st : CheckState) (depth : Nat) (e : ExprId) :
    CheckState × Option LevelId :=
  let (st1, w) := whnfAux fuel env true st depth e
  let u := asSortRaw st1.arena w
  (st1, if u != notFound32 then some u else none)

@[inline] def isDefEq (fuel : Nat) (env : EnvX) (st : CheckState) (depth : Nat) (a b : ExprId) :
    CheckState × Option Bool :=
  let (st1, r) := isDefEqCore fuel env st depth a b
  (st1, if r == triTrue then some true else if r == triFalse then some false else none)

/-! ## Single-Declaration Verification -/

@[inline] def isClosedExpr (d : DualArena) (e : ExprId) : Bool :=
  (d.exprMeta e &&& (0xFFFFFFFFFF : UInt64)) == 0

def checkConstValue (env : EnvX) (fuel : Nat) (st2 : CheckState) (tyId valId : ExprId) :
    CheckState × Bool :=
  if !isClosedExpr st2.arena valId then (st2, false)
  else
    let (st3, vty) := inferType fuel env false st2 0 valId
    if vty == notFound32 then (st3, false)
    else
      let (st4, eqR) := isDefEqCore fuel env st3 0 vty tyId
      (st4, eqR == triTrue)

/-- Check one `ConstEntry` against immutable `env`, threading a chunk-wide `CheckState`. -/
def checkConstEntryWithState (env : EnvX) (fuel : Nat) (st0 : CheckState) (ce : ConstEntry) :
    CheckState × Bool :=
  let tyId := ce.typeId ||| (0 : UInt32)
  let valId := ce.valueId ||| (0 : UInt32)
  if !isClosedExpr st0.arena tyId then (st0, false)
  else
    let (st1, sty) := inferType fuel env false st0 0 tyId
    if sty == notFound32 then (st1, false)
    else
      let (st2, wSty) := whnfAux fuel env true st1 0 sty
      let tySort := asSortRaw st2.arena wSty
      if tySort == notFound32 then (st2, false)
      else if tagInMask ce.kind maskNoValKind then (st2, true)
      else if tagInMask ce.kind maskValKind then
        if ce.kind == ckindThm then
          if levelIsAlwaysZero st2.arena fuel tySort then checkConstValue env fuel st2 tyId valId
          else (st2, false)
        else checkConstValue env fuel st2 tyId valId
      else (st2, false)

/-- Check one decoded declaration against immutable `env`, threading a chunk-wide
`CheckState` so shared subterms, types, WHNFs, and `isDefEq` verdicts are reused across
declarations in the same batch without re-initializing hash tables per decl. -/
@[inline] def checkDeclWithState (env : EnvX) (fuel : Nat) (st0 : CheckState) (decl : DecodedDecl) :
    CheckState × Bool :=
  checkConstEntryWithState env fuel st0 decl.entry

/-- Check one decoded declaration against immutable `env` inside thread-local `d`.
Returns `true` iff the declaration's type is a valid Sort (Prop for theorems) and
its definition/theorem/opaque value has a type definitionally equal to its declared type. -/
def checkDeclX (env : EnvX) (fuel : Nat) (d : DualArena) (decl : DecodedDecl) : Bool :=
  (checkDeclWithState env fuel (CheckState.ofDual d) decl).2

/-! ## Phase-A & Phase-B Batch Root Entrypoints (C / pthread Harness ABI) -/

def addBatchLoop : Nat → WordReader → EnvX → EnvX
  | 0, r, env => if r.remaining == 0 then env else EnvX.empty 0
  | n + 1, r, env =>
    match decodeEnvDecl r env with
    | none => EnvX.empty 0
    | some (r1, env1, decl) =>
      let env2 := env1.setConst decl.cid decl.entry
      addBatchLoop n r1 env2

/-- **Exported Root 1 (`cx_x86EnvEmpty.placed`)**: allocate an empty Phase-A `EnvX`. -/
def x86EnvEmpty (capHint : Nat) : EnvX :=
  EnvX.empty capHint

/-- **Exported Root 2 (`cx_x86EnvAddBatch.placed`)**: decode an `IXK1` chunk buffer
(`words : Array Nat` carrying 32-bit LE words, `byteLen : Nat`) and install all declarations into `env`.
Fails closed (returns `EnvX.empty 0`) on bad magic, truncated header, malformed/OOB records, or trailing bytes. -/
def x86EnvAddBatch (env : EnvX) (words : Array Nat) (byteLen : Nat) : EnvX :=
  let r0 : WordReader := WordReader.ofWords words byteLen
  match r0.readU32 with
  | none => EnvX.empty 0
  | some (magic, r1) =>
    if magic != ixk1Magic then EnvX.empty 0
    else
      match r1.readU32 with
      | none => EnvX.empty 0
      | some (count, r2) =>
        if !Nat.ble (count.toNat * 47) r2.remaining then EnvX.empty 0
        else addBatchLoop count.toNat r2 env

@[inline] def CheckState.shouldReset (st : CheckState) : Bool :=
  Nat.blt 524288 st.arena.locExprs.size ||
  Nat.blt 131072 st.caches.whnfCoreC.len.toNat ||
  Nat.blt 131072 st.caches.whnfC.len.toNat ||
  Nat.blt 131072 st.caches.inferC.len.toNat ||
  Nat.blt 131072 st.caches.inferIOC.len.toNat ||
  Nat.blt 131072 st.caches.defeqC.len.toNat

def checkBatchLoop (env : EnvX) (fuel : Nat) : Nat → WordReader → CheckState → Nat → Nat
  | 0, r, _, okCount => if r.remaining == 0 then okCount else 0
  | n + 1, r, st, okCount =>
    let st0 := if st.shouldReset then CheckState.ofEnv env else st
    let (d0, st0b) := st0.takeArena
    match decodeLocalDeclFlat r d0 with
    | .err _ => 0
    | .ok r1 d1 decl =>
      let (st1, ok) := checkDeclWithState env fuel (st0b.withArena d1) decl
      if ok then checkBatchLoop env fuel n r1 st1 (okCount + 1)
      else 0

def checkCidBatchLoop (env : EnvX) (fuel : Nat) : Nat → WordReader → CheckState → Nat → Nat
  | 0, r, _, okCount => if r.remaining == 0 then okCount else 0
  | n + 1, r, st, okCount =>
    let st0 := if st.shouldReset then CheckState.ofEnv env else st
    match r.readU32 with
    | none => 0
    | some (cid, r1) =>
      match env.find? cid with
      | none => 0
      | some ce =>
        let (st1, ok) := checkConstEntryWithState env fuel st0 ce
        if ok then checkCidBatchLoop env fuel n r1 st1 (okCount + 1)
        else 0

/-- **Exported Root 3 (`cx_x86CheckBatch.placed`)**: check every declaration in an
`IXK1` or `IXKR` (`cid`-list) chunk buffer against read-only immortalized `env` using
a chunk-wide thread-local `DualArena` + packed open-addressed `Array` memo caches.
Returns the exact count of accepted declarations (`> 0`), or `0` if any fails or trailing bytes exist. -/
def x86CheckBatch (env : EnvX) (words : Array Nat) (byteLen : Nat) (fuel : Nat) : Nat :=
  let env := hideEnvLoop 0 env
  let r0 : WordReader := WordReader.ofWords words byteLen
  match r0.readU32 with
  | none => 0
  | some (magic, r1) =>
    if magic == ixkRangeMagic then
      match r1.readU32 with
      | none => 0
      | some (count, r2) =>
        if !Nat.ble (count.toNat * 4) r2.remaining then 0
        else checkCidBatchLoop env fuel count.toNat r2 (CheckState.ofEnv env) 0
    else if magic == ixk1Magic then
      match r1.readU32 with
      | none => 0
      | some (count, r2) =>
        if !Nat.ble (count.toNat * 47) r2.remaining then 0
        else checkBatchLoop env fuel count.toNat r2 (CheckState.ofEnv env) 0
    else 0

/-! ## Built-in Test Fixtures & Micro-Benchmarks (`x86SelfTest`) -/

/-- Install minimal `Nat`, `Bool`, `Eq`, and `False` basis signatures into an `EnvX`
in three separate recursive-barrier helpers (prevents `Anf.Inline` copy-budget blowup). -/
def mkBasisEnvNatBool : Nat → EnvX → EnvX
  | 0, e => e
  | k + 1, e0 =>
    if k != 0 then mkBasisEnvNatBool k e0
    else
      let (e1, l0) := e0.mkLvlZero
      let (e2, l1) := e1.mkLvlSucc l0
      let (e3, prop) := e2.mkSort l0
      let (e4, type0) := e3.mkSort l1
      let (e5, natTy) := e4.mkConst0 cidNat
      let (e6, natSuccTy) := e5.mkForallE natTy natTy
      let (e7, boolTy) := e6.mkConst0 cidBool
      let e8 := e7.setConst cidNat { emptyConstEntry with kind := ckindInd, typeId := type0 }
      let e9 := e8.setConst cidNatZero { emptyConstEntry with kind := ckindCtor, typeId := natTy }
      let e10 := e9.setConst cidNatSucc { emptyConstEntry with kind := ckindCtor, typeId := natSuccTy }
      let e11 := e10.setConst cidBool { emptyConstEntry with kind := ckindInd, typeId := type0 }
      let e12 := e11.setConst cidBoolFalse { emptyConstEntry with kind := ckindCtor, typeId := boolTy }
      let e13 := e12.setConst cidBoolTrue { emptyConstEntry with kind := ckindCtor, typeId := boolTy }
      e13.setConst cidFalse { emptyConstEntry with kind := ckindInd, typeId := prop }

def mkBasisEnvEq : Nat → EnvX → EnvX
  | 0, e => e
  | k + 1, e0 =>
    if k != 0 then mkBasisEnvEq k e0
    else
      let (e1, l0) := e0.mkLvlZero
      let (e2, lu) := e1.mkLvlParam 0
      let (e3, prop) := e2.mkSort l0
      let (e4, sortU) := e3.mkSort lu
      let (e5, bv0) := e4.mkBVar 0
      let (e6, bv1) := e5.mkBVar 1
      -- Eq.{u} : ∀ (α : Sort u), α → α → Prop
      let (e7, eqPi2) := e6.mkForallE bv1 prop
      let (e8, eqPi1) := e7.mkForallE bv0 eqPi2
      let (e9, eqTy) := e8.mkForallE sortU eqPi1
      -- Eq.refl.{u} : ∀ (α : Sort u) (a : α), Eq.{u} α a a
      let (e10, eqHead) := e9.mkConst1 cidEq lu
      let (e11, eqA1) := e10.mkApp eqHead bv1
      let (e12, eqA2) := e11.mkApp eqA1 bv0
      let (e13, eqA3) := e12.mkApp eqA2 bv0
      let (e14, reflPi1) := e13.mkForallE bv0 eqA3
      let (e15, reflTy) := e14.mkForallE sortU reflPi1
      let e16 := e15.setConst cidEq { emptyConstEntry with kind := ckindInd, numLvls := 1, typeId := eqTy }
      e16.setConst cidEqRefl { emptyConstEntry with kind := ckindCtor, numLvls := 1, typeId := reflTy }

def mkBasisEnvNatOps : Nat → EnvX → EnvX
  | 0, e => e
  | k + 1, e0 =>
    if k != 0 then mkBasisEnvNatOps k e0
    else
      let (e1, natTy) := e0.mkConst0 cidNat
      let (e2, boolTy) := e1.mkConst0 cidBool
      let (e3, natSuccTy) := e2.mkForallE natTy natTy
      let (e4, natBinTy) := e3.mkForallE natTy natSuccTy
      let (e5, natBool2) := e4.mkForallE natTy boolTy
      let (e6, natCmpTy) := e5.mkForallE natTy natBool2
      let e7 := e6.setConst cidNatAdd { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
      let e8 := e7.setConst cidNatSub { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
      let e9 := e8.setConst cidNatMul { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
      let e10 := e9.setConst cidNatPow { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
      let e11 := e10.setConst cidNatBeq { emptyConstEntry with kind := ckindAxiom, typeId := natCmpTy }
      e11.setConst cidNatBle { emptyConstEntry with kind := ckindAxiom, typeId := natCmpTy }

def mkBasisEnv : EnvX :=
  mkBasisEnvNatOps 1 (mkBasisEnvEq 1 (mkBasisEnvNatBool 1 (EnvX.empty 128)))

/-- Check polymorphic identity `id.{u} : ∀ (α : Sort (u + 1)), α → α` (valid or bad). -/
def runPolyIdCase (env : EnvX) (valid : Bool) : Bool :=
  let d0 := DualArena.ofEnv env
  let (d1, lu) := d0.mkLvlParam 0
  let (d2, lu1) := d1.mkLvlSucc lu
  let (d3, sortU1) := d2.mkSort lu1
  let (d4, bv0) := d3.mkBVar 0
  let (d5, bv1) := d4.mkBVar 1
  let (d6, piInner) := d5.mkForallE bv0 bv1
  let (d7, ty) := d6.mkForallE sortU1 piInner
  let (d8, lamInner) := d7.mkLam bv0 (if valid then bv0 else bv1)
  let (d9, val) := d8.mkLam sortU1 lamInner
  let decl : DecodedDecl :=
    { cid := cidFirstUser
      entry := { emptyConstEntry with
        kind := ckindDefn, numLvls := 1, typeId := ty, valueId := val
        hintKind := hintRegular, hintHeight := 1 } }
  checkDeclX env 256 d9 decl

/-- Check `False → False` (valid) or `False` proved by `Prop` (invalid). -/
def runFalseCase (env : EnvX) (valid : Bool) : Bool :=
  let d0 := DualArena.ofEnv env
  let (d1, l0) := d0.mkLvlZero
  let (d2, prop) := d1.mkSort l0
  let (d3, falseC) := d2.mkConst0 cidFalse
  let (d4, bv0) := d3.mkBVar 0
  let (d6, ty, val) :=
    if valid then
      let (da, t) := d4.mkForallE falseC falseC
      let (db, v) := da.mkLam falseC bv0
      (db, t, v)
    else (d4, falseC, prop)
  let decl : DecodedDecl :=
    { cid := cidFirstUser + 1
      entry := { emptyConstEntry with kind := ckindThm, typeId := ty, valueId := val } }
  checkDeclX env 256 d6 decl

/-- Check arbitrary-precision `Nat ≥ 2^63` definitional equality:
`Eq.refl Nat ((2^100 + 42) - 42) : Eq Nat ((2^100 + 42) - 42) (2^100)`.
Under `--rc on --opt` without `--nat-cells` this aborts with `natOverflow`; under
`--nat-cells` (`IxCC.BigNat`) it reduces and checks cleanly! -/
def runBigNatCase (env : EnvX) : Bool :=
  let d0 := DualArena.ofEnv env
  let (d1, l0) := d0.mkLvlZero
  let (d2, l1) := d1.mkLvlSucc l0
  let (d3, natC) := d2.mkConst0 cidNat
  let (d4, eqC) := d3.mkConst1 cidEq l1
  let (d5, reflC) := d4.mkConst1 cidEqRefl l1
  let (d6, addC) := d5.mkConst0 cidNatAdd
  let (d7, subC) := d6.mkConst0 cidNatSub
  -- Compute 2^100 at runtime (avoids big literal in source)
  let big : Nat := (1 : Nat) <<< 100
  let (d8, litBig) := d7.mkNatLit big
  let (d9, lit42) := d8.mkNatLit 42
  -- lhs = Nat.sub (Nat.add 2^100 42) 42
  let (d10, a1) := d9.mkApp addC litBig
  let (d11, a2) := d10.mkApp a1 lit42
  let (d12, s1) := d11.mkApp subC a2
  let (d13, lhs) := d12.mkApp s1 lit42
  -- ty = Eq.{1} Nat lhs 2^100
  let (d14, e1) := d13.mkApp eqC natC
  let (d15, e2) := d14.mkApp e1 lhs
  let (d16, ty) := d15.mkApp e2 litBig
  -- val = Eq.refl.{1} Nat 2^100
  let (d17, r1) := d16.mkApp reflC natC
  let (d18, val) := d17.mkApp r1 litBig
  let decl : DecodedDecl :=
    { cid := cidFirstUser + 2
      entry := { emptyConstEntry with kind := ckindThm, typeId := ty, valueId := val } }
  checkDeclX env 512 d18 decl

/-- Build a shared-DAG chain of depth `n` (tree size `2^n`, DAG size `O(n)`):
`let f0 := fun x : Nat => x; let f1 := fun x => f0 (f0 x); ...; Eq.refl Nat (fn 0)`
proving `fn 0 = 0`. Uncached kernels blow up exponentially (`2^n`); our arena +
`Array`-cached `whnfC`/`inferC`/`defeqC` checks `n = 30` (`2^30` tree!) in microseconds! -/
def buildDagChainLoop (natC bv0 : ExprId) :
    Nat → DualArena → ExprId → ExprId → DualArena × ExprId
  | 0, d, _, body => (d, body)
  | k + 1, d, natFnTy, body =>
    -- let f : Nat → Nat := fun x : Nat => prev (prev x) in body
    -- inside `val`, `bvar 1` is `prev`, `bvar 0` is `x`
    let p1 := d.mkBVar 1
    let p2 := p1.1.mkApp p1.2 bv0
    let p3 := p2.1.mkApp p1.2 p2.2
    let p4 := p3.1.mkLam natC p3.2
    let p5 := p4.1.mkLetE natFnTy p4.2 body
    buildDagChainLoop natC bv0 k p5.1 natFnTy p5.2

def runDagStressCase (env : EnvX) (depth : Nat) : Bool :=
  let d0 := DualArena.ofEnv env
  let (d1, natC) := d0.mkConst0 cidNat
  let (d2, bv0) := d1.mkBVar 0
  let (d3, natFnTy) := d2.mkForallE natC natC
  let (d4, idFn) := d3.mkLam natC bv0
  let (d5, zeroLit) := d4.mkNatLit 0
  -- Base body: `bvar 0` applied to `0` (evaluates `f_depth 0`)
  let (d6, appTop) := d5.mkApp bv0 zeroLit
  -- Wrap `depth` doubling lets, then outermost `let f0 := idFn`
  let (d7, chainInner) := buildDagChainLoop natC bv0 depth d6 natFnTy appTop
  let (d8, fullTerm) := d7.mkLetE natFnTy idFn chainInner
  let decl : DecodedDecl :=
    { cid := cidFirstUser + 3
      entry := { emptyConstEntry with
        kind := ckindDefn, typeId := natC, valueId := fullTerm
        hintKind := hintRegular, hintHeight := 1 } }
  checkDeclX env 4096 d8 decl

/-- Build a minimal `IXK1` wire buffer encoding `polyId.{u}` and round-trip it
through `packBytesToU32` → `x86CheckBatch`! -/
def encodePolyIdIxk1Step (valid : Bool) : Nat → Array UInt8 → Array UInt8
  | 0, b => b
  | 1, b14 =>
    let b15 := pushU32 b14 7
    let b16 := pushU32 (pushU8 b15 etagSort) 1
    let b17 := pushU32 (pushU8 b16 etagBVar) 0
    let b18 := pushU32 (pushU8 b17 etagBVar) 1
    let b19 := pushU16 (pushU32 (pushU32 (pushU8 b18 etagForallE) 1) 2) 0
    let b20 := pushU16 (pushU32 (pushU32 (pushU8 b19 etagForallE) 0) 3) 0
    let retIdx : UInt32 := if valid then 1 else 2
    let b21 := pushU16 (pushU32 (pushU32 (pushU8 b20 etagLam) 1) retIdx) 0
    let b22 := pushU16 (pushU32 (pushU32 (pushU8 b21 etagLam) 0) 5) 0
    let b23 := pushU32 b22 4
    let b24 := pushU32 b23 6
    encodePolyIdIxk1Step valid 0 (pushU32 b24 0)
  | _ + 2, b0 =>
    let b1 := pushU32 b0 ixk1Magic
    let b2 := pushU32 b1 1
    let b3 := pushU8 b2 ckindDefn
    let b4 := pushU32 b3 cidFirstUser
    let b5 := pushU32 b4 1
    let b6 := pushU8 b5 hintRegular
    let b7 := pushU32 b6 1
    let b8 := pushU32 b7 0
    let b9 := pushU32 b8 0
    let b10 := pushU32 b9 0
    let b11 := pushU8 b10 0
    let b12 := pushU32 b11 2
    let b13 := pushU32 (pushU32 (pushU8 b12 ltagParam) 0) 0
    let b14 := pushU32 (pushU32 (pushU8 b13 ltagSucc) 0) 0
    encodePolyIdIxk1Step valid 1 b14

def encodePolyIdIxk1 (valid : Bool) : Array UInt8 :=
  encodePolyIdIxk1Step valid 2 (envEmptyU8 139)

def runWireRoundTrip (env : EnvX) : Bool :=
  let okBytes := encodePolyIdIxk1 true
  let okWords := packBytesToU32 okBytes
  let badBytes := encodePolyIdIxk1 false
  let badWords := packBytesToU32 badBytes
  x86CheckBatch env okWords okBytes.size 256 == 1 &&
  x86CheckBatch env badWords badBytes.size 256 == 0

def testHcCollision : Nat → EnvX → Bool
  | 0, _ => false
  | k + 1, env =>
    if k != 0 then testHcCollision k env
    else
      let d0 := DualArena.ofEnv env
      let (d1, b0) := d0.mkBVar 0x000FFFFF
      let (d2, b1) := d1.mkBVar 0x200FFFFF
      let (d3, b2) := d2.mkBVar 0x000FFFFF
      let (d4, l0) := d3.mkLvlParam 0x00000001
      let (d5, l1) := d4.mkLvlParam 0x20000001
      let (d6, natC) := d5.mkConst0 cidNat
      let (d7, f0) := d6.mkFVar 0x00000001 natC
      let (d8, f1) := d7.mkFVar 0x20000001 natC
      let (e1, eb0) := env.mkBVar 0x000FFFFF
      let (e2, eb1) := e1.mkBVar 0x200FFFFF
      let (e3, el0) := e2.mkLvlParam 0x00000001
      let (e4, el1) := e3.mkLvlParam 0x20000001
      -- Synthetic pre-poisoned hc probe checks on LevelArena.internRaw and EnvX.mkExprDirect
      let la0 := LevelArena.empty 16
      let la1 : LevelArena := { la0 with hc := la0.hc.insert (packTagPair32 ltagParam 1 0) 0 }
      let (la2, liHit) := la1.internRaw 0 ltagParam 1 0 lflagHasParam
      let eP0 := e4.mkExprDirect etagSort 0 0 0 false |>.1
      let sortId := e4.exprs.totalSize
      let eP1 : EnvX := { eP0 with envHc := eP0.envHc.insert (packTagPair32 etagBVar 7 0) sortId }
      let (eP2, exHit) := eP1.mkBVar 7
      b0 != b1 && b0 == b2 &&
      d8.exprArg0 b0 == 0x000FFFFF && d8.exprArg0 b1 == 0x200FFFFF &&
      l0 != l1 && d8.lvlArg0 l0 == 0x00000001 && d8.lvlArg0 l1 == 0x20000001 &&
      f0 != f1 && d8.exprArg0 f0 == 0x00000001 && d8.exprArg0 f1 == 0x20000001 &&
      eb0 != eb1 && e4.exprs.arg0At eb0 == 0x000FFFFF && e4.exprs.arg0At eb1 == 0x200FFFFF &&
      el0 != el1 && e4.levels.arg0At el0.toNat == 0x00000001 && e4.levels.arg0At el1.toNat == 0x20000001 &&
      liHit != 0 && la2.tagAt liHit.toNat == ltagParam && la2.arg0At liHit.toNat == 1 &&
      exHit != sortId && eP2.exprs.tagAt exHit == etagBVar && eP2.exprs.arg0At exHit == 7

def testClampDual : Nat → EnvX → Bool
  | 0, _ => false
  | k + 1, env =>
    if k != 0 then testClampDual k env
    else
      let d0 := DualArena.ofEnv env
      let (d1, natC) := d0.mkConst0 cidNat
      let (d2, bvSat) := d1.mkBVar 0x000FFFFF
      let (d3, lam1) := d2.mkLam natC bvSat
      let (d4, lam2) := d3.mkLam natC lam1
      let (d5, let1) := d4.mkLetE natC natC bvSat
      d5.exprBVarBound bvSat == boundClamp &&
      d5.exprBVarBound lam1 == boundClamp &&
      d5.exprBVarBound lam2 == boundClamp &&
      d5.exprBVarBound let1 == boundClamp

def testClampAbs (env : EnvX) : Bool :=
  let d0 := DualArena.ofEnv env
  let (d1, natC) := d0.mkConst0 cidNat
  let (d2, fvSat) := d1.mkFVar 0x000FFFFF natC
  let (d3, absRes) := abstract1 d2 32 fvSat 0x000FFFFF
  absRes != fvSat && d3.exprTag absRes == etagBVar

def testClampInst (env : EnvX) : Bool :=
  let d0 := DualArena.ofEnv env
  let (d1, natC) := d0.mkConst0 cidNat
  let (d2, bvSat) := d1.mkBVar 0x000FFFFF
  let (_, _, instRes) := inst1ClosedGo natC 32 d2 (Map64.empty 8) 0x000FFFFF bvSat
  instRes == natC

def testClampEnv : Nat → EnvX → Bool
  | 0, _ => false
  | k + 1, env =>
    if k != 0 then testClampEnv k env
    else
      let (e1, ebSat) := env.mkBVar 0x000FFFFF
      let (e2, enat) := e1.mkConst0 cidNat
      let (e3, elam) := e2.mkLam enat ebSat
      let (e4, efa) := e3.mkForallE enat ebSat
      let (e5, elet) := e4.mkLetE enat enat ebSat
      metaBVarBound (e5.exprs.metaAt elam) == boundClamp &&
      metaBVarBound (e5.exprs.metaAt efa) == boundClamp &&
      metaBVarBound (e5.exprs.metaAt elet) == boundClamp

def testPackSliceBounds : Nat → EnvX → Bool
  | 0, _ => false
  | k + 1, env =>
    if k != 0 then testPackSliceBounds k env
    else
      let us64 := mkFill32 64 0
      let (_, dc64) := (DualArena.ofEnv env).mkConst cidFirstUser us64
      let (_, ec64) := env.mkConst cidFirstUser us64
      packSlice 0 64 == notFound32 &&
      packSlice 0x03FFFFFF 1 == notFound32 &&
      packSlice 0x04000000 1 == notFound32 &&
      dc64 == notFound32 && ec64 == notFound32

def mkProjBadEnv (env : EnvX) : EnvX :=
  let cidS : ConstId := cidFirstUser + 50
  let cidSCtor : ConstId := cidFirstUser + 51
  let cidAx : ConstId := cidFirstUser + 52
  let (e1, l0) := env.mkLvlZero
  let (e2, prop) := e1.mkSort l0
  let (e3, natC) := e2.mkConst0 cidNat
  let (e4, sC) := e3.mkConst0 cidS
  let (e5, ctorTy) := e4.mkForallE natC sC
  let peBad : ProjEntryX :=
    { structCid := cidS, ctorCid := cidSCtor, numParams := 0, numFields := 1
      structSort := notFound32, fieldTypes := (envEmptyNat 1 1).push natC.toNat }
  let e6 := e5.setConst cidS { emptyConstEntry with kind := ckindInd, typeId := prop, proj := some peBad }
  let e7 := e6.setConst cidSCtor { emptyConstEntry with kind := ckindCtor, typeId := ctorTy }
  e7.setConst cidAx { emptyConstEntry with kind := ckindAxiom, typeId := sC }

def testProjNotFound (env : EnvX) : Bool :=
  let cidS : ConstId := cidFirstUser + 50
  let cidAx : ConstId := cidFirstUser + 52
  let e8 := mkProjBadEnv env
  let d0 := DualArena.ofEnv e8
  let (d1, axE) := d0.mkConst0 cidAx
  let (d2, prjE) := d1.mkProj cidS 0 axE
  let (_, prjTy) := inferType 64 e8 false (CheckState.ofDual d2) 0 prjE
  prjTy == notFound32

def testDecodeOptProjBad : Bool :=
  let pb := pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (envEmptyU8 24) 1) 2) 0) 1) notFound32
  let pb2 := pushU32 pb 0
  let pRes := decodeOptProj ((envEmptyNat 1 1).push 0) ((envEmptyNat 1 1).push 0)
    true (WordReader.ofWords (packBytesToU32 pb2) pb2.size)
  match pRes with | none => true | some _ => false

def testProofFastLvls : Nat → EnvX → Bool
  | 0, _ => false
  | k + 1, env =>
    if k != 0 then testProofFastLvls k env
    else
      let cidThm1 : ConstId := cidFirstUser + 53
      let (e1, l0) := env.mkLvlZero
      let (e2, lp0) := e1.mkLvlParam 0
      let (e3, prop) := e2.mkSort l0
      let e4 := hideEnvLoop 0 (e3.setConst cidThm1 { emptyConstEntry with kind := ckindThm, numLvls := 1, typeId := prop })
      let d0 := DualArena.ofEnv e4
      let (d1, tGood) := d0.mkConst1 cidThm1 lp0
      let (d2, tBad) := d1.mkConst0 cidThm1
      proofFast e4 d2 tGood == 2 && proofFast e4 d2 tBad == 0

def testWireNegative : Nat → EnvX → Bool
  | 0, _ => false
  | k + 1, env =>
    if k != 0 then testWireNegative k env
    else
      let okBytes := encodePolyIdIxk1 true
      let trailBytes := okBytes.push 0
      let oobExprBytes := okBytes.setIfInBounds (okBytes.size - 12) 99
      let oobLvlBytes := okBytes.setIfInBounds 49 99
      let badMagic := pushU32 (pushU32 (envEmptyU8 8) 0xDEADBEEF) 0
      let truncHdr := pushU32 (envEmptyU8 4) ixk1Magic
      let ixkrOk := pushU32 (pushU32 (pushU32 (envEmptyU8 12) ixkRangeMagic) 1) cidNat
      let ixkrTrail := ixkrOk.push 0
      x86CheckBatch env (packBytesToU32 trailBytes) trailBytes.size 256 == 0 &&
      x86CheckBatch env (packBytesToU32 ixkrOk) ixkrOk.size 256 == 1 &&
      x86CheckBatch env (packBytesToU32 ixkrTrail) ixkrTrail.size 256 == 0 &&
      x86CheckBatch env (packBytesToU32 oobExprBytes) oobExprBytes.size 256 == 0 &&
      x86CheckBatch env (packBytesToU32 oobLvlBytes) oobLvlBytes.size 256 == 0 &&
      (x86EnvAddBatch env (packBytesToU32 badMagic) badMagic.size).exprs.size == 0 &&
      (x86EnvAddBatch env (packBytesToU32 truncHdr) truncHdr.size).exprs.size == 0 &&
      (x86EnvAddBatch env (packBytesToU32 trailBytes) trailBytes.size).exprs.size == 0 &&
      (x86EnvAddBatch env (packBytesToU32 oobExprBytes) oobExprBytes.size).exprs.size == 0 &&
      (x86EnvAddBatch env (packBytesToU32 oobLvlBytes) oobLvlBytes.size).exprs.size == 0

def runHardeningSelfTests (env : EnvX) : Bool :=
  testHcCollision 1 env &&
  testClampDual 1 env &&
  testClampAbs env &&
  testClampInst env &&
  testClampEnv 1 env &&
  testPackSliceBounds 1 env &&
  testProjNotFound env &&
  testDecodeOptProjBad &&
  testProofFastLvls 1 env &&
  testWireNegative 1 env

def selfTestOne (env : EnvX) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, caseId =>
    if k != 0 then selfTestOne env k caseId
    else if caseId == 0 then if runPolyIdCase env false then 1 else 0
    else if caseId == 1 then if runPolyIdCase env true then 1 else 0
    else if caseId == 2 then if runFalseCase env true then 1 else 0
    else if caseId == 3 then if runFalseCase env false then 1 else 0
    else if caseId == 4 then if runBigNatCase env then 1 else 0
    else if caseId == 5 then if runDagStressCase env 30 then 1 else 0
    else if caseId == 6 then if runWireRoundTrip env && runHardeningSelfTests env then 1 else 0
    else if caseId == 7 then if runDagStressCase env 16 then 1 else 0
    else 0

def selfTestBench (env : EnvX) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let inc := selfTestOne env 1 1 + selfTestOne env 1 7 + selfTestOne env 1 4
    selfTestBench env n (acc + inc)

/-- **Exported Root 4 (`cx_x86SelfTest` / `cx_x86SelfTest.placed`)**:
1-arg `Nat → Nat` entrypoint supporting grounded Mode `0x03` `--exe --embed-cert`
and `ixcc verify-exe --nat-cells --grounded`:
* `0`: negative control (`polyIdBadVal` → `0`)
* `1`: valid `polyId.{u}` → `1`
* `2`: valid `False → False` → `1`
* `3`: negative control (bad `False` proof → `0`)
* `4`: arbitrary-precision `Nat ≥ 2^63` reduction (`(2^100 + 42) - 42 = 2^100`) → `1`
* `5`: DAG-sharing stress (`dagChain 30`, `2^30` tree size) → `1`
* `6`: `IXK1` wire round-trip (positive + negative) → `1`
* `≥ 100`: micro-benchmark running `caseId - 100` rounds × 3 checks (`polyId`, `dag16`, `bigNat`)
  and returning total accepted count (`3 * (caseId - 100)`). -/
def x86SelfTest (caseId : Nat) : Nat :=
  let env := hideEnvLoop 0 mkBasisEnv
  if Nat.ble 100 caseId then
    selfTestBench env (caseId - 100) 0
  else if Nat.ble caseId 6 then
    selfTestOne env 1 caseId
  else 0

end Ix.Experimental.X86
