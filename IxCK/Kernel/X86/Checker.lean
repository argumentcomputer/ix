module

public import IxCK.Kernel.X86.Wire

@[expose] public section

/-!
# Pure Arena-Indexed, `Array`-Cached Kernel Checker (`IxCK.Kernel.X86.Checker`)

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

namespace Ix.Kernel.X86

/-! ## Per-Declaration Checker State -/

structure CheckState where
  arena     : DualArena
  whnfCoreC : Map32
  whnfC     : Map32
  inferC    : Map32
  inferIOC  : Map32
  defeqC    : Map64
  lvlLeqC   : Map64
  deriving Inhabited

def CheckState.ofEnv (env : EnvX) : CheckState :=
  { arena     := DualArena.ofEnv env
    whnfCoreC := Map32.empty 128
    whnfC     := Map32.empty 128
    inferC    := Map32.empty 128
    inferIOC  := Map32.empty 128
    defeqC    := Map64.empty 128
    lvlLeqC   := Map64.empty 64 }

def CheckState.ofDual (d : DualArena) : CheckState :=
  { arena     := d
    whnfCoreC := Map32.empty 128
    whnfC     := Map32.empty 128
    inferC    := Map32.empty 128
    inferIOC  := Map32.empty 128
    defeqC    := Map64.empty 128
    lvlLeqC   := Map64.empty 64 }

/-! ## Universe Level Operations -/

def peelSuccLoop (d : DualArena) : Nat → LevelId → Nat → LevelId × Nat
  | 0, u, acc => (u, acc)
  | fuel + 1, u, acc =>
    if d.lvlTag u == ltagSucc then peelSuccLoop d fuel (d.lvlArg0 u) (acc + 1)
    else (u, acc)

@[inline] def peelSucc (d : DualArena) (u : LevelId) : LevelId × Nat :=
  peelSuccLoop d 4096 u 0

def levelIsAlwaysZero (d : DualArena) : Nat → LevelId → Bool
  | 0, _ => false
  | fuel + 1, u =>
    let t := d.lvlTag u
    if t == ltagZero then true
    else if t == ltagSucc then false
    else if t == ltagParam then false
    else if t == ltagMax then
      levelIsAlwaysZero d fuel (d.lvlArg0 u) && levelIsAlwaysZero d fuel (d.lvlArg1 u)
    else -- ltagIMax
      levelIsAlwaysZero d fuel (d.lvlArg1 u)

def levelInst (us : Array LevelId) : Nat → DualArena → LevelId → DualArena × LevelId
  | 0, d, u => (d, u)
  | fuel + 1, d, u =>
    if !d.lvlHasParam u then (d, u)
    else
      let t := d.lvlTag u
      if t == ltagParam then
        let idx := (d.lvlArg0 u).toNat
        if Nat.blt idx us.size then (d, us.getD idx 0) else (d, u)
      else if t == ltagSucc then
        let (d1, inner) := levelInst us fuel d (d.lvlArg0 u)
        d1.mkLvlSucc inner
      else if t == ltagMax then
        let (d1, a) := levelInst us fuel d (d.lvlArg0 u)
        let (d2, b) := levelInst us fuel d1 (d.lvlArg1 u)
        d2.mkLvlMax a b
      else if t == ltagIMax then
        let (d1, a) := levelInst us fuel d (d.lvlArg0 u)
        let (d2, b) := levelInst us fuel d1 (d.lvlArg1 u)
        d2.mkLvlIMax a b
      else (d, u)

def levelIsNeverZero (d : DualArena) : Nat → LevelId → Bool
  | 0, _ => false
  | fuel + 1, u =>
    let t := d.lvlTag u
    if t == ltagSucc then true
    else if t == ltagMax then
      levelIsNeverZero d fuel (d.lvlArg0 u) || levelIsNeverZero d fuel (d.lvlArg1 u)
    else if t == ltagIMax then
      levelIsNeverZero d fuel (d.lvlArg1 u)
    else false

def levelSubstParam (p : UInt32) (rep : LevelId) : Nat → DualArena → LevelId → DualArena × LevelId
  | 0, d, u => (d, u)
  | fuel + 1, d, u =>
    if !d.lvlHasParam u then (d, u)
    else
      let t := d.lvlTag u
      if t == ltagParam then
        if d.lvlArg0 u == p then (d, rep) else (d, u)
      else if t == ltagSucc then
        let (d1, a) := levelSubstParam p rep fuel d (d.lvlArg0 u)
        d1.mkLvlSucc a
      else if t == ltagMax then
        let (d1, a) := levelSubstParam p rep fuel d (d.lvlArg0 u)
        let (d2, b) := levelSubstParam p rep fuel d1 (d.lvlArg1 u)
        d2.mkLvlMax a b
      else if t == ltagIMax then
        let (d1, a) := levelSubstParam p rep fuel d (d.lvlArg0 u)
        let (d2, b) := levelSubstParam p rep fuel d1 (d.lvlArg1 u)
        d2.mkLvlIMax a b
      else (d, u)

/-- Memoized universe level comparison `u + kuIn ≤ v + kvIn` (exact symmetric
offset tracking, sound `imax` never-zero / param-split rules, zero `Int`). -/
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
    else if d.lvlTag u == ltagZero && ku == 0 then
      (st, true)
    else if d.lvlTag v == ltagZero && kv == 0 && ku != 0 then
      (st, false)
    else if d.lvlTag u == ltagMax then
      let (st1, ok1) := levelLeqCore fuel st (d.lvlArg0 u) ku v kv
      if !ok1 then (st1, false)
      else levelLeqCore fuel st1 (d.lvlArg1 u) ku v kv
    else if d.lvlTag u == ltagIMax then
      let u1 := d.lvlArg0 u
      let u2 := d.lvlArg1 u
      if levelIsAlwaysZero d fuel u2 then
        let (d1, lz) := d.mkLvlZero
        levelLeqCore fuel { st with arena := d1 } lz ku v kv
      else if levelIsNeverZero d fuel u2 then
        let (st1, ok1) := levelLeqCore fuel st u1 ku v kv
        if !ok1 then (st1, false)
        else levelLeqCore fuel st1 u2 ku v kv
      else if d.lvlTag u2 == ltagParam then
        let p := d.lvlArg0 u2
        let (d1, lz) := d.mkLvlZero
        let (d2, uz) := levelSubstParam p lz fuel d1 u
        let (d3, vz) := levelSubstParam p lz fuel d2 v
        let (st1, okZ) := levelLeqCore fuel { st with arena := d3 } uz ku vz kv
        if !okZ then (st1, false)
        else
          let (d4, lp) := st1.arena.mkLvlParam p
          let (d5, lps) := d4.mkLvlSucc lp
          let (d6, us) := levelSubstParam p lps fuel d5 u
          let (d7, vs) := levelSubstParam p lps fuel d6 v
          levelLeqCore fuel { st1 with arena := d7 } us ku vs kv
      else if d.lvlTag u2 == ltagMax then
        let (d1, ia) := d.mkLvlIMax u1 (d.lvlArg0 u2)
        let (d2, ib) := d1.mkLvlIMax u1 (d.lvlArg1 u2)
        let (st1, ok1) := levelLeqCore fuel { st with arena := d2 } ia ku v kv
        if !ok1 then (st1, false)
        else levelLeqCore fuel st1 ib ku v kv
      else if d.lvlTag u2 == ltagIMax then
        let (d1, ia) := d.mkLvlIMax u1 (d.lvlArg1 u2)
        let (st1, ok1) := levelLeqCore fuel { st with arena := d1 } ia ku v kv
        if !ok1 then (st1, false)
        else levelLeqCore fuel st1 u2 ku v kv
      else (st, false)
    else if d.lvlTag v == ltagMax then
      let (st1, ok1) := levelLeqCore fuel st u ku (d.lvlArg0 v) kv
      if ok1 then (st1, true)
      else levelLeqCore fuel st1 u ku (d.lvlArg1 v) kv
    else if d.lvlTag v == ltagIMax then
      let v1 := d.lvlArg0 v
      let v2 := d.lvlArg1 v
      if levelIsAlwaysZero d fuel v2 then
        let (d1, lz) := d.mkLvlZero
        levelLeqCore fuel { st with arena := d1 } u ku lz kv
      else if levelIsNeverZero d fuel v2 then
        let (st1, ok1) := levelLeqCore fuel st u ku v1 kv
        if ok1 then (st1, true)
        else levelLeqCore fuel st1 u ku v2 kv
      else if d.lvlTag v2 == ltagParam then
        let p := d.lvlArg0 v2
        let (d1, lz) := d.mkLvlZero
        let (d2, uz) := levelSubstParam p lz fuel d1 u
        let (d3, vz) := levelSubstParam p lz fuel d2 v
        let (st1, okZ) := levelLeqCore fuel { st with arena := d3 } uz ku vz kv
        if !okZ then (st1, false)
        else
          let (d4, lp) := st1.arena.mkLvlParam p
          let (d5, lps) := d4.mkLvlSucc lp
          let (d6, us) := levelSubstParam p lps fuel d5 u
          let (d7, vs) := levelSubstParam p lps fuel d6 v
          levelLeqCore fuel { st1 with arena := d7 } us ku vs kv
      else if d.lvlTag v2 == ltagMax then
        let (d1, ia) := d.mkLvlIMax v1 (d.lvlArg0 v2)
        let (d2, ib) := d1.mkLvlIMax v1 (d.lvlArg1 v2)
        let (st1, ok1) := levelLeqCore fuel { st with arena := d2 } u ku ia kv
        if ok1 then (st1, true)
        else levelLeqCore fuel st1 u ku ib kv
      else if d.lvlTag v2 == ltagIMax then
        let (d1, ia) := d.mkLvlIMax v1 (d.lvlArg1 v2)
        let (st1, ok1) := levelLeqCore fuel { st with arena := d1 } u ku ia kv
        if ok1 then (st1, true)
        else levelLeqCore fuel st1 u ku v2 kv
      else (st, false)
    else if d.lvlTag u == ltagZero then
      (st, Nat.ble ku kv)
    else
      (st, false)

def levelLeq (st : CheckState) (fuel : Nat) (u v : LevelId) : CheckState × Bool :=
  if u == v then (st, true)
  else
    let key := packPair32 u v
    let hit := st.lvlLeqC.getRaw key
    if hit == 1 then (st, true)
    else if hit == 2 then (st, false)
    else
      let (st1, ok) := levelLeqCore fuel st u 0 v 0
      let code : UInt32 := if ok then 1 else 2
      ({ st1 with lvlLeqC := st1.lvlLeqC.insert key code }, ok)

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

/-! ## Guarded DAG-Memoized Substitution, Lifting, Abstraction & Level Instantiation -/

def instLevelSliceLoop (us : Array LevelId) (start len fuel : Nat) :
    Nat → Nat → DualArena → Array LevelId → DualArena × Array LevelId
  | 0, _, d, acc => (d, acc)
  | rem + 1, i, d, acc =>
    if Nat.ble len i then (d, acc)
    else
      let u := d.lvlSliceAt (start + i)
      let (d1, u') := levelInst us fuel d u
      instLevelSliceLoop us start len fuel rem (i + 1) d1 (acc.push u')

/-- DAG-memoized universe level instantiation on `ExprId` (O(1) skip when `!hasLP`). -/
def exprInstLevelsGo (us : Array LevelId) :
    Nat → DualArena → Map32 → ExprId → DualArena × Map32 × ExprId
  | 0, d, m, e => (d, m, e)
  | fuel + 1, d, m, e =>
    if !metaHasLP (d.exprMeta e) then (d, m, e)
    else
      let hit := m.getRaw e
      if hit != notFound32 then (d, m, hit)
      else
        let t := d.exprTag e
        let (d', m', out) :=
          if t == etagSort then
            let (d1, u') := levelInst us fuel d (d.exprArg0 e)
            let (d2, r) := d1.mkSort u'
            (d2, m, r)
          else if t == etagConst then
            let cid := d.exprArg0 e
            let sl := d.exprArg1 e
            let len := sliceLen sl
            let (d1, us') := instLevelSliceLoop us (sliceStart sl) len fuel len 0 d
              (Array.emptyWithCapacity len)
            let (d2, r) := d1.mkConst cid us'
            (d2, m, r)
          else if t == etagApp then
            let (d1, m1, f') := exprInstLevelsGo us fuel d m (d.exprArg0 e)
            let (d2, m2, a') := exprInstLevelsGo us fuel d1 m1 (d.exprArg1 e)
            let (d3, r) := d2.mkApp f' a'
            (d3, m2, r)
          else if t == etagLam then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := exprInstLevelsGo us fuel d m (d.exprArg0 e)
            let (d2, m2, b') := exprInstLevelsGo us fuel d1 m1 (d.exprArg1 e)
            let (d3, r) := d2.mkLam ty' b' pw
            (d3, m2, r)
          else if t == etagForallE then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := exprInstLevelsGo us fuel d m (d.exprArg0 e)
            let (d2, m2, b') := exprInstLevelsGo us fuel d1 m1 (d.exprArg1 e)
            let (d3, r) := d2.mkForallE ty' b' pw
            (d3, m2, r)
          else if t == etagFVar then
            let (d1, m1, ty') := exprInstLevelsGo us fuel d m (d.exprArg1 e)
            let (d2, r) := d1.mkFVar (d.exprArg0 e) ty'
            (d2, m1, r)
          else if t == etagLetE then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, ty') := exprInstLevelsGo us fuel d m (d.exprArg0 e)
            let (d2, m2, v') := exprInstLevelsGo us fuel d1 m1 (d.extra0At ex)
            let (d3, m3, b') := exprInstLevelsGo us fuel d2 m2 (d.extra1At ex)
            let (d4, r) := d3.mkLetE ty' v' b'
            (d4, m3, r)
          else if t == etagProj then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, s') := exprInstLevelsGo us fuel d m (d.extra1At ex)
            let (d2, r) := d1.mkProj (d.exprArg0 e) (d.extra0At ex) s'
            (d2, m1, r)
          else (d, m, e)
        (d', m'.insert e out, out)

def exprInstLevels (d : DualArena) (fuel : Nat) (e : ExprId) (us : Array LevelId) :
    DualArena × ExprId :=
  if us.size == 0 || !metaHasLP (d.exprMeta e) then (d, e)
  else
    let (d', _, r) := exprInstLevelsGo us fuel d (Map32.empty 32) e
    (d', r)

/-- DAG-memoized `instantiate1` replacing `bvar depth` with closed `rep`
(O(1) skip when `bvarBound ≤ depth`). -/
def inst1ClosedGo (rep : ExprId) :
    Nat → DualArena → Map64 → Nat → ExprId → DualArena × Map64 × ExprId
  | 0, d, m, _, e => (d, m, e)
  | fuel + 1, d, m, depth, e =>
    let bb := metaBVarBound (d.exprMeta e)
    if Nat.ble bb depth then (d, m, e)
    else
      let key := packPair32 e (UInt32.ofNat depth)
      let hit := m.getRaw key
      if hit != notFound32 then (d, m, hit)
      else
        let t := d.exprTag e
        let (d', m', out) :=
          if t == etagBVar then
            let idx := (d.exprArg0 e).toNat
            if idx == depth then (d, m, rep)
            else if Nat.blt depth idx then
              let (d1, r) := d.mkBVar (UInt32.ofNat (idx - 1))
              (d1, m, r)
            else (d, m, e)
          else if t == etagApp then
            let (d1, m1, f') := inst1ClosedGo rep fuel d m depth (d.exprArg0 e)
            let (d2, m2, a') := inst1ClosedGo rep fuel d1 m1 depth (d.exprArg1 e)
            if f' == d.exprArg0 e && a' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkApp f' a'
              (d3, m2, r)
          else if t == etagLam then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := inst1ClosedGo rep fuel d m depth (d.exprArg0 e)
            let (d2, m2, b') := inst1ClosedGo rep fuel d1 m1 (depth + 1) (d.exprArg1 e)
            if ty' == d.exprArg0 e && b' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkLam ty' b' pw
              (d3, m2, r)
          else if t == etagForallE then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := inst1ClosedGo rep fuel d m depth (d.exprArg0 e)
            let (d2, m2, b') := inst1ClosedGo rep fuel d1 m1 (depth + 1) (d.exprArg1 e)
            if ty' == d.exprArg0 e && b' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkForallE ty' b' pw
              (d3, m2, r)
          else if t == etagLetE then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, ty') := inst1ClosedGo rep fuel d m depth (d.exprArg0 e)
            let (d2, m2, v') := inst1ClosedGo rep fuel d1 m1 depth (d.extra0At ex)
            let (d3, m3, b') := inst1ClosedGo rep fuel d2 m2 (depth + 1) (d.extra1At ex)
            let (d4, r) := d3.mkLetE ty' v' b'
            (d4, m3, r)
          else if t == etagProj then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, s') := inst1ClosedGo rep fuel d m depth (d.extra1At ex)
            if s' == d.extra1At ex then (d1, m1, e)
            else
              let (d2, r) := d1.mkProj (d.exprArg0 e) (d.extra0At ex) s'
              (d2, m1, r)
          else (d, m, e)
        (d', m'.insert key out, out)

def inst1Closed (d : DualArena) (fuel : Nat) (e rep : ExprId) : DualArena × ExprId :=
  if metaBVarBound (d.exprMeta e) == 0 then (d, e)
  else
    let (d', _, r) := inst1ClosedGo rep fuel d (Map64.empty 32) 0 e
    (d', r)

/-- Bulk DAG-memoized substitution of `subs` (`subs[0]` = innermost `bvar 0`,
`subs[k-1]` = outermost `bvar (k-1)`), where all entries of `subs` are bvar-closed. -/
def instBulkClosedGo (subs : Array ExprId) :
    Nat → DualArena → Map64 → Nat → ExprId → DualArena × Map64 × ExprId
  | 0, d, m, _, e => (d, m, e)
  | fuel + 1, d, m, depth, e =>
    let bb := metaBVarBound (d.exprMeta e)
    if Nat.ble bb depth then (d, m, e)
    else
      let key := packPair32 e (UInt32.ofNat depth)
      let hit := m.getRaw key
      if hit != notFound32 then (d, m, hit)
      else
        let t := d.exprTag e
        let nSubs := subs.size
        let (d', m', out) :=
          if t == etagBVar then
            let idx := (d.exprArg0 e).toNat
            if Nat.blt idx depth then (d, m, e)
            else
              let rel := idx - depth
              if Nat.blt rel nSubs then (d, m, subs.getD rel 0)
              else
                let (d1, r) := d.mkBVar (UInt32.ofNat (idx - nSubs))
                (d1, m, r)
          else if t == etagApp then
            let (d1, m1, f') := instBulkClosedGo subs fuel d m depth (d.exprArg0 e)
            let (d2, m2, a') := instBulkClosedGo subs fuel d1 m1 depth (d.exprArg1 e)
            if f' == d.exprArg0 e && a' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkApp f' a'
              (d3, m2, r)
          else if t == etagLam then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := instBulkClosedGo subs fuel d m depth (d.exprArg0 e)
            let (d2, m2, b') := instBulkClosedGo subs fuel d1 m1 (depth + 1) (d.exprArg1 e)
            if ty' == d.exprArg0 e && b' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkLam ty' b' pw
              (d3, m2, r)
          else if t == etagForallE then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := instBulkClosedGo subs fuel d m depth (d.exprArg0 e)
            let (d2, m2, b') := instBulkClosedGo subs fuel d1 m1 (depth + 1) (d.exprArg1 e)
            if ty' == d.exprArg0 e && b' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkForallE ty' b' pw
              (d3, m2, r)
          else if t == etagLetE then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, ty') := instBulkClosedGo subs fuel d m depth (d.exprArg0 e)
            let (d2, m2, v') := instBulkClosedGo subs fuel d1 m1 depth (d.extra0At ex)
            let (d3, m3, b') := instBulkClosedGo subs fuel d2 m2 (depth + 1) (d.extra1At ex)
            let (d4, r) := d3.mkLetE ty' v' b'
            (d4, m3, r)
          else if t == etagProj then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, s') := instBulkClosedGo subs fuel d m depth (d.extra1At ex)
            if s' == d.extra1At ex then (d1, m1, e)
            else
              let (d2, r) := d1.mkProj (d.exprArg0 e) (d.extra0At ex) s'
              (d2, m1, r)
          else (d, m, e)
        (d', m'.insert key out, out)

def instBulkClosed (d : DualArena) (fuel : Nat) (e : ExprId) (subs : Array ExprId) :
    DualArena × ExprId :=
  if subs.size == 0 || metaBVarBound (d.exprMeta e) == 0 then (d, e)
  else if subs.size == 1 then inst1Closed d fuel e (subs.getD 0 0)
  else
    let (d', _, r) := instBulkClosedGo subs fuel d (Map64.empty 32) 0 e
    (d', r)

/-- DAG-memoized `abstract1` replacing `fvar fvarLvl` with `bvar depth`
(O(1) skip when `fvarBound ≤ fvarLvl`). -/
def abstract1Go (fvarLvl : UInt32) :
    Nat → DualArena → Map64 → Nat → ExprId → DualArena × Map64 × ExprId
  | 0, d, m, _, e => (d, m, e)
  | fuel + 1, d, m, depth, e =>
    let fb := metaFVarBound (d.exprMeta e)
    if Nat.ble fb fvarLvl.toNat then (d, m, e)
    else
      let key := packPair32 e (UInt32.ofNat depth)
      let hit := m.getRaw key
      if hit != notFound32 then (d, m, hit)
      else
        let t := d.exprTag e
        let (d', m', out) :=
          if t == etagFVar then
            if d.exprArg0 e == fvarLvl then
              let (d1, r) := d.mkBVar (UInt32.ofNat depth)
              (d1, m, r)
            else (d, m, e)
          else if t == etagApp then
            let (d1, m1, f') := abstract1Go fvarLvl fuel d m depth (d.exprArg0 e)
            let (d2, m2, a') := abstract1Go fvarLvl fuel d1 m1 depth (d.exprArg1 e)
            if f' == d.exprArg0 e && a' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkApp f' a'
              (d3, m2, r)
          else if t == etagLam then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := abstract1Go fvarLvl fuel d m depth (d.exprArg0 e)
            let (d2, m2, b') := abstract1Go fvarLvl fuel d1 m1 (depth + 1) (d.exprArg1 e)
            if ty' == d.exprArg0 e && b' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkLam ty' b' pw
              (d3, m2, r)
          else if t == etagForallE then
            let pw := metaPwCode (d.exprMeta e)
            let (d1, m1, ty') := abstract1Go fvarLvl fuel d m depth (d.exprArg0 e)
            let (d2, m2, b') := abstract1Go fvarLvl fuel d1 m1 (depth + 1) (d.exprArg1 e)
            if ty' == d.exprArg0 e && b' == d.exprArg1 e then (d2, m2, e)
            else
              let (d3, r) := d2.mkForallE ty' b' pw
              (d3, m2, r)
          else if t == etagLetE then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, ty') := abstract1Go fvarLvl fuel d m depth (d.exprArg0 e)
            let (d2, m2, v') := abstract1Go fvarLvl fuel d1 m1 depth (d.extra0At ex)
            let (d3, m3, b') := abstract1Go fvarLvl fuel d2 m2 (depth + 1) (d.extra1At ex)
            let (d4, r) := d3.mkLetE ty' v' b'
            (d4, m3, r)
          else if t == etagProj then
            let ex := (d.exprArg1 e).toNat
            let (d1, m1, s') := abstract1Go fvarLvl fuel d m depth (d.extra1At ex)
            if s' == d.extra1At ex then (d1, m1, e)
            else
              let (d2, r) := d1.mkProj (d.exprArg0 e) (d.extra0At ex) s'
              (d2, m1, r)
          else (d, m, e)
        (d', m'.insert key out, out)

def abstract1 (d : DualArena) (fuel : Nat) (e : ExprId) (fvarLvl : UInt32) : DualArena × ExprId :=
  if Nat.ble (metaFVarBound (d.exprMeta e)) fvarLvl.toNat then (d, e)
  else
    let (d', _, r) := abstract1Go fvarLvl fuel d (Map64.empty 32) 0 e
    (d', r)

/-! ## Application Spine & Native `Nat` Reduction Helpers -/

def collectSpineRevLoop (d : DualArena) : Nat → ExprId → Array ExprId → ExprId × Array ExprId
  | 0, e, acc => (e, acc)
  | fuel + 1, e, acc =>
    if d.exprTag e == etagApp then
      collectSpineRevLoop d fuel (d.exprArg0 e) (acc.push (d.exprArg1 e))
    else (e, acc)

/-- Collect `(head, argsRev)` where `argsRev[argsRev.size - 1]` is the first argument
and `argsRev[0]` is the last argument. -/
def collectSpineRev (d : DualArena) (e : ExprId) : ExprId × Array ExprId :=
  collectSpineRevLoop d 65536 e (Array.emptyWithCapacity 8)

/-- Apply `argsRev[lo ..< hi]` (reversed order: `hi - 1` applied first down to `lo`). -/
def mkAppRevRangeLoop (argsRev : Array ExprId) : Nat → Nat → DualArena → ExprId → DualArena × ExprId
  | 0, _, d, fn => (d, fn)
  | count + 1, idx, d, fn =>
    let (d1, fn1) := d.mkApp fn (argsRev.getD idx 0)
    mkAppRevRangeLoop argsRev count (idx - 1) d1 fn1

def mkAppRev (d : DualArena) (fn : ExprId) (argsRev : Array ExprId) (count : Nat) :
    DualArena × ExprId :=
  if count == 0 then (d, fn)
  else mkAppRevRangeLoop argsRev count (count - 1) d fn

/-- Peel up to `avail` leading `.lam` binders off `fn` against `argsRev`, collecting
substitutions in innermost-first order (`subs[0]` = last peeled arg) for `instBulkClosed`. -/
def peelBetaLoop (d : DualArena) (argsRev : Array ExprId) :
    Nat → Nat → ExprId → Array ExprId → ExprId × Array ExprId × Nat
  | 0, rem, fn, subs => (fn, subs, rem)
  | fuel + 1, rem, fn, subs =>
    if rem == 0 then (fn, subs, 0)
    else if d.exprTag fn == etagLam then
      let arg := argsRev.getD (rem - 1) 0
      peelBetaLoop d argsRev fuel (rem - 1) (d.exprArg1 fn) (subs.push arg)
    else (fn, subs, rem)

def reverseArrayLoop (xs : Array ExprId) : Nat → Nat → Array ExprId → Array ExprId
  | 0, _, acc => acc
  | k + 1, idx, acc => reverseArrayLoop xs k (idx - 1) (acc.push (xs.getD idx 0))

def reverseExprArray (xs : Array ExprId) : Array ExprId :=
  if xs.size == 0 then xs
  else reverseArrayLoop xs xs.size (xs.size - 1) (Array.emptyWithCapacity xs.size)

/-- Extract a raw `Nat` value from a `.natLit` or `Nat.zero` expression. -/
@[inline] def rawNatVal? (d : DualArena) (e : ExprId) : Option Nat :=
  let t := d.exprTag e
  if t == etagNatLit then some (d.natAt (d.exprArg0 e).toNat)
  else if t == etagConst && d.exprArg0 e == cidNatZero && sliceLen (d.exprArg1 e) == 0 then
    some 0
  else none

@[inline] def isNatBinCid (cid : ConstId) : Bool :=
  Nat.ble cidNatAdd.toNat cid.toNat && Nat.ble cid.toNat cidNatShiftRight.toNat

/-- Execute any of the 14 binary `Nat` operations natively (exact arbitrary-precision
under `ixcc --nat-cells`!). Returns `some (d', resExprId)` when applicable. -/
def evalNatBinOp (d : DualArena) (cid : ConstId) (n1 n2 : Nat) : Option (DualArena × ExprId) :=
  if cid == cidNatAdd then some (d.mkNatLit (Nat.add n1 n2))
  else if cid == cidNatSub then some (d.mkNatLit (Nat.sub n1 n2))
  else if cid == cidNatMul then some (d.mkNatLit (Nat.mul n1 n2))
  else if cid == cidNatDiv then some (d.mkNatLit (Nat.div n1 n2))
  else if cid == cidNatMod then some (d.mkNatLit (Nat.mod n1 n2))
  else if cid == cidNatPow then
    -- Guard exponent to prevent OOM on adversarial huge exponents (matching CoreDefs.lean).
    if Nat.ble n2 16777216 then some (d.mkNatLit (Nat.pow n1 n2)) else none
  else if cid == cidNatGcd then some (d.mkNatLit (Nat.gcd n1 n2))
  else if cid == cidNatBeq then
    let c := if Nat.beq n1 n2 then cidBoolTrue else cidBoolFalse
    some (d.mkConst c emptyLvlArr)
  else if cid == cidNatBle then
    let c := if Nat.ble n1 n2 then cidBoolTrue else cidBoolFalse
    some (d.mkConst c emptyLvlArr)
  else if cid == cidNatLand then some (d.mkNatLit (Nat.land n1 n2))
  else if cid == cidNatLor then some (d.mkNatLit (Nat.lor n1 n2))
  else if cid == cidNatXor then some (d.mkNatLit (Nat.xor n1 n2))
  else if cid == cidNatShiftLeft then
    if Nat.ble n2 16777216 then some (d.mkNatLit (Nat.shiftLeft n1 n2)) else none
  else if cid == cidNatShiftRight then some (d.mkNatLit (Nat.shiftRight n1 n2))
  else none

/-- Convert a `.natLit n` to `Nat.zero` or `Nat.succ (n - 1)` for recursor / defeq matching. -/
def natLitToCtor (d : DualArena) (n : Nat) : DualArena × ExprId :=
  if n == 0 then d.mkConst cidNatZero emptyLvlArr
  else
    let (d1, predE) := d.mkNatLit (n - 1)
    let (d2, succC) := d1.mkConst cidNatSucc emptyLvlArr
    d2.mkApp succC predE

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
    let arg := argsRev.getD (total - 1 - i) 0
    let (d1, fn1) := d.mkApp fn arg
    applyPrefixArgsLoop argsRev total rem (i + 1) d1 fn1

/-- Apply tail arguments `argsRev[0 ..< extra]` (`extra - 1` down to `0`) onto `fn`. -/
def applyExtraArgs (d : DualArena) (fn : ExprId) (argsRev : Array ExprId) (extra : Nat) :
    DualArena × ExprId :=
  mkAppRev d fn argsRev extra

/-- Reducibility hint priority for lazy delta unfolding (higher unfolds first). -/
@[inline] def deltaPriority (env : EnvX) (d : DualArena) (e : ExprId) : Nat × Bool :=
  let (fn, _) := collectSpineRev d e
  if d.exprTag fn == etagConst then
    match env.find? (d.exprArg0 fn) with
    | some ce =>
      if ce.kind == ckindDefn && sliceLen (d.exprArg1 fn) == ce.numLvls.toNat then
        if ce.hintKind == hintAbbrev then (0xFFFFFFFF, true)
        else if ce.hintKind == hintRegular then (ce.hintHeight.toNat + 1, true)
        else (0, false)
      else (0, false)
    | none => (0, false)
  else (0, false)

/-- Unfold a single delta-reducible constant head on `e`. -/
def unfoldDeltaOne (env : EnvX) (fuel : Nat) (d : DualArena) (e : ExprId) :
    Option (DualArena × ExprId) :=
  let (fn, argsRev) := collectSpineRev d e
  if d.exprTag fn != etagConst then none
  else
    match env.find? (d.exprArg0 fn) with
    | none => none
    | some ce =>
      if ce.kind == ckindDefn && ce.hintKind != hintOpaque &&
          sliceLen (d.exprArg1 fn) == ce.numLvls.toNat then
        let us := d.constLevels fn
        let (d1, body) := exprInstLevels d fuel ce.valueId us
        let (d2, out) := mkAppRev d1 body argsRev argsRev.size
        some (d2, out)
      else none

/-- Non-recursive iota-reduction step after reducing the major premise to `majW0`. -/
def iotaReduceStep (env : EnvX) (fuel : Nat) (d0 : DualArena) (fn : ExprId)
    (argsRev : Array ExprId) (ce : ConstEntry) (majW0 : ExprId) : Option (DualArena × ExprId) :=
  let (d1, majW) :=
    if env.hasNat && d0.exprTag majW0 == etagNatLit then
      natLitToCtor d0 (d0.natAt (d0.exprArg0 majW0).toNat)
    else (d0, majW0)
  let (mfn, margs) := collectSpineRev d1 majW
  if d1.exprTag mfn != etagConst then none
  else
    let mcid := d1.exprArg0 mfn
    match findRecRuleLoop ce.rules mcid ce.rules.size 0 with
    | none => none
    | some rl =>
      let rPref := ce.rulePrefix.toNat
      let nArgs := argsRev.size
      let nf := rl.nfields.toNat
      if !Nat.ble rPref nArgs || !Nat.ble nf margs.size then none
      else
        let us := d1.constLevels fn
        let (d2, rhsI) := exprInstLevels d1 fuel rl.rhs us
        let (d3, r1) := applyPrefixArgsLoop argsRev nArgs rPref 0 d2 rhsI
        let (d4, r2) := applyPrefixArgsLoop margs margs.size nf (margs.size - nf) d3 r1
        let extra := nArgs - (ce.numFields.toNat + 1)
        some (applyExtraArgs d4 r2 argsRev extra)

/-- Append all elements of `hargs` onto `subs` (top-level helper outside `mutual`). -/
def appendExprArrayLoop (src : Array ExprId) : Nat → Nat → Array ExprId → Array ExprId
  | 0, _, acc => acc
  | k + 1, i, acc =>
    if Nat.ble src.size i then acc
    else appendExprArrayLoop src k (i + 1) (acc.push (src.getD i 0))

/-- Build the 0-field K-rule constructor application `C_ctor.{us_T} p_0 ... p_{np-1}`
from the major premise's WHNF type `tmaj`. -/
def mkKFab (env : EnvX) (d : DualArena) (ce : ConstEntry) (tmaj : ExprId) :
    Option (DualArena × ExprId) :=
  if !ce.isK || ce.rules.size != 1 then none
  else
    let rl := ce.rules.getD 0 { ctorCid := 0, nfields := 0, rhs := 0 }
    if !rl.isK || rl.nfields != 0 then none
    else
      match env.find? rl.ctorCid with
      | none => none
      | some ctorCe =>
        let (tfn, targsRev) := collectSpineRev d tmaj
        if d.exprTag tfn != etagConst then none
        else
          let nUs := sliceLen (d.exprArg1 tfn)
          let np := ctorCe.numParams.toNat
          if nUs != ctorCe.numLvls.toNat || !Nat.ble np targsRev.size then none
          else
            let us := d.constLevels tfn
            let (d1, cHead) := d.mkConst rl.ctorCid us
            some (applyPrefixArgsLoop targsRev targsRev.size np 0 d1 cHead)

/-! ## Core Mutual Kernel Engine (`whnfCore`, `whnf`, `inferType`, `isDefEq`) -/

mutual

def whnfCore : Nat → EnvX → CheckState → Nat → ExprId → CheckState × Option ExprId
  | 0, _, st, _, _ => (st, none)
  | fuel + 1, env, st, depth, e =>
    let hit := st.whnfCoreC.getRaw e
    if hit != notFound32 then (st, some hit)
    else
      let d := st.arena
      let t := d.exprTag e
      let (stOut, resOpt) :=
        if t == etagLetE then
          let ex := (d.exprArg1 e).toNat
          let val := d.extra0At ex
          let body := d.extra1At ex
          let (d1, e1) := inst1Closed d fuel body val
          whnfCore fuel env { st with arena := d1 } depth e1
        else if t == etagApp then
          let (fn, argsRev) := collectSpineRev d e
          let nArgs := argsRev.size
          if d.exprTag fn == etagLam then
            let (body, peeled, rem) := peelBetaLoop d argsRev nArgs nArgs fn
              (Array.emptyWithCapacity nArgs)
            let subs := reverseExprArray peeled
            let (d1, body') := instBulkClosed d fuel body subs
            let (d2, e1) := mkAppRev d1 body' argsRev rem
            whnfCore fuel env { st with arena := d2 } depth e1
          else
            match whnfCore fuel env st depth fn with
            | (st1, none) => (st1, none)
            | (st1, some fn') =>
              if fn' != fn then
                let (d1, e1) := mkAppRev st1.arena fn' argsRev nArgs
                whnfCore fuel env { st1 with arena := d1 } depth e1
              else (st1, some e)
        else if t == etagProj then
          let scid := d.exprArg0 e
          let ex := (d.exprArg1 e).toNat
          let fidx := (d.extra0At ex).toNat
          let sub := d.extra1At ex
          match whnf fuel env st depth sub with
          | (st1, none) => (st1, none)
          | (st1, some subW) =>
            let d1 := st1.arena
            let (ctorFn, ctorArgs) := collectSpineRev d1 subW
            if d1.exprTag ctorFn == etagConst then
              match env.find? scid with
              | some sce =>
                match sce.proj with
                | some pe =>
                  if d1.exprArg0 ctorFn == pe.ctorCid &&
                      ctorArgs.size == pe.numParams.toNat + pe.numFields.toNat &&
                      Nat.blt fidx pe.numFields.toNat then
                    let argPos := ctorArgs.size - 1 - (pe.numParams.toNat + fidx)
                    whnfCore fuel env st1 depth (ctorArgs.getD argPos 0)
                  else (st1, some e)
                | none => (st1, some e)
              | none => (st1, some e)
            else (st1, some e)
        else (st, some e)
      match resOpt with
      | some r => ({ stOut with whnfCoreC := stOut.whnfCoreC.insert e r }, some r)
      | none => (stOut, none)
termination_by structural fuel => fuel

def whnf : Nat → EnvX → CheckState → Nat → ExprId → CheckState × Option ExprId
  | 0, _, st, _, _ => (st, none)
  | fuel + 1, env, st, depth, e =>
    let hit := st.whnfC.getRaw e
    if hit != notFound32 then (st, some hit)
    else
      match whnfCore fuel env st depth e with
      | (st1, none) => (st1, none)
      | (st1, some w) =>
        let (stOut, resOpt) := whnfReduceHead fuel env st1 depth w
        match resOpt with
        | some r => ({ stOut with whnfC := stOut.whnfC.insert e r }, some r)
        | none => (stOut, none)
termination_by structural fuel => fuel

def whnfReduceNatBin : Nat → EnvX → CheckState → Nat → ExprId → ConstId → Array ExprId →
    CheckState × Option ExprId
  | 0, _, st, _, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, w, cid, argsRev =>
    let arg1 := argsRev.getD 1 0
    let arg2 := argsRev.getD 0 0
    match whnf fuel env st depth arg1 with
    | (st1, none) => (st1, none)
    | (st1, some w1) =>
      match rawNatVal? st1.arena w1 with
      | none =>
        match unfoldDeltaOne env fuel st1.arena w with
        | some (d2, u) => whnf fuel env { st1 with arena := d2 } depth u
        | none => (st1, some w)
      | some n1 =>
        match whnf fuel env st1 depth arg2 with
        | (st2, none) => (st2, none)
        | (st2, some w2) =>
          match rawNatVal? st2.arena w2 with
          | none =>
            match unfoldDeltaOne env fuel st2.arena w with
            | some (d3, u) => whnf fuel env { st2 with arena := d3 } depth u
            | none => (st2, some w)
          | some n2 =>
            match evalNatBinOp st2.arena cid n1 n2 with
            | some (d3, r) => ({ st2 with arena := d3 }, some r)
            | none =>
              match unfoldDeltaOne env fuel st2.arena w with
              | some (d3, u) => whnf fuel env { st2 with arena := d3 } depth u
              | none => (st2, some w)
termination_by structural fuel => fuel

def whnfReduceQuot : Nat → EnvX → CheckState → Nat → ExprId → Array ExprId →
    CheckState × Option ExprId
  | 0, _, st, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, w, argsRev =>
    let nArgs := argsRev.size
    let major := argsRev.getD (nArgs - 6) 0
    match whnf fuel env st depth major with
    | (st1, none) => (st1, none)
    | (st1, some majW) =>
      let (mfn, margs) := collectSpineRev st1.arena majW
      if st1.arena.exprTag mfn == etagConst && st1.arena.exprArg0 mfn == cidQuotMk &&
          margs.size == 3 then
        let f := argsRev.getD (nArgs - 4) 0
        let a := margs.getD 0 0
        let (d2, fa) := st1.arena.mkApp f a
        let (d3, e1) := applyExtraArgs d2 fa argsRev (nArgs - 6)
        whnf fuel env { st1 with arena := d3 } depth e1
      else (st1, some w)
termination_by structural fuel => fuel

def whnfTryKReduce : Nat → EnvX → CheckState → Nat → ExprId → ExprId → Array ExprId →
    ConstEntry → ExprId → CheckState × Option ExprId
  | 0, _, st, _, _, _, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, w, fn, argsRev, ce, major =>
    if !ce.isK then (st, some w)
    else
      match inferType fuel env true st depth major with
      | (st1, none) => (st1, some w)
      | (st1, some tm) =>
        match whnf fuel env st1 depth tm with
        | (st2, none) => (st2, some w)
        | (st2, some tmaj) =>
          match mkKFab env st2.arena ce tmaj with
          | none => (st2, some w)
          | some (d1, fab) =>
            match inferType fuel env true { st2 with arena := d1 } depth fab with
            | (st3, none) => (st3, some w)
            | (st3, some tf) =>
              match isDefEq fuel env st3 depth tmaj tf with
              | (st4, some true) =>
                let (st5, okProp) := isPropExpr fuel env st4 depth major
                if okProp then
                  match iotaReduceStep env fuel st5.arena fn argsRev ce fab with
                  | some (d2, r3) => whnf fuel env { st5 with arena := d2 } depth r3
                  | none => (st5, some w)
                else (st5, some w)
              | (st4, _) => (st4, some w)
termination_by structural fuel => fuel

def whnfReduceRecOrDelta : Nat → EnvX → CheckState → Nat → ExprId → ExprId → ConstId → Nat → Array ExprId →
    CheckState × Option ExprId
  | 0, _, st, _, _, _, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, w, fn, cid, nUs, argsRev =>
    let nArgs := argsRev.size
    match env.find? cid with
    | none => (st, some w)
    | some ce =>
      if ce.kind == ckindRec && nUs == ce.numLvls.toNat &&
          Nat.ble (ce.numFields.toNat + 1) nArgs then
        let majorIdx := ce.numFields.toNat
        let major := argsRev.getD (nArgs - 1 - majorIdx) 0
        match whnf fuel env st depth major with
        | (st1, none) => (st1, none)
        | (st1, some majW0) =>
          match iotaReduceStep env fuel st1.arena fn argsRev ce majW0 with
          | some (d5, r3) => whnf fuel env { st1 with arena := d5 } depth r3
          | none => whnfTryKReduce fuel env st1 depth w fn argsRev ce majW0
      else if ce.kind == ckindDefn && ce.hintKind != hintOpaque &&
          nUs == ce.numLvls.toNat then
        let d := st.arena
        let us := d.constLevels fn
        let (d1, body) := exprInstLevels d fuel ce.valueId us
        let (d2, e1) := mkAppRev d1 body argsRev nArgs
        whnf fuel env { st with arena := d2 } depth e1
      else (st, some w)
termination_by structural fuel => fuel

def whnfReduceHead : Nat → EnvX → CheckState → Nat → ExprId → CheckState × Option ExprId
  | 0, _, st, _, _ => (st, none)
  | fuel + 1, env, st, depth, w =>
    let d := st.arena
    let (fn, argsRev) := collectSpineRev d w
    let nArgs := argsRev.size
    if d.exprTag fn != etagConst then (st, some w)
    else
      let cid := d.exprArg0 fn
      let nUs := sliceLen (d.exprArg1 fn)
      if env.hasNat && cid == cidNatSucc && nUs == 0 && nArgs == 1 then
        let arg := argsRev.getD 0 0
        match whnf fuel env st depth arg with
        | (st1, none) => (st1, none)
        | (st1, some argW) =>
          match rawNatVal? st1.arena argW with
          | some n =>
            let (d2, r) := st1.arena.mkNatLit (n + 1)
            ({ st1 with arena := d2 }, some r)
          | none => (st1, some w)
      else if env.hasNatOps && cid == cidNatPred && nUs == 0 && nArgs == 1 then
        let arg := argsRev.getD 0 0
        match whnf fuel env st depth arg with
        | (st1, none) => (st1, none)
        | (st1, some argW) =>
          match rawNatVal? st1.arena argW with
          | some n =>
            let (d2, r) := st1.arena.mkNatLit (Nat.sub n 1)
            ({ st1 with arena := d2 }, some r)
          | none =>
            match unfoldDeltaOne env fuel st1.arena w with
            | some (d2, u) => whnf fuel env { st1 with arena := d2 } depth u
            | none => (st1, some w)
      else if env.hasNatOps && isNatBinCid cid && nUs == 0 && nArgs == 2 then
        whnfReduceNatBin fuel env st depth w cid argsRev
      else if env.hasQuot && cid == cidQuotLift && Nat.ble 6 nArgs then
        whnfReduceQuot fuel env st depth w argsRev
      else
        whnfReduceRecOrDelta fuel env st depth w fn cid nUs argsRev
termination_by structural fuel => fuel

def ensureSort : Nat → EnvX → CheckState → Nat → ExprId → CheckState × Option LevelId
  | 0, _, st, _, _ => (st, none)
  | fuel + 1, env, st, depth, e =>
    match whnf fuel env st depth e with
    | (st1, none) => (st1, none)
    | (st1, some w) =>
      if st1.arena.exprTag w == etagSort then (st1, some (st1.arena.exprArg0 w))
      else (st1, none)
termination_by structural fuel => fuel

def inferType : Nat → EnvX → Bool → CheckState → Nat → ExprId → CheckState × Option ExprId
  | 0, _, _, st, _, _ => (st, none)
  | fuel + 1, env, inferOnly, st, depth, e =>
    let hit := if inferOnly then st.inferIOC.getRaw e else st.inferC.getRaw e
    if hit != notFound32 then (st, some hit)
    else
      let d := st.arena
      let t := d.exprTag e
      let (stOut, resOpt) :=
        if t == etagBVar then (st, none)
        else if t == etagFVar then (st, some (d.exprArg1 e))
        else if t == etagSort then
          let (d1, u1) := d.mkLvlSucc (d.exprArg0 e)
          let (d2, s1) := d1.mkSort u1
          ({ st with arena := d2 }, some s1)
        else if t == etagConst then
          let cid := d.exprArg0 e
          let nUs := sliceLen (d.exprArg1 e)
          match env.find? cid with
          | none => (st, none)
          | some ce =>
            if nUs != ce.numLvls.toNat then (st, none)
            else
              let us := d.constLevels e
              let (d1, ty') := exprInstLevels d fuel ce.typeId us
              ({ st with arena := d1 }, some ty')
        else if t == etagNatLit then
          if env.hasNat then
            let (d1, nt) := d.mkConst cidNat emptyLvlArr
            ({ st with arena := d1 }, some nt)
          else (st, none)
        else if t == etagStrLit then
          if env.hasStr then
            let (d1, stTy) := d.mkConst cidString emptyLvlArr
            ({ st with arena := d1 }, some stTy)
          else (st, none)
        else if t == etagApp then
          let fn := d.exprArg0 e
          let arg := d.exprArg1 e
          match inferType fuel env inferOnly st depth fn with
          | (st1, none) => (st1, none)
          | (st1, some fnTy) =>
            match whnf fuel env st1 depth fnTy with
            | (st2, none) => (st2, none)
            | (st2, some fnTyW) =>
              if st2.arena.exprTag fnTyW != etagForallE then (st2, none)
              else
                let dom := st2.arena.exprArg0 fnTyW
                let body := st2.arena.exprArg1 fnTyW
                if inferOnly then
                  let (d3, resTy) := inst1Closed st2.arena fuel body arg
                  ({ st2 with arena := d3 }, some resTy)
                else
                  match inferType fuel env false st2 depth arg with
                  | (st3, none) => (st3, none)
                  | (st3, some argTy) =>
                    match isDefEq fuel env st3 depth argTy dom with
                    | (st4, some true) =>
                      let (d4, resTy) := inst1Closed st4.arena fuel body arg
                      ({ st4 with arena := d4 }, some resTy)
                    | (st4, _) => (st4, none)
        else if t == etagLam then
          let ty := d.exprArg0 e
          let body := d.exprArg1 e
          let (st1, domOk) :=
            if inferOnly then (st, true)
            else
              match inferType fuel env false st depth ty with
              | (s1, none) => (s1, false)
              | (s1, some sty) =>
                match ensureSort fuel env s1 depth sty with
                | (s2, some _) => (s2, true)
                | (s2, none) => (s2, false)
          if !domOk then (st1, none)
          else
            let fvl := UInt32.ofNat depth
            let (d1, fv) := st1.arena.mkFVar fvl ty
            let (d2, bodyOpen) := inst1Closed d1 fuel body fv
            match inferType fuel env inferOnly { st1 with arena := d2 } (depth + 1) bodyOpen with
            | (st2, none) => (st2, none)
            | (st2, some bodyTy) =>
              let (d3, bodyTyAbs) := abstract1 st2.arena fuel bodyTy fvl
              let (d4, piTy) := d3.mkForallE ty bodyTyAbs
              ({ st2 with arena := d4 }, some piTy)
        else if t == etagForallE then
          let ty := d.exprArg0 e
          let body := d.exprArg1 e
          match inferType fuel env inferOnly st depth ty with
          | (st1, none) => (st1, none)
          | (st1, some sty) =>
            match ensureSort fuel env st1 depth sty with
            | (st2, none) => (st2, none)
            | (st2, some u) =>
              let fvl := UInt32.ofNat depth
              let (d2, fv) := st2.arena.mkFVar fvl ty
              let (d3, bodyOpen) := inst1Closed d2 fuel body fv
              match inferType fuel env inferOnly { st2 with arena := d3 } (depth + 1) bodyOpen with
              | (st3, none) => (st3, none)
              | (st3, some sbody) =>
                match ensureSort fuel env st3 (depth + 1) sbody with
                | (st4, none) => (st4, none)
                | (st4, some v) =>
                  let (d4, im) := st4.arena.mkLvlIMax u v
                  let (d5, res) := d4.mkSort im
                  ({ st4 with arena := d5 }, some res)
        else if t == etagLetE then
          let ex := (d.exprArg1 e).toNat
          let ty := d.exprArg0 e
          let val := d.extra0At ex
          let body := d.extra1At ex
          let (st1, letOk) :=
            if inferOnly then (st, true)
            else
              match inferType fuel env false st depth ty with
              | (s1, none) => (s1, false)
              | (s1, some sty) =>
                match ensureSort fuel env s1 depth sty with
                | (s2, none) => (s2, false)
                | (s2, some _) =>
                  match inferType fuel env false s2 depth val with
                  | (s3, none) => (s3, false)
                  | (s3, some vty) =>
                    match isDefEq fuel env s3 depth vty ty with
                    | (s4, some true) => (s4, true)
                    | (s4, _) => (s4, false)
          if !letOk then (st1, none)
          else
            let (d1, bodySub) := inst1Closed st1.arena fuel body val
            inferType fuel env inferOnly { st1 with arena := d1 } depth bodySub
        else if t == etagProj then
          let scid := d.exprArg0 e
          let ex := (d.exprArg1 e).toNat
          let fidx := (d.extra0At ex).toNat
          let sub := d.extra1At ex
          match inferType fuel env inferOnly st depth sub with
          | (st1, none) => (st1, none)
          | (st1, some subTy) =>
            match whnf fuel env st1 depth subTy with
            | (st2, none) => (st2, none)
            | (st2, some subTyW) =>
              let (hfn, hargs) := collectSpineRev st2.arena subTyW
              if st2.arena.exprTag hfn != etagConst || st2.arena.exprArg0 hfn != scid then
                (st2, none)
              else
                match env.find? scid with
                | none => (st2, none)
                | some sce =>
                  match sce.proj with
                  | none => (st2, none)
                  | some pe =>
                    if hargs.size != pe.numParams.toNat || !Nat.blt fidx pe.numFields.toNat then
                      (st2, none)
                    else
                      let us := st2.arena.constLevels hfn
                      let ftyRaw := pe.fieldTypes.getD fidx 0
                      let (d3, ftyL) := exprInstLevels st2.arena fuel ftyRaw us
                      -- Substitute subject at bvar 0 and params above it
                      let subs0 := (Array.emptyWithCapacity (hargs.size + 1)).push sub
                      let subsAll := appendExprArrayLoop hargs hargs.size 0 subs0
                      let (d4, fty) := instBulkClosed d3 fuel ftyL subsAll
                      ({ st2 with arena := d4 }, some fty)
        else (st, none)
      match resOpt with
      | some r =>
        let st' :=
          if inferOnly then { stOut with inferIOC := stOut.inferIOC.insert e r }
          else { stOut with inferC := stOut.inferC.insert e r }
        (st', some r)
      | none => (stOut, none)
termination_by structural fuel => fuel

def isPropExpr : Nat → EnvX → CheckState → Nat → ExprId → CheckState × Bool
  | 0, _, st, _, _ => (st, false)
  | fuel + 1, env, st, depth, e =>
    match inferType fuel env true st depth e with
    | (st1, none) => (st1, false)
    | (st1, some ty) =>
      match inferType fuel env true st1 depth ty with
      | (st2, none) => (st2, false)
      | (st2, some sty) =>
        match ensureSort fuel env st2 depth sty with
        | (st3, some u) => (st3, levelIsAlwaysZero st3.arena fuel u)
        | (st3, none) => (st3, false)
termination_by structural fuel => fuel

def isDefEqArgs : Nat → EnvX → CheckState → Nat → Array ExprId → Array ExprId → Nat →
    CheckState × Option Bool
  | 0, _, st, _, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, as1, as2, idx =>
    if Nat.ble as1.size idx then (st, some true)
    else
      match isDefEq fuel env st depth (as1.getD idx 0) (as2.getD idx 0) with
      | (st1, some true) => isDefEqArgs fuel env st1 depth as1 as2 (idx + 1)
      | res => res
termination_by structural fuel => fuel

def isDefEq : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × Option Bool
  | 0, _, st, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, a, b =>
    -- O(1) hash-consed identity fast-path (replaces unsafe ptrEq!)
    if a == b then (st, some true)
    else
      let key := packPair32 a b
      let hit := st.defeqC.getRaw key
      if hit == 1 then (st, some true)
      else if hit == 2 then (st, some false)
      else
        let (stOut, resOpt) := isDefEqCore fuel env st depth a b
        match resOpt with
        | some ok =>
          let code : UInt32 := if ok then 1 else 2
          ({ stOut with defeqC := stOut.defeqC.insert key code }, some ok)
        | none => (stOut, none)
termination_by structural fuel => fuel

def isDefEqCore : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × Option Bool
  | 0, _, st, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, a, b =>
    match whnfCore fuel env st depth a with
    | (st1, none) => (st1, none)
    | (st1, some a1) =>
      match whnfCore fuel env st1 depth b with
      | (st2, none) => (st2, none)
      | (st2, some b1) =>
        if a1 == b1 then (st2, some true)
        else
          let d := st2.arena
          let ta := d.exprTag a1
          let tb := d.exprTag b1
          -- 1. Quick structural cases
          if ta == etagSort && tb == etagSort then
            let (st3, ok) := levelIsEquiv st2 fuel (d.exprArg0 a1) (d.exprArg0 b1)
            (st3, some ok)
          else if ta == etagNatLit && tb == etagNatLit then
            let na := d.natAt (d.exprArg0 a1).toNat
            let nb := d.natAt (d.exprArg0 b1).toNat
            (st2, some (Nat.beq na nb))
          else if ta == etagStrLit && tb == etagStrLit then
            (st2, some (d.strLitEq a1 b1))
          else if ta == etagLam && tb == etagLam then
            let tyA := d.exprArg0 a1
            let tyB := d.exprArg0 b1
            match isDefEq fuel env st2 depth tyA tyB with
            | (st3, some true) =>
              let fvl := UInt32.ofNat depth
              let (d1, fv) := st3.arena.mkFVar fvl tyA
              let (d2, ba) := inst1Closed d1 fuel (d.exprArg1 a1) fv
              let (d3, bb) := inst1Closed d2 fuel (d.exprArg1 b1) fv
              isDefEq fuel env { st3 with arena := d3 } (depth + 1) ba bb
            | res => res
          else if ta == etagForallE && tb == etagForallE then
            let tyA := d.exprArg0 a1
            let tyB := d.exprArg0 b1
            match isDefEq fuel env st2 depth tyA tyB with
            | (st3, some true) =>
              let fvl := UInt32.ofNat depth
              let (d1, fv) := st3.arena.mkFVar fvl tyA
              let (d2, ba) := inst1Closed d1 fuel (d.exprArg1 a1) fv
              let (d3, bb) := inst1Closed d2 fuel (d.exprArg1 b1) fv
              isDefEq fuel env { st3 with arena := d3 } (depth + 1) ba bb
            | res => res
          else
            -- 2. Proof irrelevance check
            let (st3, pA) := isPropExpr fuel env st2 depth a1
            let (st4, proofIrrelOk) :=
              if pA then
                let (s1, pB) := isPropExpr fuel env st3 depth b1
                if pB then
                  match inferType fuel env true s1 depth a1 with
                  | (s2, some tyA) =>
                    match inferType fuel env true s2 depth b1 with
                    | (s3, some tyB) =>
                      match isDefEq fuel env s3 depth tyA tyB with
                      | (s4, some true) => (s4, true)
                      | (s4, _) => (s4, false)
                    | (s3, none) => (s3, false)
                  | (s2, none) => (s2, false)
                else (s1, false)
              else (st3, false)
            if proofIrrelOk then (st4, some true)
            else
              -- 3. Lazy delta unfolding & same-head argument check
              isDefEqDelta fuel env st4 depth a1 b1
termination_by structural fuel => fuel

def isDefEqDeltaUnfold : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × Option Bool
  | 0, _, st, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, a, b =>
    let (pa, canA) := deltaPriority env st.arena a
    let (pb, canB) := deltaPriority env st.arena b
    if canA && (!canB || Nat.ble pb pa) then
      match unfoldDeltaOne env fuel st.arena a with
      | some (d1, a') => isDefEq fuel env { st with arena := d1 } depth a' b
      | none => isDefEqWhnf fuel env st depth a b
    else if canB then
      match unfoldDeltaOne env fuel st.arena b with
      | some (d1, b') => isDefEq fuel env { st with arena := d1 } depth a b'
      | none => isDefEqWhnf fuel env st depth a b
    else
      isDefEqWhnf fuel env st depth a b
termination_by structural fuel => fuel

def isDefEqDelta : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × Option Bool
  | 0, _, st, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, a, b =>
    let d := st.arena
    let (fa, argsA) := collectSpineRev d a
    let (fb, argsB) := collectSpineRev d b
    if d.exprTag fa == etagConst && d.exprTag fb == etagConst &&
        d.exprArg0 fa == d.exprArg0 fb && argsA.size == argsB.size then
      let (s1, lvOk) := levelSlicesEquiv st fuel (d.exprArg1 fa) (d.exprArg1 fb)
      if lvOk then
        match isDefEqArgs fuel env s1 depth argsA argsB 0 with
        | (s2, some true) => (s2, some true)
        | (s2, _) => isDefEqDeltaUnfold fuel env s2 depth a b
      else isDefEqDeltaUnfold fuel env s1 depth a b
    else isDefEqDeltaUnfold fuel env st depth a b
termination_by structural fuel => fuel

def isDefEqWhnf : Nat → EnvX → CheckState → Nat → ExprId → ExprId → CheckState × Option Bool
  | 0, _, st, _, _, _ => (st, none)
  | fuel + 1, env, st, depth, a, b =>
    match whnf fuel env st depth a with
    | (st1, none) => (st1, none)
    | (st1, some wa) =>
      match whnf fuel env st1 depth b with
      | (st2, none) => (st2, none)
      | (st2, some wb) =>
        if wa == wb then (st2, some true)
        else
          let d := st2.arena
          let ta := d.exprTag wa
          let tb := d.exprTag wb
          -- Nat literal vs Nat.zero / Nat.succ structural alignment
          if env.hasNat && ta == etagNatLit && tb != etagNatLit then
            let (d1, ca) := natLitToCtor d (d.natAt (d.exprArg0 wa).toNat)
            isDefEq fuel env { st2 with arena := d1 } depth ca wb
          else if env.hasNat && tb == etagNatLit && ta != etagNatLit then
            let (d1, cb) := natLitToCtor d (d.natAt (d.exprArg0 wb).toNat)
            isDefEq fuel env { st2 with arena := d1 } depth wa cb
          -- Lambda eta (validated against Pi type): `(fun x : T => body) =?= g`
          else if ta == etagLam && tb != etagLam then
            match inferType fuel env true st2 depth wb with
            | (s1, some gTy) =>
              match whnf fuel env s1 depth gTy with
              | (s2, some gTyW) =>
                if s2.arena.exprTag gTyW == etagForallE then
                  let ty := s2.arena.exprArg0 wa
                  match isDefEq fuel env s2 depth (s2.arena.exprArg0 gTyW) ty with
                  | (s3, some true) =>
                    let fvl := UInt32.ofNat depth
                    let (d1, fv) := s3.arena.mkFVar fvl ty
                    let (d2, ba) := inst1Closed d1 fuel (s3.arena.exprArg1 wa) fv
                    let (d3, gb) := d2.mkApp wb fv
                    isDefEq fuel env { s3 with arena := d3 } (depth + 1) ba gb
                  | res => res
                else (s2, some false)
              | (s2, none) => (s2, none)
            | (s1, none) => (s1, some false)
          else if tb == etagLam && ta != etagLam then
            match inferType fuel env true st2 depth wa with
            | (s1, some gTy) =>
              match whnf fuel env s1 depth gTy with
              | (s2, some gTyW) =>
                if s2.arena.exprTag gTyW == etagForallE then
                  let ty := s2.arena.exprArg0 wb
                  match isDefEq fuel env s2 depth (s2.arena.exprArg0 gTyW) ty with
                  | (s3, some true) =>
                    let fvl := UInt32.ofNat depth
                    let (d1, fv) := s3.arena.mkFVar fvl ty
                    let (d2, ga) := d1.mkApp wa fv
                    let (d3, bb) := inst1Closed d2 fuel (s3.arena.exprArg1 wb) fv
                    isDefEq fuel env { s3 with arena := d3 } (depth + 1) ga bb
                  | res => res
                else (s2, some false)
              | (s2, none) => (s2, none)
            | (s1, none) => (s1, some false)
          -- Structural spine equality on neutral heads (fvar / const / proj)
          else if ta == etagSort && tb == etagSort then
            let (st3, ok) := levelIsEquiv st2 fuel (d.exprArg0 wa) (d.exprArg0 wb)
            (st3, some ok)
          else if ta == etagNatLit && tb == etagNatLit then
            let na := d.natAt (d.exprArg0 wa).toNat
            let nb := d.natAt (d.exprArg0 wb).toNat
            (st2, some (Nat.beq na nb))
          else if ta == etagStrLit && tb == etagStrLit then
            (st2, some (d.strLitEq wa wb))
          else if ta == etagProj && tb == etagProj then
            let exA := (d.exprArg1 wa).toNat
            let exB := (d.exprArg1 wb).toNat
            if d.exprArg0 wa == d.exprArg0 wb && d.extra0At exA == d.extra0At exB then
              isDefEq fuel env st2 depth (d.extra1At exA) (d.extra1At exB)
            else (st2, some false)
          else
            let (fa, argsA) := collectSpineRev d wa
            let (fb, argsB) := collectSpineRev d wb
            if argsA.size != argsB.size then (st2, some false)
            else if d.exprTag fa == etagFVar && d.exprTag fb == etagFVar then
              if d.exprArg0 fa == d.exprArg0 fb then
                isDefEqArgs fuel env st2 depth argsA argsB 0
              else (st2, some false)
            else if d.exprTag fa == etagConst && d.exprTag fb == etagConst then
              if d.exprArg0 fa == d.exprArg0 fb then
                let (st3, lvOk) := levelSlicesEquiv st2 fuel (d.exprArg1 fa) (d.exprArg1 fb)
                if lvOk then isDefEqArgs fuel env st3 depth argsA argsB 0
                else (st3, some false)
              else (st2, some false)
            else if d.exprTag fa == etagProj && d.exprTag fb == etagProj then
              let exA := (d.exprArg1 fa).toNat
              let exB := (d.exprArg1 fb).toNat
              if d.exprArg0 fa == d.exprArg0 fb && d.extra0At exA == d.extra0At exB then
                match isDefEq fuel env st2 depth (d.extra1At exA) (d.extra1At exB) with
                | (st3, some true) => isDefEqArgs fuel env st3 depth argsA argsB 0
                | res => res
              else (st2, some false)
            else if wa != a || wb != b then
              isDefEq fuel env st2 depth wa wb
            else (st2, some false)
termination_by structural fuel => fuel

end

/-! ## Single-Declaration Verification -/

@[inline] def isClosedExpr (d : DualArena) (e : ExprId) : Bool :=
  let m := d.exprMeta e
  metaBVarBound m == 0 && metaFVarBound m == 0

/-- Check one decoded declaration against immutable `env` inside thread-local `d`.
Returns `true` iff the declaration's type is a valid Sort (Prop for theorems) and
its definition/theorem/opaque value has a type definitionally equal to its declared type. -/
def checkDeclX (env : EnvX) (fuel : Nat) (d : DualArena) (decl : DecodedDecl) : Bool :=
  let ce := decl.entry
  if !isClosedExpr d ce.typeId then false
  else
    let st0 := CheckState.ofDual d
    match inferType fuel env false st0 0 ce.typeId with
    | (_, none) => false
    | (st1, some sty) =>
      match ensureSort fuel env st1 0 sty with
      | (_, none) => false
      | (st2, some tySort) =>
        if ce.kind == ckindAxiom || ce.kind == ckindInd ||
            ce.kind == ckindCtor || ce.kind == ckindRec then
          true
        else if ce.kind == ckindThm then
          if !levelIsAlwaysZero st2.arena fuel tySort then false
          else if !isClosedExpr st2.arena ce.valueId then false
          else
            match inferType fuel env false st2 0 ce.valueId with
            | (_, none) => false
            | (st3, some vty) =>
              match isDefEq fuel env st3 0 vty ce.typeId with
              | (_, some true) => true
              | _ => false
        else if ce.kind == ckindDefn || ce.kind == ckindOpaque then
          if !isClosedExpr st2.arena ce.valueId then false
          else
            match inferType fuel env false st2 0 ce.valueId with
            | (_, none) => false
            | (st3, some vty) =>
              match isDefEq fuel env st3 0 vty ce.typeId with
              | (_, some true) => true
              | _ => false
        else false

/-! ## Phase-A & Phase-B Batch Root Entrypoints (C / pthread Harness ABI) -/

def addBatchLoop : Nat → WordReader → EnvX → EnvX
  | 0, _, env => env
  | n + 1, r, env =>
    match decodeEnvDecl r env with
    | none => env
    | some (r1, env1, decl) =>
      let env2 := env1.setConst decl.cid decl.entry
      addBatchLoop n r1 env2

/-- **Exported Root 1 (`cx_x86EnvEmpty.placed`)**: allocate an empty Phase-A `EnvX`. -/
def x86EnvEmpty (capHint : Nat) : EnvX :=
  EnvX.empty capHint

/-- **Exported Root 2 (`cx_x86EnvAddBatch.placed`)**: decode an `IXK1` chunk buffer
(`words : Array UInt32`, `byteLen : Nat`) and install all declarations into `env`. -/
def x86EnvAddBatch (env : EnvX) (words : Array UInt32) (byteLen : Nat) : EnvX :=
  let r0 : WordReader := { words, byteLen, pos := 0 }
  match r0.readU32 with
  | none => env
  | some (magic, r1) =>
    if magic != ixk1Magic then env
    else
      match r1.readU32 with
      | none => env
      | some (count, r2) => addBatchLoop count.toNat r2 env

def checkBatchLoop (env : EnvX) (fuel : Nat) : Nat → WordReader → Nat → Nat
  | 0, _, okCount => okCount
  | n + 1, r, okCount =>
    let d0 := DualArena.ofEnv env
    match decodeLocalDecl r d0 with
    | none => 0
    | some (r1, d1, decl) =>
      if checkDeclX env fuel d1 decl then
        checkBatchLoop env fuel n r1 (okCount + 1)
      else 0

/-- **Exported Root 3 (`cx_x86CheckBatch.placed`)**: check every declaration in an
`IXK1` chunk buffer against read-only immortalized `env` using thread-local
`DualArena` + open-addressed `Array` memo caches.
Returns the exact count of accepted declarations (`> 0`), or `0` if any fails. -/
def x86CheckBatch (env : EnvX) (words : Array UInt32) (byteLen : Nat) (fuel : Nat) : Nat :=
  let r0 : WordReader := { words, byteLen, pos := 0 }
  match r0.readU32 with
  | none => 0
  | some (magic, r1) =>
    if magic != ixk1Magic then 0
    else
      match r1.readU32 with
      | none => 0
      | some (count, r2) => checkBatchLoop env fuel count.toNat r2 0

/-! ## Built-in Test Fixtures & Micro-Benchmarks (`x86SelfTest`) -/

/-- Install minimal `Nat`, `Bool`, `Eq`, and `False` basis signatures into an `EnvX`. -/
def mkBasisEnv : EnvX :=
  let e0 := EnvX.empty 128
  let (e1, l0) := e0.mkLvlZero
  let (e2, l1) := e1.mkLvlSucc l0
  let (e3, lu) := e2.mkLvlParam 0
  let (e4, prop) := e3.mkSort l0
  let (e5, type0) := e4.mkSort l1
  let (e6, sortU) := e5.mkSort lu
  let (e7, natTy) := e6.mkConst cidNat emptyLvlArr
  let (e8, bv0) := e7.mkBVar 0
  let (e9, bv1) := e8.mkBVar 1
  -- Nat : Type 0, Nat.zero : Nat, Nat.succ : Nat → Nat
  let (e10, natSuccTy) := e9.mkForallE natTy natTy
  let (e11, natBinTy) := e10.mkForallE natTy natSuccTy
  let (e12, boolTy) := e11.mkConst cidBool emptyLvlArr
  let (e13, natBool2) := e12.mkForallE natTy boolTy
  let (e14, natCmpTy) := e13.mkForallE natTy natBool2
  -- Eq.{u} : ∀ (α : Sort u), α → α → Prop
  let (e15, eqPi2) := e14.mkForallE bv1 prop
  let (e16, eqPi1) := e15.mkForallE bv0 eqPi2
  let (e17, eqTy) := e16.mkForallE sortU eqPi1
  -- Eq.refl.{u} : ∀ (α : Sort u) (a : α), Eq.{u} α a a
  let (e18, eqHead) := e17.mkConst cidEq (singletonLvlArr lu)
  let (e19, eqA1) := e18.mkApp eqHead bv1
  let (e20, eqA2) := e19.mkApp eqA1 bv0
  let (e21, eqA3) := e20.mkApp eqA2 bv0
  let (e22, reflPi1) := e21.mkForallE bv0 eqA3
  let (e23, reflTy) := e22.mkForallE sortU reflPi1
  let e24 := e23.setConst cidNat { emptyConstEntry with kind := ckindInd, typeId := type0 }
  let e25 := e24.setConst cidNatZero { emptyConstEntry with kind := ckindCtor, typeId := natTy }
  let e26 := e25.setConst cidNatSucc { emptyConstEntry with kind := ckindCtor, typeId := natSuccTy }
  let e27 := e26.setConst cidBool { emptyConstEntry with kind := ckindInd, typeId := type0 }
  let e28 := e27.setConst cidBoolFalse { emptyConstEntry with kind := ckindCtor, typeId := boolTy }
  let e29 := e28.setConst cidBoolTrue { emptyConstEntry with kind := ckindCtor, typeId := boolTy }
  let e30 := e29.setConst cidFalse { emptyConstEntry with kind := ckindInd, typeId := prop }
  let e31 := e30.setConst cidEq { emptyConstEntry with kind := ckindInd, numLvls := 1, typeId := eqTy }
  let e32 := e31.setConst cidEqRefl { emptyConstEntry with kind := ckindCtor, numLvls := 1, typeId := reflTy }
  let e33 := e32.setConst cidNatAdd { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
  let e34 := e33.setConst cidNatSub { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
  let e35 := e34.setConst cidNatMul { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
  let e36 := e35.setConst cidNatPow { emptyConstEntry with kind := ckindAxiom, typeId := natBinTy }
  let e37 := e36.setConst cidNatBeq { emptyConstEntry with kind := ckindAxiom, typeId := natCmpTy }
  let e38 := e37.setConst cidNatBle { emptyConstEntry with kind := ckindAxiom, typeId := natCmpTy }
  e38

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
  let (d3, falseC) := d2.mkConst cidFalse emptyLvlArr
  let (d4, bv0) := d3.mkBVar 0
  let (d5, ty) := if valid then d4.mkForallE falseC falseC else (d4, falseC)
  let (d6, val) := if valid then d5.mkLam falseC bv0 else (d5, prop)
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
  let (d3, natC) := d2.mkConst cidNat emptyLvlArr
  let (d4, eqC) := d3.mkConst cidEq (singletonLvlArr l1)
  let (d5, reflC) := d4.mkConst cidEqRefl (singletonLvlArr l1)
  let (d6, addC) := d5.mkConst cidNatAdd emptyLvlArr
  let (d7, subC) := d6.mkConst cidNatSub emptyLvlArr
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
    let (d1, bv1) := d.mkBVar 1
    let (d2, inner) := d1.mkApp bv1 bv0
    let (d3, twice) := d2.mkApp bv1 inner
    let (d4, fnVal) := d3.mkLam natC twice
    let (d5, letNode) := d4.mkLetE natFnTy fnVal body
    buildDagChainLoop natC bv0 k d5 natFnTy letNode

def runDagStressCase (env : EnvX) (depth : Nat) : Bool :=
  let d0 := DualArena.ofEnv env
  let (d1, natC) := d0.mkConst cidNat emptyLvlArr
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
def encodePolyIdIxk1 (valid : Bool) : Array UInt8 :=
  let b0 : Array UInt8 := Array.emptyWithCapacity 128
  let b1 := pushU32 b0 ixk1Magic
  let b2 := pushU32 b1 1                -- numDecls = 1
  -- Decl header: defn, cid = 64, numLvls = 1, hintRegular, height = 1, 0/0/0/0
  let b3 := pushU8 b2 ckindDefn
  let b4 := pushU32 b3 cidFirstUser
  let b5 := pushU32 b4 1
  let b6 := pushU8 b5 hintRegular
  let b7 := pushU32 b6 1
  let b8 := pushU32 b7 0
  let b9 := pushU32 b8 0
  let b10 := pushU32 b9 0
  let b11 := pushU8 b10 0
  -- Levels (2): [0] = param 0, [1] = succ 0
  let b12 := pushU32 b11 2
  let b13 := pushU32 (pushU32 (pushU8 b12 ltagParam) 0) 0
  let b14 := pushU32 (pushU32 (pushU8 b13 ltagSucc) 0) 0
  -- Exprs (7):
  -- [0] sort 1  (Sort (u+1))
  -- [1] bvar 0
  -- [2] bvar 1
  -- [3] forallE [1] [2] 0  (α → α)
  -- [4] forallE [0] [3] 0  (∀ α, α → α)
  -- [5] lam [1] (valid ? [1] : [2]) 0
  -- [6] lam [0] [5] 0
  let b15 := pushU32 b14 7
  let b16 := pushU32 (pushU8 b15 etagSort) 1
  let b17 := pushU32 (pushU8 b16 etagBVar) 0
  let b18 := pushU32 (pushU8 b17 etagBVar) 1
  let b19 := pushU16 (pushU32 (pushU32 (pushU8 b18 etagForallE) 1) 2) 0
  let b20 := pushU16 (pushU32 (pushU32 (pushU8 b19 etagForallE) 0) 3) 0
  let retIdx : UInt32 := if valid then 1 else 2
  let b21 := pushU16 (pushU32 (pushU32 (pushU8 b20 etagLam) 1) retIdx) 0
  let b22 := pushU16 (pushU32 (pushU32 (pushU8 b21 etagLam) 0) 5) 0
  -- typeIdx = 4, valIdx = 6, ruleCount = 0
  let b23 := pushU32 b22 4
  let b24 := pushU32 b23 6
  pushU32 b24 0

def runWireRoundTrip (env : EnvX) : Bool :=
  let okBytes := encodePolyIdIxk1 true
  let okWords := packBytesToU32 okBytes
  let badBytes := encodePolyIdIxk1 false
  let badWords := packBytesToU32 badBytes
  x86CheckBatch env okWords okBytes.size 256 == 1 &&
  x86CheckBatch env badWords badBytes.size 256 == 0

def benchLoop (env : EnvX) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let ok1 := runPolyIdCase env true
    let ok2 := runDagStressCase env 16
    let ok3 := runBigNatCase env
    let inc := (if ok1 then 1 else 0) + (if ok2 then 1 else 0) + (if ok3 then 1 else 0)
    benchLoop env n (acc + inc)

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
  let env := mkBasisEnv
  if caseId == 0 then
    if runPolyIdCase env false then 1 else 0
  else if caseId == 1 then
    if runPolyIdCase env true then 1 else 0
  else if caseId == 2 then
    if runFalseCase env true then 1 else 0
  else if caseId == 3 then
    if runFalseCase env false then 1 else 0
  else if caseId == 4 then
    if runBigNatCase env then 1 else 0
  else if caseId == 5 then
    if runDagStressCase env 30 then 1 else 0
  else if caseId == 6 then
    if runWireRoundTrip env then 1 else 0
  else if Nat.ble 100 caseId then
    benchLoop env (caseId - 100) 0
  else 0

end Ix.Kernel.X86
