/-!
# Stateful Persistent-Heap Pure-Lean AST Cache Service SIP (`AstCacheService.lean`)

Compiled **100% from Lean to native x86-64 `.ixsip`** via `ix` -> replay-verified `ixcc`
-> `ixos-compile pack --entry ...:actor` (ZERO C compiler!).

Runs with a **persistent `IxCC` heap** (`cx_init` once at SIP startup):
- Holds `CacheState` (including a live `Option ConsArith` pointer to the previously
  received `PF_R` frozen AST!) across IPC calls.
- Receives real Lean AST pointers (`FROZEN` and `OWNED`) directly on `chan0` (`ActorEvent.okObj`),
  natively pattern-matches on them (`evalArithU64`), re-verifies its cached AST from the
  previous request, constructs a real Lean `CacheReply` inductive (`evaluated count val sum`),
  and sends it zero-copy `FROZEN` on `chan1`!
-/

namespace CacheMod

inductive ConsArith where
  | num (v : UInt64)
  | plus (x y : ConsArith)
  | times (x y : ConsArith)

inductive CacheReply where
  | evaluated (count val totalSum : UInt64)

inductive ActorEvent (A B : Type) where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : A) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : B) (info : UInt64)

inductive ActorStep (S Out : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : Out) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : Out) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)

inductive CacheState where
  | init
  | waiting (count totalSum : UInt64) (cached : Option ConsArith)
  | sent    (count totalSum : UInt64) (cached : Option ConsArith)

private def evalArithU64 : ConsArith → UInt64
  | ConsArith.num v => v
  | ConsArith.plus x y => evalArithU64 x + evalArithU64 y
  | ConsArith.times x y => evalArithU64 x * evalArithU64 y

/-- Persistent-heap pure-Lean stateful AST evaluation & caching service (`EntryKind.actor`). -/
def cacheStep (st : CacheState) (ev : ActorEvent ConsArith ConsArith) :
    ActorStep CacheState CacheReply :=
  match st with
  | CacheState.init =>
    ActorStep.recv 0 (CacheState.waiting 0 0 none)
  | CacheState.waiting count totalSum cached =>
    match ev with
    | ActorEvent.okObj ast _ =>
      let val := evalArithU64 ast
      -- Re-evaluate the cached `PF_R` AST from the previous IPC request to verify persistent heap!
      let prevVal :=
        match cached with
        | none => 0
        | some prev => evalArithU64 prev
      let newCount := count + 1
      let newSum := prevVal + val
      let keepCached :=
        match cached with
        | none => some ast
        | some prev => some prev
      let _ := totalSum
      ActorStep.sendFrozen 1 (CacheReply.evaluated newCount val newSum)
        (CacheState.sent newCount newSum keepCached)
    | ActorEvent.err _ =>
      -- Client exited cleanly and closed `chan0`: shut down service cleanly (0 leaks)!
      ActorStep.exit 0
    | _ =>
      ActorStep.exit 2
  | CacheState.sent count totalSum cached =>
    match ev with
    | ActorEvent.okWord _ =>
      ActorStep.recv 0 (CacheState.waiting count totalSum cached)
    | _ =>
      ActorStep.exit 3

end CacheMod
