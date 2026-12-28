/-
  Ix.Frontend.MetaIr.VirtState: Tagged Immutable Values (`Val`) & Deterministic
  Virtualized Runtime State (`IrState`) for `Ix.Frontend.MetaIr`.

  Provides:
  - 16-variant tagged immutable `Val` (`scalar`, `nat`, `int`, `str`, `bytes`,
    `floatBits`, `ctor`, `array`, `closure`, `ref`, `thunk`, `exprHandle`,
    `levelHandle`, `envHandle`, `extStateHandle`, `nameHandle`).
  - Deterministic `Val.beqFuel` and `Val.canonHashFuel` (Murmur64 `mixHash` —
    zero host pointer leakage).
  - Pure `HeapSlot` arena for `ST.Ref`, `Thunk`, `Task`, `Promise`, no-op `Mutex`,
    virtual stdio streams (`withIsolatedStreams`), and virtual scratch tmpfs.
  - Deterministic `IrState` carrying `fuel`, `heap`, `heartbeats`, seeded `rngState`,
    virtual stdio buffers, message log, monotonic content-interned arena IDs for
    `ptrAddrUnsafe`/`ShareCommon`, nullary `initialize` memo cache, and pure
    `saveSnapshot`/`restoreSnapshot` rollback support.

  Zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`, 100% first-order.
-/
module

public import Ix.Frontend.MetaIr.IR

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.MetaIr

/-! ## Section 1: Pure `mixHash` & `mixHash32` Matching Lean 4.37 -/

/-- Exact Lean 4.37 `lean_uint64_mix_hash` (`runtime/hash.h`). -/
@[inline] def mixHash64 (h1 h2 : UInt64) : UInt64 :=
  let m : UInt64 := 0xc6a4a7935bd1e995
  let k := h2 * m
  let k := k ^^^ (k >>> 47)
  let k := k ^^^ m
  let h := h1 ^^^ k
  h * m

/-- Exact Lean 4.37 `lean_uint32_mix_hash` (`lean.h`). -/
@[inline] def mixHash32 (h1 h2 : UInt32) : UInt32 :=
  let k := h2 * 0xcc9e2d51
  let k := k ^^^ (k >>> 15)
  let k := k * 0x1b873593
  let h := h1 ^^^ k
  let h := (h <<< 13) ||| (h >>> 19)
  h * 5 + 0xe6546b64

/-- Deterministic FNV/Murmur hash of a `ByteArray` using structural `Nat` recursion. -/
def hashBytesAux (bs : ByteArray) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < bs.size then
      let b := (bs.data[i]'h).toUInt64
      hashBytesAux bs rem (i + 1) (mixHash64 acc (b + 0x9e3779b97f4a7c15))
    else acc

def hashByteArray (bs : ByteArray) : UInt64 :=
  hashBytesAux bs bs.size 0 (mixHash64 11 bs.size.toUInt64)

def hashString (s : String) : UInt64 :=
  hashByteArray s.toUTF8

def hashIrName : IrName → UInt64
  | .anonymous => 1723
  | .str p s => mixHash64 (hashIrName p) (hashString s)
  | .num p n => mixHash64 (hashIrName p) n.toUInt64

/-! ## Section 2: Tagged Immutable `Val` (All 16 Variants) -/

/-- Tagged immutable runtime value in `MetaIr`.
    Zero raw pointers, zero RC headers, zero in-place aliasing hazards. -/
inductive Val where
  | scalar (v : UInt64)
  | nat (v : Nat)
  | int (v : Int)
  | str (v : String)
  | bytes (v : ByteArray)
  | floatBits (bits : UInt64) (isFloat32 : Bool := false)
  | ctor (tag : Nat) (objs : Array Val) (scalars : ByteArray)
  | array (elems : Array Val)
  | closure (fnName : IrName) (arity : Nat) (captured : Array Val)
  | ref (id : Nat)
  | thunk (id : Nat)
  | exprHandle (id : Nat)
  | levelHandle (id : Nat)
  | envHandle (id : Nat)
  | extStateHandle (id : Nat)
  | nameHandle (name : IrName)
  deriving Inhabited

namespace Val

@[inline] def unit : Val := .scalar 0
@[inline] def ofBool (b : Bool) : Val := .scalar (if b then 1 else 0)
@[inline] def mkCtor (tag : Nat) (objs : Array Val) : Val := .ctor tag objs ByteArray.empty

/-- `EST.Out.ok a` (constructor tag 0, 1 object field `a`, world erased). -/
@[inline] def estOk (v : Val) : Val := .ctor 0 #[v] ByteArray.empty

/-- `EST.Out.error e` (constructor tag 1, 1 object field `e`, world erased). -/
@[inline] def estError (e : Val) : Val := .ctor 1 #[e] ByteArray.empty

/-- `IO.Error.userError msg` (constructor tag 18 of `IO.Error`). -/
@[inline] def ioUserError (msg : String) : Val := .ctor 18 #[.str msg] ByteArray.empty

/-- `Option.none` (constructor tag 0, 0 fields). -/
@[inline] def optNone : Val := .ctor 0 #[] ByteArray.empty

/-- `Option.some v` (constructor tag 1, 1 object field). -/
@[inline] def optSome (v : Val) : Val := .ctor 1 #[v] ByteArray.empty

/-- `Prod.mk a b` (constructor tag 0, 2 object fields). -/
@[inline] def pair (a b : Val) : Val := .ctor 0 #[a, b] ByteArray.empty

/-- Extract constructor/enum tag for `case` dispatch. -/
def tag? : Val → Option Nat
  | .ctor tag _ _ => some tag
  | .scalar v => some v.toNat
  | _ => none

/-- Extract `Bool` from scalar or 0-field enum constructor. -/
def asBool? : Val → Option Bool
  | .scalar v => some (v != 0)
  | .ctor tag _ _ => some (tag != 0)
  | _ => none

/-- Extract `Nat` from `.nat`, `.scalar`, or 0-field scalar ctor. -/
def asNat? : Val → Option Nat
  | .nat n => some n
  | .scalar v => some v.toNat
  | _ => none

/-- Extract `Int` from `.int` or `.nat`. -/
def asInt? : Val → Option Int
  | .int i => some i
  | .nat n => some (Int.ofNat n)
  | _ => none

/-- Extract `UInt64` scalar bits from `.scalar`, `.floatBits`, `.nat`, or 0-field ctor. -/
def asUInt64? : Val → Option UInt64
  | .scalar v => some v
  | .floatBits b _ => some b
  | .nat n => some n.toUInt64
  | .ctor tag objs scalars =>
    if objs.isEmpty && scalars.isEmpty then some tag.toUInt64 else none
  | _ => none

/-- Extract `String`. -/
def asStr? : Val → Option String
  | .str s => some s
  | _ => none

/-- Extract `ByteArray`. -/
def asBytes? : Val → Option ByteArray
  | .bytes b => some b
  | _ => none

/-- Extract `Array Val`. -/
def asArray? : Val → Option (Array Val)
  | .array a => some a
  | _ => none

/-- Extract IEEE-754 bit pattern. -/
def asFloatBits? : Val → Option UInt64
  | .floatBits b _ => some b
  | .scalar v => some v
  | _ => none

/-- Lean 4.37 runtime object tag (`getObjTagNat`). -/
def objTagNat : Val → Nat
  | .ctor tag _ _ => tag
  | .scalar v => v.toNat
  | .closure .. => 245
  | .array .. => 246
  | .bytes .. => 248
  | .str .. => 249
  | .nat _ | .int _ => 250
  | .thunk _ => 251
  | .ref _ => 253
  | .floatBits .. => 0
  | .exprHandle _ | .levelHandle _ | .envHandle _ | .extStateHandle _ | .nameHandle _ => 254

/-- Whether Lean's runtime considers this value an immediate scalar (`isScalarObj`). -/
def isScalarObj : Val → Bool
  | .scalar _ => true
  | .ctor _ objs scalars => objs.isEmpty && scalars.isEmpty
  | .nat n => n < 0x8000000000000000
  | _ => false

/- Pure `Nat`-fuelled structural equality on `Val` (100% structural `Nat.rec`, zero `WellFounded.fix`). -/
mutual
  def beqFuel : Nat → Val → Val → Bool
    | 0, _, _ => false
    | fuel + 1, v1, v2 =>
      match v1, v2 with
      | .scalar a, .scalar b => a == b
      | .nat a, .nat b => a == b
      | .int a, .int b => a == b
      | .str a, .str b => a == b
      | .bytes a, .bytes b => a.data == b.data
      | .floatBits a f1, .floatBits b f2 => a == b && f1 == f2
      | .ctor t1 o1 s1, .ctor t2 o2 s2 =>
        t1 == t2 && s1.data == s2.data && o1.size == o2.size && beqArrayFuel fuel o1 o2 0
      | .array a1, .array a2 =>
        a1.size == a2.size && beqArrayFuel fuel a1 a2 0
      | .closure fn1 ar1 c1, .closure fn2 ar2 c2 =>
        fn1 == fn2 && ar1 == ar2 && c1.size == c2.size && beqArrayFuel fuel c1 c2 0
      | .ref a, .ref b => a == b
      | .thunk a, .thunk b => a == b
      | .exprHandle a, .exprHandle b => a == b
      | .levelHandle a, .levelHandle b => a == b
      | .envHandle a, .envHandle b => a == b
      | .extStateHandle a, .extStateHandle b => a == b
      | .nameHandle a, .nameHandle b => a == b
      | _, _ => false

  def beqArrayFuel : Nat → Array Val → Array Val → Nat → Bool
    | 0, a1, _, i => !(i < a1.size)
    | fuel + 1, a1, a2, i =>
      if h1 : i < a1.size then
        if h2 : i < a2.size then
          if beqFuel fuel (a1[i]'h1) (a2[i]'h2) then
            beqArrayFuel fuel a1 a2 (i + 1)
          else false
        else false
      else true
end

def beq (v1 v2 : Val) : Bool := beqFuel 65536 v1 v2

instance : BEq Val where beq := Val.beq

/- Pure deterministic `Nat`-fuelled structural hash on `Val` (`ShareCommon.Object.hash`,
   100% structural `Nat.rec`, zero `WellFounded.fix`). -/
mutual
  def canonHashFuel : Nat → Val → UInt64
    | 0, _ => 0x517cc1b727220a95
    | fuel + 1, v =>
      match v with
      | .scalar x => mixHash64 1 x
      | .nat n => mixHash64 2 n.toUInt64
      | .int (.ofNat n) => mixHash64 3 n.toUInt64
      | .int (.negSucc n) => mixHash64 4 n.toUInt64
      | .str s => mixHash64 5 (hashString s)
      | .bytes bs => mixHash64 6 (hashByteArray bs)
      | .floatBits bits f32 => mixHash64 (if f32 then 7 else 8) bits
      | .ctor tag objs scalars =>
        let h0 := mixHash64 9 tag.toUInt64
        let h1 := hashArrayFuel fuel objs 0 h0
        mixHash64 h1 (hashByteArray scalars)
      | .array elems =>
        hashArrayFuel fuel elems 0 (mixHash64 10 elems.size.toUInt64)
      | .closure fn ar cap =>
        let h0 := mixHash64 (mixHash64 11 (hashIrName fn)) ar.toUInt64
        hashArrayFuel fuel cap 0 h0
      | .ref id => mixHash64 12 id.toUInt64
      | .thunk id => mixHash64 13 id.toUInt64
      | .exprHandle id => mixHash64 14 id.toUInt64
      | .levelHandle id => mixHash64 15 id.toUInt64
      | .envHandle id => mixHash64 16 id.toUInt64
      | .extStateHandle id => mixHash64 17 id.toUInt64
      | .nameHandle n => mixHash64 18 (hashIrName n)

  def hashArrayFuel : Nat → Array Val → Nat → UInt64 → UInt64
    | 0, _, _, acc => acc
    | fuel + 1, arr, i, acc =>
      if h : i < arr.size then
        hashArrayFuel fuel arr (i + 1) (mixHash64 acc (canonHashFuel fuel (arr[i]'h)))
      else acc
end

def canonHash (v : Val) : UInt64 := canonHashFuel 65536 v

/- Pure `Nat`-fuelled debug string rendering for `Val` (zero `WellFounded.fix`). -/
mutual
  def toDebugStringFuel : Nat → Val → String
    | 0, _ => "..."
    | fuel + 1, v =>
      match v with
      | .scalar x => s!"scalar({x})"
      | .nat n => s!"nat({n})"
      | .int i => s!"int({i})"
      | .str s => s!"str({repr s})"
      | .bytes bs => s!"bytes(len={bs.size})"
      | .floatBits b f32 => if f32 then s!"f32bits({b})" else s!"f64bits({b})"
      | .ctor tag objs scalars =>
        let inner := joinArrayFuel fuel objs 0 ""
        s!"ctor({tag}, [{inner}], sbytes={scalars.size})"
      | .array elems =>
        let inner := joinArrayFuel fuel elems 0 ""
        s!"#[{inner}]"
      | .closure fn ar cap => s!"closure({fn}/{ar}, cap={cap.size})"
      | .ref id => s!"ref({id})"
      | .thunk id => s!"thunk({id})"
      | .exprHandle id => s!"expr({id})"
      | .levelHandle id => s!"level({id})"
      | .envHandle id => s!"env({id})"
      | .extStateHandle id => s!"extState({id})"
      | .nameHandle n => s!"name({n})"

  def joinArrayFuel : Nat → Array Val → Nat → String → String
    | 0, _, _, acc => acc
    | fuel + 1, arr, i, acc =>
      if h : i < arr.size then
        let s := toDebugStringFuel fuel (arr[i]'h)
        let acc' := if acc.isEmpty then s else acc ++ ", " ++ s
        joinArrayFuel fuel arr (i + 1) acc'
      else acc
end

def toDebugString (v : Val) : String := toDebugStringFuel 256 v

end Val

/-! ## Section 3: Virtual Heap Slots, Messages, Errors & Target Config -/

/-- Standard stream identity for virtual stdio (`withIsolatedStreams`, `#guard_msgs`). -/
inductive VirtStreamKind where
  | stdin
  | stdout
  | stderr
  | buffer
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Typed slot stored in `IrState.heap` for all deterministically virtualized mutable/lazy objects. -/
inductive HeapSlot where
  | refCell (val : Val)
  | thunkPending (fn : Val)
  | thunkEvaluated (val : Val)
  | taskPending (fn : Val)
  | taskDone (val : Val) (canceled : Bool)
  | promisePending
  | promiseResolved (val : Val)
  | mutexCell (locked : Bool)
  | streamCell (kind : VirtStreamKind) (buf : ByteArray) (readPos : Nat)
  | tmpFileCell (path : String) (buf : ByteArray)
  | tmpDirCell (path : String)
  deriving BEq, Inhabited

/-- Virtual message log severity. -/
inductive IrSeverity where
  | trace
  | info
  | warning
  | error
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structured message recorded by `dbgTrace`, `panicCore`, or `Core` diagnostics. -/
structure IrMessage where
  severity : IrSeverity
  text     : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structured fail-closed execution error for `MetaIr`. -/
inductive IrError where
  | outOfFuel
  | impureExternNotAllowed (name : String)
  | unknownDecl (name : String)
  | unknownExtern (name : String)
  | unboundVar (reg : Nat)
  | invalidCtorProj (detail : String)
  | invalidScalarAccess (detail : String)
  | invalidCaseTag (tag : Nat)
  | invalidHeapSlot (id : Nat) (expected : String)
  | notCallable (detail : String)
  | arityMismatch (fn : String) (expected actual : Nat)
  | unreachableReached (fn : String)
  | typeMismatch (expected actual : String)
  | hostCallbackUnavailable (op : String)
  | sorryDepRejected (decl : String) (sorryName : String)
  | panicTriggered (msg : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Fixed immutable Lean 4.37 target constants (zero host OS/arch non-determinism). -/
structure VirtConfig where
  leanMajor           : Nat    := 4
  leanMinor           : Nat    := 37
  leanPatch           : Nat    := 1
  isRelease           : Bool   := true
  specialDesc         : String := ""
  githash             : String := "ix-metair-v4.37.1"
  wordBits            : Nat    := 64
  isLinux             : Bool   := true
  isOSX               : Bool   := false
  isWindows           : Bool   := false
  isEmscripten        : Bool   := false
  platformTarget      : String := "x86_64-unknown-linux-gnu"
  hardwareConcurrency : Nat    := 1
  closureMaxArgs      : Nat    := 16
  maxCtorNumObjs      : Nat    := 255
  maxCtorScalarsSize  : Nat    := 1023
  maxCtorTag          : Nat    := 243
  maxSmallNat         : Nat    := 0x7FFFFFFFFFFFFFFF
  libuvVersion        : String := "0.0.0-virtual"
  opensslVersion      : String := "0.0.0-virtual"
  buildType           : String := "Release"
  failOnPanic         : Bool   := false
  rejectSorryDeps     : Bool   := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Section 4: Deterministic Pure `IrState` & Snapshot Rollback -/

/-- Pure deterministic virtual machine state for `Ix.Frontend.MetaIr`.
    Zero host pointer addresses, zero wall-clock time, zero OS randomness, zero `IO`. -/
structure IrState where
  fuel          : Nat
  heap          : Array HeapSlot
  heartbeats    : Nat
  rngState      : UInt64
  stdoutBuf     : ByteArray
  stderrBuf     : ByteArray
  stdinBuf      : ByteArray
  stdinPos      : Nat
  /-- Active virtual stream handles (swappable by `IO.setStdin`/`setStdout`/`setStderr`
      for `withIsolatedStreams` and `#guard_msgs`!). -/
  curStdin      : Val
  curStdout     : Val
  curStderr     : Val
  messages      : Array IrMessage
  /-- Strictly monotonic deterministic arena ID counter for `ptrAddrUnsafe` & `ShareCommon`. -/
  nextArenaId   : Nat
  /-- Deterministic canonical value → arenaId table for `ptrAddrUnsafe` & `ShareCommon`. -/
  shareTable    : Array (Val × Nat)
  /-- Nullary declaration / `initialize` memoization cache. -/
  initCache     : Array (IrName × Val)
  initializing  : Bool
  panicFlag     : Bool
  nextTmpId     : Nat
  config        : VirtConfig
  deriving BEq, Inhabited

/-- Pure snapshot of mutable virtual state for `saveState`/`restore`/`observing?` rollback. -/
structure IrSnapshot where
  heap        : Array HeapSlot
  stdoutBuf   : ByteArray
  stderrBuf   : ByteArray
  stdinPos    : Nat
  curStdin    : Val
  curStdout   : Val
  curStderr   : Val
  messages    : Array IrMessage
  nextArenaId : Nat
  shareTable  : Array (Val × Nat)
  initCache   : Array (IrName × Val)
  panicFlag   : Bool
  nextTmpId   : Nat
  deriving BEq, Inhabited

namespace IrState

/-- Canonical default virtual stream IDs pre-allocated in `IrState.init`:
    slot `0` = stdin, slot `1` = stdout, slot `2` = stderr. -/
def STDIN_SLOT  : Nat := 0
def STDOUT_SLOT : Nat := 1
def STDERR_SLOT : Nat := 2

/-- Construct a fresh deterministic `IrState` with given `fuel`, `rngSeed`, and `config`. -/
def init (fuel : Nat := 100000) (rngSeed : UInt64 := 0x9e3779b97f4a7c15)
    (config : VirtConfig := {}) (stdinBuf : ByteArray := ByteArray.empty) : IrState :=
  let initHeap : Array HeapSlot := #[
    .streamCell .stdin ByteArray.empty 0,
    .streamCell .stdout ByteArray.empty 0,
    .streamCell .stderr ByteArray.empty 0
  ]
  {
    fuel
    heap := initHeap
    heartbeats := 0
    rngState := if rngSeed == 0 then 0x9e3779b97f4a7c15 else rngSeed
    stdoutBuf := ByteArray.empty
    stderrBuf := ByteArray.empty
    stdinBuf
    stdinPos := 0
    curStdin := .ref STDIN_SLOT
    curStdout := .ref STDOUT_SLOT
    curStderr := .ref STDERR_SLOT
    messages := #[]
    nextArenaId := 1
    shareTable := #[]
    initCache := #[]
    initializing := false
    panicFlag := false
    nextTmpId := 0
    config
  }

/-- Capture a rollback snapshot of all virtual heap, stream, and memoization state. -/
def saveSnapshot (st : IrState) : IrSnapshot := {
  heap := st.heap
  stdoutBuf := st.stdoutBuf
  stderrBuf := st.stderrBuf
  stdinPos := st.stdinPos
  curStdin := st.curStdin
  curStdout := st.curStdout
  curStderr := st.curStderr
  messages := st.messages
  nextArenaId := st.nextArenaId
  shareTable := st.shareTable
  initCache := st.initCache
  panicFlag := st.panicFlag
  nextTmpId := st.nextTmpId
}

/-- Restore virtual state to a previous snapshot (preserves `fuel`, `heartbeats`, `rngState`, `config`). -/
def restoreSnapshot (st : IrState) (snap : IrSnapshot) : IrState := {
  st with
  heap := snap.heap
  stdoutBuf := snap.stdoutBuf
  stderrBuf := snap.stderrBuf
  stdinPos := snap.stdinPos
  curStdin := snap.curStdin
  curStdout := snap.curStdout
  curStderr := snap.curStderr
  messages := snap.messages
  nextArenaId := snap.nextArenaId
  shareTable := snap.shareTable
  initCache := snap.initCache
  panicFlag := snap.panicFlag
  nextTmpId := snap.nextTmpId
}

/-- Allocate a new `HeapSlot` at monotonic index `st.heap.size`. -/
@[inline] def allocSlot (st : IrState) (slot : HeapSlot) : Nat × IrState :=
  let id := st.heap.size
  (id, { st with heap := st.heap.push slot })

/-- Read `HeapSlot` at `id`. -/
@[inline] def readSlot? (st : IrState) (id : Nat) : Option HeapSlot :=
  if h : id < st.heap.size then some (st.heap[id]'h) else none

/-- Overwrite `HeapSlot` at `id` (pure functional copy-on-update). -/
@[inline] def writeSlot (st : IrState) (id : Nat) (slot : HeapSlot) : Except IrError IrState :=
  if h : id < st.heap.size then
    .ok { st with heap := st.heap.set id slot h }
  else
    .error (.invalidHeapSlot id "in-bounds slot")

/-- Allocate an isolated in-memory virtual buffer stream (`withIsolatedStreams`). -/
def allocBufferStream (st : IrState) : Nat × IrState :=
  st.allocSlot (.streamCell .buffer ByteArray.empty 0)

/-- Read the contents of a virtual stream slot as UTF-8 string (lossless if valid UTF-8). -/
def readStreamBytes? (st : IrState) (slotId : Nat) : Option ByteArray :=
  match st.readSlot? slotId with
  | some (.streamCell .stdout _ _) => some st.stdoutBuf
  | some (.streamCell .stderr _ _) => some st.stderrBuf
  | some (.streamCell .stdin _ _) => some st.stdinBuf
  | some (.streamCell .buffer buf _) => some buf
  | some (.tmpFileCell _ buf) => some buf
  | _ => none

/-- Append bytes to a virtual stream or tmpfile handle (`stdout`/`stderr`/`buffer`/`tmpFile`). -/
def writeStreamBytes (st : IrState) (slotId : Nat) (bs : ByteArray) : Except IrError IrState :=
  match st.readSlot? slotId with
  | some (.streamCell .stdout _ _) =>
    .ok { st with stdoutBuf := st.stdoutBuf ++ bs }
  | some (.streamCell .stderr _ _) =>
    .ok { st with stderrBuf := st.stderrBuf ++ bs }
  | some (.streamCell .buffer buf rpos) =>
    st.writeSlot slotId (.streamCell .buffer (buf ++ bs) rpos)
  | some (.tmpFileCell path buf) =>
    st.writeSlot slotId (.tmpFileCell path (buf ++ bs))
  | _ =>
    .error (.invalidHeapSlot slotId "writable virtual stream")

/-- Deterministic SplitMix64 PRG step returning one byte + updated `rngState`. -/
@[inline] def nextRngByte (st : IrState) : UInt8 × IrState :=
  let z0 := st.rngState + 0x9e3779b97f4a7c15
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  let z3 := z2 ^^^ (z2 >>> 31)
  (z3.toUInt8, { st with rngState := z0 })

def nextRngBytesAux : Nat → IrState → ByteArray → ByteArray × IrState
  | 0, st, acc => (acc, st)
  | n + 1, st, acc =>
    let (b, st') := st.nextRngByte
    nextRngBytesAux n st' (acc.push b)

/-- Generate `n` deterministic pseudorandom bytes (`IO.getRandomBytes`). -/
def nextRngBytes (st : IrState) (n : Nat) : ByteArray × IrState :=
  nextRngBytesAux n st ByteArray.empty

/-- Look up a value in the deterministic `shareTable` by structural equality. -/
def findShareAux (tbl : Array (Val × Nat)) (v : Val) : Nat → Nat → Option (Val × Nat)
  | 0, _ => none
  | rem + 1, i =>
    if h : i < tbl.size then
      let entry := tbl[i]'h
      if Val.beq entry.1 v then some entry
      else findShareAux tbl v rem (i + 1)
    else none

/-- Intern a `Val` into the deterministic monotonic arena (`ptrAddrUnsafe` & `ShareCommon`).
    Structurally equal values always receive the exact same deterministic arena ID;
    new distinct values receive `nextArenaId` and increment `nextArenaId` monotonically.
    ZERO host pointer addresses! -/
def internVal (st : IrState) (v : Val) : Val × Nat × IrState :=
  match findShareAux st.shareTable v st.shareTable.size 0 with
  | some (canonVal, id) => (canonVal, id, st)
  | none =>
    let id := st.nextArenaId
    let st' := {
      st with
      nextArenaId := id + 1
      shareTable := st.shareTable.push (v, id)
    }
    (v, id, st')

/-- Append a virtual diagnostic message. -/
@[inline] def pushMessage (st : IrState) (sev : IrSeverity) (text : String) : IrState :=
  { st with messages := st.messages.push { severity := sev, text } }

/-- Look up a memoized nullary declaration result in `initCache`. -/
def lookupInitAux (cache : Array (IrName × Val)) (name : IrName) : Nat → Nat → Option Val
  | 0, _ => none
  | rem + 1, i =>
    if h : i < cache.size then
      let entry := cache[i]'h
      if entry.1 == name then some entry.2
      else lookupInitAux cache name rem (i + 1)
    else none

def lookupInit? (st : IrState) (name : IrName) : Option Val :=
  lookupInitAux st.initCache name st.initCache.size 0

/-- Store a memoized nullary declaration result in `initCache`. -/
def cacheInit (st : IrState) (name : IrName) (val : Val) : IrState :=
  { st with initCache := st.initCache.push (name, val) }

/-- Increment deterministic heartbeat counter. -/
@[inline] def bumpHeartbeats (st : IrState) (delta : Nat := 1) : IrState :=
  { st with heartbeats := st.heartbeats + delta }

/-- Pure UTF-8 view of captured virtual stdout. -/
def stdoutString (st : IrState) : String :=
  match String.fromUTF8? st.stdoutBuf with
  | some s => s
  | none => ""

/-- Pure UTF-8 view of captured virtual stderr. -/
def stderrString (st : IrState) : String :=
  match String.fromUTF8? st.stderrBuf with
  | some s => s
  | none => ""

theorem internVal_nextArenaId_mono (st : IrState) (v : Val) :
    st.nextArenaId ≤ (st.internVal v).2.2.nextArenaId := by
  unfold internVal
  cases h : findShareAux st.shareTable v st.shareTable.size 0 with
  | some p => exact Nat.le_refl _
  | none => exact Nat.le_succ _

end IrState

end Ix.Frontend.MetaIr
