/-!
# Core IxOS Living-Runtime Vocabulary (`IxOS.Types`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) data types for the IxOS living runtime:
- 256-bit BLAKE3 content addresses represented as four unboxed `UInt64` words (`Digest`),
  directly compatible with `IxCC`'s native word lowering;
- Identifiers for admitted code modules, SIP instances, physical memory slabs, frozen
  immutable arenas, and content-addressed typed channels;
- The 71-class runtime size-class bounds matching `IxCC.Rt.Rc.Classes`;
- Zero-copy cross-SIP IPC payloads (`Payload`): frozen `rc < 0` pointers, linear unique
  `!` exchange-slab handoffs, and inline unboxed scalars.
-/

set_option autoImplicit false

namespace IxOS

/-! ## 256-Bit Content Addresses (Ixon v5 / BLAKE3) -/

/-- 256-bit content digest (e.g., an Ixon v5 type address `a_T`, an environment root,
or a compiled `.text` `elfHash`), stored as four 64-bit words for unboxed native equality. -/
structure Digest where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Construct a `Digest` from four `Nat` lanes (useful for specs and tests). -/
def Digest.ofNats (a b c d : Nat) : Digest :=
  { w0 := UInt64.ofNat a
    w1 := UInt64.ofNat b
    w2 := UInt64.ofNat c
    w3 := UInt64.ofNat d }

/-! ## Runtime Identifiers -/

/-- Unique identifier of a live or terminated Software-Isolated Process (SIP). -/
abbrev SipId := Nat

/-- Unique identifier of an admitted `.text` code module loaded in the 2 GiB code window. -/
abbrev CodeId := Nat

/-- Unique identifier of a physical memory slab managed by the shared OS slab pool. -/
abbrev SlabId := Nat

/-- Unique identifier of a read-only frozen immutable arena (`rc < 0`, `PF_R`). -/
abbrev ArenaId := Nat

/-- Unique identifier of a content-addressed typed IPC channel (`Chan a_T`). -/
abbrev ChanId := Nat

/-- Unique identifier of a NIC / network driver DMA ring. -/
abbrev NetRingId := Nat

/-- Worker core / OS thread index in the M:N cooperative scheduler. -/
abbrev CoreId := Nat

/-- Identity of a human user, tenant, or system principal (ultimately backed by a
256-bit public key hash `principalKey : Digest`). Grants ZERO ambient authority. -/
abbrev PrincipalId := Nat

/-- Hierarchical resource-accounting scope (slab quota, fuel weight, teardown subtree). -/
abbrev AccountId := Nat

/-- Unique identifier of an in-flight GPU compute job submitted to the GPU driver SIP. -/
abbrev GpuJobId := Nat

/-- Unique identifier of a GPU device buffer allocation tracked by the GPU driver SIP. -/
abbrev GpuBufId := Nat

/-! ## 71-Class Size Table (Matching `IxCC.Rt.Rc.Classes`) -/

/-- Maximum size class in `IxCC`'s verified RC runtime (`1..71`). -/
def maxSizeClass : Nat := 71

/-- Size class threshold at which allocations are ≥ 4 KiB (512 words = class 50)
and backed by direct page-aligned runs rather than sub-page slabs. -/
def largeClassMin : Nat := 51

/-- Whether `cls` is a valid `IxCC` runtime size class (`1 ≤ cls ≤ 71`). -/
def isValidSizeClass (cls : Nat) : Bool :=
  decide (1 ≤ cls) && decide (cls ≤ maxSizeClass)

/-- Exact word count (including 8-byte RC header) of `IxCC` size class `c` (`1..71`). -/
def classWords (c : Nat) : Nat :=
  if c ≤ 32 then c
  else if c ≤ 56 then 2 ^ ((c - 33) / 4) * (32 + 8 * ((c - 33) % 4 + 1))
  else 2 ^ (c - 57) * 4096

/-- Exact byte footprint of a cell in size class `c`. -/
def classBytes (c : Nat) : Nat := 8 * classWords c

theorem isValidSizeClass_iff (cls : Nat) :
    isValidSizeClass cls = true ↔ 1 ≤ cls ∧ cls ≤ maxSizeClass := by
  simp [isValidSizeClass]

/-! ## Canonical Cross-SIP Boundary Type Contract -/

/-- Canonical cross-SIP heap ABI contract bound to an Ixon v5 type address `typeAddr`.
Two independently compiled SIPs may exchange raw heap pointers over a channel iff both
pin the same `typeAddr`, `firstOrder = true` (no closures across SIP boundaries, per
`IxCC` Decision 1), and the same `abiVersion`. -/
structure CanonicalTypeAbi where
  typeAddr   : Digest
  firstOrder : Bool := true
  abiVersion : Nat  := 1
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## Principals, Accounts & Explicit Capabilities (Zero Ambient Authority) -/

/-- Resource-accounting scope owned by a `PrincipalId`.
Running under an `Account` charges slab allocations and defines the subtree torn down by
`killAccount`, but NEVER grants ambient IPC, file, or spawn authority: all authority flows
strictly through explicit typed capability handles (`SpawnCap`, `LoadCap`, `Chan a_T`, etc.). -/
structure Account where
  id           : AccountId
  principal    : PrincipalId
  principalKey : Digest
  parent?      : Option AccountId := none
  slabQuota    : Nat
  fuelWeight   : Nat := 1
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Explicit capability to query the Monitor's loaded Function Registry (`targetAddr ↦ EntrySpec`). -/
structure LookupCap where
  holder : SipId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Explicit capability to submit `.ixsip` images to the Monitor's admission/load gate. -/
structure LoadCap where
  holder : SipId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Explicit capability to spawn new SIPs charged to `account` (bounded by that account's quota). -/
structure SpawnCap where
  holder  : SipId
  account : AccountId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Explicit capability to terminate SIPs belonging to `account`. -/
structure KillCap where
  holder  : SipId
  account : AccountId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Explicit capability to invoke a narrow external I/O device/host bridge (Stage 1 Linux /
Stage 3 VirtIO driver SIPs only; ordinary SIPs use typed `Chan` IPC). -/
structure IoCap where
  holder   : SipId
  deviceId : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Explicit Monitor control-plane capability held by a SIP inside `SipRecord.caps`.
Zero ambient authority: a SIP spawned by a parent receives ONLY capabilities explicitly
delegated by that parent (strictly a subset of the parent's own `caps`, never amplified). -/
inductive SipCap where
  /-- Permission to query the Monitor Function Registry (`lookupEntryBy`). -/
  | lookup
  /-- Permission to admit `.ixsip` code modules into the 2 GiB code window (`admitCodeBy`). -/
  | load
  /-- Permission to spawn child SIPs charged to `account` (`spawnEntry` / `spawnEntryWithCaps`). -/
  | spawn (account : AccountId)
  /-- Permission to terminate SIPs belonging to `account` (`killSipBy` / `killAccountBy`). -/
  | kill (account : AccountId)
  /-- Permission to read aggregate Monitor stats (`queryMonitorStats`, read-only). -/
  | monitorView
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Full root control-plane capabilities for `account`, granted only at host/init bootstrap
(`caller? = none`). Leaf SIPs spawned by a parent default to `[]` unless delegated. -/
def SipCap.rootAccountCaps (account : AccountId) : List SipCap :=
  [.lookup, .load, .spawn account, .kill account, .monitorView]

/-- Check whether every capability in `sub` is already present in `sup` (non-amplification). -/
def SipCap.subset (sub sup : List SipCap) : Bool :=
  sub.all fun c => sup.contains c

/-- Decode a 5-bit `capMask` (`bit 0=lookup, 1=load, 2=spawn(acc), 3=kill(acc), 4=monitorView`)
into a canonical `List SipCap` scoped to `account`. -/
def SipCap.ofMask (account : AccountId) (mask : Nat) : List SipCap :=
  (if (mask % 2) == 1 then [.lookup] else []) ++
  (if ((mask / 2) % 2) == 1 then [.load] else []) ++
  (if ((mask / 4) % 2) == 1 then [.spawn account] else []) ++
  (if ((mask / 8) % 2) == 1 then [.kill account] else []) ++
  (if ((mask / 16) % 2) == 1 then [.monitorView] else [])

/-- Encode a SIP's `List SipCap` scoped to `account` into the 5-bit `capMask`. -/
def SipCap.toMask (account : AccountId) (caps : List SipCap) : Nat :=
  (if caps.contains .lookup then 1 else 0) +
  (if caps.contains .load then 2 else 0) +
  (if caps.contains (.spawn account) then 4 else 0) +
  (if caps.contains (.kill account) then 8 else 0) +
  (if caps.contains .monitorView then 16 else 0)

/-- Read-only aggregate Monitor snapshot returned by `queryMonitorStats`. -/
structure MonitorStats where
  totalSlabs     : Nat
  freeSlabs      : Nat
  privateSlabs   : Nat
  frozenSlabs    : Nat
  inTransitSlabs : Nat
  arenaCount     : Nat
  channelCount   : Nat
  moduleCount    : Nat
  liveSipCount   : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## Multi-Entrypoint Signatures (`EntryKind`, `ParamSpec`, `EntrySpec`, `SpawnArg`) -/

/-- Execution discipline of an exported entrypoint inside an `.ixsip` module:
- `.pure`: side-effect-free function `A₁ → … → Aₖ → B` (only `yield`/`slabAlloc`/`slabFree`
  stubs permitted; deterministic, memoizable, zero capabilities required);
- `.monadic`: direct-style `RtM` coroutine running on a SIP stack with `call rel32` stubs;
- `.monadicStep`: pure `IxCC.Sys.Session` X4 `StepMachine` (`init` + `step` with empty stack
  between yields, enabling single-root boundary compaction);
- `.actor`: persistent-heap pure-Lean typed actor (`cx_init` once at startup; holds live Lean
  inductive state across IPC/call steps and exchanges real `FROZEN`/`OWNED` Lean heap pointers). -/
inductive EntryKind where
  | pure
  | monadic
  | monadicStep
  | actor
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def EntryKind.toUInt8 : EntryKind → UInt8
  | .pure        => 0
  | .monadic     => 1
  | .monadicStep => 2
  | .actor       => 3

def EntryKind.ofUInt8? : UInt8 → Option EntryKind
  | 0 => some .pure
  | 1 => some .monadic
  | 2 => some .monadicStep
  | 3 => some .actor
  | _ => none

/-- Declared parameter specification for an exported `.ixsip` entrypoint, pinning both
the passing convention (value vs. zero-copy arena/slab vs. channel endpoint) and the exact
256-bit Ixon type address `typeAddr`. -/
inductive ParamSpec where
  | inlineWord (typeAddr : Digest)
  | frozen     (typeAddr : Digest)
  | owned      (typeAddr : Digest)
  | chanSend   (typeAddr : Digest)
  | chanRecv   (typeAddr : Digest)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def ParamSpec.tag : ParamSpec → UInt8
  | .inlineWord _ => 0
  | .frozen _     => 1
  | .owned _      => 2
  | .chanSend _   => 3
  | .chanRecv _   => 4

def ParamSpec.typeAddr : ParamSpec → Digest
  | .inlineWord ta | .frozen ta | .owned ta | .chanSend ta | .chanRecv ta => ta

def ParamSpec.ofTag? (tag : UInt8) (ta : Digest) : Option ParamSpec :=
  match tag with
  | 0 => some (.inlineWord ta)
  | 1 => some (.frozen ta)
  | 2 => some (.owned ta)
  | 3 => some (.chanSend ta)
  | 4 => some (.chanRecv ta)
  | _ => none

/-- Exported function descriptor inside an `.ixsip` module's entrypoint table.
Loading an `.ixsip` registers every `EntrySpec` into the living runtime's Function Registry
keyed by its 256-bit content address `targetAddr`; spawning selects an entry by `targetAddr`
(no mandatory `main` name or separate file). -/
structure EntrySpec where
  targetAddr : Digest
  textOffset : UInt32
  kind       : EntryKind := .monadic
  params     : List ParamSpec := []
  retType    : Digest
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Concrete typed argument supplied when spawning a SIP from a loaded `EntrySpec`. -/
inductive SpawnArg where
  | inlineWord (val : UInt64) (typeAddr : Digest)
  | frozen     (arena : ArenaId) (offset : Nat) (typeAddr : Digest)
  | owned      (slab : SlabId) (offset : Nat) (typeAddr : Digest) (recvCls : Nat)
  | chanSend   (chan : ChanId)
  | chanRecv   (chan : ChanId)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## Admitted Code Modules (2 GiB W^X Code Window) -/

/-- An admitted, verified `.text` image mapped read-execute inside the living runtime's
code window. Multiple SIP instances running the same `elfHash` share one `CodeModule`.
Loading a `CodeModule` registers all of its `entries` in the Monitor's Function Registry. -/
structure CodeModule where
  id            : CodeId
  elfHash       : Digest
  envRoot       : Digest
  targetAddr    : Digest
  codeBase      : UInt64
  textSize      : Nat
  /-- Certificate admission bit: `true` iff `Ring0Sip.verifyProgram` / `UpperHalfSip.verifyProgram`
  accepted the image (no privileged opcodes, no indirect branches, valid `CompileClaim`). -/
  ring0Admitted : Bool
  /-- Canonical cross-SIP types this module is compiled to produce/consume over channels. -/
  boundaryTypes : List CanonicalTypeAbi := []
  /-- Exported functions registered into the living runtime's Function Registry on `load`. -/
  entries       : List EntrySpec := []
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## Zero-Copy Typed IPC Payloads -/

/-- A message passed over a content-addressed typed channel `Chan a_T`.
All three variants carry the 256-bit `typeAddr` of the value so channel admission checks
exact type identity without serialization or nominal schemas. -/
inductive Payload where
  /-- Zero-copy shared immutable pointer (`rc < 0` inside a `PF_R` frozen arena). -/
  | frozen (arena : ArenaId) (offset : Nat) (typeAddr : Digest)
  /-- Zero-copy unique (`!`) ownership transfer of an entire exchange slab. -/
  | owned (slab : SlabId) (offset : Nat) (typeAddr : Digest)
  /-- Inline unboxed 64-bit scalar/enum value (no heap allocation). -/
  | inlineWord (val : UInt64) (typeAddr : Digest)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Extract the 256-bit Ixon type address carried by a `Payload`. -/
def Payload.typeAddr : Payload → Digest
  | .frozen _ _ ta => ta
  | .owned _ _ ta => ta
  | .inlineWord _ ta => ta

/-! ## Termination Reasons -/

/-- Reason a SIP was forcibly terminated by the monitor or tender. -/
inductive KillReason where
  | oom
  | stackOverflow
  | trap
  | fuelPolicy
  | monitorKill
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

end IxOS
