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

/-- Worker core / OS thread index in the M:N cooperative scheduler. -/
abbrev CoreId := Nat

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

/-! ## Admitted Code Modules (2 GiB W^X Code Window) -/

/-- An admitted, verified `.text` image mapped read-execute inside the living runtime's
code window. Multiple SIP instances running the same `elfHash` share one `CodeModule`. -/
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
