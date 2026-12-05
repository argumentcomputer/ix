module
public import Ix.Aiur.Protocol

/-!
The formal Aiur prover (`crates/ix-prover`) linked into this process,
through the adapter in `crates/ffi/src/formal.rs`. Manifests and their
aggregation run on the Rust aggregate controller (`proveLanes`,
`aggregate`); single claims are proven, checked and verified on the
program and system handles a command selected. Registries, programs,
systems, environments and requests are opaque Rust-owned handles.
Configuration and results are typed records read and built field by field by
the adapter; a job's JSON report is rendered only when the caller asks for
it, as a diagnostic.

A `Registry` belongs to one command. It loads each selected compiled package
(`Aiur.Artifact`) once and prepares each program's `System` (its verifying
backend and key under explicit `ProtocolParameters`) once, however many
checks, key queries and verifications use it.

These are runtime operations outside the formal development. They return
data and proof bytes, never Lean proofs about the Rust execution, and trusted
artifacts and expected claims are still selected and checked by the caller.
-/

public section

namespace Ix.FormalProver

private opaque EnvNonempty : NonemptyType
/-- A Rust-owned environment, shared by the requests that name it. -/
def Env : Type := EnvNonempty.type
instance : Nonempty Env := EnvNonempty.property

private opaque RegistryNonempty : NonemptyType
/-- The programs and systems one command selected. -/
def Registry : Type := RegistryNonempty.type
instance : Nonempty Registry := RegistryNonempty.property

private opaque ProgramNonempty : NonemptyType
/-- A checked compiler output: bytecode, circuits and population plans. -/
def Program : Type := ProgramNonempty.type
instance : Nonempty Program := ProgramNonempty.property

private opaque SystemNonempty : NonemptyType
/-- A program under explicit STARK parameters, with its verifying backend
and key. -/
def System : Type := SystemNonempty.type
instance : Nonempty System := SystemNonempty.property

/-- The STARK parameters a system is prepared for. The defaults are the
prover's (`aiur::trace::stark::Parameters::DEFAULT`). -/
structure ProtocolParameters where
  logBlowup : Nat := 2
  numQueries : Nat := 128
  commitProofOfWorkBits : Nat := 0
  queryProofOfWorkBits : Nat := 20

@[extern "rs_formal_registry_new"]
opaque Registry.new : IO Registry

/-- The compiled package at `path`, decoded and checked once per registry.
A content-addressed file name must match the file's digest. -/
@[extern "rs_formal_registry_load"]
opaque Registry.load (registry : @& Registry) (path : @& String) : IO Program

/-- `program` under `params`, prepared once per registry. -/
@[extern "rs_formal_registry_system"]
opaque Registry.system (registry : @& Registry) (program : @& Program)
  (params : @& ProtocolParameters) : IO System

/-- The BLAKE3 digest of the package a program was loaded from. -/
@[extern "rs_formal_program_identity"]
opaque Program.identity (program : @& Program) : IO ByteArray

/-- The 32-byte BLAKE3 digest of the fixed `kind = 0` IxVM verifying key baked
into `program` (`MultiStark.FixedIxvmKey`), or `none` for dynamic-VK
aggregation and other programs. -/
@[extern "rs_formal_program_fixed_ixvm_key"]
opaque Program.fixedIxvmKey (program : @& Program) : IO (Option ByteArray)

/-- The executor `program` runs on (`interpreter`, or a linked native
executor such as `native-ixvm`), the fingerprint a native executor generated
from it carries, and whether it records call heights for depth circuits. -/
@[extern "rs_formal_program_executor"]
opaque Program.executor (program : @& Program) : IO (String × String × Bool)

/-- The generated sources of the formal program `name` (`ixvm`, `verifier`
or `aggregation`): its native executor, and with `cuda` its compiled trace
writers, as paths relative to the generated directory with their contents
(`ix_prover::codegen`). -/
@[extern "rs_formal_program_codegen"]
opaque Program.codegen (program : @& Program) (name : @& String) (cuda : Bool) :
  IO (Array (String × String))

/-- The certified programs the linked compiler builds. -/
inductive Target where
  | ixvm | verifier | aggregation
  deriving BEq, Repr, Inhabited

/-- The compiler linked into an executable: its identity, the digest of each
target's program (`IxVM.programDigest`, `MultiStark.recursionDigest`,
`MultiStark.aggregateDigest`), and a function that compiles a target into its
package bytes (`Aiur.Artifact.package`), as the exporters do. An executable
that does not import `Ix.FormalCompiler` has none. -/
structure Compiler where
  /-- Lowercase hex digest of the compiler code linked into this executable. -/
  identity : String
  digest : Target → String
  compile : Target → IO ByteArray
  /-- Lowercase hex digest of the fixed-`IxVM`-VK aggregation compiler code. -/
  fixedIxvmIdentity : Option String := none
  /-- Program digest of a fixed-`IxVM`-VK aggregation program for `ixvmVkBytes`. -/
  fixedIxvmDigest : ByteArray → Except String String :=
    fun _ => .error "fixed-IxVM-VK compiler not linked"
  /-- Compile a fixed-`IxVM`-VK aggregation package for `ixvmVkBytes`. -/
  compileFixedIxvm : ByteArray → IO ByteArray :=
    fun _ => throw (IO.userError "fixed-IxVM-VK compiler not linked")

initialize compilerRef : IO.Ref (Option Compiler) ← IO.mkRef none

/-- The linked compiler, which `Ix.FormalCompiler` registers when it is
initialized. -/
def compiler? : IO (Option Compiler) := compilerRef.get

/-- Programs, trace plans, systems and proving backends this process has
constructed. -/
@[extern "rs_formal_counters"]
opaque counters : IO (Nat × Nat × Nat × Nat)

/-- How a proof retains trace shards between its stages. -/
inductive Retention where
  | auto | retain | regenerate
  deriving Inhabited, BEq, Repr

/-- Planner options of one job: a row bound, a RAM budget, the CUDA device
(`none`: the CPU) and the retention policy. -/
structure JobOptions where
  maxRows : Option Nat := none
  maxRamBytes : Option Nat := none
  device : Option Nat := none
  retention : Retention := .auto

/-- The default host budget (`MemTotal` less the 20% host reservation), when
known, logical cores, and the GPUs this build can prove on. -/
structure Resources where
  budgetBytes : Option Nat
  cores : Nat
  gpus : Nat

/-- What a job's plan decided: its estimated peaks and whether it fits; a
caller that splits claims splits into `suggestedParts` when `canSplit`. -/
structure PlanSummary where
  suggestedParts : Nat
  generationPeakBytes : Nat
  provingPeakBytes : Nat
  fits : Bool
  canSplit : Bool

/-- The result of one job: its plan (none for execution alone), a JSON
report when one was requested (otherwise empty), and its status (0, or 75
when no plan fits the budget). -/
structure Outcome where
  plan : Option PlanSummary
  report : String
  status : UInt32

/-- `ix prove --lanes` as configured. `maxRamBytes` is the process-wide host
budget across all lanes; zero uses the default budget (`MemTotal` less the
20% host reservation). `select` restricts a `claimsOnly` run to these shard ids. A
`bindingProof` is the store address of the environment's `Binding` proof:
claims assume their binding and the root discharges it. -/
structure LaneConfig where
  manifest : String
  lanes : Nat
  device : Option Nat
  maxRamBytes : Nat
  execJobs : Nat
  structuralAbove : Nat
  outManifest : Option String
  select : Option (Array Nat)
  bindingProof : Option ByteArray
  options : JobOptions
  useCache : Bool
  useIndex : Bool
  claimsOnly : Bool
  assumeBinding : Bool
  fresh : Bool := false

/-- What a lane run proved: the verified root's store address and the trace
shards of the claim proofs the run made (reused claims count none), or with
`claimsOnly` each proven claim's shard id and proof address. -/
inductive LaneResult where
  | root (address : ByteArray) (claimTraceShards : Nat)
  | claims (proven : Array (Nat × ByteArray))

/-- `ix aggregate` as configured. `proofs` are store addresses of claim and
plan-slot proofs; `bindingProof` the store address of a binding proof. -/
structure AggregateConfig where
  manifest : String
  proofs : Array ByteArray
  lanes : Nat
  device : Option Nat
  execAhead : Nat
  structuralAbove : Nat
  reproveSlot : Option Nat
  subtree : Option Nat
  bindingProof : Option ByteArray
  options : JobOptions
  planOnly : Bool
  useCache : Bool
  writeOutputs : Bool
  wrapRoot : Bool
  assumeBinding : Bool

/-- A catalog member: its label, its claim (`Ix.Claim.ser`), its role
binding section, its literal class's address, and its optional sorted
user-axiom leaves (for A7 axiom-set merging across cross-binding joins). -/
structure CatalogMember where
  label : String
  claim : ByteArray
  bindingSection : ByteArray
  literalClass : Option ByteArray
  axiomLeaves : Array ByteArray := #[]

/-- `ix aggregate --ixc` as configured: the members in manifest order, the
store addresses of their roots and the root claim (`Ix.Claim.ser`) the
caller's plan reaches. -/
structure CatalogConfig where
  members : Array CatalogMember
  proofs : Array ByteArray
  expectedRoot : ByteArray
  device : Option Nat
  options : JobOptions
  useCache : Bool
  writeOutputs : Bool

/-- `ix compress` normalization as configured. -/
structure NormalizeConfig where
  device : Option Nat
  options : JobOptions

private opaque RequestNonempty : NonemptyType
/-- What a prover executes: a claim prepared from an environment,
or an existing witness held as compact advice. -/
def Request : Type := RequestNonempty.type
instance : Nonempty Request := RequestNonempty.property

/-- Copy the environment of an `Aiur.EnvHandle` (`Ix.Check.loadBoundIxe`, or
one compiled in Lean); constant bytes are shared, not copied. The prover
never opens `.ixe` files itself, so it checks exactly the environment Lean
checks. -/
@[extern "rs_formal_env_of_handle"]
opaque Env.ofHandle (handle : @& Aiur.EnvHandle) : IO Env

/-- `Check target` without assumptions. The prover recomputes the claim
from the target and rejects the job unless it equals `claim`
(`Ix.Claim.ser` bytes). -/
@[extern "rs_formal_request_check"]
opaque Request.check (env : @& Env) (target claim : @& ByteArray) : IO Request

/-- A shard `CheckEnv` over the constants that the manifest `blocks`
(concatenated 32-byte addresses) own. The prover builds the witness and
rejects the job unless the recomputed claim equals `claim`. -/
@[extern "rs_formal_request_shard"]
opaque Request.shard (env : @& Env) (blocks claim : @& ByteArray) : IO Request

/-- An existing witness. `layout` holds little-endian `UInt64`s, per stream
its channel, payload kind (0 bytes, 1 numeric words), key length, key and
payload length; byte payloads are consecutive in `bytes`, numeric payloads
consecutive little-endian words in `words`. Buffers are validated and
copied once. -/
@[extern "rs_formal_request_buffers"]
opaque Request.buffers (entry : @& String) (args : @& Array UInt64)
  (layout bytes words : @& ByteArray) : IO Request

/-- Prove one IxVM claim within the options' device and RAM budget on
`threads` threads (0: all), writing the proof, key and claims next to
`output`. With `report`, the outcome carries the JSON report. -/
@[extern "rs_formal_system_prove"]
opaque System.prove (system : @& System) (request : @& Request) (output : @& String)
  (options : @& JobOptions) (threads : @& Nat) (report : Bool) : IO Outcome

@[extern "rs_formal_resources"]
opaque resources : IO Resources

/-- The executors linked into this build: `interpreter`, and the native
kernels when built with them. -/
@[extern "rs_formal_executors"]
opaque executors : IO (Array String)

/-- Verify a proof of `entry(args)` against a system's circuits on the
CPU, independently of CUDA settings. IxVM proofs carry their `IXAIUR2`
prefix; recursive proofs are raw. Returns the number of trace shards. -/
@[extern "rs_formal_system_verify"]
opaque System.verify (system : @& System) (entry : @& String) (args : @& Array UInt64)
  (proof : @& ByteArray) : IO Nat

/-- A system's verifying key. -/
@[extern "rs_formal_system_key"]
opaque System.key (system : @& System) : IO ByteArray

/-- The fixed data of a system's program, from which its fixed traces are built
(`Ix.Cert.MultiStark.FixedTables.Source.ofBytes`): little-endian `u64`s, the table count, per
table its row count, row width and rows, the map count, per map its input and output table. -/
@[extern "rs_formal_system_fixed_source"]
opaque System.fixedSource (system : @& System) : IO ByteArray

/-- A system's verifying key, function index and call channel. -/
@[extern "rs_formal_system_identity"]
opaque System.identity (system : @& System) (recursive : Bool) : IO (ByteArray × Nat × Nat)

/-- Execute an IxVM request on the system's program without proving. The
report carries the record's circuit statistics. -/
@[extern "rs_formal_system_check"]
opaque System.check (system : @& System) (request : @& Request) (threads : @& Nat)
  (report : Bool) : IO Outcome

/-- Execute an IxVM request and plan its proof within the options' budget,
without proving. -/
@[extern "rs_formal_system_plan"]
opaque System.plan (system : @& System) (request : @& Request) (options : @& JobOptions)
  (threads : @& Nat) (report : Bool) : IO Outcome

/-- Prove a manifest over `env` (`Ix.Check.loadBoundIxe`) on the aggregate
controller with the IxVM and aggregation systems. Returns the address of a
root the controller verified natively, or the proven claims; the caller
still checks a root against the statement it expects. -/
@[extern "rs_formal_prove_lanes"]
opaque proveLanes (ixvm aggr : @& System) (env : @& Aiur.EnvHandle) (config : @& LaneConfig) :
  IO LaneResult

/-- `ix aggregate` over `env` (`Ix.Check.loadBoundIxe`): nothing for a
plan, otherwise the address of the proof it produced and the proof's encoded
`Ixon.Proof` wrapper when the run did not write it to the store (empty
otherwise). `bindingProof` is the encoded wrapper of a binding proof for a
run that writes nothing. A result still has to pass the caller's acceptance
check. -/
@[extern "rs_formal_aggregate"]
opaque aggregate (ixvm aggr : @& System) (env : @& Aiur.EnvHandle) (config : @& AggregateConfig)
  (bindingProof : @& Option ByteArray) : IO (Option (ByteArray × ByteArray))

/-- `ix aggregate --ixc`: every join of the catalog's plan, proven from its
members' roots, and the store address of the root's proof wrapper. The root
still has to pass the caller's acceptance check. -/
@[extern "rs_formal_aggregate_catalog"]
opaque aggregateCatalog (ixvm aggr : @& System) (config : @& CatalogConfig) : IO ByteArray

/-- Wrap the aggregate root `proof` (an encoded `IXAGGR2` proof) of `claim`
once more with `ix_aggr` and prove the wrap as one all-active trace shard at
the heights of the fixed layout `layout` (`.ixl` bytes). The root is verified
first and the normalized proof after; returns the raw normalized proof. -/
@[extern "rs_formal_normalize_root"]
opaque normalizeRoot (ixvm aggr : @& System) (config : @& NormalizeConfig)
  (layout claim proof : @& ByteArray) : IO ByteArray

/-- Like `normalizeRoot`, taking the 80-byte `allowed` identity blob directly
without loading or preparing the `IxVM` system. -/
@[extern "rs_formal_normalize_root_allowed"]
opaque normalizeRootAllowed (aggr : @& System) (allowed : @& ByteArray)
  (config : @& NormalizeConfig) (layout claim proof : @& ByteArray) : IO ByteArray

/-- Like `normalizeRoot`, proving the single-shard all-active wrap under the
active compact 8-ary FRI profile (`IX_COMPACT_ROOT_LB`, default `lb=2, q=108,
qpow=28, mla=3, lfp=min(8, min_log - 1)`), cutting Endpoint 1 Hop-1 verifier
rows dramatically while fitting in 96 GiB HBM with zero NVMe spilling. Returns
`(compactVk, rawNormalizedProof)`. -/
@[extern "rs_formal_normalize_root_compact"]
opaque normalizeRootCompact (ixvm aggr : @& System) (config : @& NormalizeConfig)
  (layout claim proof : @& ByteArray) : IO (ByteArray × ByteArray)

/-- Like `normalizeRootCompact`, taking the 80-byte `allowed` identity blob
directly without loading or preparing the `IxVM` system. -/
@[extern "rs_formal_normalize_root_compact_allowed"]
opaque normalizeRootCompactAllowed (aggr : @& System) (allowed : @& ByteArray)
  (config : @& NormalizeConfig) (layout claim proof : @& ByteArray) : IO (ByteArray × ByteArray)

/-- Derive the trusted compact 8-ary normalized-root verifying key bytes
(for the active `IX_COMPACT_ROOT_LB` profile, default `lb=2, q=108, qpow=28,
mla=3, lfp=min(8, min_log - 1)`) for `aggr` and `layout` on CPU without any
proof or CUDA context. -/
@[extern "rs_formal_compact_root_vk"]
opaque compactRootVk (aggr : @& System) (layout : @& ByteArray) : IO ByteArray

end Ix.FormalProver

end
