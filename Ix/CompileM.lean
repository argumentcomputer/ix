module
import Std.Sync
import Std.Data.HashMap.Lemmas
import all Init.Util
import all IxCK.Ixon.Types
import all IxCK.Address.Core
import all Ix.Environment
public import Ix.Ixon
public import Ix.IxonUniv
public import IxCK.Ixon.WireCheck
public import Ix.Environment
public import Ix.SemanticContract
public import Ix.Compile.SourceContract.Transport
public import Ix.Common
public import Ix.Store
public import Ix.Mutual
public import Ix.GraphM
public import Ix.CondenseM
public import Ix.SOrder
public import Ix.Compile.ExactKey
public import Ix.CanonM

/-!
  Pure per-block compilation from Lean declarations to Ixon.

  Architecture:
  - CompileEnv: shared compilation snapshot (Reader)
  - BlockEnv: per-block read-only context (Reader)
  - BlockState: per-block writes and caches (State)

  The certified compiler uses these operations. CompileDriver schedules
  independent blocks on tasks and merges their outcomes in key order;
  Ix.Cert.compileReport checks the assembled result.
-/

namespace Ix.CompileM
public section

/-! ## Unshared constant root helpers (retired K16 sharing search)

`IxON v6` (`ConstantV6` + `WireCheckV6` bijectivity) replaced K16 subset
search. These pure, total helpers operate on `Ixon.ConstantInfo` roots
directly and emit unshared records (`sharing := #[]`) validated by
`Ixon.WireCheck.validInfo`. -/

/-- Pure structural limits carried on `CompileEnv` (no K16 search budgets). -/
structure Limits where
  maxDepth : Nat := 100000
  maxOutputBytes : Nat := 1073741824
  deriving Repr, BEq, Inhabited

/-- Errors from root write-back or constant expansion. -/
inductive SharingError where
  | rootCountMismatch (expected got : Nat)
  | resourceExhausted (reason : String) (limit : Nat)
  | shareInExpandedInput (root : Nat) (idx : UInt64)
  | nonBackwardShare (entry : Nat) (idx : UInt64)
  | shareOutOfRange (entry : Option Nat) (idx : UInt64) (tableSize : Nat)
  | internal (reason : String)
  deriving Repr, BEq, Inhabited

instance : ToString SharingError where
  toString
    | .rootCountMismatch e g => s!"root count mismatch: expected {e}, got {g}"
    | .resourceExhausted r l => s!"resource exhausted: {r} (limit {l})"
    | .shareInExpandedInput root idx => s!"share {idx} in expanded input root {root}"
    | .nonBackwardShare entry idx => s!"non-backward share {idx} at entry {entry}"
    | .shareOutOfRange (some entry) idx sz => s!"share {idx} out of range (size {sz}) at entry {entry}"
    | .shareOutOfRange none idx sz => s!"share {idx} out of range (size {sz}) at root"
    | .internal r => s!"internal error: {r}"

/-- Roots of one mutual member, in `mutConstRootExprs` order. -/
def mutConstRoots : Ixon.MutConst → List Ixon.Expr
  | .defn d => [d.typ, d.value]
  | .indc i => i.typ :: i.ctors.toList.map (·.typ)
  | .recr r => r.typ :: r.rules.toList.map (·.rhs)

/-- All ordered expression roots of a `ConstantInfo`. -/
def constantInfoRoots : Ixon.ConstantInfo → Array Ixon.Expr
  | .defn d => (mutConstRoots (.defn d)).toArray
  | .recr r => (mutConstRoots (.recr r)).toArray
  | .axio a => #[a.typ]
  | .quot q => #[q.typ]
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => #[]
  | .muts ms => (ms.toList.flatMap mutConstRoots).toArray

/-- Apply `f` to every root of a mutual member, in `mutConstRoots` order. -/
def mapMutConstRoots (f : Ixon.Expr → Ixon.Expr) : Ixon.MutConst → Ixon.MutConst
  | .defn d => .defn { d with typ := f d.typ, value := f d.value }
  | .indc i => .indc { i with typ := f i.typ, ctors := i.ctors.map fun c => { c with typ := f c.typ } }
  | .recr r => .recr { r with typ := f r.typ, rules := r.rules.map fun rl => { rl with rhs := f rl.rhs } }

/-- Apply `f` to every root of a `ConstantInfo`, in `constantInfoRoots` order. -/
def mapRoots (f : Ixon.Expr → Ixon.Expr) : Ixon.ConstantInfo → Ixon.ConstantInfo
  | .defn d => .defn { d with typ := f d.typ, value := f d.value }
  | .recr r => .recr { r with typ := f r.typ, rules := r.rules.map fun rl => { rl with rhs := f rl.rhs } }
  | .axio a => .axio { a with typ := f a.typ }
  | .quot q => .quot { q with typ := f q.typ }
  | .cPrj p => .cPrj p
  | .rPrj p => .rPrj p
  | .iPrj p => .iPrj p
  | .dPrj p => .dPrj p
  | .muts ms => .muts (ms.map (mapMutConstRoots f))

/-- Pop the next root from the cursor. -/
def takeRoot : List Ixon.Expr → Except SharingError (Ixon.Expr × List Ixon.Expr)
  | e :: rest => .ok (e, rest)
  | [] => .error (.internal "root cursor underflow")

/-- Pop the next `k` roots from the cursor. -/
def takeRoots : Nat → List Ixon.Expr →
    Except SharingError (List Ixon.Expr × List Ixon.Expr)
  | 0, rest => .ok ([], rest)
  | k + 1, rest => do
    let (e, rest) ← takeRoot rest
    let (es, rest) ← takeRoots k rest
    return (e :: es, rest)

/-- Replace the roots of one mutual member from the cursor. -/
def withMutConstRoots (m : Ixon.MutConst) (rs : List Ixon.Expr) :
    Except SharingError (Ixon.MutConst × List Ixon.Expr) :=
  match m with
  | .defn d => do
    let (typ, rs) ← takeRoot rs
    let (value, rs) ← takeRoot rs
    return (.defn { d with typ, value }, rs)
  | .indc i => do
    let (typ, rs) ← takeRoot rs
    let (tys, rs) ← takeRoots i.ctors.size rs
    let ctors := (i.ctors.toList.zip tys).toArray.map fun (c, t) => { c with typ := t }
    return (.indc { i with typ, ctors }, rs)
  | .recr r => do
    let (typ, rs) ← takeRoot rs
    let (rhss, rs) ← takeRoots r.rules.size rs
    let rules := (r.rules.toList.zip rhss).toArray.map fun (rule, rhs) => { rule with rhs }
    return (.recr { r with typ, rules }, rs)

/-- Replace the roots of `info` by `roots`, requiring an exact root-count match. -/
def withRoots (info : Ixon.ConstantInfo) (roots : Array Ixon.Expr) :
    Except SharingError Ixon.ConstantInfo := do
  let expected := (constantInfoRoots info).size
  if roots.size != expected then
    throw (.rootCountMismatch expected roots.size)
  let rs := roots.toList
  let (info', rest) ← match info with
    | .defn d => do
      let (m, rest) ← withMutConstRoots (.defn d) rs
      match m with
      | .defn d' => pure (Ixon.ConstantInfo.defn d', rest)
      | _ => throw (.internal "member kind changed")
    | .recr r => do
      let (m, rest) ← withMutConstRoots (.recr r) rs
      match m with
      | .recr r' => pure (Ixon.ConstantInfo.recr r', rest)
      | _ => throw (.internal "member kind changed")
    | .axio a => do
      let (typ, rest) ← takeRoot rs
      pure (Ixon.ConstantInfo.axio { a with typ }, rest)
    | .quot q => do
      let (typ, rest) ← takeRoot rs
      pure (Ixon.ConstantInfo.quot { q with typ }, rest)
    | .cPrj p => pure (Ixon.ConstantInfo.cPrj p, rs)
    | .rPrj p => pure (Ixon.ConstantInfo.rPrj p, rs)
    | .iPrj p => pure (Ixon.ConstantInfo.iPrj p, rs)
    | .dPrj p => pure (Ixon.ConstantInfo.dPrj p, rs)
    | .muts ms => do
      let mut out : Array Ixon.MutConst := #[]
      let mut rest := rs
      for m in ms do
        let (m', rest') ← withMutConstRoots m rest
        out := out.push m'
        rest := rest'
      pure (Ixon.ConstantInfo.muts out, rest)
  unless rest.isEmpty do
    throw (.internal "root cursor not exhausted")
  return info'

/-- Global compilation environment shared across all blocks. -/
structure CompileEnv where
  /-- Canonicalized Lean environment -/
  env : Ix.Environment
  /-- Map from constant name to Named (address + metadata): the final NAMED
      REGISTRY (Rust `stt.env.named`), with the blocks' `Muts` entries. It
      is NOT the resolution map — `compileExpr` resolves through
      `nameToAddr`. -/
  nameToNamed : Std.HashMap Name Ixon.Named
  /-- Resolution map from constant name to compiled address (Rust
      `stt.name_to_addr`): the primary block/projection registrations.
      First hop of `lookupConstAddr`. Keys are compared structurally
      (`ExactName`). -/
  nameToAddr : Std.HashMap Ix.Compile.ExactKey.ExactName Address := {}
  /-- Compiled constants storage, SERIALIZED. Holding structured
      `Ixon.Constant`s here retained a whole-env-scale object graph for
      the entire compile; the serialized bytes (already computed when a
      block merges) retain the encoded form instead. Readers
      needing structure parse on demand (`Ixon.deConstantAt`); assembly
      wraps entries as byte-backed `Ixon.LazyConstant`s. -/
  constants : Std.HashMap Address ByteArray
  /-- Blob storage for literals -/
  blobs : Std.HashMap Address ByteArray
  /-- Total bytes of serialized constants (for profiling) -/
  totalBytes : Nat
  /-- Constants that couldn't be compiled, name → error description
      (Rust `stt.ungrounded`): pre-compile grounding rejections plus
      per-block compile failures recorded by the scheduler. -/
  ungrounded : Std.HashMap Name String := {}
  /-- Mutual-block class ordering, keyed by every member name in the block
      (Rust `stt.blocks`; the driver merges each block's
      `BlockResult.classNames` here on completion). -/
  blocks : Std.HashMap Name (Array (Array Name)) := {}
  /-- Structural limits carried on the compile environment (`compilerSharingLimits`
      by default). Limits decide only whether a block compiles, never its bytes. -/
  sharingLimits : Limits := {}

/-- Initialize global state from canonicalization result. -/
def CompileEnv.new (env: Ix.Environment) : CompileEnv :=
  { env, nameToNamed := {}, constants := {}, blobs := {}, totalBytes := 0 }

instance : Inhabited CompileEnv where
  default := { env := { consts := {} }, nameToNamed := {}, constants := {}, blobs := {}, totalBytes := 0 }

/-- Zero-allocation lexicographic byte comparison on `ByteArray` matching `Ord Address`. -/
@[expose] def addrCmpLoop (x y : ByteArray) (i : Nat) : Ordering :=
  if hx : i < x.size then
    if hy : i < y.size then
      match compare (x[i]'hx) (y[i]'hy) with
      | .eq => addrCmpLoop x y (i + 1)
      | o => o
    else .gt
  else if i < y.size then .lt
  else .eq
termination_by x.size - i

private theorem addrCmpLoop_eq_aux (x y : ByteArray) :
    ∀ (n i : Nat), x.size - i = n →
      addrCmpLoop x y i = List.compareLex (compare : UInt8 → UInt8 → Ordering)
        (x.data.toList.drop i) (y.data.toList.drop i)
  | 0, i, hn => by
    unfold addrCmpLoop
    have hx : ¬ i < x.size := by omega
    simp only [hx, ↓reduceDIte]
    have hxs : x.data.toList.length = x.size := Array.length_toList
    have hys : y.data.toList.length = y.size := Array.length_toList
    have hxge : x.data.toList.length ≤ i := by omega
    rw [List.drop_eq_nil_of_le hxge]
    by_cases hy : i < y.size
    · simp only [hy, ↓reduceIte]
      have hy' : i < y.data.toList.length := hys.symm ▸ hy
      rw [List.drop_eq_getElem_cons hy']
      rfl
    · simp only [hy, ↓reduceIte]
      have hyge : y.data.toList.length ≤ i := by omega
      rw [List.drop_eq_nil_of_le hyge]
      rfl
  | n + 1, i, hn => by
    unfold addrCmpLoop
    have hx : i < x.size := by omega
    simp only [hx, ↓reduceDIte]
    have hxs : x.data.toList.length = x.size := Array.length_toList
    have hys : y.data.toList.length = y.size := Array.length_toList
    have hx' : i < x.data.toList.length := hxs.symm ▸ hx
    rw [List.drop_eq_getElem_cons hx']
    by_cases hy : i < y.size
    · simp only [hy, ↓reduceDIte]
      have hy' : i < y.data.toList.length := hys.symm ▸ hy
      rw [List.drop_eq_getElem_cons hy']
      have hgx : x[i]'hx = x.data.toList[i]'hx' := rfl
      have hgy : y[i]'hy = y.data.toList[i]'hy' := rfl
      rw [hgx, hgy, List.compareLex]
      cases compare (x.data.toList[i]'hx') (y.data.toList[i]'hy')
      · rfl
      · exact addrCmpLoop_eq_aux x y n (i + 1) (by omega)
      · rfl
    · simp only [hy, ↓reduceDIte]
      have hyge : y.data.toList.length ≤ i := by omega
      rw [List.drop_eq_nil_of_le hyge]
      rfl

/-- Zero-allocation `Ord Address` comparison (`addrCmpFast_eq`). -/
@[expose, inline] def addrCmpFast (a b : Address) : Ordering :=
  addrCmpLoop a.hash b.hash 0

theorem addrCmpFast_eq (a b : Address) : addrCmpFast a b = compare a b := by
  have h := addrCmpLoop_eq_aux a.hash b.hash a.hash.size 0 (by simp)
  simpa [addrCmpFast, compare, Ord.compare] using h

/-- Zero-allocation `Ix.nameCompare a b == .lt` (`nameLtFast_eq`). -/
@[expose, inline] def nameLtFast (a b : Name) : Bool :=
  addrCmpFast a.getHash b.getHash == .lt

theorem nameLtFast_eq (a b : Name) : nameLtFast a b = (Ix.nameCompare a b == .lt) := by
  unfold nameLtFast Ix.nameCompare
  rw [addrCmpFast_eq]

/-- The canonical choice between two aliases (distinct names at one
    address): the earlier in seed order (`Ix.nameCompare`, the name hash). A
    total order on names that depends on nothing else, so a choice made with
    it is a function of the SET of aliases, not of the order a map was filled
    or iterated in. -/
def aliasPrecedes (a b : Name) : Bool :=
  Ix.nameCompare a b == .lt

@[csimp] theorem aliasPrecedes_eq_fast : @aliasPrecedes = @nameLtFast := by
  funext a b
  exact (nameLtFast_eq a b).symm

/-- Insert `name` into a reverse index (address → one name) keeping the
    canonical alias (`aliasPrecedes`). The reverse index was filled
    last-wins over `HashMap` iteration, so which alias an address named
    depended on the map's iteration order (and so on what else was in the
    map: a closure compile could name an address differently from the whole
    compile). With this insert it is the earliest alias in seed order
    whatever the order of the inserts. -/
def insertCanonicalAlias (m : Std.HashMap Address Name) (addr : Address) (name : Name)
    : Std.HashMap Address Name :=
  m.alter addr fun
    | some prev => some (if aliasPrecedes name prev then name else prev)
    | none => some name

/-- Result of compiling a block, including the main constant and any projections. -/
structure BlockResult where
  /-- The main block constant (Muts for mutual blocks, or direct constant) -/
  block : Ixon.Constant
  /-- Pre-computed serialized bytes and address (avoids re-serialization). -/
  blockBytes : ByteArray
  blockAddr : Address
  /-- Metadata for the block constant (for singleton blocks without projections) -/
  blockMeta : Ixon.ConstantMeta := .empty
  /-- Projections: each name maps to its projection constant and metadata.
      Empty for single non-inductive constants (name maps directly to block).
      For inductives/mutual blocks: contains IPrj/DPrj/RPrj/CPrj for each name. -/
  projections : Array (Name × Ixon.Constant × Ixon.ConstantMeta) := #[]
  /-- Canonical class ordering of this block's members (Rust
      `class_ordering`, compile.rs:4049), for the driver to merge into
      `CompileEnv.blocks`. Empty for non-mutual/early-return paths —
      Rust's `stt.blocks` insert sits after the alpha-collapsed
      standalone early return (compile.rs:3872) and is skipped there
      too. -/
  classNames : Array (Array Name) := #[]
  deriving Inhabited

/-- Per-block compilation state and tables. -/
structure BlockState where
  /-- Expression cache indexed by stored hash and confirmed by exact source
      equality. Value is (compiled expression, arena root index). -/
  exprCache : Std.HashMap Ix.Compile.ExactKey.ExprKey (Ixon.Expr × UInt64) := {}
  /-- Compiled universes, indexed by digest and confirmed by exact source
      level and complete parameter-context equality. -/
  univCache : Std.HashMap Ix.Compile.ExactKey.UnivKey Ixon.Univ := {}
  /-- Reference table (ordered unique addresses) -/
  refs : Array Address := #[]
  refsIndex : Std.HashMap Address UInt64 := {}
  /-- Universe table (ordered unique universes). Canonicity §10.6: every
      entry is `canonUniv`-fixed — `compileAndInternUnivCanon` interns
      only canonical forms and preseeding canonicalizes before sorting. -/
  univs : Array Ixon.Univ := #[]
  univsIndex : Std.HashMap Ixon.Univ UInt64 := {}
  /-- Set once preseeding finalizes the primary `univs` table. From then
      on any on-the-fly intern of a canonical form must HIT a preseeded
      entry — a miss would silently shift the `univPatches` virtual
      indices (`univs.size + slot`), so `compileAndInternUnivCanon`
      errors instead (canonicity §10.6 V3). -/
  univsFinal : Bool := false
  /-- `Ixon.canonUniv` memo (positional trees — context-free, so the
      cache is sound across constants and univ contexts). -/
  canonUnivCache : Std.HashMap Ixon.Univ Ixon.Univ := {}
  /-- Extension univs of the CURRENT constant: original (non-canonical)
      spellings referenced by `univPatches`, in first-use order.
      Canonicity §10.6 — resets with the arena. -/
  metaUnivs : Array Ixon.Univ := #[]
  metaUnivsIndex : Std.HashMap Ixon.Univ UInt64 := {}
  /-- Level-spelling patches of the CURRENT constant, keyed by the arena
      root of each affected `sort`/`const` occurrence — resets with the
      arena. -/
  univPatches : Array Ixon.UnivPatch := #[]
  /-- Blob storage collected during block compilation -/
  blockBlobs : Std.HashMap Address ByteArray := {}
  /-- Name components collected during block compilation -/
  blockNames : Std.HashMap Address Ix.Name := {}
  /-- Reducibility hints per definition name compiled in this block.
      Hints are not part of `ConstantMeta`; the driver resolves this
      map into `Ixon.Env.anonHints` once addresses are final. -/
  defHints : Std.HashMap Name Lean.ReducibilityHints := {}
  /-- Arena-based expression metadata for the current constant -/
  arena : Ixon.ExprMetaArena := {}
  /-- Primary name→address registrations of the CURRENT block (member
      projection addresses), inserted after the primary block compiles —
      Rust's `compile_mutual` writes them into the global
      `stt.name_to_addr` at that point (compile.rs). The driver merges these
      into `CompileEnv.nameToAddr` on block completion. -/
  blockNameToAddr : Std.HashMap Ix.Compile.ExactKey.ExactName Address := {}
  /-- The CURRENT block's synthetic `Muts` named entry (Rust
      `register_named` in `compile_mutual`), registered after the members'
      projections; later entries for a name override earlier. Empty for a
      block without a `Muts` record. The driver merges it into
      `CompileEnv.nameToNamed` after the members' entries. -/
  mutsNamed : Array (Name × Ixon.Named) := #[]
  deriving Inhabited

/-- Get or insert a reference into the refs table, returning its index. -/
def BlockState.internRef (cache : BlockState) (addr : Address) : BlockState × UInt64 :=
  match cache.refsIndex.get? addr with
  | some idx => (cache, idx)
  | none =>
    let idx := cache.refs.size.toUInt64
    ({ cache with
      refs := cache.refs.push addr
      refsIndex := cache.refsIndex.insert addr idx
    }, idx)

/-- Get or insert a universe into the univs table, returning its index. -/
def BlockState.internUniv (cache : BlockState) (u : Ixon.Univ) : BlockState × UInt64 :=
  match cache.univsIndex.get? u with
  | some idx => (cache, idx)
  | none =>
    let idx := cache.univs.size.toUInt64
    ({ cache with
      univs := cache.univs.push u
      univsIndex := cache.univsIndex.insert u idx
    }, idx)

/-- Memoize the compiled positional form of a named universe level. -/
def BlockState.cacheUniv (cache : BlockState) (key : Ix.Compile.ExactKey.UnivKey)
    (u : Ixon.Univ) : BlockState :=
  { cache with univCache := cache.univCache.insert key u }

/-- Per-block compilation environment. -/
structure BlockEnv where
  /-- All constants in current mutual block -/
  all : Set Name
  /-- Current constant being compiled -/
  current : Name
  /-- Mutual recursion context: name → index within block -/
  mutCtx : MutCtx
  /-- Universe parameter context (de Bruijn indices) -/
  univCtx : List Name

/-! ## Compilation Error -/

/-- Compilation error type. -/
inductive CompileError where
  | missingConstant (name : String)
  | missingAddress (addr : Address)
  | invalidMutualBlock (reason : String)
  | unsupportedExpr (desc : String)
  | unknownUnivParam (curr param : String)
  | resourceLimit (reason : String)
  /-- The sharing construction failed (other than by resource exhaustion, which is
      `resourceLimit`). -/
  | sharingConstruction (reason : String)
  /-- No admissible binder-data section for a block record. -/
  | binderData (reason : String)
  deriving Repr, BEq

instance : ToString CompileError where
  toString
  | .missingConstant name => s!"missingConstant: {name}"
  | .missingAddress addr => s!"missingAddress: {addr}"
  | .invalidMutualBlock reason => s!"invalidMutualBlock: {reason}"
  | .unsupportedExpr desc => s!"unsupportedExpr: {desc}"
  | .unknownUnivParam curr param => s!"unknownUnivParam: compiling {curr}, param {param}"
  | .resourceLimit reason => s!"resourceLimit: {reason}"
  | .sharingConstruction reason => s!"sharingConstruction: {reason}"
  | .binderData reason => s!"binderData: {reason}"

abbrev CompileM := ReaderT (CompileEnv × BlockEnv) (ExceptT CompileError (StateT BlockState Id))

/-- Run a CompileM computation purely. -/
def CompileM.run (compileEnv : CompileEnv) (blockEnv : BlockEnv) (blockState : BlockState)
    (m : CompileM α) : Except CompileError (α × BlockState) :=
  match StateT.run (ExceptT.run (ReaderT.run m (compileEnv, blockEnv))) blockState with
  | (Except.ok a, state') => Except.ok (a, state')
  | (Except.error e, _) => Except.error e

/-- Get the global compile environment. -/
def getCompileEnv : CompileM CompileEnv := do
  pure (← read).1

/-- Get the block environment. -/
def getBlockEnv : CompileM BlockEnv := do
  pure (← read).2

/-- Get the block state. -/
def getBlockState : CompileM BlockState := do
  get

/-- The named error of an out-of-range access in the compiler. It names the
    block (`BlockEnv.current`) and the site; the drivers record it for every
    member of the block, like any other block failure. -/
def internalIndexError (what : String) (i size : Nat) : CompileM α := do
  throw (.invalidMutualBlock s!"internal error in block '{(← getBlockEnv).current.pretty}': \
{what}: index {i} out of range (size {size})")

/-- Total array access for the compiler's monads (`CompileM` and the stacks
    over it, by lifting). Replaces `a[i]!`, which on an out-of-range index
    printed `PANIC` and continued with `default`, so a construction bug could
    reach the output as a well-formed but wrong constant; now it is
    `internalIndexError`. On every index that was in range the value is the
    same. -/
@[inline] def arrIdx (a : Array α) (i : Nat) (what : String) : CompileM α :=
  match a[i]? with
  | some x => pure x
  | none => internalIndexError what i a.size

/-- Modify the block state. -/
def modifyBlockState (f : BlockState → BlockState) : CompileM Unit := do
  modify f

/-- Modify the block state and return a value. -/
def modifyGetBlockState (f : BlockState → α × BlockState) : CompileM α := do
  modifyGet fun state =>
    let (a, state') := f state
    (a, state')

/-- Modify the block environment locally. -/
def withBlockEnv (f : BlockEnv → BlockEnv) (m : CompileM α) : CompileM α :=
  withReader (fun (env, blockEnv) => (env, f blockEnv)) m

/-- Set the universe-parameter context, dropping cached universes on entry to
bound their lifetime. Exact context keys also keep nested calls sound when
the reader restores an outer context but retains the inner call's state.
The expression cache is cleared separately per constant (`clearExprCache`). -/
def withUnivCtx (univCtx : List Name) : CompileM α → CompileM α := fun act => do
  modifyBlockState fun c => { c with univCache := {} }
  withBlockEnv (fun env => { env with univCtx }) act

/-- Set mutual context. -/
def withMutCtx (mutCtx : MutCtx) : CompileM α → CompileM α :=
  withBlockEnv fun env => { env with mutCtx }

/-- Get the mutual context as an array of name hashes, ordered by index then name. -/
def getMutCtxAddrs : CompileM (Array Address) := do
  let ctx := (← getBlockEnv).mutCtx
  pure <| ctx.toList.toArray.qsort (fun a b =>
    if a.2 != b.2 then a.2 < b.2 else (compare a.1 b.1).isLT) |>.map (·.1.getHash)

/-- Set current constant. -/
def withCurrent (name : Name) : CompileM α → CompileM α :=
  withBlockEnv fun env => { env with current := name }

/-- Set all constants in block. -/
def withAll (all : Set Name) : CompileM α → CompileM α :=
  withBlockEnv fun env => { env with all }

/-! ## Metadata Management (Arena-Based) -/

/-- Allocate a new node in the arena, returning its index. -/
def allocArenaNode (node : Ixon.ExprMetaData) : CompileM UInt64 :=
  modifyGetBlockState fun c =>
    let idx := c.arena.nodes.size.toUInt64
    (idx, { c with arena := { nodes := c.arena.nodes.push node } })

/-- Take the current arena and reset for next constant. -/
def takeArena : CompileM Ixon.ExprMetaArena :=
  modifyGetBlockState fun c => (c.arena, { c with arena := {} })

/-- Reset the arena for a new constant. -/
def resetArena : CompileM Unit :=
  modifyBlockState fun c =>
    { c with arena := {}, metaUnivs := #[], metaUnivsIndex := {},
             univPatches := #[] }

/-- Clear the expression cache (between constants to avoid cross-constant arena references). -/
def clearExprCache : CompileM Unit :=
  modifyBlockState fun c => { c with exprCache := {} }

/-- A source index (bound variable, mutual slot, projection field,
    universe parameter) or a table index as its Ixon wire integer, or the
    compile's refusal when it does not fit in a `UInt64`. `Nat.toUInt64`
    would wrap it to its residue, so a `bvar 2⁶⁴` would compile as `bvar 0`;
    the Rust compiler refuses these (`nat_to_u64` in `compile_expr`).
    Virtual indices are checked after adding their natural offsets, before
    any truncation or machine-word addition. -/
def checkedTableIndex (table : String) (index : Nat) : CompileM UInt64 :=
  if index < UInt64.size then pure index.toUInt64
  else throw (.resourceLimit s!"{table} table index {index} exceeds the Ixon UInt64 range")

/-- Check a serialized table count before conversion. Insertion must check
    the resulting count, which is one greater than the new slot index. -/
def checkedTableCount (table : String) (count : Nat) : CompileM UInt64 :=
  if count < UInt64.size then pure count.toUInt64
  else throw (.resourceLimit s!"{table} table count {count} exceeds the Ixon UInt64 range")

/-! ## Universe Compilation -/

/-- Compile an Ix.Level to Ixon.Univ type. A parameter compiles to its
    position in the context (`nameIndex`, structural), refused when it does
    not fit the wire's `UInt64` (`checkedTableIndex`): the
    result is then a function of the level and the context alone, whatever
    the context's length. -/
def compileUniv (lvl : Level) : CompileM Ixon.Univ := do
  -- Stored hashes index candidates; exact source equality confirms a hit.
  let state ← getBlockState
  let ctx := (← getBlockEnv).univCtx
  let key : Ix.Compile.ExactKey.UnivKey := ⟨lvl, ctx⟩
  if let some u := state.univCache.get? key then
    return u

  let u ← match lvl with
  | .zero _ => pure .zero
  | .succ l _ => pure (.succ (← compileUniv l))
  | .max l r _ => pure (.max (← compileUniv l) (← compileUniv r))
  | .imax l r _ => pure (.imax (← compileUniv l) (← compileUniv r))
  | .param name _ => do
    match Ix.Compile.ExactKey.nameIndex name ctx with
    | some i => pure (.var (← checkedTableIndex "universe parameter" i))
    | none => throw (.unknownUnivParam s!"{(← getBlockEnv).current}" s!"{name}")
  | .mvar _ _ => throw (.unsupportedExpr "level metavariable")

  -- Cache result
  modifyBlockState fun c => c.cacheUniv key u
  pure u
termination_by lvl

/-- Intern a universe into the block's univs table, returning its index. -/
def internUniv (u : Ixon.Univ) : CompileM UInt64 := do
  -- A full wire count may still serve an existing slot. Check the count
  -- after insertion; the usual path does not repeat the map lookup.
  if (← getBlockState).univs.size + 1 ≥ UInt64.size then
    if !(← getBlockState).univsIndex.contains u then
      discard <| checkedTableCount "universe" ((← getBlockState).univs.size + 1)
  modifyGetBlockState fun state =>
    let (state', idx) := state.internUniv u
    (idx, state')

/-- `Ixon.canonUniv` through the block memo. -/
def canonUnivCached (u : Ixon.Univ) : CompileM Ixon.Univ := do
  if let some c := (← getBlockState).canonUnivCache.get? u then
    return c
  let c := Ixon.canonUniv u
  modifyBlockState fun st =>
    { st with canonUnivCache := st.canonUnivCache.insert u c }
  return c

/-- Intern an original (non-canonical) spelling into the current
    constant's `metaUnivs` extension, returning its VIRTUAL index
    (`univs.size + slot` — the primary table is preseed-final by the
    time expressions compile, so the offset is stable). -/
def BlockState.internMetaUniv (state : BlockState)
    (raw : Ixon.Univ) : BlockState × UInt64 :=
  match state.metaUnivsIndex.get? raw with
  | some k => (state, state.univs.size.toUInt64 + k)
  | none =>
    let k := state.metaUnivs.size.toUInt64
    ({ state with metaUnivs := state.metaUnivs.push raw
                  metaUnivsIndex := state.metaUnivsIndex.insert raw k },
      state.univs.size.toUInt64 + k)

def internMetaUniv (raw : Ixon.Univ) : CompileM UInt64 := do
  let state ← getBlockState
  let offset := match state.metaUnivsIndex.get? raw with
    | some index => index.toNat
    | none => state.metaUnivs.size
  discard <| checkedTableIndex "metadata universe" (state.univs.size + offset)
  modifyGetBlockState fun st =>
    let (st', idx) := st.internMetaUniv raw
    (idx, st')

/-- Compile a level and intern its CANONICAL form into the primary
    table (canonicity §10.6). Returns the canonical index plus, when
    the source spelling differs, the virtual index of the original
    spelling in the `metaUnivs` extension (the patch payload). -/
def compileAndInternUnivCanon (lvl : Level) : CompileM (UInt64 × Option UInt64) := do
  let raw ← compileUniv lvl
  let canon ← canonUnivCached raw
  let sizeBefore := (← getBlockState).univs.size
  let cidx ← internUniv canon
  -- V3 tripwire (canonicity §10.6): the primary table must not grow
  -- after preseeding — a miss here would shift every virtual patch
  -- index minted so far. Mirrors the Rust refusal in
  -- `compile_univ_idx`.
  if (← getBlockState).univsFinal && (← getBlockState).univs.size != sizeBefore then
    throw (.invalidMutualBlock
      s!"preseed missed canonical form {repr canon} — primary univ table \
        grew after preseeding, shifting univPatches virtual indices \
        (canonicity 10.6 V3)")
  if canon == raw then
    return (cidx, none)
  let vidx ← internMetaUniv raw
  return (cidx, some vidx)

/-- Record a level-spelling patch for the occurrence at `arenaIdx`. -/
def pushUnivPatch (arenaIdx : UInt64) (univIdxs : Array UInt64) : CompileM Unit :=
  modifyBlockState fun st =>
    { st with univPatches := st.univPatches.push { arenaIdx, univIdxs } }

/-- Take (and clear) the current constant's level-spelling channels:
    the `metaUnivs` extension and the arena-keyed patches. -/
def takeUnivPatches : CompileM (Array Ixon.Univ × Array Ixon.UnivPatch) :=
  modifyGetBlockState fun st =>
    ((st.metaUnivs, st.univPatches),
     { st with metaUnivs := #[], metaUnivsIndex := {}, univPatches := #[] })

/-! ## Reference Handling -/

/-- Intern an address into the block's refs table, returning its index.
    The wire stores a reference as 32 bytes, so an address of another width
    is refused (it never arises: every address the compiler forms is an
    admission hash; the refusal makes the refs table's width hold by
    construction). Read the capacity before the update without retaining the
    old state in the update closure. -/
def internRef (addr : Address) : CompileM UInt64 := do
  if addr.hash.size != 64 then
    throw (.unsupportedExpr
      s!"internRef: reference address {addr} has {addr.hash.size} bytes; the wire stores 64")
  if (← getBlockState).refs.size + 1 ≥ UInt64.size then
    if !(← getBlockState).refsIndex.contains addr then
      discard <| checkedTableCount "reference" ((← getBlockState).refs.size + 1)
  modifyGetBlockState fun state =>
    let (state', idx) := state.internRef addr
    (idx, state')

/-- Look up a constant's address: the current block's primary registrations,
    then the merged resolution map. Mirrors Rust `stt.resolve_addr`
    (compile.rs — `name_to_addr`; the block-local layer stands in for Rust's
    global DashMap being visible mid-block). -/
def lookupConstAddr (name : Name) : CompileM Address := do
  let env ← getCompileEnv
  let bstate ← getBlockState
  match bstate.blockNameToAddr.get? name with
  | some addr => pure addr
  | none =>
  match env.nameToAddr.get? name with
  | some addr => pure addr
  | none => throw (.missingConstant s!"{name}")

/-- Find a constant in the Ix environment (through the streaming
    fallback when the driver runs canon-on-demand). -/
def findConst (name : Name) : CompileM ConstantInfo := do
  let env ← getCompileEnv
  match env.env.get? name with
  | some const => pure const
  | none => throw (.missingConstant s!"{name}")

/-- Get the Expr for a constant's type. -/
def getConstType (name : Name) : CompileM Expr := do
  let const ← findConst name
  pure const.getCnst.type

/-- Get the Expr for a definition/theorem/opaque value. -/
def getConstValue (name : Name) : CompileM Expr := do
  let const ← findConst name
  match const with
  | .defnInfo v => pure v.value
  | .thmInfo v => pure v.value
  | .opaqueInfo v => pure v.value
  | _ => throw (.invalidMutualBlock s!"Constant {name} has no value")

/-! ## DataValue and KVMap Compilation -/

/-- Serialize an Ix.Int to bytes. -/
def serializeIxInt (i : Ix.Int) : ByteArray :=
  match i with
  | .ofNat n =>
    let natBytes := ByteArray.mk (Nat.toBytesLE n)
    ByteArray.mk #[0] ++ natBytes
  | .negSucc n =>
    let natBytes := ByteArray.mk (Nat.toBytesLE n)
    ByteArray.mk #[1] ++ natBytes

/-- A reused address must contain exactly the same bytes: a local blob write
must agree with both the accumulated block and the published prefix
(checking only at publication would lose conflicts overwritten inside the
accumulator). Digest injectivity is not assumed, and identical payloads may
share an address. -/
def contentMatches (store : Std.HashMap Address ByteArray)
    (key : Address) (bytes : ByteArray) : Bool :=
  match store[key]? with
  | none => true
  | some old => decide (old = bytes)

/-- Insert a blob into the block's table if it agrees with the block's own
blobs and with `ambient`, the published ones; otherwise the conflict error. -/
def BlockState.storeBlob (state : BlockState) (ambient : Std.HashMap Address ByteArray)
    (address : Address) (bytes : ByteArray) : Except CompileError BlockState :=
  if contentMatches state.blockBlobs address bytes && contentMatches ambient address bytes then
    .ok { state with blockBlobs := state.blockBlobs.insert address bytes }
  else .error (.invalidMutualBlock "anonymous publication: conflicting blob payload")

/-- Apply a checked, pure state update. A rejected update leaves the original
state intact, including name-cache entries that could otherwise mask a retry. -/
def applyBlockState (result : Except CompileError BlockState) : CompileM Unit := do
  match result with
  | .error error => throw error
  | .ok state => modifyBlockState fun _ => state

/-- Store a blob in the block's table, checked against the block's and the
published blobs (`BlockState.storeBlob`), and return its content address. -/
def storeBlob (bytes : ByteArray) : CompileM Address := do
  let address := Address.admissionHash bytes
  let state ← getBlockState
  let env ← getCompileEnv
  applyBlockState (state.storeBlob env.blobs address bytes)
  pure address

/-- Store a string as a blob and return its 32-byte address. -/
def storeString (s : String) : CompileM Address := storeBlob s.toUTF8

/-- Record a definition's reducibility hints (see `BlockState.defHints`). -/
def recordDefHints (name : Name) (hints : Lean.ReducibilityHints) : CompileM Unit :=
  modifyBlockState fun c => { c with defHints := c.defHints.insert name hints }

/-- Pure state transition underlying `compileName`: each string component is
a blob checked against the block's and the published blobs (`ambient`). -/
def BlockState.compileName (ambient : Std.HashMap Address ByteArray) :
    BlockState → Ix.Name → Except CompileError BlockState
  | state, name =>
    let addr := name.getHash
    if state.blockNames.contains addr then
      .ok state
    else
      match name with
      | .anonymous _ =>
        .ok { state with blockNames := state.blockNames.insert addr name }
      | .str parent s _ => do
        let state :=
          { state with blockNames := state.blockNames.insert addr name }
        let bytes := s.toUTF8
        let stringAddr := Address.admissionHash bytes
        let state ← state.storeBlob ambient stringAddr bytes
        state.compileName ambient parent
      | .num parent _ _ =>
        let state :=
          { state with blockNames := state.blockNames.insert addr name }
        state.compileName ambient parent
termination_by _ name => name

/-- Compile a name: store all string components as blobs and track
    name components in blockNames for deduplication.
    This matches Rust's compile_name behavior. -/
def compileName (name : Ix.Name) : CompileM Unit := do
  let state ← getBlockState
  let env ← getCompileEnv
  applyBlockState (state.compileName env.blobs name)

/-- Record an array of names through the same left-to-right pure transition
used by repeated `compileName` calls; nothing is recorded if any fails. -/
def BlockState.compileNames (state : BlockState) (ambient : Std.HashMap Address ByteArray)
    (names : Array Ix.Name) : Except CompileError BlockState :=
  names.foldlM (fun current name => current.compileName ambient name) state

def compileNames (names : Array Ix.Name) : CompileM Unit := do
  let state ← getBlockState
  let env ← getCompileEnv
  applyBlockState (state.compileNames env.blobs names)

/-- A Nat as a TagN (`f = 0`) integer (`Ixon.putTagN 0 0`). -/
def tagN0Bytes (n : Nat) : ByteArray :=
  Ixon.runPut (Ixon.putTagN 0 0 n.toUInt64)

/-- Serialize an Ix.Substring to bytes, storing strings as blobs. -/
def serializeIxSubstring (ss : Ix.Substring) : CompileM ByteArray := do
  let strAddr ← storeString ss.str
  pure (strAddr.hash ++ tagN0Bytes ss.startPos ++ tagN0Bytes ss.stopPos)

/-- Serialize an Ix.SourceInfo to bytes, storing strings as blobs. -/
def serializeIxSourceInfo (si : Ix.SourceInfo) : CompileM ByteArray := do
  match si with
  | .original leading leadingPos trailing trailingPos =>
    let leadingBytes ← serializeIxSubstring leading
    let trailingBytes ← serializeIxSubstring trailing
    pure (ByteArray.mk #[0] ++ leadingBytes ++ tagN0Bytes leadingPos ++
      trailingBytes ++ tagN0Bytes trailingPos)
  | .synthetic start stop canonical =>
    pure (ByteArray.mk #[1] ++ tagN0Bytes start ++ tagN0Bytes stop ++
      ByteArray.mk #[if canonical then 1 else 0])
  | .none => pure (ByteArray.mk #[2])

/-- Serialize an Ix.SyntaxPreresolved to bytes, storing strings as blobs. -/
def serializeIxSyntaxPreresolved (sp : Ix.SyntaxPreresolved) : CompileM ByteArray := do
  match sp with
  | .namespace name =>
    compileName name
    pure (ByteArray.mk #[0] ++ name.getHash.hash)
  | .decl name aliases =>
    compileName name
    let header := ByteArray.mk #[1] ++ name.getHash.hash ++ tagN0Bytes aliases.size
    let aliasAddrs ← aliases.mapM storeString
    let aliasesBytes := aliasAddrs.foldl (fun bytes addr => bytes ++ addr.hash)
      ByteArray.empty
    pure (header ++ aliasesBytes)

/-- Serialize an `Ix.Syntax` to bytes, storing strings as blobs. Traversing
`args.attach` exposes the structural membership proof needed to keep this
production serializer kernel-visible and total without changing array order. -/
def serializeIxSyntax (syn : Ix.Syntax) : CompileM ByteArray := do
  match syn with
  | .missing => pure (ByteArray.mk #[0])
  | .node info kind args =>
    compileName kind
    let header := ByteArray.mk #[1]
    let infoBytes ← serializeIxSourceInfo info
    let kindBytes := kind.getHash.hash
    let lenBytes := tagN0Bytes args.size
    let serializedArgs ← args.attach.mapM fun arg => serializeIxSyntax arg.1
    let argsBytes := serializedArgs.foldl (fun bytes arg => bytes ++ arg)
      ByteArray.empty
    pure (header ++ infoBytes ++ kindBytes ++ lenBytes ++ argsBytes)
  | .atom info val =>
    let infoBytes ← serializeIxSourceInfo info
    let valAddr ← storeString val
    pure (ByteArray.mk #[2] ++ infoBytes ++ valAddr.hash)
  | .ident info rawVal val preresolved =>
    compileName val
    let header := ByteArray.mk #[3]
    let infoBytes ← serializeIxSourceInfo info
    let rawBytes ← serializeIxSubstring rawVal
    let valBytes := val.getHash.hash
    let lenBytes := tagN0Bytes preresolved.size
    let serializedPres ← preresolved.mapM serializeIxSyntaxPreresolved
    let presBytes := serializedPres.foldl (fun bytes pr => bytes ++ pr)
      ByteArray.empty
    pure (header ++ infoBytes ++ rawBytes ++ valBytes ++ lenBytes ++ presBytes)
termination_by sizeOf syn
decreasing_by
  simp_wf
  exact Nat.lt_trans (Array.sizeOf_lt_of_mem arg.property) (by omega)

/-- Compile a DataValue to Ixon.DataValue, storing blobs as needed. -/
def compileDataValue (dv : Ix.DataValue) : CompileM Ixon.DataValue := do
  match dv with
  | .ofString s =>
    let bytes := s.toUTF8
    let addr ← storeBlob bytes
    pure (.ofString addr)
  | .ofBool b => pure (.ofBool b)
  | .ofName n =>
    compileName n
    pure (.ofName n.getHash)
  | .ofNat n =>
    let bytes := ByteArray.mk (Nat.toBytesLE n)
    let addr ← storeBlob bytes
    pure (.ofNat addr)
  | .ofInt i =>
    let bytes := serializeIxInt i
    let addr ← storeBlob bytes
    pure (.ofInt addr)
  | .ofSyntax syn =>
    let bytes ← serializeIxSyntax syn
    let addr ← storeBlob bytes
    pure (.ofSyntax addr)

/-- Compile a KVMap (array of name-value pairs). -/
def compileKVMap (kvs : Array (Ix.Name × Ix.DataValue)) : CompileM Ixon.KVMap := do
  kvs.mapM fun (k, v) => do
    compileName k
    let vData ← compileDataValue v
    pure (k.getHash, vData)

/-! ## Expression Compilation -/

/-- Decompose an application spine: `f a1 a2 ... an` → `(f, #[a1, ..., an])`
    (Rust `decompose_apps`). The structural tail recursion keeps the
    push/reverse traversal while exposing its subterm bounds to the ordinary
    expression compiler (`compileExprStep`). -/
def decomposeApps.go (expr : Expr) (args : Array Expr) : Expr × Array Expr :=
  match expr with
  | .app f a _ => decomposeApps.go f (args.push a)
  | head => (head, args.reverse)

/-- Application head and arguments, in application order. -/
def decomposeApps (expr : Expr) : Expr × Array Expr := decomposeApps.go expr #[]

theorem decomposeApps.go_head_le (expr : Expr) (args : Array Expr) :
    sizeOf (decomposeApps.go expr args).1 ≤ sizeOf expr := by
  induction expr generalizing args <;> simp only [decomposeApps.go]
  case app fn arg hash ihfn iharg =>
    have small := ihfn (args.push arg)
    simp only [Expr.app.sizeOf_spec]
    omega
  all_goals exact Nat.le_refl _

theorem decomposeApps.go_mem (expr : Expr) (args : Array Expr) {x : Expr}
    (mem : x ∈ (decomposeApps.go expr args).2) : sizeOf x < sizeOf expr ∨ x ∈ args := by
  induction expr generalizing args <;> simp only [decomposeApps.go] at mem
  case app fn arg hash ihfn iharg =>
    rcases ihfn (args.push arg) mem with small | prior
    · left
      simp only [Expr.app.sizeOf_spec]
      omega
    · simp only [Array.mem_push] at prior
      rcases prior with prior | rfl
      · exact Or.inr prior
      · left
        simp only [Expr.app.sizeOf_spec]
        omega
  all_goals exact Or.inr (Array.mem_reverse.mp mem)

/-- The head of an application spine is a strict subterm of it. -/
theorem decomposeApps_app_head_lt (fn arg : Expr) (hash : Address) :
    sizeOf (decomposeApps (.app fn arg hash)).1 < sizeOf (Expr.app fn arg hash) := by
  have small := decomposeApps.go_head_le fn (#[].push arg)
  simp only [decomposeApps, decomposeApps.go, Expr.app.sizeOf_spec]
  omega

/-- Every argument of an application spine is a strict subterm of it. -/
theorem decomposeApps_app_mem_lt (fn arg : Expr) (hash : Address) {x : Expr}
    (mem : x ∈ (decomposeApps (.app fn arg hash)).2) :
    sizeOf x < sizeOf (Expr.app fn arg hash) := by
  have small := decomposeApps.go_mem (.app fn arg hash) #[] mem
  simpa only [Array.not_mem_empty, or_false] using small

/-- One cache-miss step of ordinary expression compilation, parameterized by
    the recursive compiler, which it calls only on strict source subterms of
    `e` (the bound is its argument). Factoring the constructor transition
    from cache lookup/insertion keeps the executable behavior unchanged while
    exposing a small kernel-visible proof boundary. -/
def compileExprStep (e : Expr)
    (compile : (x : Expr) → sizeOf x < sizeOf e → CompileM (Ixon.Expr × UInt64)) :
    CompileM (Ixon.Expr × UInt64) :=
  match e with
    | .bvar idx _ => do
      let index ← checkedTableIndex "bound variable" idx
      let root ← allocArenaNode .leaf
      pure (.var index, root)

    | .sort lvl _ => do
      let (idx, orig?) ← compileAndInternUnivCanon lvl
      let root ← allocArenaNode .leaf
      if let some vidx := orig? then
        pushUnivPatch root #[vidx]
      pure (.sort idx, root)

    | .const name lvls _ => do
      let mutCtx := (← getBlockEnv).mutCtx
      let compiled ← lvls.mapM compileAndInternUnivCanon
      let univIndices := compiled.map (·.1)
      compileName name
      let nameAddr := name.getHash
      let recordPatch (root : UInt64) : CompileM Unit := do
        if compiled.any (·.2.isSome) then
          pushUnivPatch root (compiled.map fun (cidx, orig?) => orig?.getD cidx)
      match mutCtx.get? name with
      | some recIdx =>
        let index ← checkedTableIndex "mutual reference" recIdx
        let root ← allocArenaNode (.ref nameAddr)
        recordPatch root
        pure (.recur index univIndices, root)
      | none => do
        let addr ← lookupConstAddr name
        let refIdx ← internRef addr
        let root ← allocArenaNode (.ref nameAddr)
        recordPatch root
        pure (.ref refIdx univIndices, root)

    | .app fn arg hash => do
      -- One flattened App spine: `compile` only for the head and the
      -- arguments, so partial-spine App nodes are allocated but never
      -- expression-cached (Rust `compile_expr`).
      let parts := decomposeApps (.app fn arg hash)
      let (h, hRoot) ← compile parts.1
        (decomposeApps_app_head_lt fn arg hash)
      let mut acc := h
      let mut accRoot := hRoot
      for hmem : x in parts.2 do
        let (a, aRoot) ← compile x
          (decomposeApps_app_mem_lt fn arg hash hmem)
        let root ← allocArenaNode (.app accRoot aRoot)
        acc := .app acc a
        accRoot := root
      pure (acc, accRoot)

    | .lam name ty body bi _ => do
      compileName name
      let nameAddr := name.getHash
      let (t, tyRoot) ← compile ty (by simp; omega)
      let (b, bodyRoot) ← compile body (by simp; omega)
      let root ← allocArenaNode (.binder nameAddr bi tyRoot bodyRoot)
      pure (.leanLam t b, root)

    | .forallE name ty body bi _ => do
      compileName name
      let nameAddr := name.getHash
      let (t, tyRoot) ← compile ty (by simp; omega)
      let (b, bodyRoot) ← compile body (by simp; omega)
      let root ← allocArenaNode (.binder nameAddr bi tyRoot bodyRoot)
      pure (.leanAll t b, root)

    | .letE name ty val body nonDep _ => do
      compileName name
      let nameAddr := name.getHash
      let (t, tyRoot) ← compile ty (by simp; omega)
      let (v, valRoot) ← compile val (by simp; omega)
      let (b, bodyRoot) ← compile body (by simp; omega)
      let root ← allocArenaNode (.letBinder nameAddr tyRoot valRoot bodyRoot)
      pure (.leanLet nonDep t v b, root)

    | .lit (.natVal n) _ => do
      let bytes := ByteArray.mk (Nat.toBytesLE n)
      let addr ← storeBlob bytes
      let idx ← internRef addr
      let root ← allocArenaNode .leaf
      pure (.nat idx, root)

    | .lit (.strVal s) _ => do
      let bytes := s.toUTF8
      let addr ← storeBlob bytes
      let idx ← internRef addr
      let root ← allocArenaNode .leaf
      pure (.str idx, root)

    | .proj typeName fieldIdx struct _ => do
      let field ← checkedTableIndex "projection field" fieldIdx
      compileName typeName
      let typeAddr ← lookupConstAddr typeName
      let typeRefIdx ← internRef typeAddr
      let structNameAddr := typeName.getHash
      let (s, sRoot) ← compile struct (by simp; omega)
      let root ← allocArenaNode (.prj structNameAddr sRoot)
      pure (.prj typeRefIdx field s, root)

    | .mdata kvData inner _ => do
      if SemanticContract.hasMetadata kvData then
        let contract ← match SemanticContract.read kvData with
          | .ok contract => pure contract
          | .error error => throw (.unsupportedExpr error)
        let (value, root) ← compile inner (by simp; omega)
        match contract.lower inner value with
        | .ok value => return (value, root)
        | .error error => throw (.unsupportedExpr error)
      let kvmap ← compileKVMap kvData
      let (innerResult, innerRoot) ← compile inner (by simp; omega)
      let root ← allocArenaNode (.mdata #[kvmap] innerRoot)
      pure (innerResult, root)

    | .fvar _ _ => throw (.unsupportedExpr "free variable")
    | .mvar _ _ => throw (.unsupportedExpr "metavariable")

/-- Compile an expression through its cache and then
    one step (`compileExprStep`), whose recursive calls are on
    strict source subterms. The App arm flattens the complete telescope
    first, so inner partial-spine nodes are allocated but not
    expression-cached, matching the Rust compiler. Total by well-founded
    recursion on `sizeOf e`, without fuel or an executable walk of the
    source tree to compute a bound. Such a walk would be exponential on
    DAG-shared proof terms. -/
def compileExpr (e : Expr) : CompileM (Ixon.Expr × UInt64) := do
  let state ← getBlockState
  if let some cached := state.exprCache.get? e then
    return cached
  let (result, root) ← compileExprStep e fun x _h => compileExpr x
  modifyBlockState fun c =>
    { c with exprCache := c.exprCache.insert e (result, root) }
  pure (result, root)
termination_by sizeOf e

/-- Compile a constant reference: a mutual reference into the block, or an
    external reference through the refs table, with its universe arguments
    and its `Ref` metadata. The ordinary step's `.const` arm is this
    (`ExpressionSteps.const_step_eq`). Mirrors Rust
    `compile_const_expr_raw`. -/
def compileConstExprRaw (name : Name) (lvls : Array Level) :
    CompileM (Ixon.Expr × UInt64) := do
  let mutCtx := (← getBlockEnv).mutCtx
  let compiled ← lvls.mapM compileAndInternUnivCanon
  let univIndices := compiled.map (·.1)
  compileName name
  let nameAddr := name.getHash
  let recordPatch (root : UInt64) : CompileM Unit := do
    if compiled.any (·.2.isSome) then
      pushUnivPatch root (compiled.map fun (cidx, orig?) => orig?.getD cidx)
  match mutCtx.get? name with
  | some recIdx =>
    let index ← checkedTableIndex "mutual reference" recIdx
    let root ← allocArenaNode (.ref nameAddr)
    recordPatch root
    pure (.recur index univIndices, root)
  | none =>
    let addr ← lookupConstAddr name
    let refIdx ← internRef addr
    let root ← allocArenaNode (.ref nameAddr)
    recordPatch root
    pure (.ref refIdx univIndices, root)

/-! ## Table Preseeding

Before compiling a block, walk every expression the block will compile,
collect all external refs (consts, nat/str literal blobs, proj type
addresses) and all universes, then intern them into the block tables in
CANONICAL SORTED order — refs by address bytes, univs by their serialized
encoding. Table indices thereby become
traversal-order-independent; the on-the-fly interning during actual
compilation then always finds the preseeded entries. Without this pass,
ref/univ indices depend on compile traversal order and every nontrivial
constant's serialized form (hence address) would depend on it. -/

/-- Blake3 key over a univ-param context: hash of the concatenated
    32-byte name hashes. Mirrors Rust `univ_params_key` (compile.rs:482). -/
def univParamsKey (univParams : List Name) : Address := Id.run do
  let mut buf := ByteArray.empty
  for n in univParams do
    buf := buf ++ n.getHash.hash
  return Address.blake3 buf

/-- Sort key for preseeded universes: the serialized encoding. Mirrors
    Rust `univ_sort_key` (compile.rs:476). -/
def univSortKey (u : Ixon.Univ) : ByteArray :=
  Ixon.runPut (Ixon.putUniv u)

/-- Byte-loop lexicographic ByteArray comparison (same convention as
    `Address.cmpBytes`; Rust `Vec<u8>` `Ord`). -/
def byteArrayCmp (x y : ByteArray) : Ordering := Id.run do
  let n := min x.size y.size
  for h : i in [0:n] do
    let xi := x[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _))
    let yi := y[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))
    if xi < yi then return .lt
    if xi > yi then return .gt
  return compare x.size y.size

/-- Accumulator shared by the proof-visible and iterative preseed walks. -/
abbrev ExprTableCollection :=
  Array Address × Array Ixon.Univ ×
    Std.HashMap Ix.Compile.ExactKey.PreseedKey Unit

/-- Compile one source level list and append its positional universes in
    source order. This is the proof-visible counterpart of the tight array
    loop used by the runtime collector. -/
def collectExprTableUnivs : List Level → Array Ixon.Univ →
    CompileM (Array Ixon.Univ)
  | [], univs => pure univs
  | lvl :: lvls, univs => do
    let u ← compileUniv lvl
    collectExprTableUnivs lvls (univs.push u)

/-- Structurally recursive semantics of the expression-table collection
    walk. Children are visited in the same preorder as the production stack
    machine: function before argument, binder type before body, and let type,
    value, then body. Visited keys confirm the complete expression and
    positional parameter context, matching the Rust collector. -/
def collectExprTablesStructural (ctxKey : Address) (mutCtx : MutCtx) (params : List Name) :
    (e : Expr) → ExprTableCollection → CompileM ExprTableCollection
  | e, (refs, univs, seen) => do
    let key : Ix.Compile.ExactKey.PreseedKey := ⟨e, params, ctxKey⟩
    if seen.contains key then
      return (refs, univs, seen)
    let seen := seen.insert key ()
    match e with
    | .bvar .. => pure (refs, univs, seen)
    | .sort lvl _ =>
      pure (refs, univs.push (← compileUniv lvl), seen)
    | .const name lvls _ =>
      let univs ← collectExprTableUnivs lvls.toList univs
      if (mutCtx.get? name).isNone then
        pure (refs.push (← lookupConstAddr name), univs, seen)
      else
        pure (refs, univs, seen)
    | .app func arg _ =>
      let acc ← collectExprTablesStructural ctxKey mutCtx params func
        (refs, univs, seen)
      collectExprTablesStructural ctxKey mutCtx params arg acc
    | .lam _ ty body _ _ =>
      let acc ← collectExprTablesStructural ctxKey mutCtx params ty
        (refs, univs, seen)
      collectExprTablesStructural ctxKey mutCtx params body acc
    | .forallE _ ty body _ _ =>
      let acc ← collectExprTablesStructural ctxKey mutCtx params ty
        (refs, univs, seen)
      collectExprTablesStructural ctxKey mutCtx params body acc
    | .letE _ ty val body _ _ =>
      let acc ← collectExprTablesStructural ctxKey mutCtx params ty
        (refs, univs, seen)
      let acc ← collectExprTablesStructural ctxKey mutCtx params val acc
      collectExprTablesStructural ctxKey mutCtx params body acc
    | .lit (.natVal n) _ =>
      let bytes := ByteArray.mk (Nat.toBytesLE n)
      let addr ← storeBlob bytes
      pure (refs.push addr, univs, seen)
    | .lit (.strVal s) _ =>
      let bytes := s.toUTF8
      let addr ← storeBlob bytes
      pure (refs.push addr, univs, seen)
    | .proj typeName _ struct _ =>
      let refs := refs.push (← lookupConstAddr typeName)
      collectExprTablesStructural ctxKey mutCtx params struct
        (refs, univs, seen)
    | .mdata _ inner _ =>
      collectExprTablesStructural ctxKey mutCtx params inner
        (refs, univs, seen)
    | .fvar .. => throw (.unsupportedExpr "free variable")
    | .mvar .. => throw (.unsupportedExpr "metavariable")
termination_by e _ => e

namespace TableWorklist

/-- Used only in erased termination proofs, never as a runtime traversal of
the expression tree. In particular, shared inputs need no size prepass. -/
noncomputable def weight : List Expr → Nat
  | [] => 0
  | expr :: rest => sizeOf expr + weight rest

theorem expr_size_pos (expr : Expr) : 0 < sizeOf expr := by
  cases expr <;> simp <;> omega

/-- Total tail-recursive preorder over a worklist, the runtime collector of
`collectExprTables` (`collectExprTables_eq_worklist`): the same exact
visited keys as `collectExprTablesStructural` and every monadic effect,
including effects before an error. -/
def collect (context : Address) (mutualContext : MutCtx) (params : List Name)
    (work : List Expr) (acc : ExprTableCollection) : CompileM ExprTableCollection := do
  match work with
  | [] => return acc
  | expr :: rest =>
    let (refs, univs, seen) := acc
    let key : Ix.Compile.ExactKey.PreseedKey := ⟨expr, params, context⟩
    if seen.contains key then return ← collect context mutualContext params rest acc
    let seen := seen.insert key ()
    match expr with
    | .bvar .. => collect context mutualContext params rest (refs, univs, seen)
    | .sort level _ =>
      let univ ← compileUniv level
      collect context mutualContext params rest (refs, univs.push univ, seen)
    | .const name levels _ =>
      let univs ← levels.foldlM (fun univs level => do
        let univ ← compileUniv level
        pure (univs.push univ)) univs
      if (mutualContext.get? name).isNone then
        let address ← lookupConstAddr name
        collect context mutualContext params rest (refs.push address, univs, seen)
      else collect context mutualContext params rest (refs, univs, seen)
    | .app fn arg _ => collect context mutualContext params (fn :: arg :: rest) (refs, univs, seen)
    | .lam _ type body _ _ | .forallE _ type body _ _ =>
      collect context mutualContext params (type :: body :: rest) (refs, univs, seen)
    | .letE _ type value body _ _ =>
      collect context mutualContext params (type :: value :: body :: rest) (refs, univs, seen)
    | .lit (.natVal n) _ =>
      let address ← storeBlob (ByteArray.mk (Nat.toBytesLE n))
      collect context mutualContext params rest (refs.push address, univs, seen)
    | .lit (.strVal text) _ =>
      let address ← storeBlob text.toUTF8
      collect context mutualContext params rest (refs.push address, univs, seen)
    | .proj name _ struct _ =>
      let address ← lookupConstAddr name
      collect context mutualContext params (struct :: rest) (refs.push address, univs, seen)
    | .mdata _ inner _ => collect context mutualContext params (inner :: rest) (refs, univs, seen)
    | .fvar .. => throw (.unsupportedExpr "free variable")
    | .mvar .. => throw (.unsupportedExpr "metavariable")
termination_by weight work
decreasing_by
  all_goals simp only [weight]
  all_goals first
    | exact Nat.lt_add_of_pos_left (expr_size_pos _)
    | simp_wf; omega

theorem levels_fold (levels : List Level) (univs : Array Ixon.Univ) :
    levels.foldlM (fun univs level => do
      let univ ← compileUniv level
      pure (univs.push univ)) univs = collectExprTableUnivs levels univs := by
  induction levels generalizing univs with
  | nil => rfl
  | cons level levels ih =>
    simp only [List.foldlM_cons, collectExprTableUnivs, bind_assoc, pure_bind, ih]

theorem collect_cons (context : Address) (mutualContext : MutCtx) (params : List Name)
    (expr : Expr) (rest : List Expr) (acc : ExprTableCollection) :
    collect context mutualContext params (expr :: rest) acc = (do
      let acc ← collectExprTablesStructural context mutualContext params expr acc
      collect context mutualContext params rest acc) := by
  induction expr generalizing rest acc
  all_goals try cases ‹Lean.Literal›
  all_goals
    rcases acc with ⟨refs, univs, seen⟩
    rw [collect, collectExprTablesStructural]
    dsimp only
    split <;> try simp_all only [pure_bind, bind_assoc]
  all_goals first
    | rfl
    | simp only [← Array.foldlM_toList, levels_fold]
  all_goals split <;> simp_all only [pure_bind, bind_assoc]

theorem collect_singleton (context : Address) (mutualContext : MutCtx) (params : List Name)
    (expr : Expr) (acc : ExprTableCollection) :
    collect context mutualContext params [expr] acc =
      collectExprTablesStructural context mutualContext params expr acc := by
  rw [collect_cons]
  simp only [collect, bind_pure]

end TableWorklist

/-- Walk one expression collecting refs and univs for preseeding.
    Mirrors Rust `collect_expr_tables`: digest pairs choose buckets, while
    exact expressions and positional parameter lists confirm reuse.
    Nat/str literal blobs are stored as
    a side effect (their addresses join the refs), and universes are compiled
    through the shared `univCache`. The kernel sees the structurally recursive
    semantics, while compiled code runs the proved-equal worklist walk
    (`collectExprTables_eq_worklist`). Must run under the expression's own
    `univCtx` (Rust passes `univ_params` explicitly). -/
def collectExprTables (top : Expr) (ctxKey : Address)
    (acc : ExprTableCollection) : CompileM ExprTableCollection := do
  let block ← getBlockEnv
  collectExprTablesStructural ctxKey block.mutCtx block.univCtx top acc

/-- `collectExprTables` by the total worklist walk (`TableWorklist.collect`). -/
def collectExprTablesWorklist (top : Expr) (ctxKey : Address)
    (acc : ExprTableCollection) : CompileM ExprTableCollection := do
  let block ← getBlockEnv
  TableWorklist.collect ctxKey block.mutCtx block.univCtx [top] acc

/-- Register the checked runtime equation before compiling any production
preseed caller. The equality covers arbitrary contexts, states and caches. -/
@[csimp] theorem collectExprTables_eq_worklist :
    @collectExprTables = @collectExprTablesWorklist := by
  funext top context acc
  simp only [collectExprTables, collectExprTablesWorklist, TableWorklist.collect_singleton]

/-- Collect a list of roots, resetting the context-sensitive universe cache
    before each root exactly as production `withUnivCtx` requires. -/
def collectPreseedExprs : List (Expr × List Name) → ExprTableCollection →
    CompileM ExprTableCollection
  | [], acc => pure acc
  | (e, params) :: rest, acc => do
    let acc ← withUnivCtx params
      (collectExprTables e (univParamsKey params) acc)
    collectPreseedExprs rest acc

/-- Intern adjacent-unique references from the canonically sorted list. -/
def internPreseedRefs : List Address → Option Address → CompileM Unit
  | [], _ => pure ()
  | addr :: rest, previous => do
    if previous != some addr then
      discard <| internRef addr
    internPreseedRefs rest (some addr)

/-- Canonicalize every collected positional universe in source order. -/
def canonPreseedUnivs : List Ixon.Univ → Array Ixon.Univ →
    CompileM (Array Ixon.Univ)
  | [], result => pure result
  | u :: rest, result => do
    let canon ← canonUnivCached u
    canonPreseedUnivs rest (result.push canon)

/-- Validate the canonical universe wire domain before serialized keys can
    be compared or primary entries inserted: a successor count that does not
    fit the wire's `UInt64` is refused. Canonicalization itself stays total. -/
def checkPreseedUnivs (univs : Array Ixon.Univ) : CompileM Unit :=
  if univs.all Ixon.WireCheck.validUniv then pure ()
  else throw (.resourceLimit "canonical universe successor count exceeds the Ixon UInt64 range")

/-- Intern adjacent-unique universes from canonically sorted serialized keys.
    The caller first validates the wire domain, where equal serialized keys
    identify the same universe value. -/
def internPreseedUnivs : List (ByteArray × Ixon.Univ) →
    Option ByteArray → CompileM Unit
  | [], _ => pure ()
  | (key, u) :: rest, previous => do
    if previous != some key then
      discard <| internUniv u
    internPreseedUnivs rest (some key)

/-- Preseed the block's ref/univ intern tables from the given
    `(expr, levelParams)` list, in canonical sorted order. Mirrors Rust
    `preseed_expr_tables` (compile.rs:576). Call sites mirror Rust's:
    every singleton path in `compileConstantInfo` and the mutual path in
    `compileMutualBlock`.

    The public body composes total recursive phases. The checked `csimp`
    equation below supplies the array-fold implementation to compiled callers. -/
def preseedExprTables (exprs : Array (Expr × List Name)) : CompileM Unit := do
  let (refs, univs, _) ←
    collectPreseedExprs exprs.toList (#[], #[], {})
  let sortedRefs := refs.qsort fun a b => a.cmpBytes b == .lt
  internPreseedRefs sortedRefs.toList none
  let canonUnivs ←
    canonPreseedUnivs univs.toList (Array.mkEmpty univs.size)
  checkPreseedUnivs canonUnivs
  let keyed := canonUnivs.map fun u => (univSortKey u, u)
  let sortedUnivs :=
    keyed.qsort fun (ka, _) (kb, _) => byteArrayCmp ka kb == .lt
  internPreseedUnivs sortedUnivs.toList none
  modifyBlockState fun st => { st with univsFinal := true }

namespace TableWorklist

theorem roots_fold (roots : List (Expr × List Name)) (acc : ExprTableCollection) :
    roots.foldlM (fun acc root => withUnivCtx root.2
      (collectExprTables root.1 (univParamsKey root.2) acc)) acc =
        collectPreseedExprs roots acc := by
  induction roots generalizing acc with
  | nil => rfl
  | cons root rest ih =>
    rcases root with ⟨expr, params⟩
    simp only [List.foldlM_cons, collectPreseedExprs, ih]

def refsStep (previous : Option Address) (address : Address) : CompileM (Option Address) := do
  if previous != some address then discard <| internRef address
  pure (some address)

theorem refs_fold (refs : List Address) (previous : Option Address) :
    (do let _ ← refs.foldlM refsStep previous; pure ()) = internPreseedRefs refs previous := by
  induction refs generalizing previous with
  | nil => rfl
  | cons address rest ih =>
    simp only [List.foldlM_cons, refsStep, internPreseedRefs, bind_assoc, ih]
    split <;> simp_all only [pure_bind, bind_assoc]

theorem canon_fold (univs : List Ixon.Univ) (acc : Array Ixon.Univ) :
    univs.foldlM (fun acc univ => do
      let canon ← canonUnivCached univ
      pure (acc.push canon)) acc = canonPreseedUnivs univs acc := by
  induction univs generalizing acc with
  | nil => rfl
  | cons univ rest ih =>
    simp only [List.foldlM_cons, canonPreseedUnivs, bind_assoc, pure_bind, ih]

def univsStep (previous : Option ByteArray) (entry : ByteArray × Ixon.Univ) :
    CompileM (Option ByteArray) := do
  if previous != some entry.1 then discard <| internUniv entry.2
  pure (some entry.1)

theorem univs_fold (univs : List (ByteArray × Ixon.Univ)) (previous : Option ByteArray) :
    (do let _ ← univs.foldlM univsStep previous; pure ()) = internPreseedUnivs univs previous := by
  induction univs generalizing previous with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, univ⟩
    simp only [List.foldlM_cons, univsStep, internPreseedUnivs, bind_assoc, ih]
    split <;> simp_all only [pure_bind, bind_assoc]

/-- `preseedExprTables` by array folds, the runtime implementation
(`preseedExprTables_eq_worklist`). -/
def preseed (exprs : Array (Expr × List Name)) : CompileM Unit := do
  let (refs, univs, _) ← exprs.foldlM (fun acc root => withUnivCtx root.2
    (collectExprTables root.1 (univParamsKey root.2) acc)) (#[], #[], {})
  let sortedRefs := refs.qsort fun a b => a.cmpBytes b == .lt
  discard <| sortedRefs.foldlM refsStep none
  let canonUnivs ← univs.foldlM (fun acc univ => do
    let canon ← canonUnivCached univ
    pure (acc.push canon)) (Array.mkEmpty univs.size)
  checkPreseedUnivs canonUnivs
  let keyed := canonUnivs.map fun univ => (univSortKey univ, univ)
  let sortedUnivs := keyed.qsort fun (ka, _) (kb, _) => byteArrayCmp ka kb == .lt
  discard <| sortedUnivs.foldlM univsStep none
  modifyBlockState fun state => { state with univsFinal := true }

theorem preseed_eq (exprs : Array (Expr × List Name)) :
    preseed exprs = preseedExprTables exprs := by
  unfold preseed preseedExprTables
  simp only [← Array.foldlM_toList, roots_fold, canon_fold]
  congr 1
  funext acc
  rcases acc with ⟨refs, univs, seen⟩
  dsimp only
  simp only [← refs_fold, ← univs_fold, discard, map_const, Function.comp_apply,
    map_eq_pure_bind, bind_assoc, pure_bind]

end TableWorklist

/-- This substitution is installed in the production module before the
singleton and mutual writers are compiled, not in a later proof-only import. -/
@[csimp] theorem preseedExprTables_eq_worklist :
    @preseedExprTables = @TableWorklist.preseed := by
  funext exprs
  exact (TableWorklist.preseed_eq exprs).symm

/-- Source expressions of a recursor in production compilation order. -/
def recursorSourceExprs (recursorVal : RecursorVal) : List Expr :=
  recursorVal.cnst.type :: recursorVal.rules.toList.map (·.rhs)

def recursorPreseedExprs (recursorVal : RecursorVal) :
    Array (Expr × List Name) :=
  (recursorSourceExprs recursorVal).map
    (fun source => (source, recursorVal.cnst.levelParams.toList)) |>.toArray

/-- Exact standalone-inductive preseed inputs. Constructors retain their own
recorded universe-parameter contexts, matching mutual-block preseeding. -/
def inductivePreseedExprs (inductiveVal : InductiveVal)
    (ctorVals : Array ConstructorVal) : Array (Expr × List Name) :=
  #[(inductiveVal.cnst.type, inductiveVal.cnst.levelParams.toList)] ++
    ctorVals.map fun ctorVal =>
      (ctorVal.cnst.type, ctorVal.cnst.levelParams.toList)

/-- The `(expr, levelParams)` list a `MutConst` contributes to preseeding.
Mirrors Rust `collect_mut_const_exprs` (compile.rs:618). -/
def mutConstPreseedInputs (c : MutConst) : List (Expr × List Name) :=
  match c with
  | .defn d =>
    [(d.type, d.levelParams.toList), (d.value, d.levelParams.toList)]
  | .indc i =>
    (i.type, i.levelParams.toList) :: i.ctors.toList.map fun ctor =>
      (ctor.cnst.type, ctor.cnst.levelParams.toList)
  | .recr r =>
    (recursorSourceExprs r).map fun source =>
      (source, r.cnst.levelParams.toList)

def mutConstPreseedExprs (c : MutConst) : Array (Expr × List Name) :=
  (mutConstPreseedInputs c).toArray

/-- Resolve one inductive member's constructors for SCC collection. -/
def collectMutConstConstructors :
    List Name → Array ConstructorVal → CompileM (Array ConstructorVal)
  | [], acc => pure acc
  | name :: rest, acc => do
    match ← findConst name with
    | .ctorInfo ctor =>
      collectMutConstConstructors rest (acc.push ctor)
    | _ => throw (.invalidMutualBlock s!"Expected constructor: {name}")

/-- Create a MutConst.indc from an InductiveVal by fetching constructors. -/
def MutConst.mkIndc (i : InductiveVal) : CompileM MutConst := do
  let ctors ← collectMutConstConstructors i.ctors.toList #[]
  pure (.indc ⟨i.cnst.name, i.cnst.levelParams, i.cnst.type, i.numParams,
    i.numIndices, i.all, ctors, i.numNested, i.isRec, i.isReflexive,
    i.isUnsafe⟩)

/-- `u64::MAX`, the "no position" key of `recursorFamilyPosition`. -/
def recursorFamilyNoPosition : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The declared flat position of a recursor in its family: `X.rec` of the
`i`-th member of `RecursorVal.all` is at `i`, and the nested auxiliary
recursor `all[0].rec_N` (`N ≥ 1` in plain decimal digits) at
`all.size + N - 1`; `u64::MAX` otherwise, and for a position that does not
fit below it. Mirrors Rust `recursor_family_position`. -/
def recursorFamilyPosition (r : RecursorVal) : UInt64 :=
  match r.cnst.name with
  | .str parent "rec" _ =>
    match r.all.findIdx? (· == parent) with
    | some i => UInt64.ofNat i
    | none => recursorFamilyNoPosition
  | .str parent s _ =>
    match s.dropPrefix? "rec_" with
    | some d =>
      let d := d.toString
      if d.isEmpty || !d.all Char.isDigit then recursorFamilyNoPosition
      else
        let k := d.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
        let pos := r.all.size + k - 1
        if 1 ≤ k && r.all[0]? == some parent && pos < recursorFamilyNoPosition.toNat then
          UInt64.ofNat pos
        else recursorFamilyNoPosition
    | none => recursorFamilyNoPosition
  | _ => recursorFamilyNoPosition

/-- The member order of a block: Lean's order
(`Ix.sourceOrderLt`). An inductive is at its position in Lean's `all`, a
recursor at its family's declared position (`recursorFamilyPosition`), a
definition at its position in its Lean `all` (restricted to the block). The
order of a block is the source's, as the order of an inductive's constructors
is, and α-equal members are never merged. Members whose positions and names tie
(only on input that is not Lean's) keep their order in `cs`. Mirrors Rust
`source_members`. -/
def sourceMembers (cs : Array MutConst) : List MutConst :=
  let key : MutConst → Nat × Name := fun
    | .indc i => (Ix.blockPosition i.all i.name, i.name)
    | .recr r => ((recursorFamilyPosition r).toNat, r.cnst.name)
    | .defn d => (Ix.blockPosition d.all d.name, d.name)
  let before (a b : MutConst × Nat) : Bool :=
    Ix.sourceOrderLt (key a.1) (key b.1) || (!Ix.sourceOrderLt (key b.1) (key a.1) && a.2 < b.2)
  (cs.zipIdx.qsort before).toList.map (·.1)

/-! ## Constant Building -/

/-- Expressions rewritten by production sharing for one mutual member, in
the cursor order `withRootExprs` writes them back. -/
def mutConstRootExprs : Ixon.MutConst → List Ixon.Expr
  | .defn definition => [definition.typ, definition.value]
  | .indc indInfo =>
    indInfo.typ :: indInfo.ctors.toList.map (·.typ)
  | .recr recursor =>
    recursor.typ :: recursor.rules.toList.map (·.rhs)

/-- Canonical production roots for a `ConstantInfo`. Projection
payloads contain no expressions, while mutual members are flattened in member
order. Matches `Ix.CompileM.constantInfoRoots`, which `withRootExprs` consumes. -/
def constantInfoRootExprs : Ixon.ConstantInfo → Array Ixon.Expr
  | .defn definition =>
    (mutConstRootExprs (.defn definition)).toArray
  | .recr recursor =>
    (mutConstRootExprs (.recr recursor)).toArray
  | .axio axiomInfo => #[axiomInfo.typ]
  | .quot quotient => #[quotient.typ]
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => #[]
  | .muts members =>
    (members.toList.flatMap mutConstRootExprs).toArray

/-! ## Unshared constant assembly

K16 subset search is retired; the compiler builds every block `Constant` with
`sharing := #[]` after validating its payload with `Ixon.WireCheck.validInfo`.
Every validation failure is a compile error. -/

/-- Default structural limits carried on `CompileEnv`. -/
def compilerSharingLimits : Limits := {}

/-- A root-writeback or validation failure as a compile error. -/
def sharingCompileError : SharingError → CompileError
  | .resourceExhausted reason limit =>
    .resourceLimit s!"canonical sharing: resource exhausted: {reason} (limit {limit})"
  | e => .sharingConstruction s!"canonical sharing: {e}"

/-- Write `rewrittenExprs` back into the root slots of `info`, in
    `constantInfoRootExprs` order (`Ix.CompileM.withRoots`). -/
def withRootExprs (info : Ixon.ConstantInfo) (rewrittenExprs : Array Ixon.Expr) :
    Except CompileError Ixon.ConstantInfo :=
  (withRoots info rewrittenExprs).mapError sharingCompileError

/-- State for lightweight bottom-up DAG interning of compound `Ixon.Expr` nodes. -/
structure DagState where
  nodes : Array Ixon.Expr := #[]
  index : Std.HashMap Ixon.Expr Nat := {}

/-- Intern an O(1)-depth compound `Ixon.Expr` node into `st`, returning `.share idx`
when deduplicated or freshly pushed (within `UInt64.size`). -/
@[expose] def dagPush (node : Ixon.Expr) (st : DagState) : Ixon.Expr × DagState :=
  match st.index[node]? with
  | some idx =>
    if h : idx < st.nodes.size ∧ idx < UInt64.size then
      if st.nodes[idx]'(h.1) == node then
        (.share idx.toUInt64, st)
      else if st.nodes.size < UInt64.size then
        let n := st.nodes.size
        (.share n.toUInt64, { nodes := st.nodes.push node, index := st.index.insert node n })
      else
        (node, st)
    else if st.nodes.size < UInt64.size then
      let n := st.nodes.size
      (.share n.toUInt64, { nodes := st.nodes.push node, index := st.index.insert node n })
    else
      (node, st)
  | none =>
    if st.nodes.size < UInt64.size then
      let n := st.nodes.size
      (.share n.toUInt64, { nodes := st.nodes.push node, index := st.index.insert node n })
    else
      (node, st)

/-- Bottom-up structural interning of an unshared `Ixon.Expr` into `DagState`.
Returns `none` if the input already contains a `.share` node. -/
@[expose] def dagIntern : Ixon.Expr → DagState → Option (Ixon.Expr × DagState)
  | .share _, _ => none
  | .prj t f v, st => do
    let (v', st) ← dagIntern v st
    some (dagPush (.prj t f v') st)
  | .app f a, st => do
    let (f', st) ← dagIntern f st
    let (a', st) ← dagIntern a st
    some (dagPush (.app f' a') st)
  | .lam t b, st => do
    let (t', st) ← dagIntern t st
    let (b', st) ← dagIntern b st
    some (dagPush (.lam t' b') st)
  | .all t b, st => do
    let (t', st) ← dagIntern t st
    let (b', st) ← dagIntern b st
    some (dagPush (.all t' b') st)
  | .letE nd m t v b, st => do
    let (t', st) ← dagIntern t st
    let (v', st) ← dagIntern v st
    let (b', st) ← dagIntern b st
    some (dagPush (.letE nd m t' v' b') st)
  | e, st => some (e, st)

/-- Intern a list of unshared roots in order. -/
@[expose] def dagInternRootsList : List Ixon.Expr → DagState → Option (List Ixon.Expr × DagState)
  | [], st => some ([], st)
  | e :: rest, st => do
    let (e', st1) ← dagIntern e st
    let (rest', st2) ← dagInternRootsList rest st1
    some (e' :: rest', st2)

/-- Increment reference counts for direct `.share` references in `e`. -/
@[expose] def addChildUses : Ixon.Expr → Array Nat → Array Nat
  | .share i, uses =>
    let k := i.toNat
    if h : k < uses.size then uses.set k (uses[k] + 1) else uses
  | .prj _ _ v, uses => addChildUses v uses
  | .app f a, uses => addChildUses a (addChildUses f uses)
  | .lam t b, uses => addChildUses b (addChildUses t uses)
  | .all t b, uses => addChildUses b (addChildUses t uses)
  | .letE _ _ t v b, uses => addChildUses b (addChildUses v (addChildUses t uses))
  | _, uses => uses

/-- Substitute `.share i` slots using `remap`. -/
@[expose] def remapExpr (remap : Array Ixon.Expr) : Ixon.Expr → Ixon.Expr
  | .share i => remap.getD i.toNat (.share i)
  | .prj t f v => .prj t f (remapExpr remap v)
  | .app f a => .app (remapExpr remap f) (remapExpr remap a)
  | .lam t b => .lam (remapExpr remap t) (remapExpr remap b)
  | .all t b => .all (remapExpr remap t) (remapExpr remap b)
  | .letE nd m t v b => .letE nd m (remapExpr remap t) (remapExpr remap v) (remapExpr remap b)
  | e => e

/-- One compaction step: share nodes used at least twice, inline single-use nodes. -/
@[expose] def dagCompactStep (uses : Array Nat) (node : Ixon.Expr)
    (acc : Array Ixon.Expr × Array Ixon.Expr) (i : Nat) : Array Ixon.Expr × Array Ixon.Expr :=
  let (sharing, remap) := acc
  let e' := remapExpr remap node
  if uses.getD i 0 ≥ 2 && sharing.size < UInt64.size then
    let slot := sharing.size
    (sharing.push e', remap.push (.share slot.toUInt64))
  else
    (sharing, remap.push e')

/-- Tail-recursive compaction pass over `nodes[i .. i + rem)`. -/
@[expose] def dagCompactLoop (nodes : Array Ixon.Expr) (uses : Array Nat) :
    Nat → Nat → Array Ixon.Expr × Array Ixon.Expr → Array Ixon.Expr × Array Ixon.Expr
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    let acc' := dagCompactStep uses (nodes.getD i default) acc i
    dagCompactLoop nodes uses (i + 1) rem acc'

/-- Pure, total 2-pass bottom-up DAG sharing over an array of unshared roots:
Pass 1 hash-conses compound subexpressions into O(1)-depth nodes; Pass 2 keeps
only nodes used at least twice in `sharing` and inlines single-use nodes. -/
@[expose] def dagShareRoots (roots : Array Ixon.Expr) : Option (Array Ixon.Expr × Array Ixon.Expr) := do
  let (dagRootsList, st) ← dagInternRootsList roots.toList {}
  let dagRoots := dagRootsList.toArray
  let uses0 := Array.replicate st.nodes.size 0
  let uses1 := st.nodes.foldl (fun u e => addChildUses e u) uses0
  let uses := dagRoots.foldl (fun u e => addChildUses e u) uses1
  let (sharing, remap) := dagCompactLoop st.nodes uses 0 st.nodes.size (#[], #[])
  some (sharing, dagRoots.map (remapExpr remap))

namespace DagMemo

private theorem expr_eq_of_beq : ∀ {a b : Ixon.Expr}, (a == b) = true → a = b := by
  intro a
  induction a with
  | sort x => intro b h; cases b with | sort y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | var x => intro b h; cases b with | var y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | ref x1 x2 =>
    intro b h; cases b with
    | ref y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | recur x1 x2 =>
    intro b h; cases b with
    | recur y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | prj x1 x2 x3 ih =>
    intro b h; cases b with
    | prj y1 y2 y3 =>
      have h' : ((x1 == y1) && ((x2 == y2) && (x3 == y3))) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.2.1, ih h'.2.2]
    | _ => cases h
  | str x => intro b h; cases b with | str y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | nat x => intro b h; cases b with | nat y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | app x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | app y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | lam x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | lam y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | all x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | all y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | letE x1 x2 x3 x4 x5 ih1 ih2 ih3 =>
    intro b h; cases b with
    | letE y1 y2 y3 y4 y5 =>
      have h' : ((x1 == y1) && ((x2 == y2) && ((x3 == y3) && ((x4 == y4) && (x5 == y5))))) = true := h
      simp only [Bool.and_eq_true] at h'
      rcases h' with ⟨e1, e2, e3, e4, e5⟩
      rw [beq_iff_eq.mp e1, beq_iff_eq.mp e2, ih1 e3, ih2 e4, ih3 e5]
    | _ => cases h
  | share x => intro b h; cases b with | share y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h

private theorem expr_beq_refl : ∀ a : Ixon.Expr, (a == a) = true := by
  intro a
  induction a with
  | sort x | var x | str x | nat x | share x => exact beq_self_eq_true x
  | ref x1 x2 | recur x1 x2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [beq_self_eq_true, beq_self_eq_true]; rfl
  | prj x1 x2 x3 ih =>
    show ((x1 == x1) && ((x2 == x2) && (x3 == x3))) = true
    rw [beq_self_eq_true, beq_self_eq_true, ih]; rfl
  | app x1 x2 ih1 ih2 | lam x1 x2 ih1 ih2 | all x1 x2 ih1 ih2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [ih1, ih2]; rfl
  | letE x1 x2 x3 x4 x5 ih1 ih2 ih3 =>
    show ((x1 == x1) && ((x2 == x2) && ((x3 == x3) && ((x4 == x4) && (x5 == x5))))) = true
    rw [beq_self_eq_true, beq_self_eq_true, ih1, ih2, ih3]; rfl

private local instance : LawfulBEq Ixon.Expr where
  eq_of_beq := expr_eq_of_beq
  rfl := expr_beq_refl _

private local instance : LawfulHashable Ixon.Expr where
  hash_eq a b h := by rw [eq_of_beq h]

/-- Every entry of `st.index` points to the matching node in `st.nodes`, within `UInt64.size`. -/
def StateWF (st : DagState) : Prop :=
  ∀ k idx, st.index[k]? = some idx →
    ∃ h : idx < st.nodes.size, idx < UInt64.size ∧ st.nodes[idx]'h = k

/-- Monotonic extension of a `DagState`: nodes are append-only, index entries persist,
and once the table reaches `UInt64.size` no further mutations occur. -/
def StateExt (st₁ st₂ : DagState) : Prop :=
  ∃ hle : st₁.nodes.size ≤ st₂.nodes.size,
    (∀ i (h : i < st₁.nodes.size), st₂.nodes[i]'(Nat.lt_of_lt_of_le h hle) = st₁.nodes[i]'h) ∧
    (∀ (k : Ixon.Expr) (idx : Nat), st₁.index[k]? = some idx → st₂.index[k]? = some idx) ∧
    (st₁.nodes.size ≥ UInt64.size → st₂ = st₁)

theorem stateWF_empty : StateWF {} := by
  intro k idx h; simp at h

theorem stateExt_refl (st : DagState) : StateExt st st :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h, fun _ => rfl⟩

theorem stateExt_trans {a b c : DagState} (hab : StateExt a b) (hbc : StateExt b c) :
    StateExt a c := by
  obtain ⟨hle1, hget1, hidx1, hcap1⟩ := hab
  obtain ⟨hle2, hget2, hidx2, hcap2⟩ := hbc
  refine ⟨Nat.le_trans hle1 hle2, fun i hi => ?_, fun k idx h => hidx2 k idx (hidx1 k idx h), fun hge => ?_⟩
  · exact (hget2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hget1 i hi)
  · have hb : b = a := hcap1 hge
    subst hb
    exact hcap2 hge

private theorem dagPush_hit {node : Ixon.Expr} {st : DagState} {idx : Nat}
    (hwf : StateWF st) (hget : st.index[node]? = some idx) :
    dagPush node st = (.share idx.toUInt64, st) := by
  obtain ⟨hlt, h64, hval⟩ := hwf node idx hget
  unfold dagPush
  rw [hget]
  dsimp only
  have hcond : idx < st.nodes.size ∧ idx < UInt64.size := ⟨hlt, h64⟩
  simp only [hcond]
  have hbeq : (st.nodes[idx]'hlt == node) = true := hval ▸ expr_beq_refl node
  simp [hbeq]

private theorem dagPush_miss_lt {node : Ixon.Expr} {st : DagState}
    (hget : st.index[node]? = none) (hlt : st.nodes.size < UInt64.size) :
    dagPush node st = (.share st.nodes.size.toUInt64,
      { nodes := st.nodes.push node, index := st.index.insert node st.nodes.size }) := by
  unfold dagPush
  rw [hget]
  simp [hlt]

private theorem dagPush_miss_ge {node : Ixon.Expr} {st : DagState}
    (hget : st.index[node]? = none) (hge : ¬ st.nodes.size < UInt64.size) :
    dagPush node st = (node, st) := by
  unfold dagPush
  rw [hget]
  simp [hge]

theorem dagPush_wf_ext_idem {node : Ixon.Expr} {st : DagState} (hwf : StateWF st) :
    StateWF (dagPush node st).2 ∧
    StateExt st (dagPush node st).2 ∧
    (∀ st₂, StateWF st₂ → StateExt (dagPush node st).2 st₂ →
      dagPush node st₂ = ((dagPush node st).1, st₂)) := by
  cases hget : st.index[node]? with
  | some idx =>
    rw [dagPush_hit hwf hget]
    exact ⟨hwf, stateExt_refl st, fun st₂ hwf₂ hext =>
      dagPush_hit hwf₂ (hext.2.2.1 node idx hget)⟩
  | none =>
    by_cases hlt : st.nodes.size < UInt64.size
    · rw [dagPush_miss_lt hget hlt]
      dsimp only
      let st' : DagState := { nodes := st.nodes.push node, index := st.index.insert node st.nodes.size }
      have hwf' : StateWF st' := by
        intro k idx hk
        dsimp only [st'] at hk
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i hbeq
          cases hk
          have hkeq : node = k := eq_of_beq hbeq
          subst hkeq
          exact ⟨by simp [st'], hlt, by simp [st']⟩
        · obtain ⟨h1, h2, h3⟩ := hwf k idx hk
          exact ⟨by simp [st']; omega, h2, by simp [st', Array.getElem_push_lt h1, h3]⟩
      have hext : StateExt st st' := by
        refine ⟨by simp [st'], fun i hi => by simp [st', Array.getElem_push_lt hi], fun k idx hk => ?_, fun hge => by omega⟩
        dsimp only [st']
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i hbeq
          have hkeq : node = k := eq_of_beq hbeq
          subst hkeq
          rw [hget] at hk; cases hk
        · exact hk
      refine ⟨hwf', hext, fun st₂ hwf₂ hext₂ => ?_⟩
      have hget' : st'.index[node]? = some st.nodes.size := by simp [st']
      exact dagPush_hit hwf₂ (hext₂.2.2.1 node st.nodes.size hget')
    · rw [dagPush_miss_ge hget hlt]
      refine ⟨hwf, stateExt_refl st, fun st₂ _ hext₂ => ?_⟩
      have hEq : st₂ = st := hext₂.2.2.2 (Nat.le_of_not_lt hlt)
      subst hEq
      exact dagPush_miss_ge hget hlt

private theorem option_bind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : Option.bind x f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem dagIntern_wf_ext_idem : ∀ {e : Ixon.Expr} {st st' : DagState} {res : Ixon.Expr},
    StateWF st → dagIntern e st = some (res, st') →
    StateWF st' ∧ StateExt st st' ∧
      (∀ st₂, StateWF st₂ → StateExt st' st₂ → dagIntern e st₂ = some (res, st₂))
  | .share _, _, _, _, _, h => by cases h
  | .sort _, st, st', res, hwf, h | .var _, st, st', res, hwf, h
  | .ref _ _, st, st', res, hwf, h | .recur _ _, st, st', res, hwf, h
  | .str _, st, st', res, hwf, h | .nat _, st, st', res, hwf, h => by
    simp only [dagIntern, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hwf, stateExt_refl st, fun _ _ _ => rfl⟩
  | .prj t f v, st, st', res, hwf, h => by
    simp only [dagIntern, bind] at h
    obtain ⟨⟨v', st1⟩, hv, hpush⟩ := option_bind_some h
    have hpeq := Option.some.inj hpush
    obtain ⟨hwf1, hext1, hidem1⟩ := dagIntern_wf_ext_idem hwf hv
    obtain ⟨hwf2, hext2, hidem2⟩ := dagPush_wf_ext_idem (node := .prj t f v') hwf1
    rw [hpeq] at hwf2 hext2 hidem2
    refine ⟨hwf2, stateExt_trans hext1 hext2, fun st₂ hwf₂ hext₂ => ?_⟩
    simp only [dagIntern, bind, Option.bind,
      hidem1 st₂ hwf₂ (stateExt_trans hext2 hext₂), hidem2 st₂ hwf₂ hext₂]
  | .app f a, st, st', res, hwf, h => by
    simp only [dagIntern, bind] at h
    obtain ⟨⟨f', st1⟩, hf, h⟩ := option_bind_some h
    obtain ⟨⟨a', st2⟩, ha, hpush⟩ := option_bind_some h
    have hpeq := Option.some.inj hpush
    obtain ⟨hwf1, hext1, hidem1⟩ := dagIntern_wf_ext_idem hwf hf
    obtain ⟨hwf2, hext2, hidem2⟩ := dagIntern_wf_ext_idem hwf1 ha
    obtain ⟨hwf3, hext3, hidem3⟩ := dagPush_wf_ext_idem (node := .app f' a') hwf2
    rw [hpeq] at hwf3 hext3 hidem3
    refine ⟨hwf3, stateExt_trans (stateExt_trans hext1 hext2) hext3, fun st₂ hwf₂ hext₂ => ?_⟩
    simp only [dagIntern, bind, Option.bind,
      hidem1 st₂ hwf₂ (stateExt_trans (stateExt_trans hext2 hext3) hext₂),
      hidem2 st₂ hwf₂ (stateExt_trans hext3 hext₂),
      hidem3 st₂ hwf₂ hext₂]
  | .lam t b, st, st', res, hwf, h => by
    simp only [dagIntern, bind] at h
    obtain ⟨⟨t', st1⟩, ht, h⟩ := option_bind_some h
    obtain ⟨⟨b', st2⟩, hb, hpush⟩ := option_bind_some h
    have hpeq := Option.some.inj hpush
    obtain ⟨hwf1, hext1, hidem1⟩ := dagIntern_wf_ext_idem hwf ht
    obtain ⟨hwf2, hext2, hidem2⟩ := dagIntern_wf_ext_idem hwf1 hb
    obtain ⟨hwf3, hext3, hidem3⟩ := dagPush_wf_ext_idem (node := .lam t' b') hwf2
    rw [hpeq] at hwf3 hext3 hidem3
    refine ⟨hwf3, stateExt_trans (stateExt_trans hext1 hext2) hext3, fun st₂ hwf₂ hext₂ => ?_⟩
    simp only [dagIntern, bind, Option.bind,
      hidem1 st₂ hwf₂ (stateExt_trans (stateExt_trans hext2 hext3) hext₂),
      hidem2 st₂ hwf₂ (stateExt_trans hext3 hext₂),
      hidem3 st₂ hwf₂ hext₂]
  | .all t b, st, st', res, hwf, h => by
    simp only [dagIntern, bind] at h
    obtain ⟨⟨t', st1⟩, ht, h⟩ := option_bind_some h
    obtain ⟨⟨b', st2⟩, hb, hpush⟩ := option_bind_some h
    have hpeq := Option.some.inj hpush
    obtain ⟨hwf1, hext1, hidem1⟩ := dagIntern_wf_ext_idem hwf ht
    obtain ⟨hwf2, hext2, hidem2⟩ := dagIntern_wf_ext_idem hwf1 hb
    obtain ⟨hwf3, hext3, hidem3⟩ := dagPush_wf_ext_idem (node := .all t' b') hwf2
    rw [hpeq] at hwf3 hext3 hidem3
    refine ⟨hwf3, stateExt_trans (stateExt_trans hext1 hext2) hext3, fun st₂ hwf₂ hext₂ => ?_⟩
    simp only [dagIntern, bind, Option.bind,
      hidem1 st₂ hwf₂ (stateExt_trans (stateExt_trans hext2 hext3) hext₂),
      hidem2 st₂ hwf₂ (stateExt_trans hext3 hext₂),
      hidem3 st₂ hwf₂ hext₂]
  | .letE nd m t v b, st, st', res, hwf, h => by
    simp only [dagIntern, bind] at h
    obtain ⟨⟨t', st1⟩, ht, h⟩ := option_bind_some h
    obtain ⟨⟨v', st2⟩, hv, h⟩ := option_bind_some h
    obtain ⟨⟨b', st3⟩, hb, hpush⟩ := option_bind_some h
    have hpeq := Option.some.inj hpush
    obtain ⟨hwf1, hext1, hidem1⟩ := dagIntern_wf_ext_idem hwf ht
    obtain ⟨hwf2, hext2, hidem2⟩ := dagIntern_wf_ext_idem hwf1 hv
    obtain ⟨hwf3, hext3, hidem3⟩ := dagIntern_wf_ext_idem hwf2 hb
    obtain ⟨hwf4, hext4, hidem4⟩ := dagPush_wf_ext_idem (node := .letE nd m t' v' b') hwf3
    rw [hpeq] at hwf4 hext4 hidem4
    refine ⟨hwf4, stateExt_trans (stateExt_trans (stateExt_trans hext1 hext2) hext3) hext4,
      fun st₂ hwf₂ hext₂ => ?_⟩
    simp only [dagIntern, bind, Option.bind,
      hidem1 st₂ hwf₂ (stateExt_trans (stateExt_trans (stateExt_trans hext2 hext3) hext4) hext₂),
      hidem2 st₂ hwf₂ (stateExt_trans (stateExt_trans hext3 hext4) hext₂),
      hidem3 st₂ hwf₂ (stateExt_trans hext4 hext₂),
      hidem4 st₂ hwf₂ hext₂]

structure Entry where
  src : Ixon.Expr
  res : Ixon.Expr

abbrev Memo := Std.HashMap USize Entry

def MemoInv (st : DagState) (memo : Memo) : Prop :=
  ∀ (k : USize) (entry : Entry), memo[k]? = some entry →
    ∀ st₂, StateWF st₂ → StateExt st st₂ → dagIntern entry.src st₂ = some (entry.res, st₂)

theorem memoInv_empty (st : DagState) : MemoInv st {} := by
  intro k entry h; simp at h

theorem memoInv_mono {st₁ st₂ : DagState} {memo : Memo}
    (hext : StateExt st₁ st₂) (hinv : MemoInv st₁ memo) : MemoInv st₂ memo :=
  fun k entry hk st₃ hwf₃ hext₃ => hinv k entry hk st₃ hwf₃ (stateExt_trans hext hext₃)

theorem memoInv_insert {st : DagState} {memo : Memo} {k : USize} {src res : Ixon.Expr}
    (hinv : MemoInv st memo)
    (hidem : ∀ st₂, StateWF st₂ → StateExt st st₂ → dagIntern src st₂ = some (res, st₂)) :
    MemoInv st (memo.insert k ⟨src, res⟩) := by
  intro k' entry hk' st₂ hwf₂ hext₂
  rw [Std.HashMap.getElem?_insert] at hk'
  split at hk'
  · cases hk'
    exact hidem st₂ hwf₂ hext₂
  · exact hinv k' entry hk' st₂ hwf₂ hext₂

@[inline] def probe (memo : Memo) (pa : USize) (e : @& Ixon.Expr) (st : DagState)
    (hwf : StateWF st) (hinv : MemoInv st memo) :
    Option { res : Ixon.Expr // dagIntern e st = some (res, st) } :=
  match hget : memo[pa]? with
  | none => none
  | some entry =>
    if heq : withPtrEq entry.src e (fun _ => entry.src == e)
        (fun same => same ▸ expr_beq_refl entry.src) = true then
      have hsrc : entry.src = e := expr_eq_of_beq heq
      some ⟨entry.res, hsrc ▸ hinv pa entry hget st hwf (stateExt_refl st)⟩
    else none

structure Res (e : Ixon.Expr) (st : DagState) where
  out : Option (Ixon.Expr × DagState)
  eq : out = dagIntern e st
  memo : Memo
  inv : ∀ r st', out = some (r, st') → StateWF st' ∧ StateExt st st' ∧ MemoInv st' memo

/-- Pointer-memoized `dagIntern`: visits each distinct heap `Ixon.Expr` DAG node once,
returning the exact result of `dagIntern` (with identical table layout and indices). -/
def go (e : @& Ixon.Expr) (st : DagState) (memo : Memo)
    (hwf : StateWF st) (hinv : MemoInv st memo) : Squash (Res e st) :=
  match e with
  | .share _ => Squash.mk ⟨none, rfl, memo, fun _ _ h => by cases h⟩
  | .sort u => Squash.mk ⟨some (.sort u, st), rfl, memo, fun _ _ h => by
      cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
  | .var i => Squash.mk ⟨some (.var i, st), rfl, memo, fun _ _ h => by
      cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
  | .ref i us => Squash.mk ⟨some (.ref i us, st), rfl, memo, fun _ _ h => by
      cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
  | .recur i us => Squash.mk ⟨some (.recur i us, st), rfl, memo, fun _ _ h => by
      cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
  | .str i => Squash.mk ⟨some (.str i, st), rfl, memo, fun _ _ h => by
      cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
  | .nat i => Squash.mk ⟨some (.nat i, st), rfl, memo, fun _ _ h => by
      cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
  | e =>
    withPtrAddr e (fun pa =>
      match probe memo pa e st hwf hinv with
      | some hit => Squash.mk ⟨some (hit.1, st), hit.2.symm, memo, fun _ _ h => by
          cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
      | none =>
        let node : Squash (Res e st) := match e with
          | .prj t f v =>
            Squash.lift (go v st memo hwf hinv) fun rv =>
              match hrv : rv.out with
              | none => Squash.mk ⟨none, by simp [dagIntern, ← rv.eq, hrv], rv.memo,
                  fun _ _ h => by cases h⟩
              | some (v', st1) =>
                let ⟨hwf1, hext1, hinv1⟩ := rv.inv v' st1 hrv
                let p := dagPush (.prj t f v') st1
                let hpush := dagPush_wf_ext_idem (node := .prj t f v') hwf1
                have heq : some (p.1, p.2) = dagIntern (.prj t f v) st := by
                  simp [dagIntern, ← rv.eq, hrv, p]
                Squash.mk ⟨some (p.1, p.2), heq, rv.memo, fun r st' h => by
                  cases h
                  exact ⟨hpush.1, stateExt_trans hext1 hpush.2.1, memoInv_mono hpush.2.1 hinv1⟩⟩
          | .app f a =>
            Squash.lift (go f st memo hwf hinv) fun rf =>
              match hrf : rf.out with
              | none => Squash.mk ⟨none, by simp [dagIntern, ← rf.eq, hrf], rf.memo,
                  fun _ _ h => by cases h⟩
              | some (f', st1) =>
                let ⟨hwf1, hext1, hinv1⟩ := rf.inv f' st1 hrf
                Squash.lift (go a st1 rf.memo hwf1 hinv1) fun ra =>
                  match hra : ra.out with
                  | none => Squash.mk ⟨none, by simp [dagIntern, ← rf.eq, hrf, ← ra.eq, hra], ra.memo,
                      fun _ _ h => by cases h⟩
                  | some (a', st2) =>
                    let ⟨hwf2, hext2, hinv2⟩ := ra.inv a' st2 hra
                    let p := dagPush (.app f' a') st2
                    let hpush := dagPush_wf_ext_idem (node := .app f' a') hwf2
                    have heq : some (p.1, p.2) = dagIntern (.app f a) st := by
                      simp [dagIntern, ← rf.eq, hrf, ← ra.eq, hra, p]
                    Squash.mk ⟨some (p.1, p.2), heq, ra.memo, fun r st' h => by
                      cases h
                      exact ⟨hpush.1, stateExt_trans (stateExt_trans hext1 hext2) hpush.2.1,
                        memoInv_mono hpush.2.1 hinv2⟩⟩
          | .lam t b =>
            Squash.lift (go t st memo hwf hinv) fun rt =>
              match hrt : rt.out with
              | none => Squash.mk ⟨none, by simp [dagIntern, ← rt.eq, hrt], rt.memo,
                  fun _ _ h => by cases h⟩
              | some (t', st1) =>
                let ⟨hwf1, hext1, hinv1⟩ := rt.inv t' st1 hrt
                Squash.lift (go b st1 rt.memo hwf1 hinv1) fun rb =>
                  match hrb : rb.out with
                  | none => Squash.mk ⟨none, by simp [dagIntern, ← rt.eq, hrt, ← rb.eq, hrb], rb.memo,
                      fun _ _ h => by cases h⟩
                  | some (b', st2) =>
                    let ⟨hwf2, hext2, hinv2⟩ := rb.inv b' st2 hrb
                    let p := dagPush (.lam t' b') st2
                    let hpush := dagPush_wf_ext_idem (node := .lam t' b') hwf2
                    have heq : some (p.1, p.2) = dagIntern (.lam t b) st := by
                      simp [dagIntern, ← rt.eq, hrt, ← rb.eq, hrb, p]
                    Squash.mk ⟨some (p.1, p.2), heq, rb.memo, fun r st' h => by
                      cases h
                      exact ⟨hpush.1, stateExt_trans (stateExt_trans hext1 hext2) hpush.2.1,
                        memoInv_mono hpush.2.1 hinv2⟩⟩
          | .all t b =>
            Squash.lift (go t st memo hwf hinv) fun rt =>
              match hrt : rt.out with
              | none => Squash.mk ⟨none, by simp [dagIntern, ← rt.eq, hrt], rt.memo,
                  fun _ _ h => by cases h⟩
              | some (t', st1) =>
                let ⟨hwf1, hext1, hinv1⟩ := rt.inv t' st1 hrt
                Squash.lift (go b st1 rt.memo hwf1 hinv1) fun rb =>
                  match hrb : rb.out with
                  | none => Squash.mk ⟨none, by simp [dagIntern, ← rt.eq, hrt, ← rb.eq, hrb], rb.memo,
                      fun _ _ h => by cases h⟩
                  | some (b', st2) =>
                    let ⟨hwf2, hext2, hinv2⟩ := rb.inv b' st2 hrb
                    let p := dagPush (.all t' b') st2
                    let hpush := dagPush_wf_ext_idem (node := .all t' b') hwf2
                    have heq : some (p.1, p.2) = dagIntern (.all t b) st := by
                      simp [dagIntern, ← rt.eq, hrt, ← rb.eq, hrb, p]
                    Squash.mk ⟨some (p.1, p.2), heq, rb.memo, fun r st' h => by
                      cases h
                      exact ⟨hpush.1, stateExt_trans (stateExt_trans hext1 hext2) hpush.2.1,
                        memoInv_mono hpush.2.1 hinv2⟩⟩
          | .letE nd m t v b =>
            Squash.lift (go t st memo hwf hinv) fun rt =>
              match hrt : rt.out with
              | none => Squash.mk ⟨none, by simp [dagIntern, ← rt.eq, hrt], rt.memo,
                  fun _ _ h => by cases h⟩
              | some (t', st1) =>
                let ⟨hwf1, hext1, hinv1⟩ := rt.inv t' st1 hrt
                Squash.lift (go v st1 rt.memo hwf1 hinv1) fun rv =>
                  match hrv : rv.out with
                  | none => Squash.mk ⟨none, by simp [dagIntern, ← rt.eq, hrt, ← rv.eq, hrv], rv.memo,
                      fun _ _ h => by cases h⟩
                  | some (v', st2) =>
                    let ⟨hwf2, hext2, hinv2⟩ := rv.inv v' st2 hrv
                    Squash.lift (go b st2 rv.memo hwf2 hinv2) fun rb =>
                      match hrb : rb.out with
                      | none => Squash.mk ⟨none, by simp [dagIntern, ← rt.eq, hrt, ← rv.eq, hrv, ← rb.eq, hrb],
                          rb.memo, fun _ _ h => by cases h⟩
                      | some (b', st3) =>
                        let ⟨hwf3, hext3, hinv3⟩ := rb.inv b' st3 hrb
                        let p := dagPush (.letE nd m t' v' b') st3
                        let hpush := dagPush_wf_ext_idem (node := .letE nd m t' v' b') hwf3
                        have heq : some (p.1, p.2) = dagIntern (.letE nd m t v b) st := by
                          simp [dagIntern, ← rt.eq, hrt, ← rv.eq, hrv, ← rb.eq, hrb, p]
                        Squash.mk ⟨some (p.1, p.2), heq, rb.memo, fun r st' h => by
                          cases h
                          exact ⟨hpush.1,
                            stateExt_trans (stateExt_trans (stateExt_trans hext1 hext2) hext3) hpush.2.1,
                            memoInv_mono hpush.2.1 hinv3⟩⟩
          | .share _ => Squash.mk ⟨none, rfl, memo, fun _ _ h => by cases h⟩
          | .sort u => Squash.mk ⟨some (.sort u, st), rfl, memo, fun _ _ h => by
              cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
          | .var i => Squash.mk ⟨some (.var i, st), rfl, memo, fun _ _ h => by
              cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
          | .ref i us => Squash.mk ⟨some (.ref i us, st), rfl, memo, fun _ _ h => by
              cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
          | .recur i us => Squash.mk ⟨some (.recur i us, st), rfl, memo, fun _ _ h => by
              cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
          | .str i => Squash.mk ⟨some (.str i, st), rfl, memo, fun _ _ h => by
              cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
          | .nat i => Squash.mk ⟨some (.nat i, st), rfl, memo, fun _ _ h => by
              cases h; exact ⟨hwf, stateExt_refl st, hinv⟩⟩
        Squash.lift node fun r =>
          match hr : r.out with
          | none => Squash.mk r
          | some (res, st') =>
            have hinv' := r.inv res st' hr
            have hidem := (dagIntern_wf_ext_idem hwf (r.eq.symm.trans hr)).2.2
            Squash.mk ⟨r.out, r.eq, r.memo.insert pa ⟨e, res⟩, fun r0 st0 h0 => by
              rw [hr] at h0; cases h0
              exact ⟨hinv'.1, hinv'.2.1, memoInv_insert hinv'.2.2 hidem⟩⟩)
      (fun _ _ => Subsingleton.elim _ _)

structure ResList (rs : List Ixon.Expr) (st : DagState) where
  out : Option (List Ixon.Expr × DagState)
  eq : out = dagInternRootsList rs st
  memo : Memo

def goList (rs : List Ixon.Expr) (st : DagState) (memo : Memo)
    (hwf : StateWF st) (hinv : MemoInv st memo) : Squash (ResList rs st) :=
  match rs with
  | [] => Squash.mk ⟨some ([], st), rfl, memo⟩
  | e :: rest =>
    Squash.lift (go e st memo hwf hinv) fun re =>
      match hre : re.out with
      | none => Squash.mk ⟨none, by simp [dagInternRootsList, ← re.eq, hre], re.memo⟩
      | some (e', st1) =>
        let ⟨hwf1, _, hinv1⟩ := re.inv e' st1 hre
        Squash.lift (goList rest st1 re.memo hwf1 hinv1) fun rr =>
          match hrr : rr.out with
          | none => Squash.mk ⟨none, by simp [dagInternRootsList, ← re.eq, hre, ← rr.eq, hrr], rr.memo⟩
          | some (rest', st2) =>
            Squash.mk ⟨some (e' :: rest', st2),
              by simp [dagInternRootsList, ← re.eq, hre, ← rr.eq, hrr], rr.memo⟩

structure RootsVal (rs : List Ixon.Expr) where
  out : Option (List Ixon.Expr × DagState)
  eq : out = dagInternRootsList rs {}

instance (rs : List Ixon.Expr) : Subsingleton (RootsVal rs) :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by subst ha; subst hb; rfl⟩

def internRootsVal (rs : List Ixon.Expr) : RootsVal rs :=
  Squash.lift (goList rs {} {} stateWF_empty (memoInv_empty {})) fun r => ⟨r.out, r.eq⟩

def internRoots (rs : List Ixon.Expr) : Option (List Ixon.Expr × DagState) :=
  (internRootsVal rs).out

theorem internRoots_eq (rs : List Ixon.Expr) : internRoots rs = dagInternRootsList rs {} :=
  (internRootsVal rs).eq

end DagMemo

/-- Pointer-memoized runtime implementation of `dagShareRoots` (`dagShareRoots_eq_memo`). -/
@[expose] def dagShareRootsMemo (roots : Array Ixon.Expr) :
    Option (Array Ixon.Expr × Array Ixon.Expr) := do
  let (dagRootsList, st) ← DagMemo.internRoots roots.toList
  let dagRoots := dagRootsList.toArray
  let uses0 := Array.replicate st.nodes.size 0
  let uses1 := st.nodes.foldl (fun u e => addChildUses e u) uses0
  let uses := dagRoots.foldl (fun u e => addChildUses e u) uses1
  let (sharing, remap) := dagCompactLoop st.nodes uses 0 st.nodes.size (#[], #[])
  some (sharing, dagRoots.map (remapExpr remap))

@[csimp] theorem dagShareRoots_eq_memo : @dagShareRoots = @dagShareRootsMemo := by
  funext roots
  unfold dagShareRoots dagShareRootsMemo
  rw [DagMemo.internRoots_eq]

/-- Assemble a block `Constant` with lightweight bottom-up DAG sharing after
    checking `Ixon.WireCheck.validInfo` and `Ixon.WireCheck.validExpr`. -/
@[expose] def buildConstantWithSharing (_limits : Limits)
    (info : Ixon.ConstantInfo) (refs : Array Address) (univs : Array Ixon.Univ) :
    Except CompileError Ixon.Constant := do
  let roots := constantInfoRootExprs info
  let some (sharing, shRoots) := dagShareRoots roots
    | throw (.sharingConstruction "share in expanded input")
  let info' ← withRootExprs info shRoots
  if Ixon.WireCheck.validInfo info' && sharing.size < UInt64.size &&
      sharing.all Ixon.WireCheck.validExpr then
    .ok { info := info', sharing, refs, univs }
  else
    .error (.sharingConstruction "constant payload failed wire-format check")

/-- Lift a sharing result into `CompileM`. -/
def liftSharing (r : Except CompileError Ixon.Constant) : CompileM Ixon.Constant :=
  match r with
  | .ok c => pure c
  | .error e => throw e

/-! ## Binder data

Every block record carries the binder data of its `lam` and `all` nodes
(`Ixon.Constant.binders`), which its address hashes. The compiler takes them
from the annotator of its input environment (`Ix.Environment.binderAnnotator?`)
and keeps them only when they are in the wire domain, in canonical form and
complete for the record (`sectionAdmissible`); otherwise the record carries the
undecided section (`undecidedSection`), so a record with binders always carries
a complete one. Nothing else about the record depends on the annotator: its
payload, sharing, refs and univs are the canonical construction's,
definitionally (`withBinderSection` updates the section only).

The data are not trusted. A checker that reads them validates every datum it
uses. So the logic needs nothing of the annotator, and every theorem about the
compiler holds for every annotator; the compile's result is a function of its
input environment, annotator included. -/

/-- Whether `binders` is a section the record `c` may carry: every count in the
wire domain, the canonical form a reader checks (`Ixon.Constant.bindersCanonical`)
and the complete one the compiler writes (`Ixon.Constant.bindersComplete`), on a
record whose modes outside the section are canonical too
(`Ixon.Constant.modesCanonical`: no theorem asserts anything). -/
@[expose] def sectionAdmissible (c : Ixon.Constant) (binders : Array Ixon.BinderBlock) : Bool :=
  Ixon.WireCheck.validArray binders Ixon.WireCheck.validBinderBlock &&
    Ixon.Constant.bindersCanonical { c with binders } &&
    Ixon.Constant.bindersComplete { c with binders } &&
    Ixon.Constant.modesCanonical { c with binders }

/-! ### The undecided section

The section with every binder undecided (`0x04`), in the canonical structure:
one block per root with a numbered node, one variant per sharing entry a share
node reaches. The compiler writes it when the annotator's section is not
admissible: a record with binders always carries a complete section. -/

/-- `e`'s numbered nodes, every binder undecided and every share of an entry
with a binder that entry's one variant. -/
@[expose] def undecidedNodes (full : Array Bool) : Ixon.Expr → Array Ixon.BinderNode → Array Ixon.BinderNode
  | .lam t b, out => undecidedNodes full b (undecidedNodes full t (out.push (.undecided {})))
  | .all t b, out => undecidedNodes full b (undecidedNodes full t (out.push (.undecided {})))
  | .app f a, out => undecidedNodes full a (undecidedNodes full f out)
  | .letE _ _ t v b, out => undecidedNodes full b (undecidedNodes full v (undecidedNodes full t out))
  | .prj _ _ v, out => undecidedNodes full v out
  | .share n, out => if full[n.toNat]?.getD false then out.push (.share 0) else out
  | _, out => out

/-- The entries with a binder that `e`'s share nodes name, appended to `acc`. -/
@[expose] def directShares (full : Array Bool) : Ixon.Expr → Array Nat → Array Nat
  | .lam t b, acc => directShares full b (directShares full t acc)
  | .all t b, acc => directShares full b (directShares full t acc)
  | .app f a, acc => directShares full a (directShares full f acc)
  | .letE _ _ t v b, acc => directShares full b (directShares full v (directShares full t acc))
  | .prj _ _ v, acc => directShares full v acc
  | .share n, acc => if full[n.toNat]?.getD false then acc.push n.toNat else acc
  | _, acc => acc

/-- The undecided section of `c`. -/
@[expose] def undecidedSection (c : Ixon.Constant) : Array Ixon.BinderBlock := Id.run do
  let full := Ixon.binderfulEntries c.sharing
  let roots := c.info.binderRoots
  let mut out : Array Ixon.BinderBlock := #[]
  let mut work : Array Nat := #[]
  for h : r in [:roots.size] do
    let nodes := undecidedNodes full roots[r] #[]
    unless nodes.isEmpty do
      out := out.push { shared := false, index := r.toUInt64, variant := 0, nodes }
    work := directShares full roots[r] work
  let mut seen : Array Bool := Array.replicate c.sharing.size false
  for _ in [:c.sharing.size + 1] do
    if work.isEmpty then break
    let mut next : Array Nat := #[]
    for n in work do
      unless seen[n]?.getD true do
        seen := seen.set! n true
        if let some e := c.sharing[n]? then next := directShares full e next
    work := next
  for h : n in [:c.sharing.size] do
    if seen[n]?.getD false then
      out := out.push { shared := true, index := n.toUInt64, variant := 0,
                        nodes := undecidedNodes full c.sharing[n] #[] }
  return out

/-- The annotator's section for `c`, or none without an annotator. -/
@[expose] def annotatorSection (annotator? : Option BinderAnnotator) (names : Array Name)
    (c : Ixon.Constant) : Array Ixon.BinderBlock :=
  match annotator? with
  | some annotate => annotate.run annotate.extra names c
  | none => #[]

/-- The section kept for `c` given the annotator's section `s`: `s` when it is
admissible, otherwise the undecided section, otherwise none; among the records
with none, every record with `Ixon.maxLevelCount` (`2^32`) universe parameters
or more, whose level count no reader admits (`Ixon.Constant.bindersCanonical`). -/
@[expose] def sectionChoose (c : Ixon.Constant) (s : Array Ixon.BinderBlock) :
    Except CompileError (Array Ixon.BinderBlock) :=
  if sectionAdmissible c s then .ok s
  else if sectionAdmissible c (undecidedSection c) then .ok (undecidedSection c)
  else if c.info.maxLvls < Ixon.maxLevelCount then
    .error (.binderData "no admissible binder-data section")
  else
    .error (.binderData "2^32 universe parameters or more, which no reader admits")

/-- Whether a member of `c` is unsafe or partial: such a record keeps an
undecided binder, which only the typing tier reads. -/
@[expose] def unsafeOrPartial (c : Ixon.Constant) : Bool :=
  let defn (d : Ixon.Definition) : Bool := match d.safety with
    | .safe => false
    | _ => true
  match c.info with
  | .defn d => defn d
  | .recr r => r.isUnsafe
  | .axio a => a.isUnsafe
  | .muts ms => ms.any fun
    | .defn d => defn d
    | .indc i => i.isUnsafe || i.ctors.any (·.isUnsafe)
    | .recr r => r.isUnsafe
  | _ => false

/-- Whether a section has an undecided binder. -/
@[expose] def hasUndecided (s : Array Ixon.BinderBlock) : Bool :=
  s.any (·.nodes.any (·.isUndecided))

/-- The section the compiler gives a block record `c`: the annotator's when it
is admissible, otherwise the undecided section (`undecidedSection`). A record
for which neither is admissible does not compile; with an annotator, neither
does a safe record whose section has an undecided binder: a safe record always
carries its binder data. The annotator runs once. -/
@[expose] def sectionFor (annotator? : Option BinderAnnotator) (names : Array Name)
    (c : Ixon.Constant) : Except CompileError (Array Ixon.BinderBlock) :=
  match sectionChoose c (annotatorSection annotator? names c) with
  | .ok s =>
    if (annotator?.map (·.requireDecided)).getD false && !unsafeOrPartial c && hasUndecided s then
      .error (.binderData "a safe record with an undecided binder")
    else .ok s
  | .error e => .error e

/-- `c` with the section the compiler gives it (`sectionFor`). Every other
field is `c`'s, definitionally. -/
@[expose] def withBinderSection (annotator? : Option BinderAnnotator) (names : Array Name)
    (c : Ixon.Constant) : Except CompileError Ixon.Constant :=
  match sectionFor annotator? names c with
  | .ok binders => .ok { c with binders }
  | .error e => .error e

/-- The section `sectionChoose` keeps is admissible. -/
theorem sectionChoose_ok {c : Ixon.Constant} {s binders : Array Ixon.BinderBlock}
    (h : sectionChoose c s = .ok binders) : sectionAdmissible c binders = true := by
  unfold sectionChoose at h
  split at h
  · rename_i ha
    cases h
    exact ha
  · split at h
    · rename_i hu
      cases h
      exact hu
    · split at h <;> cases h

/-- `sectionChoose` fails only with a binder-data error. -/
theorem sectionChoose_error {c : Ixon.Constant} {s : Array Ixon.BinderBlock} {err : CompileError}
    (h : sectionChoose c s = .error err) : ∃ reason, err = .binderData reason := by
  unfold sectionChoose at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        exact ⟨_, rfl⟩
      · cases h
        exact ⟨_, rfl⟩

/-- The section the compiler keeps is admissible. -/
theorem sectionFor_ok {annotator? : Option BinderAnnotator} {names : Array Name}
    {c : Ixon.Constant} {binders : Array Ixon.BinderBlock}
    (h : sectionFor annotator? names c = .ok binders) : sectionAdmissible c binders = true := by
  unfold sectionFor at h
  split at h
  · rename_i s hs
    split at h
    · cases h
    · cases h
      exact sectionChoose_ok hs
  · cases h

/-- `sectionFor` fails only with a binder-data error. -/
theorem sectionFor_error {annotator? : Option BinderAnnotator} {names : Array Name}
    {c : Ixon.Constant} {err : CompileError}
    (h : sectionFor annotator? names c = .error err) : ∃ reason, err = .binderData reason := by
  unfold sectionFor at h
  split at h
  · split at h
    · cases h
      exact ⟨_, rfl⟩
    · cases h
  · rename_i e hs
    cases h
    exact sectionChoose_error hs

/-- **The compiler's section is admissible**: a record built with a section
is `c` with an admissible one. -/
theorem withBinderSection_ok {annotator? : Option BinderAnnotator} {names : Array Name}
    {c out : Ixon.Constant} (h : withBinderSection annotator? names c = .ok out) :
    ∃ binders, sectionAdmissible c binders = true ∧ out = { c with binders } := by
  unfold withBinderSection at h
  split at h
  · rename_i binders hs
    cases h
    exact ⟨binders, sectionFor_ok hs, rfl⟩
  · cases h

/-- A record the compiler cannot give an admissible section fails with a binder-data error. -/
theorem withBinderSection_error {annotator? : Option BinderAnnotator} {names : Array Name}
    {c : Ixon.Constant} {err : CompileError} (h : withBinderSection annotator? names c = .error err) :
    ∃ reason, err = .binderData reason := by
  unfold withBinderSection at h
  split at h
  · cases h
  · rename_i e hs
    cases h
    exact sectionFor_error hs

/-- An admissible section is in the wire domain. -/
theorem sectionAdmissible_wire {c : Ixon.Constant} {binders : Array Ixon.BinderBlock}
    (h : sectionAdmissible c binders = true) :
    Ixon.WireCheck.validArray binders Ixon.WireCheck.validBinderBlock = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1

/-- An admissible section is canonical for its record. -/
theorem sectionAdmissible_canonical {c : Ixon.Constant} {binders : Array Ixon.BinderBlock}
    (h : sectionAdmissible c binders = true) :
    Ixon.Constant.bindersCanonical { c with binders } = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).2

/-- An admissible section is complete for its record. -/
theorem sectionAdmissible_complete {c : Ixon.Constant} {binders : Array Ixon.BinderBlock}
    (h : sectionAdmissible c binders = true) :
    Ixon.Constant.bindersComplete { c with binders } = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2

/-- A record with an admissible section has canonical modes. -/
theorem sectionAdmissible_modes {c : Ixon.Constant} {binders : Array Ixon.BinderBlock}
    (h : sectionAdmissible c binders = true) :
    Ixon.Constant.modesCanonical { c with binders } = true :=
  ((Bool.and_eq_true _ _).mp h).2

/-- Build a block Constant with the compiler's canonical sharing under
    `CompileEnv.sharingLimits`, and its binder data (`withBinderSection` at the
    block's member names `names`). Every block the compiler emits goes through
    here or through `buildCompiledMutualBlock`. -/
def buildBlockConstant (info : Ixon.ConstantInfo) (refs : Array Address)
    (univs : Array Ixon.Univ) (names : Array Name) : CompileM Ixon.Constant := do
  let ctx ← read
  liftSharing (buildConstantWithSharing ctx.1.sharingLimits info refs univs >>=
    withBinderSection ctx.1.env.binderAnnotator? names)

/-! ## Individual Constant Compilation -/

/-- Convert Lean DefinitionSafety to Ixon DefinitionSafety -/
def convertSafety : Lean.DefinitionSafety → DefinitionSafety
  | .unsafe => .unsaf
  | .safe => .safe
  | .partial => .part

def definitionValData (d : DefinitionVal) : Def :=
  { name := d.cnst.name
    levelParams := d.cnst.levelParams
    type := d.cnst.type
    kind := .defn
    value := d.value
    hints := d.hints
    safety := convertSafety d.safety
    all := d.all }

def theoremValData (d : TheoremVal) : Def :=
  { name := d.cnst.name
    levelParams := d.cnst.levelParams
    type := d.cnst.type
    kind := .thm
    value := d.value
    hints := .opaque
    safety := .safe
    all := d.all }

def opaqueValData (d : OpaqueVal) : Def :=
  { name := d.cnst.name
    levelParams := d.cnst.levelParams
    type := d.cnst.type
    kind := .opaq
    value := d.value
    hints := .opaque
    safety := if d.isUnsafe then .unsaf else .safe
    all := d.all }

/-- Finish already compiled definition-like type and value expressions: drain
per-constant metadata, record source and mutual-context names, assemble the
Ixon payload, and retain the appropriate reducibility hint. -/
def finishDefinitionDataCompilation (d : Def)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64)
    (valueExpr : Ixon.Expr) (valueRoot : UInt64) :
    CompileM (Ixon.Definition × Ixon.ConstantMeta × Ixon.Expr × Ixon.Expr) := do
  let arena ← takeArena
  let (metaUnivs, univPatches) ← takeUnivPatches
  clearExprCache

  -- Header counts must fit before the conversions used to assemble the payload.
  let _ ← checkedTableCount "declaration universe parameters" d.levelParams.size

  -- Store name string components as blobs for deduplication
  compileName d.name
  compileNames d.levelParams
  compileNames d.all
  let mutNames := (← getBlockEnv).mutCtx.toList.toArray.map (·.1)
  compileNames mutNames

  let nameAddr := d.name.getHash
  let lvlAddrs := d.levelParams.map (·.getHash)
  let allAddrs := d.all.map (·.getHash)
  let ctxAddrs ← getMutCtxAddrs

  let defn : Ixon.Definition := {
    kind := d.kind
    safety := d.safety
    asserts := SemanticContract.defAsserts d.kind d.type
    lvls := d.levelParams.size.toUInt64
    typ := typeExpr
    value := valueExpr
  }
  let hints := match d.kind with
    | .defn => d.hints
    | .thm | .opaq => .opaque
  recordDefHints d.name hints
  let constMeta := { Ixon.ConstantMeta.new
    (.defn nameAddr lvlAddrs allAddrs ctxAddrs arena typeRoot valueRoot) with
    metaSharing := #[], metaUnivs, univPatches }
  pure (defn, constMeta, typeExpr, valueExpr)

/-- Definition specialization of the common definition-like finalizer. -/
def finishDefinitionCompilation (d : DefinitionVal)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64)
    (valueExpr : Ixon.Expr) (valueRoot : UInt64) :
    CompileM (Ixon.Definition × Ixon.ConstantMeta × Ixon.Expr × Ixon.Expr) :=
  finishDefinitionDataCompilation (definitionValData d)
    typeExpr typeRoot valueExpr valueRoot

/-- Theorem specialization of the common definition-like finalizer. -/
def finishTheoremCompilation (d : TheoremVal)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64)
    (valueExpr : Ixon.Expr) (valueRoot : UInt64) :
    CompileM (Ixon.Definition × Ixon.ConstantMeta × Ixon.Expr × Ixon.Expr) :=
  finishDefinitionDataCompilation (theoremValData d)
    typeExpr typeRoot valueExpr valueRoot

/-- Opaque specialization of the common definition-like finalizer. -/
def finishOpaqueCompilation (d : OpaqueVal)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64)
    (valueExpr : Ixon.Expr) (valueRoot : UInt64) :
    CompileM (Ixon.Definition × Ixon.ConstantMeta × Ixon.Expr × Ixon.Expr) :=
  finishDefinitionDataCompilation (opaqueValData d)
    typeExpr typeRoot valueExpr valueRoot

/-- Compile a definition to Ixon.Definition with metadata. -/
def compileDefinition (d : DefinitionVal) :
    CompileM (Ixon.Definition × Ixon.ConstantMeta × Ixon.Expr × Ixon.Expr) :=
  withCurrent d.cnst.name do
    withUnivCtx d.cnst.levelParams.toList do
      resetArena
      let (typeExpr, typeRoot) ← compileExpr d.cnst.type
      let (valueExpr, valueRoot) ← compileExpr d.value
      finishDefinitionCompilation d typeExpr typeRoot valueExpr valueRoot

/-- Finish an already compiled axiom type: drain per-constant metadata,
record its source names, and assemble the Ixon payload and metadata. -/
def finishAxiomCompilation (a : AxiomVal) (typeExpr : Ixon.Expr)
    (typeRoot : UInt64) :
    CompileM (Ixon.Axiom × Ixon.ConstantMeta × Ixon.Expr) := do
  let arena ← takeArena
  let (metaUnivs, univPatches) ← takeUnivPatches
  clearExprCache

  let _ ← checkedTableCount "declaration universe parameters" a.cnst.levelParams.size

  -- Store name string components for deduplication
  compileName a.cnst.name
  compileNames a.cnst.levelParams

  let nameAddr := a.cnst.name.getHash
  let lvlAddrs := a.cnst.levelParams.map (·.getHash)

  let axio : Ixon.Axiom := {
    isUnsafe := a.isUnsafe
    lvls := a.cnst.levelParams.size.toUInt64
    typ := typeExpr
  }
  let constMeta := { Ixon.ConstantMeta.new
    (.axio nameAddr lvlAddrs arena typeRoot) with
    metaSharing := #[], metaUnivs, univPatches }
  pure (axio, constMeta, typeExpr)

/-- Compile an axiom to Ixon.Axiom with metadata. -/
def compileAxiom (a : AxiomVal) :
    CompileM (Ixon.Axiom × Ixon.ConstantMeta × Ixon.Expr) :=
  withCurrent a.cnst.name do
    withUnivCtx a.cnst.levelParams.toList do
      resetArena
      let (typeExpr, typeRoot) ← compileExpr a.cnst.type
      finishAxiomCompilation a typeExpr typeRoot

/-- Convert Lean's quotient-declaration discriminator to its Ixon form. -/
def convertQuotKind : Lean.QuotKind → Ix.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

/-- Finish an already compiled quotient type while preserving the primary
expression tables. -/
def finishQuotientCompilation (q : QuotVal) (typeExpr : Ixon.Expr)
    (typeRoot : UInt64) :
    CompileM (Ixon.Quotient × Ixon.ConstantMeta × Ixon.Expr) := do
  let arena ← takeArena
  let (metaUnivs, univPatches) ← takeUnivPatches
  clearExprCache

  let _ ← checkedTableCount "declaration universe parameters" q.cnst.levelParams.size

  compileName q.cnst.name
  compileNames q.cnst.levelParams

  let quot : Ixon.Quotient := {
    kind := convertQuotKind q.kind
    lvls := q.cnst.levelParams.size.toUInt64
    typ := typeExpr
  }
  let constMeta := { Ixon.ConstantMeta.new
    (.quot q.cnst.name.getHash
      (q.cnst.levelParams.map (·.getHash)) arena typeRoot) with
    metaSharing := #[], metaUnivs, univPatches }
  pure (quot, constMeta, typeExpr)

/-- Compile a quotient to Ixon.Quotient with metadata. -/
def compileQuotient (q : QuotVal) :
    CompileM (Ixon.Quotient × Ixon.ConstantMeta × Ixon.Expr) :=
  withCurrent q.cnst.name do
    withUnivCtx q.cnst.levelParams.toList do
      resetArena
      let (typeExpr, typeRoot) ← compileExpr q.cnst.type
      finishQuotientCompilation q typeExpr typeRoot

/-- Compile a recursor rule to Ixon, returning the ctor address and rhs expression. -/
def compileRecursorRule (rule : RecursorRule) : CompileM (Ixon.RecursorRule × Address × UInt64) := do
  let (rhs, ruleRoot) ← compileExpr rule.rhs
  let _ ← checkedTableCount "recursor rule fields" rule.nfields
  let ctorAddr := rule.ctor.getHash
  pure ({ fields := rule.nfields.toUInt64, rhs }, ctorAddr, ruleRoot)

/-- Accumulated rule payloads and metadata roots during recursor compilation. -/
structure RecursorRuleCompileState where
  rules : Array Ixon.RecursorRule := #[]
  ruleAddrs : Array Address := #[]
  ruleRoots : Array UInt64 := #[]

/-- Compile recursor rules in source order.  This proof-visible list fold is
extensionally the mutable array loop used by the original implementation. -/
def compileRecursorRules :
    List RecursorRule → RecursorRuleCompileState →
      CompileM RecursorRuleCompileState
  | [], acc => pure acc
  | rule :: rest, acc => do
    let (ixonRule, ctorAddr, ruleRoot) ← compileRecursorRule rule
    compileRecursorRules rest {
      rules := acc.rules.push ixonRule
      ruleAddrs := acc.ruleAddrs.push ctorAddr
      ruleRoots := acc.ruleRoots.push ruleRoot
    }

/-- Finish an already compiled recursor type and rule array while preserving
the primary expression tables. -/
def finishRecursorCompilation (r : RecursorVal)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64)
    (compiledRules : RecursorRuleCompileState) :
    CompileM (Ixon.Recursor × Ixon.ConstantMeta × Ixon.Expr) := do
  let arena ← takeArena
  let (metaUnivs, univPatches) ← takeUnivPatches
  clearExprCache

  let _ ← checkedTableCount "declaration universe parameters" r.cnst.levelParams.size
  let _ ← checkedTableCount "recursor parameters" r.numParams
  let _ ← checkedTableCount "recursor indices" r.numIndices
  let _ ← checkedTableCount "recursor motives" r.numMotives
  let _ ← checkedTableCount "recursor minors" r.numMinors
  let _ ← checkedTableCount "recursor rules" compiledRules.rules.size

  -- Store name string components as blobs for deduplication
  compileName r.cnst.name
  compileNames r.cnst.levelParams
  compileNames r.all
  let mutNames := (← getBlockEnv).mutCtx.toList.toArray.map (·.1)
  compileNames mutNames
  compileNames (r.rules.map (·.ctor))

  let nameAddr := r.cnst.name.getHash
  let lvlAddrs := r.cnst.levelParams.map (·.getHash)
  let allAddrs := r.all.map (·.getHash)
  let ctxAddrs ← getMutCtxAddrs

  let recursor : Ixon.Recursor := {
    k := r.k
    isUnsafe := r.isUnsafe
    lvls := r.cnst.levelParams.size.toUInt64
    params := r.numParams.toUInt64
    indices := r.numIndices.toUInt64
    motives := r.numMotives.toUInt64
    minors := r.numMinors.toUInt64
    typ := typeExpr
    rules := compiledRules.rules
  }
  let constMeta := { Ixon.ConstantMeta.new
    (.recr nameAddr lvlAddrs compiledRules.ruleAddrs allAddrs ctxAddrs
      arena typeRoot compiledRules.ruleRoots) with
    metaSharing := #[], metaUnivs, univPatches }
  pure (recursor, constMeta, typeExpr)

/-- Compile a recursor to Ixon.Recursor with metadata. -/
def compileRecursor (r : RecursorVal) : CompileM (Ixon.Recursor × Ixon.ConstantMeta × Ixon.Expr) := withCurrent r.cnst.name do
  withUnivCtx r.cnst.levelParams.toList do
    resetArena
    let (typeExpr, typeRoot) ← compileExpr r.cnst.type
    let compiledRules ← compileRecursorRules r.rules.toList {}
    finishRecursorCompilation r typeExpr typeRoot compiledRules

/-- Finish an already compiled constructor type while preserving the primary
expression tables. -/
def finishConstructorCompilation (c : ConstructorVal)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64) :
    CompileM (Ixon.Constructor × Ixon.ConstantMeta × Ixon.Expr) := do
  let arena ← takeArena
  let (metaUnivs, univPatches) ← takeUnivPatches
  clearExprCache

  let _ ← checkedTableCount "declaration universe parameters" c.cnst.levelParams.size
  let _ ← checkedTableIndex "constructor index" c.cidx
  let _ ← checkedTableCount "constructor parameters" c.numParams
  let _ ← checkedTableCount "constructor fields" c.numFields

  -- Store name string components as blobs for deduplication
  compileName c.cnst.name
  compileNames c.cnst.levelParams

  let nameAddr := c.cnst.name.getHash
  let lvlAddrs := c.cnst.levelParams.map (·.getHash)

  let ctor : Ixon.Constructor := {
    isUnsafe := c.isUnsafe
    lvls := c.cnst.levelParams.size.toUInt64
    cidx := c.cidx.toUInt64
    params := c.numParams.toUInt64
    fields := c.numFields.toUInt64
    fieldModes := SemanticContract.ctorFieldModes c.numParams c.numFields.toUInt64 c.cnst.type
    typ := typeExpr
  }
  let ctorMeta := { Ixon.ConstantMeta.new
    (.ctor nameAddr lvlAddrs c.induct.getHash arena typeRoot) with
    metaSharing := #[], metaUnivs, univPatches }
  pure (ctor, ctorMeta, typeExpr)

/-- Compile a constructor to Ixon.Constructor with metadata (ConstantMeta.ctor). -/
def compileConstructor (c : ConstructorVal) :
    CompileM (Ixon.Constructor × Ixon.ConstantMeta × Ixon.Expr) :=
  withCurrent c.cnst.name do
    resetArena
    let (typeExpr, typeRoot) ← compileExpr c.cnst.type
    finishConstructorCompilation c typeExpr typeRoot

/-- Accumulated constructor payloads, metadata, and sharing roots. -/
structure InductiveConstructorCompileState where
  ctors : Array Ixon.Constructor := #[]
  ctorMetaPairs : Array (Name × Ixon.ConstantMeta) := #[]
  ctorNameAddrs : Array Address := #[]
  ctorExprs : Array Ixon.Expr := #[]

/-- Metadata drained from the inductive type before constructor compilation
starts. Each constructor subsequently owns an independent arena. -/
structure InductiveTypeCompileMeta where
  arena : Ixon.ExprMetaArena
  metaUnivs : Array Ixon.Univ
  univPatches : Array Ixon.UnivPatch

def takeInductiveTypeCompileMeta : CompileM InductiveTypeCompileMeta := do
  let arena ← takeArena
  let (metaUnivs, univPatches) ← takeUnivPatches
  clearExprCache
  pure { arena, metaUnivs, univPatches }

/-- Compile constructors in source order. -/
def compileInductiveConstructors :
    List ConstructorVal → InductiveConstructorCompileState →
      CompileM InductiveConstructorCompileState
  | [], acc => pure acc
  | ctorVal :: rest, acc => do
    let (ctor, ctorMeta, ctorExpr) ← compileConstructor ctorVal
    compileInductiveConstructors rest {
      ctors := acc.ctors.push ctor
      ctorMetaPairs := acc.ctorMetaPairs.push (ctorVal.cnst.name, ctorMeta)
      ctorNameAddrs := acc.ctorNameAddrs.push ctorVal.cnst.name.getHash
      ctorExprs := acc.ctorExprs.push ctorExpr
    }

/-- Assemble an inductive after its type metadata has been drained and all
constructors have been compiled. -/
def finishInductiveCompilation (i : InductiveVal)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64)
    (typeMeta : InductiveTypeCompileMeta)
    (compiledCtors : InductiveConstructorCompileState) :
    CompileM (Ixon.Inductive × Ixon.ConstantMeta ×
      Array (Name × Ixon.ConstantMeta) × Array Ixon.Expr) := do
  let _ ← checkedTableCount "declaration universe parameters" i.cnst.levelParams.size
  let _ ← checkedTableCount "inductive parameters" i.numParams
  let _ ← checkedTableCount "inductive indices" i.numIndices
  let _ ← checkedTableCount "inductive constructors" compiledCtors.ctors.size
  -- Store name string components as blobs for deduplication
  compileName i.cnst.name
  compileNames i.cnst.levelParams
  compileNames i.all
  let mutNames := (← getBlockEnv).mutCtx.toList.toArray.map (·.1)
  compileNames mutNames

  let nameAddr := i.cnst.name.getHash
  let lvlAddrs := i.cnst.levelParams.map (·.getHash)
  let allAddrs := i.all.map (·.getHash)
  let ctxAddrs ← getMutCtxAddrs

  let ind : Ixon.Inductive := {
    isUnsafe := i.isUnsafe
    lvls := i.cnst.levelParams.size.toUInt64
    params := i.numParams.toUInt64
    indices := i.numIndices.toUInt64
    typ := typeExpr
    ctors := compiledCtors.ctors
  }
  let constMeta := { Ixon.ConstantMeta.new
    (.indc nameAddr lvlAddrs compiledCtors.ctorNameAddrs allAddrs ctxAddrs
      typeMeta.arena typeRoot) with
    metaSharing := #[]
    metaUnivs := typeMeta.metaUnivs
    univPatches := typeMeta.univPatches }
  pure (ind, constMeta, compiledCtors.ctorMetaPairs,
    compiledCtors.ctorExprs)

/-- Compile an inductive to Ixon.Inductive with metadata.
    Takes the inductive and its constructors (looked up from Ix.Environment).
    Returns (inductive, indc meta, ctor metas with names, all exprs). -/
def compileInductive (i : InductiveVal) (ctorVals : Array ConstructorVal)
    : CompileM (Ixon.Inductive × Ixon.ConstantMeta × Array (Name × Ixon.ConstantMeta) × Array Ixon.Expr) := withCurrent i.cnst.name do
  withUnivCtx i.cnst.levelParams.toList do
    resetArena
    let (typeExpr, typeRoot) ← compileExpr i.cnst.type
    let typeMeta ← takeInductiveTypeCompileMeta

    let compiledCtors ← compileInductiveConstructors ctorVals.toList {
      ctorExprs := #[typeExpr] }
    finishInductiveCompilation i typeExpr typeRoot typeMeta compiledCtors

/-! ## Internal compilation helpers for mutual blocks -/

/-- Compile definition data for a `Def` structure (from `Mutual.lean`). -/
def compileDefinitionData (d : Def) :
    CompileM (Ixon.Definition × Ixon.ConstantMeta × Ixon.Expr × Ixon.Expr) :=
  withCurrent d.name do
    withUnivCtx d.levelParams.toList do
      resetArena
      let (typeExpr, typeRoot) ← compileExpr d.type
      let (valueExpr, valueRoot) ← compileExpr d.value
      finishDefinitionDataCompilation d typeExpr typeRoot valueExpr valueRoot

/-- Compile inductive data for an Ind structure (from Mutual.lean).
    Returns (inductive, indc meta, ctor metas with names, all exprs). -/
def finishInductiveDataCompilation (i : Ind)
    (typeExpr : Ixon.Expr) (typeRoot : UInt64)
    (typeMeta : InductiveTypeCompileMeta)
    (compiledCtors : InductiveConstructorCompileState) :
    CompileM (Ixon.Inductive × Ixon.ConstantMeta ×
      Array (Name × Ixon.ConstantMeta) × Array Ixon.Expr) := do
  let _ ← checkedTableCount "declaration universe parameters" i.levelParams.size
  let _ ← checkedTableCount "inductive parameters" i.numParams
  let _ ← checkedTableCount "inductive indices" i.numIndices
  let _ ← checkedTableCount "inductive constructors" compiledCtors.ctors.size
  -- Store name components for deduplication
  compileName i.name
  compileNames i.levelParams
  compileNames i.all
  let mutNames := (← getBlockEnv).mutCtx.toList.toArray.map (·.1)
  compileNames mutNames

  let nameAddr := i.name.getHash
  let lvlAddrs := i.levelParams.map (·.getHash)
  let allAddrs := i.all.map (·.getHash)
  let ctxAddrs ← getMutCtxAddrs

  let ind : Ixon.Inductive := {
    isUnsafe := i.isUnsafe
    lvls := i.levelParams.size.toUInt64
    params := i.numParams.toUInt64
    indices := i.numIndices.toUInt64
    typ := typeExpr
    ctors := compiledCtors.ctors
  }
  let constMeta := { Ixon.ConstantMeta.new
    (.indc nameAddr lvlAddrs compiledCtors.ctorNameAddrs allAddrs ctxAddrs
      typeMeta.arena typeRoot) with
    metaSharing := #[]
    metaUnivs := typeMeta.metaUnivs
    univPatches := typeMeta.univPatches }
  pure (ind, constMeta, compiledCtors.ctorMetaPairs,
    compiledCtors.ctorExprs)

/-- Compile inductive data for an Ind structure (from Mutual.lean).
    Returns (inductive, indc meta, ctor metas with names, all exprs). -/
def compileInductiveData (i : Ind)
    : CompileM (Ixon.Inductive × Ixon.ConstantMeta × Array (Name × Ixon.ConstantMeta) × Array Ixon.Expr) := withCurrent i.name do
  withUnivCtx i.levelParams.toList do
    resetArena
    let (typeExpr, typeRoot) ← compileExpr i.type
    let typeMeta ← takeInductiveTypeCompileMeta
    let compiledCtors ← compileInductiveConstructors i.ctors.toList {
      ctorExprs := #[typeExpr] }
    finishInductiveDataCompilation i typeExpr typeRoot typeMeta compiledCtors

/-- Compile recursor data for a RecursorVal. -/
def compileRecursorData (r : RecursorVal) :
    CompileM (Ixon.Recursor × Ixon.ConstantMeta × Ixon.Expr) :=
  compileRecursor r

/-! ## Mutual Block Compilation -/

/-- The payload, sharing roots and metadata of one source mutual member. -/
structure CompiledMutConstMember where
  payload : Ixon.MutConst
  roots : Array Ixon.Expr
  metas : Array (Name × Ixon.ConstantMeta)

/-- Compile one mutual member. -/
def compileMutConstMember : MutConst → CompileM CompiledMutConstMember
  | .indc i => do
    let (ind, constMeta, ctorMetaPairs, exprs) ←
      withCurrent i.name (compileInductiveData i)
    pure {
      payload := .indc ind
      roots := exprs
      metas := #[(i.name, constMeta)] ++ ctorMetaPairs }
  | .defn d => do
    let (defn, constMeta, typeExpr, valueExpr) ←
      withCurrent d.name (compileDefinitionData d)
    pure {
      payload := .defn defn
      roots := #[typeExpr, valueExpr]
      metas := #[(d.name, constMeta)] }
  | .recr r => do
    let (recursor, constMeta, typeExpr) ←
      withCurrent r.cnst.name (compileRecursorData r)
    pure {
      payload := .recr recursor
      roots := #[typeExpr] ++ recursor.rules.map (·.rhs)
      metas := #[(r.cnst.name, constMeta)] }

/-- Accumulator for the ordered mutual members. -/
structure MutConstCompileState where
  payloads : Array Ixon.MutConst := #[]
  roots : Array Ixon.Expr := #[]
  metas : Array (Name × Ixon.ConstantMeta) := #[]

def MutConstCompileState.addMember
    (state : MutConstCompileState) (member : CompiledMutConstMember) :
    MutConstCompileState :=
  { payloads := state.payloads.push member.payload
    roots := state.roots ++ member.roots
    metas := state.metas ++ member.metas }

/-- Compile each member in source order, retaining every payload. -/
def compileMutConstMembers :
    List MutConst → MutConstCompileState →
      CompileM MutConstCompileState
  | [], state => pure state
  | source :: rest, state => do
    let member ← compileMutConstMember source
    compileMutConstMembers rest (state.addMember member)

/-- Compile ordered mutual constants.
    Returns compiled constants, all root expressions, and metadata for each constant.
    No caller uses the roots (`buildBlockConstant` derives them from the payload
    with `constantInfoRootExprs`). -/
def compileMutConsts (sources : List MutConst)
    : CompileM (Array Ixon.MutConst × Array Ixon.Expr × Array (Name × Ixon.ConstantMeta)) := do
  let state ← compileMutConstMembers sources {}
  pure (state.payloads, state.roots, state.metas)

/-- Exact heterogeneous preseed inputs in mutual-member order. -/
def mutualPreseedInputs :
    List MutConst → List (Expr × List Name)
  | [] => []
  | source :: rest =>
    mutConstPreseedInputs source ++ mutualPreseedInputs rest

def mutualPreseedExprs (sources : List MutConst) :
    Array (Expr × List Name) :=
  (mutualPreseedInputs sources).toArray

/-- Standalone collapse used for a single definition or recursor.
Inductives retain the mutual wrapper for their projection
scheme. -/
def standaloneMutConstInfo? (payloads : Array Ixon.MutConst) :
    Option Ixon.ConstantInfo :=
  match payloads with
  | #[.defn definition] => some (.defn definition)
  | #[.recr recursor] => some (.recr recursor)
  | _ => none

/-- Build a BlockResult from a block constant, serializing once. -/
@[expose] def BlockResult.mk' (block : Ixon.Constant)
    (blockMeta : Ixon.ConstantMeta := .empty)
    (projections : Array
      (Name × Ixon.Constant × Ixon.ConstantMeta) := #[]) : BlockResult :=
  let blockBytes := Ixon.ser block
  let blockAddr := Address.admissionHash blockBytes
  ⟨block, blockBytes, blockAddr, blockMeta, projections, #[]⟩

/-- Name-to-block registrations for a collapsed standalone representative. -/
def buildStandaloneMutualProjections (sources : List MutConst)
    (block : Ixon.Constant)
    (metas : Array (Name × Ixon.ConstantMeta)) :
    Array (Name × Ixon.Constant × Ixon.ConstantMeta) := Id.run do
  let metaMap : Std.HashMap Name Ixon.ConstantMeta :=
    metas.foldl (init := {}) fun map (name, constMeta) =>
      map.insert name constMeta
  let mut projections :
      Array (Name × Ixon.Constant × Ixon.ConstantMeta) := #[]
  for source in sources do
    let name := source.name
    projections := projections.push
      (name, block, metaMap.get? name |>.getD .empty)
  return projections

/-- Definition, inductive/constructor, and recursor projections for a mutual
wrapper. -/
def buildMutualProjections (sources : List MutConst)
    (blockAddr : Address)
    (metas : Array (Name × Ixon.ConstantMeta)) :
    Array (Name × Ixon.Constant × Ixon.ConstantMeta) := Id.run do
  let metaMap : Std.HashMap Name Ixon.ConstantMeta :=
    metas.foldl (init := {}) fun map (name, constMeta) =>
      map.insert name constMeta
  let mut projections :
      Array (Name × Ixon.Constant × Ixon.ConstantMeta) := #[]
  let mut idx : UInt64 := 0
  for source in sources do
    let projInfo : Ixon.ConstantInfo := match source with
      | .defn _ => .dPrj ⟨idx, blockAddr⟩
      | .indc _ => .iPrj ⟨idx, blockAddr⟩
      | .recr _ => .rPrj ⟨idx, blockAddr⟩
    let proj : Ixon.Constant := ⟨projInfo, #[], #[], #[], #[]⟩
    let sourceMeta := metaMap.get? source.name |>.getD .empty
    projections := projections.push (source.name, proj, sourceMeta)
    if let .indc inductiveData := source then
      let mut cidx : UInt64 := 0
      for ctor in inductiveData.ctors do
        let ctorProjInfo : Ixon.ConstantInfo :=
          .cPrj ⟨idx, cidx, blockAddr⟩
        let ctorProj : Ixon.Constant := ⟨ctorProjInfo, #[], #[], #[], #[]⟩
        let ctorMeta := metaMap.get? ctor.cnst.name |>.getD .empty
        projections := projections.push
          (ctor.cnst.name, ctorProj, ctorMeta)
        cidx := cidx + 1
    idx := idx + 1
  return projections

/-- Assembly of an already compiled mutual payload with the canonical sharing
under `limits`; fails exactly when the construction does. Projection arrays do
not affect the serialized main-block codec but remain part of the exact
production result. -/
@[expose] def buildCompiledMutualBlock (limits : Limits)
    (annotator? : Option BinderAnnotator)
    (sources : List MutConst) (payloads : Array Ixon.MutConst)
    (metas : Array (Name × Ixon.ConstantMeta))
    (cache : BlockState) : Except CompileError BlockResult := do
  let names := (sources.map MutConst.name).toArray
  if let some info := standaloneMutConstInfo? payloads then
    let block ← withBinderSection annotator? names
      (← buildConstantWithSharing limits info cache.refs cache.univs)
    pure (BlockResult.mk' block .empty
      (buildStandaloneMutualProjections sources block metas))
  else
    let block ← withBinderSection annotator? names
      (← buildConstantWithSharing limits (.muts payloads) cache.refs cache.univs)
    let res := BlockResult.mk' block
    pure { res with projections := buildMutualProjections sources res.blockAddr metas }

/-- Check only the non-expression wire counts of a mutual member. Canonical
sharing validates the rewritten expressions separately. -/
def checkMutConstArrayCounts : Ixon.MutConst → CompileM Unit
  | .defn _ => pure ()
  | .indc value => do
    let _ ← checkedTableCount "inductive constructors" value.ctors.size
    pure ()
  | .recr value => do
    let _ ← checkedTableCount "recursor rules" value.rules.size
    pure ()

/-- Admit the mutual payload's outer and nested array counts before building
or serializing its shared representation. The pure sharing API is unchanged. -/
def checkMutualPayloadCounts (payloads : Array Ixon.MutConst) : CompileM Unit := do
  let _ ← checkedTableCount "mutual members" payloads.size
  for payload in payloads do checkMutConstArrayCounts payload

/-- Read the finished table state and assemble a compiled mutual payload with
the compiler's canonical sharing (`CompileEnv.sharingLimits`). -/
def finishMutualCompilation (sources : List MutConst)
    (payloads : Array Ixon.MutConst)
    (metas : Array (Name × Ixon.ConstantMeta)) : CompileM BlockResult := do
  checkMutualPayloadCounts payloads
  let cache ← getBlockState
  let ctx ← read
  match buildCompiledMutualBlock ctx.1.sharingLimits ctx.1.env.binderAnnotator? sources payloads metas
      cache with
  | .ok result => pure result
  | .error e => throw e

/-- Compile all mutual members and assemble their payloads. -/
def compileMutualPayload (sources : List MutConst) :
    CompileM BlockResult := do
  let (payloads, _, metas) ← compileMutConsts sources
  finishMutualCompilation sources payloads metas

/-- Compile a mutual block and create projections for each constant.
    Returns the Muts block constant and projections for each name with metadata. -/
def compileMutualBlock (sources : List MutConst)
    : CompileM BlockResult := do
  let mutCtx := MutConst.ctx sources
  withMutCtx mutCtx do
    -- Collect every member's roots before compiling; the tables are
    -- canonically sorted by the shared preseed implementation.
    preseedExprTables (mutualPreseedExprs sources)
    compileMutualPayload sources

/-! ## Main Compilation Entry Points -/

/-- Build mutCtx for an inductive: includes the inductive and all its constructors. -/
def buildInductiveMutCtx (i : InductiveVal) (ctorVals : Array ConstructorVal) : Ix.MutCtx := Id.run do
  let mut ctx : Ix.MutCtx := Std.TreeMap.empty
  -- Inductive at index 0
  ctx := ctx.insert i.cnst.name 0
  -- Constructors at indices 1, 2, ...
  for (ctor, idx) in ctorVals.zipIdx do
    ctx := ctx.insert ctor.cnst.name (idx + 1)
  return ctx

/-- Resolve an inductive's constructors in declaration order. -/
def collectInductiveConstructors :
    List Name → Array ConstructorVal → CompileM (Array ConstructorVal)
  | [], acc => pure acc
  | ctorName :: rest, acc => do
    match ← findConst ctorName with
    | .ctorInfo ctorVal =>
      collectInductiveConstructors rest (acc.push ctorVal)
    | _ =>
      throw (.invalidMutualBlock s!"Expected constructor for {ctorName}")

def lookupInductiveConstructors (i : InductiveVal) :
    CompileM (Array ConstructorVal) :=
  collectInductiveConstructors i.ctors.toList #[]

/-- Projection constants for a standalone one-member inductive block. -/
def buildInductiveProjections (i : InductiveVal)
    (indMeta : Ixon.ConstantMeta)
    (ctorMetaPairs : Array (Name × Ixon.ConstantMeta))
    (blockAddr : Address) :
    Array (Name × Ixon.Constant × Ixon.ConstantMeta) :=
  let indProjInfo : Ixon.ConstantInfo := .iPrj ⟨0, blockAddr⟩
  let indProj : Ixon.Constant := ⟨indProjInfo, #[], #[], #[], #[]⟩
  #[(i.cnst.name, indProj, indMeta)] ++
    ctorMetaPairs.mapIdx fun cidx (ctorName, ctorMeta) =>
      let ctorProjInfo : Ixon.ConstantInfo :=
        .cPrj ⟨0, cidx.toUInt64, blockAddr⟩
      let ctorProj : Ixon.Constant := ⟨ctorProjInfo, #[], #[], #[], #[]⟩
      (ctorName, ctorProj, ctorMeta)

/-- Finish the main block and projections of a compiled standalone inductive
family. -/
@[expose] def finishInductiveFamilyBlock (i : InductiveVal)
    (ind : Ixon.Inductive) (indMeta : Ixon.ConstantMeta)
    (ctorMetaPairs : Array (Name × Ixon.ConstantMeta)) : CompileM BlockResult := do
  let _ ← checkedTableCount "inductive constructors" i.ctors.size
  let _ ← checkedTableCount "constructor projections" ctorMetaPairs.size
  let cache ← getBlockState
  let block ← buildBlockConstant
    (.muts #[.indc ind]) cache.refs cache.univs #[i.cnst.name]
  let res := BlockResult.mk' block
  let projections :=
    buildInductiveProjections i indMeta ctorMetaPairs res.blockAddr
  pure { res with projections }

/-- Finish a compiled singleton payload using the current block tables, the
compiler's canonical sharing (`buildBlockConstant`, roots derived from the
payload), and the canonical `BlockResult` serializer. Its one member is the block's
constant (`BlockEnv.current`). -/
def finishConstantWithSharing (info : Ixon.ConstantInfo)
    (blockMeta : Ixon.ConstantMeta := .empty) : CompileM BlockResult := do
  let cache ← getBlockState
  let block ← buildBlockConstant info cache.refs cache.univs #[(← getBlockEnv).current]
  pure (BlockResult.mk' block blockMeta)

/-- Finish a singleton declaration (`finishConstantWithSharing`; the sharing
roots are the payload's). -/
def finishConstantInfoWithSharing (info : Ixon.ConstantInfo)
    (blockMeta : Ixon.ConstantMeta := .empty) : CompileM BlockResult :=
  finishConstantWithSharing info blockMeta

/-- Compile and finalize the payload of a singleton definition declaration.
The outer singleton driver remains responsible for preseeding. -/
def compileDefinitionBlock (definitionVal : DefinitionVal) :
    CompileM BlockResult := do
  let (defn, constMeta, _typeExpr, _valueExpr) ←
    compileDefinition definitionVal
  finishConstantInfoWithSharing (.defn defn) constMeta

/-- Preseed and compile a singleton definition after the singleton
mutual-context setup performed by `compileConstantInfo`. -/
def compileDefinitionInfo (definitionVal : DefinitionVal) :
    CompileM BlockResult := do
  preseedExprTables
    #[(definitionVal.cnst.type, definitionVal.cnst.levelParams.toList),
      (definitionVal.value, definitionVal.cnst.levelParams.toList)]
  compileDefinitionBlock definitionVal

/-- Compile and finalize a common definition-like payload. -/
def compileDefinitionDataBlock (definitionData : Def) : CompileM BlockResult := do
  let (defn, constMeta, _typeExpr, _valueExpr) ←
    compileDefinitionData definitionData
  finishConstantInfoWithSharing (.defn defn) constMeta

/-- Preseed and compile a common two-expression definition-like payload. -/
def compileDefinitionDataInfo (definitionData : Def) : CompileM BlockResult := do
  preseedExprTables
    #[(definitionData.type, definitionData.levelParams.toList),
      (definitionData.value, definitionData.levelParams.toList)]
  compileDefinitionDataBlock definitionData

def compileTheoremInfo (theoremVal : TheoremVal) : CompileM BlockResult :=
  compileDefinitionDataInfo (theoremValData theoremVal)

def compileOpaqueInfo (opaqueVal : OpaqueVal) : CompileM BlockResult :=
  compileDefinitionDataInfo (opaqueValData opaqueVal)

/-- Compile and finalize the payload of a singleton axiom declaration.  The
outer singleton driver remains responsible for preseeding. -/
def compileAxiomBlock (axiomVal : AxiomVal) : CompileM BlockResult := do
  let (axiomInfo, constMeta, _typeExpr) ← compileAxiom axiomVal
  finishConstantInfoWithSharing (.axio axiomInfo) constMeta

/-- Preseed and compile a singleton axiom after the singleton
mutual-context setup performed by `compileConstantInfo`. -/
def compileAxiomInfo (axiomVal : AxiomVal) : CompileM BlockResult := do
  preseedExprTables
    #[(axiomVal.cnst.type, axiomVal.cnst.levelParams.toList)]
  compileAxiomBlock axiomVal

/-- Compile and finalize a singleton quotient payload. -/
def compileQuotientBlock (quotientVal : QuotVal) : CompileM BlockResult := do
  let (quotientInfo, constMeta, _typeExpr) ← compileQuotient quotientVal
  finishConstantInfoWithSharing (.quot quotientInfo) constMeta

/-- Preseed and compile a singleton quotient after its driver setup. -/
def compileQuotientInfo (quotientVal : QuotVal) : CompileM BlockResult := do
  preseedExprTables
    #[(quotientVal.cnst.type, quotientVal.cnst.levelParams.toList)]
  compileQuotientBlock quotientVal

/-- Compile and finalize a singleton recursor payload. -/
def compileRecursorBlock (recursorVal : RecursorVal) : CompileM BlockResult := do
  let (recursor, constMeta, _typeExpr) ← compileRecursor recursorVal
  finishConstantInfoWithSharing (.recr recursor) constMeta

/-- Preseed and compile a singleton recursor after its driver setup. -/
def compileRecursorInfo (recursorVal : RecursorVal) : CompileM BlockResult := do
  preseedExprTables (recursorPreseedExprs recursorVal)
  compileRecursorBlock recursorVal

/-- Compile and finalize a standalone inductive family after its family mutual
context and preseed have been installed. -/
def compileInductiveFamilyBlock (inductiveVal : InductiveVal)
    (ctorVals : Array ConstructorVal) : CompileM BlockResult := do
  let (ind, indMeta, ctorMetaPairs, _) ←
    compileInductive inductiveVal ctorVals
  finishInductiveFamilyBlock inductiveVal ind indMeta ctorMetaPairs

def compileInductiveFamilyInfo (inductiveVal : InductiveVal)
    (ctorVals : Array ConstructorVal) : CompileM BlockResult := do
  preseedExprTables (inductivePreseedExprs inductiveVal ctorVals)
  compileInductiveFamilyBlock inductiveVal ctorVals

/-- Reconstruct and compile a standalone inductive family. -/
def compileInductiveInfo (inductiveVal : InductiveVal) : CompileM BlockResult := do
  let ctorVals ← lookupInductiveConstructors inductiveVal
  let indMutCtx := buildInductiveMutCtx inductiveVal ctorVals
  withMutCtx indMutCtx
    (compileInductiveFamilyInfo inductiveVal ctorVals)

/-- A constructor singleton is represented by recompiling its parent family. -/
def compileConstructorInfo (constructorVal : ConstructorVal) :
    CompileM BlockResult := do
  match ← findConst constructorVal.induct with
  | .inductInfo inductiveVal => compileInductiveInfo inductiveVal
  | _ => throw (.invalidMutualBlock "Constructor has non-inductive parent")

/-- Establish the singleton mutual context, and compile a definition.
Kept separate so the definition dispatch equation reduces without unfolding the
other `ConstantInfo` branches. -/
def compileDefinitionConstantInfo (definitionVal : DefinitionVal) : CompileM BlockResult := do
  let mutCtx : Ix.MutCtx := Std.TreeMap.empty.insert definitionVal.cnst.name 0
  withMutCtx mutCtx (compileDefinitionInfo definitionVal)

def compileTheoremConstantInfo (theoremVal : TheoremVal) : CompileM BlockResult := do
  let mutCtx : Ix.MutCtx := Std.TreeMap.empty.insert theoremVal.cnst.name 0
  withMutCtx mutCtx (compileTheoremInfo theoremVal)

def compileOpaqueConstantInfo (opaqueVal : OpaqueVal) : CompileM BlockResult := do
  let mutCtx : Ix.MutCtx := Std.TreeMap.empty.insert opaqueVal.cnst.name 0
  withMutCtx mutCtx (compileOpaqueInfo opaqueVal)

def compileQuotientConstantInfo (quotientVal : QuotVal) : CompileM BlockResult := do
  let mutCtx : Ix.MutCtx := Std.TreeMap.empty.insert quotientVal.cnst.name 0
  withMutCtx mutCtx (compileQuotientInfo quotientVal)

def compileRecursorConstantInfo (recursorVal : RecursorVal) : CompileM BlockResult := do
  let mutCtx : Ix.MutCtx := Std.TreeMap.empty.insert recursorVal.cnst.name 0
  withMutCtx mutCtx (compileRecursorInfo recursorVal)

def compileInductiveConstantInfo (inductiveVal : InductiveVal) :
    CompileM BlockResult := do
  let mutCtx : Ix.MutCtx :=
    Std.TreeMap.empty.insert inductiveVal.cnst.name 0
  withMutCtx mutCtx (compileInductiveInfo inductiveVal)

def compileConstructorConstantInfo (constructorVal : ConstructorVal) :
    CompileM BlockResult := do
  let mutCtx : Ix.MutCtx :=
    Std.TreeMap.empty.insert constructorVal.cnst.name 0
  withMutCtx mutCtx (compileConstructorInfo constructorVal)

/-- Shared implementation of the remaining singleton `ConstantInfo` branches. -/
def compileConstantInfoCore (const : ConstantInfo) : CompileM BlockResult := do
  let name := const.getCnst.name
  let mutCtx : Ix.MutCtx := Std.TreeMap.empty.insert name 0
  withMutCtx mutCtx do
    match const with
    | .defnInfo d =>
      -- Preseed mirrors Rust compile_single_def (compile.rs:3492).
      compileDefinitionInfo d

    | .thmInfo d =>
      compileTheoremInfo d

    | .opaqueInfo d =>
      compileOpaqueInfo d

    | .axiomInfo a =>
      -- Preseed mirrors Rust compile_const_inner Axiom arm (compile.rs:3584).
      compileAxiomInfo a

    | .quotInfo q =>
      compileQuotientInfo q

    | .recInfo r =>
      -- Preseed mirrors Rust compile_const_inner RecInfo arm (compile.rs:3656).
      compileRecursorInfo r

    | .inductInfo i =>
      compileInductiveInfo i

    | .ctorInfo c =>
      compileConstructorInfo c

/-- Compile a single Ix.ConstantInfo directly (singleton, non-mutual).
    Returns BlockResult with the constant and any projections needed. -/
def compileConstantInfo : ConstantInfo → CompileM BlockResult
  | .defnInfo definitionVal => compileDefinitionConstantInfo definitionVal
  | .thmInfo theoremVal => compileTheoremConstantInfo theoremVal
  | .opaqueInfo opaqueVal => compileOpaqueConstantInfo opaqueVal
  | .quotInfo quotientVal => compileQuotientConstantInfo quotientVal
  | .recInfo recursorVal => compileRecursorConstantInfo recursorVal
  | .inductInfo inductiveVal => compileInductiveConstantInfo inductiveVal
  | .ctorInfo constructorVal => compileConstructorConstantInfo constructorVal
  | const => compileConstantInfoCore const

/-! ## Compile Status and Phases -/

/-- Structured result of environment compilation. -/
structure CompileEnvStatus where
  /-- 64-hex canonical consts merkle root. Equals the `.ixe` header root
      when a file was written; still computed on a fail-closed abort. -/
  root : String
  /-- `(pretty name, reason)` for every requested constant whose block
      failed to compile, sorted by name. Empty ⇔ complete environment. -/
  ungrounded : Array (String × String)
  /-- `(pretty name, cause)` rows the compiler once reported for blocks
      it rewrote. Always empty: the compiler compiles every block as given. -/
  nonCanonical : Array (String × String)
  /-- Bytes written to `outPath` (0 when nothing was written). -/
  bytes : UInt64
  /-- Named constants in the compiled env. -/
  named : UInt64
  /-- Unique anonymous constants (content-deduplicated). -/
  uniqueAnon : UInt64
  deriving Repr, Inhabited

/-- Bundled compilation phases (`rawEnv`, `condensed`, `compileEnv`) for
    downstream incremental compilation and testing. -/
structure CompilePhases where
  rawEnv : Ix.Environment           -- HashMap-based canonicalized constants
  condensed : CondensedBlocks       -- Map/Set-based SCC data
  compileEnv : Ixon.Env             -- HashMap-based Ixon environment

end
end Ix.CompileM


