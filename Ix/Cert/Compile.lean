module

public import Ix.CompileDriver
public import Ix.Compile.FrontEnd
public import IxCK.Kernel.Ixon.Reader
public import IxCK.Kernel.Ixon.Prelude
public import Ix.LeanIngress
import all Ix.Ground
import all Init.Util
import Init.Internal.Order.While

/-! # The compiler as a pure function

`compile` is the function the certification statements (`Ix.Cert.Statement`)
are about. Its checked report, `compileReport`, is the production default
after canonicalization, with these stages:

1. the reference graph (`Ix.GraphM`);
2. the ground filter: the immediately ungrounded constants
   (`Ix.groundConstCheck`), spread through the reverse graph
   (`Ix.proliferateUngrounded`), are removed from the graph together with
   every edge into them (`Ix.groundConsts` composes the two);
3. the condensation (`Ix.CondenseM.run`), which `blocksOf` names because the
   Source-mode statements group by it too;
4. the driver, `Ix.CompileM.compileEnvFold`: a fold over waves of ready
   blocks, their outcomes applied in block-key order. Independent blocks
   run on tasks; the streamed comparison pipeline uses this same driver.

Its input is `Ix.Environment`, `Ix.CanonM`'s output, which is also Source
mode's input (`Ix.LeanIngress`). Only `env.consts` is read: the streaming
fallback (`Ix.Environment.fallback?`) is dropped.

Every content address it computes (each record, projection and blob) is
`Address.admissionHash`, the hash the authenticated entries check: pure
BLAKE3 (`Address.blake3Pure`) in the logic, executed as the Rust BLAKE3
(`Address.blake3`). The structural hashes of `Ix.Name`, `Ix.Level` and
`Ix.Expr`, which are map keys and never authenticated, stay the Rust
BLAKE3's.

The production CLI surrounds this function with `Ix.CompileM.compileCertified`:
it prepares source contracts, canonicalizes consecutive input chunks on
tasks (`canonInput`), calls `compileReport` at its fixed sharing limits, and
checks source accounting and semantic resources. Role support, evidence and
binding are added by `Ix.RoleBinding.Compile.finalize`, which checks the
finalized artifact before serialization (`Ixon.serEnv`).

Parallel execution also applies inside the certified core. `checkReportPar`
runs independent checks on tasks, with `checkReport_eq_par` proving the same
result. `compileReportShared` computes the ground split and condensation once
for both compilation and checking; `compileReport_eq_shared` proves that
sharing this work preserves the function. These are checked `csimp`
replacements, not a separate compiler.

**Failures.** The compile records what it leaves out instead of dropping it:
`compileReport` returns, with the environment, every constant the ground
filter removed, with its named refusal (`Ix.GroundError.refusal`, the text
the IO pipeline and the Rust compiler record), and every constant of a block
that failed to compile, with the driver's error (`CompileEnv.ungrounded`: the
block's own failure, including a refused claim or payload, or a
dependent's `MissingConstant`). `compile` is its first component, so a
failure leaves the result defined; `compileComplete` (the policy
`requireComplete`) makes any failure an error instead.

**Checks.** `compileReport` ends by checking its own result
(`checkReport`): every input constant is published or reported as failed,
exactly one of the two, and every stored record and blob is at the admission
hash of its bytes; the later checks are listed at `checkReport`. An
inconsistency is an error, with no artifact. The
statements' coverage and authenticity (`CompileCovers`, `CompileAuthentic`)
therefore hold by construction, without an invariant of the driver's loop.

`Tests.Ix.Cert.Statement` compares the serialized output of `Ix.Cert.compile`
and the certified IO pipeline on the Source-mode fixtures (`cert-statement`),
while `Ix.Compile.ReadyCompile.reportIO` proves by type that the IO
worker-queue compile returns `Ix.Cert.compileReport` (`CompileCorrect` proves
semantic correctness of the wave-snapshot fold directly; equivalence with a
one-block-at-a-time live-state fold is not proved in `Ix.Cert.Schedule`). -/

public section

namespace Ix.Cert

/-- The reference graph of `env` without its ungrounded constants and
without the edges into them, and the ungrounded constants themselves
(`Ix.groundConsts`: the immediately ungrounded ones, spread through the
reverse graph). -/
@[expose] def groundSplit (env : Ix.Environment) :
    Ix.Map Ix.Name (Ix.Set Ix.Name) × Ix.Map Ix.Name Ix.GroundError :=
  let outRefs := Ix.GraphM.envSerial env
  let inRefs : Ix.Map Ix.Name (Ix.Set Ix.Name) := outRefs.fold (init := {}) fun m n refs =>
    refs.fold (init := m) fun m r =>
      m.alter r fun
        | some s => some (s.insert n)
        | none => some (({} : Ix.Set Ix.Name).insert n)
  let ungrounded := Ix.groundConsts env inRefs
  if ungrounded.isEmpty then (outRefs, ungrounded)
  else (outRefs.fold (init := {}) fun m n refs =>
    if ungrounded.contains n then m
    else m.insert n (refs.fold (init := {}) fun s r =>
      if ungrounded.contains r then s else s.insert r), ungrounded)

/-- With no immediate failures, propagation never reads the reverse graph. -/
private theorem proliferate_empty (errors : Ix.Map Ix.Name Ix.GroundError)
    (refs : Ix.Map Ix.Name (Ix.Set Ix.Name)) (h : errors.keysArray.isEmpty = true) :
    Ix.proliferateUngrounded errors refs = errors := by
  have keys : errors.keysArray = #[] := Array.empty_of_isEmpty h
  simp only [Ix.proliferateUngrounded, keys, Id.run]
  change (Lean.Loop.forIn (m := Id) {} (errors, #[]) _).1 = errors
  rw [Lean.Loop.forIn_eq_of_monadTail]
  rfl

/-- Construct reverse references only when the immediate scan found failures.
The failure branch retains the original propagation and filtering order. -/
@[expose] def groundSplitLazy (env : Ix.Environment) :
    Ix.Map Ix.Name (Ix.Set Ix.Name) × Ix.Map Ix.Name Ix.GroundError :=
  let constsArr := env.consts.toList.toArray
  let outRefsTask := Task.spawn fun _ => Ix.Compile.FrontEnd.graphWith env constsArr
  let immediate := Ix.Compile.FrontEnd.immediateWith env constsArr
  let outRefs := outRefsTask.get
  let ungrounded := if immediate.keysArray.isEmpty then immediate else
    let inRefs : Ix.Map Ix.Name (Ix.Set Ix.Name) := outRefs.fold (init := {}) fun m n refs =>
      refs.fold (init := m) fun m r =>
        m.alter r fun
          | some s => some (s.insert n)
          | none => some (({} : Ix.Set Ix.Name).insert n)
    Ix.proliferateUngrounded immediate inRefs
  if ungrounded.isEmpty then (outRefs, ungrounded)
  else (outRefs.fold (init := {}) fun m n refs =>
    if ungrounded.contains n then m
    else m.insert n (refs.fold (init := {}) fun s r =>
      if ungrounded.contains r then s else s.insert r), ungrounded)

@[csimp] theorem groundSplit_eq_lazy : @groundSplit = @groundSplitLazy := by
  funext env
  have hGraph : (Task.spawn fun _ => Ix.Compile.FrontEnd.graphWith env env.consts.toList.toArray).get =
      Ix.GraphM.envSerial env := by
    change Ix.Compile.FrontEnd.graph env = Ix.GraphM.envSerial env
    exact Ix.Compile.FrontEnd.graph_eq.symm ▸ rfl
  have hImm : Ix.Compile.FrontEnd.immediateWith env env.consts.toList.toArray =
      Ix.Compile.FrontEnd.immediate env := rfl
  by_cases h : (Ix.Compile.FrontEnd.immediate env).keysArray.isEmpty = true
  · simp only [groundSplit, groundSplitLazy, hGraph, hImm, Ix.Compile.FrontEnd.ground_eq,
      Ix.Compile.FrontEnd.ground, h, ite_true, proliferate_empty _ _ h]
  · simp only [groundSplit, groundSplitLazy, hGraph, hImm, Ix.Compile.FrontEnd.ground_eq,
      Ix.Compile.FrontEnd.ground, h]
    rfl

/-- The reference graph of `env` without its ungrounded constants, and
without the edges into them. -/
@[expose] def groundedRefs (env : Ix.Environment) : Ix.Map Ix.Name (Ix.Set Ix.Name) :=
  (groundSplit env).1

/-- The compiler's declaration groups: the strongly connected components of
the grounded reference graph. -/
@[expose] def blocksOf (env : Ix.Environment) : Ix.CondensedBlocks :=
  Ix.CondenseM.run (groundedRefs env)

/-- What a compile left out, by name, with the reason. A name is in at most
one of the two maps: the ground filter removes its constants before any
block is compiled. -/
structure Failures where
  /-- The constants the ground filter removed, with their named refusals
  (`Ix.GroundError.refusal`). -/
  ungrounded : Std.HashMap Ix.Name String := {}
  /-- The constants of the blocks that failed to compile, with the driver's
  error (`Ix.CompileM.CompileEnv.ungrounded`). -/
  blocks : Std.HashMap Ix.Name String := {}

/-- Every failure in one map (`CompileEnv.ungrounded`). -/
@[expose] def Failures.toMap (f : Failures) : Std.HashMap Ix.Name String :=
  f.blocks.fold (init := f.ungrounded) fun m n e => if m.contains n then m else m.insert n e

/-- Nothing failed. -/
@[expose] def Failures.isEmpty (f : Failures) : Bool :=
  f.ungrounded.isEmpty && f.blocks.isEmpty

/-- The compile and its failures, before `compileReport`'s checks, with the
driver's compile environment at the end of the fold, whose maps the checks
read: the resolution map (`CompileEnv.nameToAddr`: the address each name the
compile registered resolves to) and the recorded failures
(`CompileEnv.ungrounded`). A block that fails to compile is recorded, with its
dependents, and left out of the environment; the result is an error only when
the driver itself fails (a refused input, or a condensation it cannot
schedule). -/
@[expose] def compileUnchecked (env : Ix.Environment) :
    Except String (Ixon.Env × Failures × Ix.CompileM.CompileEnv) := do
  let env : Ix.Environment := env.materialized
  let split := groundSplit env
  let blocks := Ix.CondenseM.run split.1
  let (ixe, _, cenv) ← Ix.CompileM.compileEnvFold env blocks
  let ungrounded := split.2.fold (init := {}) fun m n e =>
    m.insert n (e.refusal split.2.contains)
  pure (ixe, { ungrounded, blocks := cenv.ungrounded }, cenv)

/-- **The compile's condensation**: the declaration groups the driver
compiles, and their references (the strongly connected components of the
grounded reference graph of the input's map). `compileUnchecked` compiles
exactly these blocks (its `blocks`, by `rfl`; it computes the ground split
once, for its failures too). -/
@[expose] def compileBlocks (env : Ix.Environment) : Ix.CondensedBlocks :=
  Ix.CondenseM.run (groundSplit env.materialized).1

/-- The compile reports `n` as failed: the ground filter removed it, or its
block failed to compile. -/
@[expose] def Failures.failed (failures : Failures) (n : Ix.Name) : Bool :=
  failures.ungrounded.contains n || failures.blocks.contains n

/-- The input constants that a compile's result accounts for wrongly: those
both published (`Ixon.Env.named`) and listed as failed, and those neither. -/
@[expose] def uncovered (env : Ix.Environment) (ixe : Ixon.Env) (failures : Failures) :
    List Ix.Name :=
  env.consts.keys.filter fun n => ixe.named.contains n == failures.failed n

/-- The records and blobs of `ixe` not stored at the admission hash of their
stored bytes (`Address.admissionHash`: pure BLAKE3 in the logic, the Rust
BLAKE3 at run time). -/
@[expose] def unauthentic (ixe : Ixon.Env) : List Address :=
  (ixe.consts.toList.filter fun (a, lc) => a != Address.admissionHash lc.rawBytes).map (·.1) ++
    (ixe.blobs.toList.filter fun (a, bytes) => a != Address.admissionHash bytes).map (·.1)

/-- The record stored at `a`, decoded (`Ix.Cert.recordAt`). -/
@[expose] def storedRecord (ixe : Ixon.Env) (a : Address) : Option Ixon.Constant :=
  (ixe.consts.get? a).bind (·.get?)

/-- The record a reference to the record `c` at `a` resolves to: a
projection's block, otherwise `a` itself (`Ix.Cert.ownerOf`). -/
@[expose] def refOwner (a : Address) (c : Ixon.Constant) : Address :=
  match c.info with
  | .dPrj p => p.block
  | .iPrj p => p.block
  | .rPrj p => p.block
  | .cPrj p => p.block
  | _ => a

/-! ### A record's references, read without its expressions

The reference check needs, of each stored record, only its `refs` table and,
for a projection, its block. `RecordRefs.getRefs` reads exactly that. It walks
the record's bytes by `Ixon.Bounded.getConstant`'s grammar, step for step and with the
same checks and messages, but keeps no expression or universe: of an
expression only its outermost constructor, where the reader's canonicity
checks look at it (`Head`). Universe entries share the loader's node budget.
So it succeeds exactly when `Ixon.Bounded.getConstant`
does, at the same position, with the decoded record's `refs` and projection
block (`Ix.Cert.RefsRead.getRefs_eq`). -/

namespace RecordRefs
open Ixon

/-- The outermost constructor of an expression, as far as
`Ixon.getExprFromTag`'s canonicity checks look at it. -/
inductive Head where
  | app | lam | all | other
  deriving DecidableEq, Inhabited

/-- An expression's `Head`. -/
@[expose] def head : Ixon.Expr → Head
  | .app .. => .app
  | .lam .. => .lam
  | .all .. => .all
  | _ => .other

/-- `count` decodings by `m`, keeping nothing (`Ixon.getArray`). -/
@[expose] def skipMany (m : GetM Unit) : Nat → GetM Unit
  | 0 => pure ()
  | count + 1 => do
    m
    skipMany m count

/-- `Ixon.getTagN0Values`, keeping nothing. -/
@[expose] def skipTagN0Values : Nat → GetM Unit
  | 0 => pure ()
  | count + 1 => do
    let _ ← getTagN 0
    skipTagN0Values count

/-- `Ixon.getExprAppArgs`, keeping the result's head. -/
@[expose] def skipAppArgs (recur : GetM Head) : Nat → Head → GetM Head
  | 0, result => pure result
  | count + 1, _ => do
    let _ ← recur
    skipAppArgs recur count .app

/-- `Ixon.getExprLamBinders`, keeping whether the telescope is empty. -/
@[expose] def skipLamBinders (recur : GetM Head) : Nat → GetM Bool
  | 0 => pure true
  | count + 1 => do
    let _ ← recur
    let _ ← skipLamBinders recur count
    pure false

/-- `Ixon.getExprAllBinders`, keeping whether the telescope is empty. -/
@[expose] def skipAllBinders (recur : GetM Head) : Nat → GetM Bool
  | 0 => pure true
  | count + 1 => do
    let _ ← recur
    let _ ← skipAllBinders recur count
    pure false

/-- `Ixon.getExprFromTag`, keeping the head. -/
@[expose] def skipExprFromTag (recur : GetM Head) (tag : TagN) : GetM Head := do
  match tag.flag with
  | 0x0 => return .other
  | 0x1 => return .other
  | 0x2 => do
    let _ ← getTagN 0
    checkCount tag.value
    skipTagN0Values tag.value.toNat
    return .other
  | 0x3 => do
    let _ ← getTagN 0
    checkCount tag.value
    skipTagN0Values tag.value.toNat
    return .other
  | 0x4 => do
    let _ ← getTagN 0
    let _ ← recur
    return .other
  | 0x5 => return .other
  | 0x6 => return .other
  | 0x7 => do
    if tag.value == 0 then
      throw "getExpr: empty app spine"
    checkCount tag.value
    let base ← recur
    match base with
    | .app => throw "getExpr: non-canonical app base"
    | _ => pure ()
    skipAppArgs recur tag.value.toNat base
  | 0x8 => do
    if tag.value == 0 then
      throw "getExpr: Lam with zero binders"
    checkCount tag.value
    let empty ← skipLamBinders recur tag.value.toNat
    let body ← recur
    match body with
    | .lam => throw "getExpr: non-canonical lam telescope"
    | _ => pure ()
    return if empty then body else .lam
  | 0x9 => do
    if tag.value == 0 then
      throw "getExpr: All with zero binders"
    checkCount tag.value
    let empty ← skipAllBinders recur tag.value.toNat
    let body ← recur
    match body with
    | .all => throw "getExpr: non-canonical all telescope"
    | _ => pure ()
    return if empty then body else .all
  | 0xA => do
    let some _ := LetMode.ofHeader? tag.value
      | throw s!"getExpr: invalid let header {tag.value}"
    let _ ← recur
    let _ ← recur
    let _ ← recur
    return .other
  | 0xB => return .other
  | f => throw s!"getExpr: invalid flag {f}"

/-- `Ixon.getExprFuel`, keeping the head. -/
@[expose] def skipExprFuel : Nat → GetM Head
  | 0 => throw "getExpr: recursion budget exhausted"
  | fuel + 1 => getTagN 4 >>= skipExprFromTag (skipExprFuel fuel)

/-- `Ixon.getExpr`, keeping nothing. -/
@[expose] def skipExpr : GetM Unit := do
  let state ← get
  let _ ← skipExprFuel (state.bytes.size - state.idx + 1)
  pure ()

/-- `Ixon.Bounded.getUnivFromTag`, keeping only the unspent node budget. -/
@[expose] def skipUnivFromTag (recur : Nat → GetM Nat) (budget : Nat)
    (tag : TagN) : GetM Nat := do
  let charge := Bounded.univTagCharge tag
  if charge ≤ budget then
    let remaining := budget - charge
    match tag.flag with
    | 0 => if tag.value == 0 then pure remaining else recur remaining
    | 1 => do
      let remaining ← recur remaining
      recur remaining
    | 2 => do
      let remaining ← recur remaining
      recur remaining
    | 3 => pure remaining
    | f => throw s!"getUniv: invalid flag {f}"
  else
    throw "getUnivBounded: expanded-node budget exhausted"

/-- `Ixon.Bounded.getUnivFuel`, keeping only the unspent node budget. -/
@[expose] def skipUnivFuel : Nat → Nat → GetM Nat
  | 0, _ => throw "getUniv: recursion budget exhausted"
  | fuel + 1, budget => getTagN 2 >>= skipUnivFromTag (skipUnivFuel fuel) budget

/-- `Ixon.Bounded.getUniv`, without allocating the expanded universe. -/
@[expose] def skipUniv (budget : Nat) : GetM Nat := do
  let state ← get
  skipUnivFuel (state.bytes.size - state.idx + 1) budget

/-- Skip a universe table with one budget shared by all its entries. -/
@[expose] def skipUnivArray : Nat → Nat → GetM Nat
  | 0, budget => pure budget
  | count + 1, budget => do
    let remaining ← skipUniv budget
    skipUnivArray count remaining

/-- `Ixon.getDefinition`, keeping nothing. -/
@[expose] def skipDefinition : GetM Unit := do
  let flags ← getU8
  if (flags >>> 2) &&& 3 > 2 || (flags &&& 3) > 2 then
    throw "invalid definition kind/safety"
  let ext ← getDefAssertsExt (flags >>> 4)
  let some _ := DefAsserts.ofCodes? (flags >>> 4) ext
    | throw s!"invalid definition assertions {flags >>> 4} {ext}"
  let _ ← getTagN 0
  skipExpr
  skipExpr

/-- `Ixon.getRecursorRule`, keeping nothing. -/
@[expose] def skipRecursorRule : GetM Unit := do
  let _ ← getTagN 0
  skipExpr

/-- `Ixon.getRecursor`, keeping nothing. -/
@[expose] def skipRecursor : GetM Unit := do
  let flags ← getU8
  if flags > 3 then throw "invalid recursor flags"
  let _ ← getTagN 0
  let _ ← getTagN 0
  let _ ← getTagN 0
  let _ ← getTagN 0
  let _ ← getTagN 0
  skipExpr
  let numRules := (← getTagN 0).value.toNat
  checkCount numRules.toUInt64 2
  skipMany skipRecursorRule numRules

/-- `Ixon.getAxiom`, keeping nothing. -/
@[expose] def skipAxiom : GetM Unit := do
  let _ ← (Serialize.get : GetM Bool)
  let _ ← getTagN 0
  skipExpr

/-- `Ixon.getQuotient`, keeping nothing. -/
@[expose] def skipQuotient : GetM Unit := do
  let v ← getU8
  match v with
  | 0 | 1 | 2 | 3 =>
    let _ ← getTagN 0
    skipExpr
  | _ => throw s!"invalid QuotKind tag {v}"

/-- `Ixon.getConstructor`, keeping nothing. -/
@[expose] def skipConstructor : GetM Unit := do
  let flags ← getU8
  if flags > 3 then throw s!"invalid constructor flags {flags}"
  let _ ← getTagN 0
  let _ ← getTagN 0
  let _ ← getTagN 0
  let fields := (← getTagN 0).value
  let _ ← getConstructorFieldModes (flags &&& 2 == 2) fields.toNat
  skipExpr

/-- `Ixon.getInductive`, keeping nothing. -/
@[expose] def skipInductive : GetM Unit := do
  let _ ← (Serialize.get : GetM Bool)
  let _ ← getTagN 0
  let _ ← getTagN 0
  let _ ← getTagN 0
  skipExpr
  let numCtors := (← getTagN 0).value.toNat
  checkCount numCtors.toUInt64 6
  skipMany skipConstructor numCtors

/-- `Ixon.getMutConst`, keeping nothing. -/
@[expose] def skipMutConst : GetM Unit := do
  match ← getU8 with
  | 0 => skipDefinition
  | 1 => skipInductive
  | 2 => skipRecursor
  | t => throw s!"getMutConst: invalid tag {t}"

/-- `Ixon.getConstantInfo`, keeping only a projection's block. -/
@[expose] def skipInfo : GetM (Option Address) := do
  let tag ← getTagN 4
  if tag.flag == Constant.FLAG_MUTS then
    skipMany skipMutConst tag.value.toNat
    return none
  else if tag.flag == Constant.FLAG then
    match tag.value with
    | 0 => do skipDefinition; return none
    | 1 => do skipRecursor; return none
    | 2 => do skipAxiom; return none
    | 3 => do skipQuotient; return none
    | 4 => do let p ← getConstructorProj; return some p.block
    | 5 => do let p ← getRecursorProj; return some p.block
    | 6 => do let p ← getInductiveProj; return some p.block
    | 7 => do let p ← getDefinitionProj; return some p.block
    | v => throw s!"getConstantInfo: invalid variant {v}"
  else
    throw s!"getConstantInfo: invalid flag {tag.flag}"

/-- **A record's `refs` table and its projection block**, read by
`Ixon.Bounded.getConstant`'s grammar without keeping its expressions, universes or
binder data. -/
@[expose] def getRefs (maxUnivNodes : Nat := loadMaxUnivNodes) :
    GetM (Array Address × Option Address) := do
  let block ← skipInfo
  let numSharing := (← getTagN 0).value.toNat
  skipMany skipExpr numSharing
  let numRefs := (← getTagN 0).value.toNat
  let refs ← getArray Serialize.get numRefs
  let numUnivs := (← getTagN 0).value.toNat
  let _ ← skipUnivArray numUnivs maxUnivNodes
  let _ ← getBinders
  return (refs, block)

/-- `getRefs` over exactly the window `buf[off, off + len)`, as
`Ixon.deConstantAt` decodes it: the window inside `buf`, and the read ending at
`off + len`. -/
@[expose] def refsAt (buf : ByteArray) (off len : Nat)
    (maxUnivNodes : Nat := loadMaxUnivNodes) : Option (Array Address × Option Address) :=
  if off + len ≤ buf.size then
    match (getRefs maxUnivNodes).run { idx := off, bytes := buf } with
    | .ok r s => if s.idx = off + len then some r else none
    | .error _ _ => none
  else none

/-- The references and the owner (`Ix.Cert.refOwner`) of the record `lc`
stored at `a`, read without its expressions; `none` exactly when `lc.get?`
is (`Ix.Cert.RefsRead.lazyRefs_eq`). -/
@[expose] def lazyRefs (a : Address) (lc : Ixon.LazyConstant) : Option (Array Address × Address) :=
  match lc.cache with
  | some c => some (c.refs, refOwner a c)
  | none => (refsAt lc.buf lc.off lc.len).map fun (refs, block) => (refs, block.getD a)

end RecordRefs

/-- The references and the owner of the record stored at `a`: those of
`storedRecord ixe a`, read without its expressions (`RecordRefs.lazyRefs`). -/
@[expose] def storedRefs (ixe : Ixon.Env) (a : Address) : Option (Array Address × Address) :=
  (ixe.consts.get? a).bind (RecordRefs.lazyRefs a)

/-- How many tasks `parMap` runs on, at most. -/
@[expose] def recordTasks : Nat := 256

/-- `xs.map f`, computed on at most `recordTasks` tasks over contiguous chunks
of `xs` (`Task.spawn`, the task pool); the tasks see only `xs` and `f`. The
value is `xs.map f`: `(Task.spawn g).get = g ()` by definition, and the
chunks, flattened, are `xs` (`Ix.Cert.Order.parMap_eq`). -/
@[expose] def parMap {α β : Type} (f : α → β) (xs : Array α) : Array β :=
  Ix.Compile.Parallel.map recordTasks f xs

/-- The references and owner of each record of `recs` (an address and what is
stored there), in order, read without the records' expressions
(`RecordRefs.lazyRefs`) on tasks (`parMap`) that see only `recs`, not the
artifact. -/
@[expose] def recordRefs (recs : Array (Address × Option Ixon.LazyConstant)) :
    Array (Option (Array Address × Address)) :=
  parMap (fun (a, lc) => lc.bind (RecordRefs.lazyRefs a)) recs

/-- The stored records' reference graph: the records (`ixe.consts`' keys) as
nodes `0 … n-1`, and an edge from a record to the record each of its
references resolves to (`refOwner`), when that is a stored record: the
edges of `Ix.Cert.RecordRef`, and a record's edges to itself. Each record is
read once, without its expressions (`recordRefs`), and the edges are resolved
on tasks (`parMap`). Logical reference definition; the runtime check uses
`recordGraphPar` (proven equal by `recordGraphPar_eq`). -/
@[expose] def recordGraph (ixe : Ixon.Env) : Array Address × Array (Array Nat) :=
  let addrs := ixe.consts.keys.toArray
  let index : Std.HashMap Address Nat := Std.HashMap.ofList addrs.toList.zipIdx
  let info := recordRefs (addrs.map fun a => (a, ixe.consts.get? a))
  let ownerAt : Address → Option Address := fun r => do
    let j ← index.get? r
    let (_, o) ← (info[j]?).join
    pure o
  let adj := parMap (fun
    | none => #[]
    | some (refs, _) => refs.filterMap fun r => ownerAt r >>= index.get?) info
  (addrs, adj)

/-- The stored records of a reference cycle, if any: a component of the
records' reference graph (`Ix.Compile.Canon.condensation`, Tarjan's
strongly connected components, proved) with more than one record, or one
record that references itself. `none` when there is no such component, so
the references are acyclic. (`condensation` always returns,
`Ix.CompileCert.Canon.condensation_isSome`; were it not to, the check fails.)
Logical reference definition; the runtime check uses `referenceCyclePar`
(proven equal by `referenceCyclePar_eq`). -/
@[expose] def referenceCycle (ixe : Ixon.Env) : Option (List Address) :=
  let (addrs, adj) := recordGraph ixe
  let cyclic (c : Array Nat) : Bool :=
    c.size != 1 || c.any fun i => (adj[i]?.getD #[]).contains i
  match Ix.Compile.Canon.condensation adj with
  | none => some []
  | some C => (C.comps.toList.find? cyclic).map fun c => c.toList.filterMap (addrs[·]?)

/-- Two different names with one stored hash among the input's constants and
the artifact's published names, the first such pair met, if any.
`Ix.Name`'s `==` compares stored hashes, so every map keyed by name (the
input's, the artifact's, the changed set's) identifies two such names; the
statements read names structurally (`Ix.nameCompareExact`). -/
@[expose] def nameHashCollision (env : Ix.Environment) (ixe : Ixon.Env) : Option (Ix.Name × Ix.Name) :=
  ((env.consts.keys ++ ixe.named.keys).foldl
    (init := ((∅ : Std.HashMap Address Ix.Name), (none : Option (Ix.Name × Ix.Name))))
    fun acc n =>
      match acc.2 with
      | some _ => acc
      | none =>
        match acc.1.get? n.getHash with
        | some m => if Ix.nameCompareExact m n == .eq then acc else (acc.1, some (m, n))
        | none => (acc.1.insert n.getHash n, none)).2

@[expose, inline] def nameCompareExactEqFast (a b : Ix.Name) : Bool :=
  withPtrEq a b (fun _ => Ix.nameCompareExact a b == .eq)
    (fun same => by subst b; exact Ix.Compile.FrontEnd.nameCompareExact_self_beq a)

@[simp] private theorem nameCompareExactEqFast_eq (a b : Ix.Name) :
    nameCompareExactEqFast a b = (Ix.nameCompareExact a b == .eq) := rfl

@[expose] def nameHashStep (acc : Std.HashMap Address Ix.Name × Option (Ix.Name × Ix.Name))
    (n : Ix.Name) : Std.HashMap Address Ix.Name × Option (Ix.Name × Ix.Name) :=
  match acc.2 with
  | some _ => acc
  | none =>
    match acc.1.get? n.getHash with
    | some m => if nameCompareExactEqFast m n then acc else (acc.1, some (m, n))
    | none => (acc.1.insert n.getHash n, none)

@[expose] def nameHashCollisionFast (env : Ix.Environment) (ixe : Ixon.Env)
    (envKeys : List Ix.Name := env.consts.keys)
    (namedKeys : List Ix.Name := ixe.named.keys) : Option (Ix.Name × Ix.Name) :=
  let init : Std.HashMap Address Ix.Name × Option (Ix.Name × Ix.Name) :=
    (Std.HashMap.emptyWithCapacity (env.consts.size + ixe.named.size), none)
  (namedKeys.foldl nameHashStep (envKeys.foldl nameHashStep init)).2

private theorem nameHashStep_foldl_eq (l : List Ix.Name)
    (m₁ m₂ : Std.HashMap Address Ix.Name) (o : Option (Ix.Name × Ix.Name))
    (hm : ∀ k, m₁.get? k = m₂.get? k) :
    (l.foldl nameHashStep (m₁, o)).2 = (l.foldl nameHashStep (m₂, o)).2 ∧
    ∀ k, (l.foldl nameHashStep (m₁, o)).1.get? k = (l.foldl nameHashStep (m₂, o)).1.get? k := by
  induction l generalizing m₁ m₂ o with
  | nil => exact ⟨rfl, hm⟩
  | cons n l ih =>
    simp only [List.foldl_cons, nameHashStep]
    cases o with
    | some p => exact ih m₁ m₂ (some p) hm
    | none =>
      simp only [hm n.getHash]
      cases m₂.get? n.getHash with
      | some m =>
        dsimp only
        cases nameCompareExactEqFast m n
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih m₁ m₂ (some (m, n)) hm
        · simp only [↓reduceIte]
          exact ih m₁ m₂ none hm
      | none =>
        dsimp only
        refine ih (m₁.insert n.getHash n) (m₂.insert n.getHash n) none fun k => ?_
        have hmk := hm k
        simp only [Std.HashMap.get?_eq_getElem?] at hmk ⊢
        simp only [Std.HashMap.getElem?_insert, hmk]

theorem nameHashCollisionFast_eq (env : Ix.Environment) (ixe : Ixon.Env) :
    nameHashCollisionFast env ixe = nameHashCollision env ixe := by
  unfold nameHashCollisionFast nameHashCollision
  have hStep : (fun (acc : Std.HashMap Address Ix.Name × Option (Ix.Name × Ix.Name)) (n : Ix.Name) =>
      match acc.2 with
      | some _ => acc
      | none =>
        match acc.1.get? n.getHash with
        | some m => if Ix.nameCompareExact m n == .eq then acc else (acc.1, some (m, n))
        | none => (acc.1.insert n.getHash n, none)) = nameHashStep := by
    funext acc n
    simp only [nameHashStep, nameCompareExactEqFast_eq]
    rfl
  dsimp only
  rw [hStep, ← List.foldl_append]
  refine (nameHashStep_foldl_eq (env.consts.keys ++ ixe.named.keys) _ _ none fun k => ?_).1
  simp [Std.HashMap.get?_eq_getElem?]

/-- The block and member index of a stored member projection record (a
definition's, an inductive's or a recursor's). -/
@[expose] def memberProjection (c : Ixon.Constant) : Option (Address × Nat) :=
  match c.info with
  | .dPrj p => some (p.block, p.idx.toNat)
  | .iPrj p => some (p.block, p.idx.toNat)
  | .rPrj p => some (p.block, p.idx.toNat)
  | _ => none

/-- Whether the name with hash `h` is published at the projection of member
`i` of the block at `block` (`byHash`: the published names by hash). -/
@[expose] def publishedAtMember (ixe : Ixon.Env) (byHash : Std.HashMap Address Ix.Name)
    (block : Address) (i : Nat) (h : Address) : Bool :=
  match byHash.get? h with
  | none => false
  | some n => match ixe.named.get? n with
    | none => false
    | some m => match storedRecord ixe m.addr with
      | none => false
      | some c => memberProjection c == some (block, i)

/-- A `Muts` entry whose class `i` lists a name hash not published at member
`i`'s projection of the entry's block, if any: the entry's name, `i` and the
hash. The changed set reads a compiled component's classes off these entries;
with no mismatch they are the block's own, as its projections publish them. -/
@[expose] def mutsMismatch (ixe : Ixon.Env) : Option (Ix.Name × Nat × Address) :=
  let byHash : Std.HashMap Address Ix.Name := ixe.named.fold (init := {}) fun m n _ => m.insert n.getHash n
  ixe.named.toList.findSome? fun (entry, named) =>
    match named.constMeta.info with
    | .muts all _ =>
      all.toList.zipIdx.findSome? fun (cls, i) =>
        (cls.toList.find? fun h => !publishedAtMember ixe byHash named.addr i h).map fun h => (entry, i, h)
    | _ => none

/-- A name the driver resolves that the artifact does not publish at that
address, the first met, if any: the name, the address it resolves to
(`resolved`, the driver's resolution map at the end of the fold,
`CompileEnv.nameToAddr`), and the address `ixe.named` publishes it at, if
any. A block's merge registers its names in both tables at one address, and
later merges (another block's names, or its `Muts` entry) write `ixe.named`
without the resolution map's single-ownership check, so a name could end
published at another address than the one the compile resolved it to. With no
mismatch, every name the compile resolves is published at that address. -/
@[expose] def resolutionMismatch (resolved : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
    (ixe : Ixon.Env) : Option (Ix.Name × Address × Option Address) :=
  resolved.toList.findSome? fun (n, a) =>
    let published := (ixe.named.get? n).map (·.addr)
    if published = some a then none else some (n, a, published)

/-- The first input name published in `ixe` that is not in the driver's final
resolution map (`resolved`), if any. A `Named` entry can come from a block's
`Muts` entry (`BlockState.mutsNamed`), so publication alone says nothing of
where a name's record came from. With no such name, every published input
name is a primary claim of a block compiled during the fold
(`Ix.Cert.Resolution.compileReport_claim`). -/
@[expose] def unresolvedPublished (env : Ix.Environment)
    (resolved : Std.HashMap Ix.Compile.ExactKey.ExactName Address) (ixe : Ixon.Env) :
    Option Ix.Name :=
  ixe.named.toList.findSome? fun (n, _) =>
    if env.consts.contains n && !resolved.contains n then some n else none

/-- The first input constant whose own name (`ConstantVal.name`) is not the
name it is stored under, spelled exactly (`Ix.nameCompareExact`, stored hashes
included), if any. The block compile names its projections by its members' own
names (`MutConst`), while the condensation and the driver group and look them
up by the names they are stored under. With no such constant, every name a
block's compile claims is a member's or a member's constructor's, and a
constant is published under one spelling whichever path compiles it. `Ix.Name`'s
`==` compares stored hashes only, so it would let an own name be a respelling
of the stored name that shares its hash. -/
@[expose] def misnamedInput (env : Ix.Environment) : Option Ix.Name :=
  env.consts.toList.findSome? fun (n, ci) =>
    if Ix.nameCompareExact ci.getCnst.name n == .eq then none else some n

/-- The first constructor name (`InductiveVal.ctors`) of an input inductive
that the input does not store as a constructor of that inductive
(`ConstructorVal.induct` hashing like the name the inductive is stored under),
if any. A block's compile claims its inductives' constructors, looked up by
those names; with no such name, each claimed constructor references its
inductive (`Ix.graphConst`), so it is in the inductive's component and in
every closure that holds it. -/
@[expose] def strayConstructor (env : Ix.Environment) : Option Ix.Name :=
  env.consts.toList.findSome? fun (n, ci) =>
    match ci with
    | .inductInfo iv => iv.ctors.toList.find? fun c =>
        match env.consts.get? c with
        | some (.ctorInfo cv) => !(cv.induct == n)
        | _ => true
    | _ => none

/-- The first address that holds both a stored blob and a stored record, if
any. Blobs (literal bytes) and records share one address space,
`Address.admissionHash` with no domain separation, and a record's reference
table lists its literals' blob addresses beside the records it references: a
literal whose bytes are another record's serialization would make that record
look referenced. With none, no blob address is a record's. -/
@[expose] def blobRecordCollision (ixe : Ixon.Env) : Option Address :=
  ixe.blobs.toList.findSome? fun (a, _) => if ixe.consts.contains a then some a else none

/-- A stored record, if it has a recursor member (`Ix.Kernel.Reader.recursorMembers`). -/
@[expose] def recursorRecord (e : Address × Ixon.LazyConstant) : Option (Address × Ixon.Constant) :=
  match e.2.get? with
  | some c => if (Ix.Kernel.Reader.recursorMembers c).isEmpty then none else some (e.1, c)
  | none => none

/-- Whether the uncached decoder's first TagN can introduce a record with a
recursor member: a block (`FLAG_MUTS`) or a standalone recursor (`FLAG`, `CONST_RECR`). -/
@[expose] def recursorRecordHeader (buf : ByteArray) (off : Nat) : Bool :=
  match (Ixon.getTagN 4).run { idx := off, bytes := buf } with
  | .ok tag _ =>
    tag.flag == Ixon.Constant.FLAG_MUTS ||
      (tag.flag == Ixon.Constant.FLAG && tag.value == Ixon.ConstantInfo.CONST_RECR)
  | .error _ _ => false

/-- The same record as `recursorRecord`, with a header filter before decoding an
uncached record (`ProjectionRead.recursor_fast_eq`, on every input). -/
@[expose] def recursorRecordFast (e : Address × Ixon.LazyConstant) : Option (Address × Ixon.Constant) :=
  match e.2.cache with
  | some _ => recursorRecord e
  | none =>
    if recursorRecordHeader e.2.buf e.2.off then recursorRecord e else none

/-- The stored records with a recursor member
(`Ix.Kernel.Reader.recursorMembers`), in `ixe.consts`' order: each candidate
record decoded once, on tasks (`parMap`), after the header filter skips
non-recursor singletons and projections. The recursor index
(`Ix.Kernel.Reader.buildIndex`) reads nothing of the other records in its scan,
so over these it is the artifact's index (`Ix.Cert.recursorIndex_eq`). -/
@[expose] def storedRecursorRecords (ixe : Ixon.Env) : Array (Address × Ixon.Constant) :=
  (parMap recursorRecordFast ixe.consts.toArray).filterMap id

/-- The block of the record stored at `a`: a projection's block, otherwise
`a` itself (`Ix.Cert.ClosureLayout.blockAt`), read without the record's
expressions (`storedRefs`). -/
@[expose] def recordBlock (ixe : Ixon.Env) (a : Address) : Address :=
  match storedRefs ixe a with
  | some (_, owner) => owner
  | none => a

/-- Whether the uncached decoder's first TagN can introduce a projection record
(`cPrj`, `rPrj`, `iPrj`, or `dPrj`). -/
@[expose] def projectionRecordHeader (buf : ByteArray) (off : Nat) : Bool :=
  match (Ixon.getTagN 4).run { idx := off, bytes := buf } with
  | .ok tag _ =>
    tag.flag == Ixon.Constant.FLAG &&
      (tag.value == 4 || tag.value == 5 || tag.value == 6 || tag.value == 7)
  | .error _ _ => false

/-- `recordBlock` with a header filter that returns `a` without scanning a
non-projection record's expressions (`recordBlockFast_eq`). -/
@[expose] def recordBlockFast (ixe : Ixon.Env) (a : Address) : Address :=
  match ixe.consts.get? a with
  | some lc =>
    match lc.cache with
    | some _ => recordBlock ixe a
    | none =>
      match projectionRecordHeader lc.buf lc.off with
      | true => recordBlock ixe a
      | false => a
  | none => a

private theorem bind_ok {α β : Type} {action : Ixon.GetM α} {next : α → Ixon.GetM β}
    {start finish : Ixon.GetState} {out : β} (h : (action >>= next) start = .ok out finish) :
    ∃ middle state, action start = .ok middle state ∧ next middle state = .ok out finish := by
  change EStateM.bind action next start = _ at h
  cases ran : action start with
  | error e state => simp [EStateM.bind, ran] at h
  | ok middle state => exact ⟨middle, state, rfl, by simpa [EStateM.bind, ran] using h⟩

private theorem skipInfo_some_header {start finish : Ixon.GetState} {b : Address}
    (h : RecordRefs.skipInfo start = .ok (some b) finish) :
    projectionRecordHeader start.bytes start.idx = true := by
  unfold RecordRefs.skipInfo at h
  obtain ⟨tag, state, ht, h⟩ := bind_ok h
  have hinfo :
      tag.flag = Ixon.Constant.FLAG ∧
        (tag.value = 4 ∨ tag.value = 5 ∨ tag.value = 6 ∨ tag.value = 7) := by
    split at h
    · obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h
    · split at h
      · rename_i flag
        refine ⟨beq_iff_eq.mp flag, ?_⟩
        by_cases v0 : tag.value = 0
        · simp only [v0] at h; obtain ⟨_, _, _, h⟩ := bind_ok h; cases h
        by_cases v1 : tag.value = 1
        · simp only [v1] at h; obtain ⟨_, _, _, h⟩ := bind_ok h; cases h
        by_cases v2 : tag.value = 2
        · simp only [v2] at h; obtain ⟨_, _, _, h⟩ := bind_ok h; cases h
        by_cases v3 : tag.value = 3
        · simp only [v3] at h; obtain ⟨_, _, _, h⟩ := bind_ok h; cases h
        by_cases v4 : tag.value = 4
        · exact Or.inl v4
        by_cases v5 : tag.value = 5
        · exact Or.inr (Or.inl v5)
        by_cases v6 : tag.value = 6
        · exact Or.inr (Or.inr (Or.inl v6))
        by_cases v7 : tag.value = 7
        · exact Or.inr (Or.inr (Or.inr v7))
        · simp only at h
          cases h
      · cases h
  rcases hinfo with ⟨hf, hv | hv | hv | hv⟩ <;>
    simp [projectionRecordHeader, EStateM.run, ht, hf, hv]

private theorem getRefs_some_header {buf : ByteArray} {off maxUnivNodes : Nat}
    {refs : Array Address} {b : Address} {finish : Ixon.GetState}
    (h : (RecordRefs.getRefs maxUnivNodes).run { idx := off, bytes := buf } = .ok (refs, some b) finish) :
    projectionRecordHeader buf off = true := by
  unfold RecordRefs.getRefs EStateM.run at h
  obtain ⟨block, state, hinfo, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  exact skipInfo_some_header hinfo

theorem recordBlockFast_eq (ixe : Ixon.Env) (a : Address) :
    recordBlockFast ixe a = recordBlock ixe a := by
  unfold recordBlockFast
  cases hget : ixe.consts.get? a with
  | none =>
    unfold recordBlock storedRefs
    rw [hget]
    rfl
  | some lc =>
    dsimp only
    cases hcache : lc.cache with
    | some c => rfl
    | none =>
      dsimp only
      cases hhdr : projectionRecordHeader lc.buf lc.off with
      | true => rfl
      | false =>
        dsimp only
        unfold recordBlock storedRefs RecordRefs.lazyRefs
        rw [hget]
        dsimp only [Option.bind]
        rw [hcache]
        dsimp only
        cases hrefs : RecordRefs.refsAt lc.buf lc.off lc.len with
        | none => rfl
        | some rb =>
          rcases rb with ⟨refs, block⟩
          cases block with
          | none => rfl
          | some b =>
            unfold RecordRefs.refsAt at hrefs
            split at hrefs
            · cases hrun : (RecordRefs.getRefs Ixon.loadMaxUnivNodes).run { idx := lc.off, bytes := lc.buf } with
              | error _ _ => simp [hrun] at hrefs
              | ok r s =>
                simp only [hrun] at hrefs
                split at hrefs
                · simp only [Option.some.injEq] at hrefs
                  subst r
                  rw [getRefs_some_header hrun] at hhdr
                  cases hhdr
                · cases hrefs
            · cases hrefs

/-- A name's published record and that record's block
(`Ix.Cert.ClosureLayout.nameRecords`). -/
@[expose] def publishedRecords (ixe : Ixon.Env) (n : Ix.Name) : List Address :=
  match ixe.named.get? n with
  | some named => [named.addr, recordBlock ixe named.addr]
  | none => []

/-- The first inductive of the family of an input inductive, constructor or
recursor: its `all[0]`, its inductive's, or its `all[0]`'s; `none` for any other
name. -/
@[expose] def familyFirst? (env : Ix.Environment) (x : Ix.Name) : Option Ix.Name :=
  match env.consts.get? x with
  | some (.inductInfo iv) => iv.all[0]?
  | some (.ctorInfo cv) =>
    match env.consts.get? cv.induct with
    | some (.inductInfo iv) => iv.all[0]?
    | _ => none
  | some (.recInfo rv) =>
    match rv.all[0]? with
    | some i =>
      match env.consts.get? i with
      | some (.inductInfo iv) => iv.all[0]?
      | _ => none
    | none => none
  | _ => none

/-- Whether the input name `rn` is a recursor of the family whose first
inductive is `first`, published at the record `blk` or at a projection of it. -/
@[expose] def familyRecursorAt (env : Ix.Environment) (ixe : Ixon.Env) (first rn : Ix.Name)
    (blk : Address) : Bool :=
  match env.consts.get? rn with
  | some (.recInfo rv) => decide (rv.all[0]? = some first) && decide (blk ∈ publishedRecords ixe rn)
  | _ => false

/-- `familyRecursors`' step at the input constant `n`: a recursor is filed under
its family's first inductive's name hash. -/
@[expose] def familyRecursorsStep (m : Std.HashMap Address (Array Ix.Name)) (n : Ix.Name)
    (ci : Ix.ConstantInfo) : Std.HashMap Address (Array Ix.Name) :=
  match ci with
  | .recInfo rv =>
    match rv.all[0]? with
    | some first => m.insert first.getHash ((m.getD first.getHash #[]).push n)
    | none => m
  | _ => m

/-- The input recursors, by the name hash of their family's first inductive:
the candidates `unownedRecursor` tries for a family. Each candidate is checked
in full (`familyRecursorAt`), so the table only narrows the search. -/
@[expose] def familyRecursors (env : Ix.Environment) : Std.HashMap Address (Array Ix.Name) :=
  env.consts.fold (init := {}) familyRecursorsStep

/-- Whether a recursor of the family whose first inductive is `first` is published
at the record `blk` or at a projection of it (`cands`, `familyRecursors`, gives the
candidates). -/
@[expose] def familyOwns (env : Ix.Environment) (ixe : Ixon.Env)
    (cands : Std.HashMap Address (Array Ix.Name)) (first : Ix.Name) (blk : Address) : Bool :=
  (cands.getD first.getHash #[]).any fun rn => familyRecursorAt env ixe first rn blk

/-- For the published name `x` (its entry `named`), if it is an input name and
its record's block has recursors in the index `idx`: the block and `x`, with no
recursor if `x` has no family (`familyFirst?`), otherwise with the first of the
block's recursors that is not a published recursor of `x`'s family
(`familyOwns`), if any. -/
@[expose] def unownedRecursorOf (env : Ix.Environment) (ixe : Ixon.Env)
    (idx : Ix.Kernel.Reader.RecIndex) (cands : Std.HashMap Address (Array Ix.Name))
    (x : Ix.Name) (named : Ixon.Named) :
    Option (Address × Ix.Name × Option (Ix.Kernel.ConstRef Address)) :=
  if env.consts.contains x then
    match idx.blocks[recordBlock ixe named.addr]? with
    | some shape =>
      match familyFirst? env x with
      | some first =>
        (shape.recs.find? fun r => !familyOwns env ixe cands first r.block).map fun r =>
          (recordBlock ixe named.addr, x, some r)
      | none => some (recordBlock ixe named.addr, x, none)
    | none => none
  else none

/-- An inductive block the recursor index (`Ix.Kernel.Reader.buildIndex`) attaches
recursors to and an input name published in that block (at the block or a
projection of it) that has no family, or with a recursor attached there that is
not a published recursor of the name's family: the first met, if any. The index files a recursor under the
block its type's first motive carrier names and keeps the first per motive in
store order, so a recursor record of another family whose type eliminates a
block's motive could take the place of the block's own. Published input names
are read on tasks (`parMap`). With none, every input name published in a block
the index attaches recursors to has a family (it is an inductive, constructor or
recursor), and every recursor the index attaches there is a published recursor
of that family (`Ix.Cert.RecursorsOwned`). -/
@[expose] def unownedRecursor (env : Ix.Environment) (ixe : Ixon.Env) :
    Option (Address × Ix.Name × Option (Ix.Kernel.ConstRef Address)) :=
  let idx := Ix.Kernel.Reader.buildIndex (storedRecord ixe) (storedRecursorRecords ixe)
  let cands := familyRecursors env
  (parMap (fun (e : Ix.Name × Ixon.Named) => unownedRecursorOf env ixe idx cands e.1 e.2)
    ixe.named.toList.toArray).findSome? id

/-- `unownedRecursorOf` using `recordBlockFast` (`unownedRecursorOfFast_eq`). -/
@[expose] def unownedRecursorOfFast (env : Ix.Environment) (ixe : Ixon.Env)
    (idx : Ix.Kernel.Reader.RecIndex) (cands : Std.HashMap Address (Array Ix.Name))
    (x : Ix.Name) (named : Ixon.Named) :
    Option (Address × Ix.Name × Option (Ix.Kernel.ConstRef Address)) :=
  if env.consts.contains x then
    let blk := recordBlockFast ixe named.addr
    match idx.blocks[blk]? with
    | some shape =>
      match familyFirst? env x with
      | some first =>
        (shape.recs.find? fun r => !familyOwns env ixe cands first r.block).map fun r =>
          (blk, x, some r)
      | none => some (blk, x, none)
    | none => none
  else none

theorem unownedRecursorOfFast_eq (env : Ix.Environment) (ixe : Ixon.Env)
    (idx : Ix.Kernel.Reader.RecIndex) (cands : Std.HashMap Address (Array Ix.Name))
    (x : Ix.Name) (named : Ixon.Named) :
    unownedRecursorOfFast env ixe idx cands x named =
      unownedRecursorOf env ixe idx cands x named := by
  simp only [unownedRecursorOfFast, unownedRecursorOf, recordBlockFast_eq]

/-- `unownedRecursor` over precomputed `storedRecursorRecords ixe`. -/
@[expose] def unownedRecursorWith (env : Ix.Environment) (ixe : Ixon.Env)
    (recs : Array (Address × Ixon.Constant))
    (cands : Std.HashMap Address (Array Ix.Name) := familyRecursors env)
    (namedArr : Array (Ix.Name × Ixon.Named) := ixe.named.toList.toArray) :
    Option (Address × Ix.Name × Option (Ix.Kernel.ConstRef Address)) :=
  let idx := Ix.Kernel.Reader.buildIndex (storedRecord ixe) recs
  (parMap (fun (e : Ix.Name × Ixon.Named) => unownedRecursorOfFast env ixe idx cands e.1 e.2)
    namedArr).findSome? id

theorem unownedRecursorWith_eq (env : Ix.Environment) (ixe : Ixon.Env) :
    unownedRecursorWith env ixe (storedRecursorRecords ixe) (familyRecursors env) =
      unownedRecursor env ixe := by
  simp only [unownedRecursorWith, unownedRecursor, unownedRecursorOfFast_eq]

/-- The kind of the specification of the role `r` (`(Ix.Kernel.Role.spec r).kind`,
`Ix.Cert.roleKind_eq`), without building the specification's expressions. -/
@[expose] def roleKind : Ix.Kernel.Role → Ix.Kernel.SpecKind
  | .nat | .natZero | .natSucc | .natRec | .eq | .eqRefl | .eqRec | .punit | .punitUnit | .punitRec
  | .empty | .emptyRec | .false | .falseRec | .quot | .quotMk | .quotLift | .quotInd | .quotSound
  | .iff | .iffIntro | .iffRec | .nonempty | .nonemptyIntro | .nonemptyRec => .block
  | .natPred | .natAdd | .natSub | .natMul | .natPow | .natBeq | .natBle | .natDiv | .natMod
  | .natGcd | .natLand | .natLor | .natXor | .natShiftLeft | .natShiftRight => .ops
  | .propext | .choice | .sorryAx | .trustCompiler | .ofReduceBool | .ofReduceNat => .axiom
  | .decidableDecide | .natDecEq | .natDecLe | .natDecLt | .intNegOfNat | .intSubNatNat | .intNeg
  | .intAdd | .intSub | .intMul | .intNatAbs | .intEdiv | .intEmod | .intPow | .bitVecToNat
  | .bitVecUlt | .stringDecEq | .stringToByteArray | .listAppend | .stringAppend | .ifThenElse
  | .intDecEq | .intDecLe | .intDecLt | .intBmod | .intBdiv | .charUtf8Size | .stringUtf8ByteSize
  | .stringBack => .eqns
  | _ => .anchor

/-- Whether the record `c` has the kind the specification of the role `r` asks
of the record stored at its bound address: a standalone definition for a `Nat`
operation (an `ops` specification), an axiom for an axiom role (`propext`,
`Classical.choice` and the inert `sorryAx`, `Lean.trustCompiler`,
`Lean.ofReduceBool`, `Lean.ofReduceNat`); any kind for every other role. -/
@[expose] def roleRecordKindOk (r : Ix.Kernel.Role) (c : Ixon.Constant) : Bool :=
  match roleKind r, c.info with
  | .ops, .defn d => decide (d.kind = .defn)
  | .ops, _ => false
  | .axiom, .axio _ => true
  | .axiom, _ => false
  | _, _ => true

/-- The bound entries of the default role table's binding section, decoded
canonically (`Ix.Kernel.Reader.defaultTable`'s decoding, without its
well-formedness check, which builds the roles' specifications); none if it
does not decode. -/
@[expose] def roleTableBound : Array (Ix.Kernel.Role × Address) :=
  ((Ix.Kernel.Reader.defaultTableBytes.toOption.bind Ix.Kernel.RoleTable.ofBytes).map
    (·.bound)).getD #[]

/-- The addresses of the bound entries `bound`. -/
@[expose] def roleAddrs (bound : Array (Ix.Kernel.Role × Address)) : Std.HashSet Address :=
  Std.HashSet.ofList (bound.toList.map (·.2))

/-- The first role of the bound entries `bound` bound to the address `p` whose
specification asks another kind of record than `c` (`roleRecordKindOk`), if any.
Every entry is read, so whichever entry a lookup of the role finds is covered. -/
@[expose] def roleRecordKindAt (bound : Array (Ix.Kernel.Role × Address)) (p : Address)
    (c : Ixon.Constant) : Option Ix.Kernel.Role :=
  (bound.toList.find? fun e => e.2 == p && !roleRecordKindOk e.1 c).map (·.1)

/-- A stored record at an address the default role table binds
(`roleTableBound`) whose kind is not the one a role bound there asks
(`roleRecordKindAt`), with that role, the first met, if any. Only records at
bound addresses are decoded. An address the artifact stores nothing at, and a
table that does not decode, are unconstrained. With none, the stored record at
a bound `Nat` operation's address is a standalone definition and at a bound
axiom role's address an axiom (`Ix.Cert.RoleRecordKinds`). -/
@[expose] def roleRecordKind (ixe : Ixon.Env) : Option (Ix.Kernel.Role × Address) :=
  let bound := roleTableBound
  let addrs := roleAddrs bound
  ixe.consts.toList.findSome? fun (p, lc) =>
    if addrs.contains p then
      match lc.get? with
      | some c => (roleRecordKindAt bound p c).map fun r => (r, p)
      | none => none
    else none

/-- `roleRecordKind` over precomputed `ixe.consts.toList`. -/
@[expose] def roleRecordKindWith (ixe : Ixon.Env)
    (constsList : List (Address × Ixon.LazyConstant) := ixe.consts.toList) :
    Option (Ix.Kernel.Role × Address) :=
  let bound := roleTableBound
  let addrs := roleAddrs bound
  constsList.findSome? fun (p, lc) =>
    if addrs.contains p then
      match lc.get? with
      | some c => (roleRecordKindAt bound p c).map fun r => (r, p)
      | none => none
    else none

/-- The roles a literal is checked against: the `Nat` basis and the string support
(the roles of `Ix.Kernel.Reader.strLitSupportNames`). -/
@[expose] def literalSupportRoles : List Ix.Kernel.Role :=
  [.nat, .natZero, .natSucc, .string, .stringOfList, .list, .listNil, .listCons, .char, .charOfNat]

/-- The Lean name of a literal-support role, as `Ix.RoleEvidence.toLeanName` spells the
role's key (`Ix.Cert.literalRoleName_eq`), written out so that the check does not evaluate
the kernel's name keys. -/
@[expose] def literalLeanName : Ix.Kernel.Role → Lean.Name
  | .nat => `Nat
  | .natZero => `Nat.zero
  | .natSucc => `Nat.succ
  | .string => `String
  | .stringOfList => `String.ofList
  | .list => `List
  | .listNil => `List.nil
  | .listCons => `List.cons
  | .char => `Char
  | .charOfNat => `Char.ofNat
  | _ => .anonymous

/-- The input name of a literal-support role. -/
@[expose] def literalRoleIxName (s : Ix.Kernel.Role) : Ix.Name :=
  Ix.Name.fromLeanName (literalLeanName s)

/-- The roles a `Nat` literal is checked against: the `Nat` basis (the roles of
`Ix.Kernel.Reader.natLitSupportNames`). -/
@[expose] def natLiteralRoles : List Ix.Kernel.Role :=
  [.nat, .natZero, .natSucc]

/-- Whether some stored record holds a `Nat` literal, and whether some holds a `String`
literal (`Ix.Kernel.Reader.literalKinds` of each stored record, decoded on tasks). -/
@[expose] def storedLiteralKinds (ixe : Ixon.Env) : Bool × Bool :=
  let kinds := parMap (fun (e : Address × Ixon.LazyConstant) =>
    match e.2.get? with
    | some c => Ix.Kernel.Reader.literalKinds c
    | none => (false, false)) ixe.consts.toArray
  (kinds.any (·.1), kinds.any (·.2))

/-- The roles the stored records' literals are checked against: the string support when
some stored record holds a `String` literal, otherwise the `Nat` basis when some holds a
`Nat` literal, otherwise none. -/
@[expose] def storedLiteralRoles (ixe : Ixon.Env) : List Ix.Kernel.Role :=
  let kinds := storedLiteralKinds ixe
  if kinds.2 then literalSupportRoles else if kinds.1 then natLiteralRoles else []

/-- A literal-support role of the default role table (`roleTableBound`) that a stored
record's literal is checked against (`storedLiteralRoles`), at whose address the artifact
stores a record while the role's name (`literalRoleIxName`) is not an input constant
published at that address, with that address, the first met, if any. The stored records'
literals are read only when some bound literal-support role is stored unnamed. With none,
a literal's support role stored in the artifact is its name's
(`Ix.Cert.LiteralRolesNamed`). -/
@[expose] def literalRoleUnnamed (env : Ix.Environment) (ixe : Ixon.Env) :
    Option (Ix.Kernel.Role × Address) :=
  let unnamed := roleTableBound.toList.filter fun (s, b) =>
    literalSupportRoles.contains s && ixe.consts.contains b &&
      !(env.consts.contains (literalRoleIxName s) &&
        (ixe.named.get? (literalRoleIxName s)).map (·.addr) == some b)
  if unnamed.isEmpty then none
  else
    let roles := storedLiteralRoles ixe
    unnamed.find? fun (s, _) => roles.contains s

/-! ## Inductive input shapes

The compiler copies an inductive family's declarations as Lean gives them, and
reads only some of what it copies. The certified reading of a family
(quotient Source) and the reading of its compiled records (the Ixon reader)
agree only on inputs of the shapes Lean produces; these checks refuse every
other input. Real inputs pass all of them, and none changes a compiled byte. -/

/-- The first constructor name of an input inductive that is stored as a constructor declaring
another index than its position in the inductive's list, if any. The compiler stores the
declared index in the block and addresses the constructor by its position, so they must agree
for its projection to resolve. -/
@[expose] def misplacedConstructor (env : Ix.Environment) : Option Ix.Name :=
  env.consts.toList.findSome? fun (_, ci) =>
    match ci with
    | .inductInfo iv =>
      (iv.ctors.toList.zipIdx.find? fun (c, j) =>
        match env.consts.get? c with
        | some (.ctorInfo cv) => cv.cidx != j
        | _ => false).map (·.1)
    | _ => none

/-- Whether two arrays of names are equal, name by name structurally
(`Ix.Name.beqRaw`, through `Ix.LeanIngress.TableName`'s lawful `==`). -/
@[expose] def namesEq (a b : Array Ix.Name) : Bool :=
  @BEq.beq (Array Ix.LeanIngress.TableName) _ a b

@[expose, inline] def namesEqFast (a b : Array Ix.Name) : Bool :=
  withPtrEq a b (fun _ => namesEq a b) (fun same => by subst b; exact BEq.rfl)

@[simp] private theorem namesEqFast_eq (a b : Array Ix.Name) :
    namesEqFast a b = namesEq a b := rfl

/-- The level parameters of the first input recursor met for each family's first inductive
(its `all[0]`, compared structurally). -/
@[expose] def recursorLevelParams (env : Ix.Environment) :
    Std.HashMap Ix.LeanIngress.TableName (Array Ix.Name) :=
  env.consts.fold (init := {}) fun m _ ci =>
    match ci with
    | .recInfo rv =>
      match rv.all[0]? with
      | some first => if m.contains first then m else m.insert first rv.cnst.levelParams
      | none => m
    | _ => m

/-- Whether the recursor `rv` has as many level parameters as its family's first inductive
`first`, or one more (a large eliminator's); any count when `first` is not an input
inductive. -/
@[expose] def recursorLevelCountOk (env : Ix.Environment) (first : Ix.Name) (rv : Ix.RecursorVal) : Bool :=
  match env.consts.get? first with
  | some (.inductInfo iv) =>
    rv.cnst.levelParams.size == iv.cnst.levelParams.size ||
      rv.cnst.levelParams.size == iv.cnst.levelParams.size + 1
  | _ => true

/-- The first input name whose level parameters are not its family's, if any: a member an
input inductive lists, or a constructor it lists, without the inductive's names, or a
recursor without the names of the first recursor met with its `all[0]`
(`recursorLevelParams`), or with neither its family's count nor one more
(`recursorLevelCountOk`). The compiler compiles a constructor's type under its inductive's
level parameters, while quotient Source numbers each constant by its own. -/
@[expose] def strayLevelParams (env : Ix.Environment) : Option Ix.Name :=
  let recLps := recursorLevelParams env
  env.consts.toList.findSome? fun (n, ci) =>
    match ci with
    | .inductInfo iv =>
      match iv.all.find? (fun m =>
          match env.consts.get? m with
          | some (.inductInfo iv') => !namesEq iv'.cnst.levelParams iv.cnst.levelParams
          | _ => false) with
      | some m => some m
      | none =>
        iv.ctors.find? fun c =>
          match env.consts.get? c with
          | some (.ctorInfo cv) => !namesEq cv.cnst.levelParams iv.cnst.levelParams
          | _ => false
    | .recInfo rv =>
      match rv.all[0]? with
      | some first =>
        if (recLps[(first : Ix.LeanIngress.TableName)]?).any (namesEq · rv.cnst.levelParams) &&
            recursorLevelCountOk env first rv then none
        else some n
      | none => none
    | _ => none

/-- The names an input constant lists as members of its family: an inductive's `all` and
constructors, a constructor's inductive, a recursor's `all` and its rules' constructors. -/
@[expose] def familyNamesOf : Ix.ConstantInfo → List Ix.Name
  | .inductInfo v => v.all.toList ++ v.ctors.toList
  | .ctorInfo c => [c.induct]
  | .recInfo r => r.all.toList ++ r.rules.toList.map (·.ctor)
  | _ => []

/-- An input name and a name its family lists (`familyNamesOf`) that is not an input
constant's own name, spelled exactly, the first met, if any. `Ix.Name`'s `==` compares
stored hashes only, so a name stored nowhere that carries another's hash would otherwise be
looked up as that other name; with none, every family name is an input key exactly
(`Ix.Cert.FamilyNamesStored`, with `misnamedInput`). -/
@[expose] def unstoredFamilyName (env : Ix.Environment) : Option (Ix.Name × Ix.Name) :=
  env.consts.toList.findSome? fun (n, ci) =>
    ((familyNamesOf ci).find? fun a =>
      !(env.consts.get? a).any fun ci' => Ix.nameCompareExact ci'.getCnst.name a == .eq).map (n, ·)

/-- The names of the family whose Lean block is `block`: the names it lists, then the
constructors of each inductive it lists. -/
@[expose] def familyNames (env : Ix.Environment) (block : Array Ix.Name) : Array Ix.Name :=
  block ++ block.flatMap fun n =>
    match env.consts.get? n with
    | some (.inductInfo iv) => iv.ctors
    | _ => #[]

/-- Whether the compile block `all` holds exactly the names `names` (by `==`). -/
@[expose] def sameNames (all : Ix.Set Ix.Name) (names : Array Ix.Name) : Bool :=
  let set : Ix.Set Ix.Name := Std.HashSet.ofList names.toList
  all.toList.all set.contains && names.all all.contains

/-- Whether an inductive family's motive positions fit the compiled records' 64-bit
fields: its members and auxiliary motives number fewer than `2 ^ 63`. -/
@[expose] def familySized (iv : Ix.InductiveVal) : Bool :=
  decide (iv.all.size + iv.numNested < 2 ^ 63)

/-- Whether the compile block `all` is the family of its member `y`: exactly the types and
constructors of `y`'s family when `y` is an inductive or a constructor of an input inductive;
exactly the input recursors with `y`'s `all[0]` (`recs`, `familyRecursors`, by the name's
hash) when `y` is a recursor whose `all[0]` is an input inductive with `y`'s `all`, of a
family that is `familySized`. Any other member passes. -/
@[expose] def familyBlockOk (env : Ix.Environment) (recs : Std.HashMap Address (Array Ix.Name))
    (all : Ix.Set Ix.Name) (y : Ix.Name) : Bool :=
  match env.consts.get? y with
  | some (.inductInfo iv) => sameNames all (familyNames env iv.all)
  | some (.ctorInfo cv) =>
    match env.consts.get? cv.induct with
    | some (.inductInfo iv) => sameNames all (familyNames env iv.all)
    | _ => false
  | some (.recInfo rv) =>
    match rv.all[0]? with
    | some first =>
      match env.consts.get? first with
      | some (.inductInfo iv) =>
        namesEq rv.all iv.all && familySized iv &&
        (all.toList.all fun x =>
          match env.consts.get? x with
          | some (.recInfo rx) => rx.all[0]?.any (Ix.Name.beqRaw · first)
          | _ => false) &&
        (recs.getD first.getHash #[]).all all.contains
      | _ => false
    | none => false
  | _ => true

/-- A block of the condensation `blocks` (its representative) and a member of it whose family
it is not exactly (`familyBlockOk`), the first met, if any. The compile compiles each block
of its condensation as one unit; with none, a block holding a family member holds exactly
that family's types and constructors, or exactly its recursors
(`Ix.Cert.FamilyBlocks`). -/
@[expose] def strayFamilyMember (env : Ix.Environment) (blocks : Ix.CondensedBlocks) :
    Option (Ix.Name × Ix.Name) :=
  let recs := familyRecursors env
  blocks.blocks.toList.findSome? fun (rep, all) =>
    (all.toList.find? fun y => !familyBlockOk env recs all y).map (rep, ·)

/-- The inductive members of a block's members, with their positions
(`Ix.CompileCert.ReaderIndex.inductives`). -/
@[expose] def inductiveMembers (members : Array Ixon.MutConst) : Array (Nat × Ixon.Inductive) :=
  members.zipIdx.filterMap fun | (.indc ind, index) => some (index, ind) | _ => none

/-- The positions of `owner`'s members among the first `count` carriers
(`Ix.CompileCert.ReaderIndex.orderFor`). -/
@[expose] def motiveOrder (carriers : Array (Ix.Kernel.ConstRef Address)) (owner : Address) (count : Nat) :
    Array Nat :=
  (carriers.extract 0 count).filterMap fun
    | .member block index => if block == owner then some index else none
    | .ctor .. => none

/-- Whether `order` orders the block's inductive members, starting at `firstIndex`
(`Ix.CompileCert.ReaderIndex.orderValid`). -/
@[expose] def motiveOrderValid (firstIndex : Nat) (indcs : Array (Nat × Ixon.Inductive)) (order : Array Nat) :
    Bool :=
  order.size == indcs.size && order[0]? == some firstIndex &&
    order.all (fun index => indcs.any (·.1 == index)) && order.toList.eraseDups.length == indcs.size

/-- **The analysis the recursor index files a recursor member by**, when it files it
(`Ix.CompileCert.ReaderIndex.candidate`, before its one-recursor-per-motive test): its block
and motive, its motives' carriers, its major premise's carrier. -/
@[expose] def recursorAnalysis? (store : Ix.Kernel.Reader.Store) (owner : Address) (c : Ixon.Constant)
    (r : Ixon.Recursor) :
    Option (Address × Nat × Array (Ix.Kernel.ConstRef Address) × Ix.Kernel.ConstRef Address) := do
  let (motive, carriers, major) ← Ix.Kernel.Reader.analyseRecursor store owner c r
  let .member block firstIndex ← carriers[0]? | none
  let blockRecord ← store block
  let .muts members := blockRecord.info | none
  let indcs := inductiveMembers members
  let _ ← indcs[0]?
  guard (motiveOrderValid firstIndex indcs (motiveOrder carriers block indcs.size))
  pure (block, motive, carriers, major)

/-- The slot a recursor member is filed at: its block and motive. -/
@[expose] def recursorSlot? (store : Ix.Kernel.Reader.Store) (owner : Address) (c : Ixon.Constant)
    (r : Ixon.Recursor) : Option (Address × Nat) :=
  (recursorAnalysis? store owner c r).map fun (b, m, _, _) => (b, m)

/-- The motive an input recursor's name gives it in its family's block, in
`Ix.LeanIngress.blockRecursors`' order: `T.rec` for the `i`-th member `T` of `first.all`;
`first.rec_{j+1}` for `j < first.numNested` at `first.all.size + j`. -/
@[expose] def namedMotive? (first : Ix.InductiveVal) (n : Ix.Name) : Option Nat :=
  (first.all.toList.findIdx? fun T => Ix.LeanIngress.isStrName T "rec" n).orElse fun _ =>
    ((List.range first.numNested).find? fun j =>
      Ix.LeanIngress.isStrName first.cnst.name s!"rec_{j + 1}" n).map (first.all.size + ·)

/-- The record member a published name sits at: a recursor projection's block member, or a
lone recursor's member 0. -/
@[expose] def publishedRecursor? (ixe : Ixon.Env) (n : Ix.Name) : Option (Address × Nat) := do
  let named ← ixe.named.get? n
  let c ← storedRecord ixe named.addr
  match c.info with
  | .rPrj q => pure (q.block, q.idx.toNat)
  | .recr _ => pure (named.addr, 0)
  | _ => none

/-- What the recursor shape check found. -/
inductive RecursorShapeError where
  /-- a stored recursor member the recursor index would not file -/
  | unanalysed (owner : Address) (member : Nat)
  /-- two stored recursor members on one slot -/
  | clash (block : Address) (motive : Nat)
  /-- a published input recursor whose name gives no motive in its family -/
  | unnamed (n : Ix.Name)
  /-- a published input recursor not filed at its family's block and named motive, with
  the block's members as its first carriers -/
  | misfiled (n : Ix.Name)
  /-- a published input recursor whose major premise's constructors are not its rules' -/
  | major (n : Ix.Name)

/-- The text of a recursor shape refusal. -/
@[expose] def RecursorShapeError.message : RecursorShapeError → String
  | .unanalysed o j => s!"the recursor at member {j} of the record {o} does not have the shape \
      the recursor index files by"
  | .clash b m => s!"two stored recursor records fall on motive {m} of the inductive block at {b}"
  | .unnamed n => s!"the input recursor {n.pretty} is named neither T.rec for a member T of its \
      family nor rec_j for an auxiliary motive j of it"
  | .misfiled n => s!"the input recursor {n.pretty} is not filed at its family's block and the \
      motive its name gives it, with the block's members as its first carriers"
  | .major n => s!"the major premise of the input recursor {n.pretty} is not an inductive whose \
      constructors, in order, are its rules' constructors"

/-- Each stored recursor member, by its record and position, with its slot
(`recursorSlot?`), analysed on tasks (`parMap`). -/
@[expose] def recursorSlots (ixe : Ixon.Env) : List ((Address × Nat) × Option (Address × Nat)) :=
  (parMap (fun (e : Address × Ixon.Constant) =>
    (Ix.Kernel.Reader.recursorMembers e.2).toList.map fun (j, r) =>
      ((e.1, j), recursorSlot? (storedRecord ixe) e.1 e.2 r))
    (storedRecursorRecords ixe)).toList.flatten

/-- A stored recursor member that is not filed, or a slot two stored recursor members are
filed at, the first met, if any. Every filed member's first slot is recorded, then each
member is compared with its slot's. -/
@[expose] def recursorSlotError (ixe : Ixon.Env) : Option RecursorShapeError :=
  let slots := recursorSlots ixe
  match slots.find? (·.2.isNone) with
  | some ((o, j), _) => some (.unanalysed o j)
  | none =>
    let filed := slots.filterMap fun (k, s) => s.map (·, k)
    let first : Std.HashMap (Address × Nat) (Address × Nat) := filed.foldl (init := {}) fun m (s, k) =>
      if m.contains s then m else m.insert s k
    filed.findSome? fun (s, k) => if decide (first[s]? = some k) then none else some (.clash s.1 s.2)

/-- Whether the recursor's rules' constructors are, in order, the constructors of the
inductive at member `mi` of the block `mb`: each published where it resolves to its
position. -/
@[expose] def rulesAt (ixe : Ixon.Env) (rv : Ix.RecursorVal) (mb : Address) (mi : Nat) : Bool :=
  (List.finRange rv.rules.size).all fun k =>
    match ixe.named.get? rv.rules[k].ctor with
    | some cn => Ix.Kernel.Reader.resolve (storedRecord ixe) cn.addr == some (.ctor mb mi k.val)
    | none => false

/-- The published input recursor `n` (`rv`), when it is not filed by its name: at its
family's block, at the motive its name gives it (`namedMotive?`), its first carriers the
block's members in order, its major premise an inductive whose constructors, in order, are
where its rules' constructors are published. An unpublished name passes. -/
@[expose] def recursorNameError (env : Ix.Environment) (ixe : Ixon.Env) (n : Ix.Name)
    (rv : Ix.RecursorVal) : Option RecursorShapeError :=
  if (ixe.named.get? n).isNone then none else
  match rv.all[0]? with
  | none => some (.unnamed n)
  | some first =>
    match env.consts.get? first with
    | some (.inductInfo fv) =>
      match namedMotive? fv n with
      | none => some (.unnamed n)
      | some m =>
        match ixe.named.get? first, publishedRecursor? ixe n with
        | some fnamed, some (owner, j) =>
          match storedRecord ixe owner with
          | none => some (.misfiled n)
          | some c =>
            match (Ix.Kernel.Reader.recursorMembers c).find? (·.1 == j) with
            | none => some (.misfiled n)
            | some (_, r) =>
              match recursorAnalysis? (storedRecord ixe) owner c r with
              | none => some (.unanalysed owner j)
              | some (b, m', carriers, major) =>
                if b == recordBlock ixe fnamed.addr && m' == m &&
                    (List.range fv.all.size).all (fun i => carriers[i]? == some (.member b i)) then
                  match major with
                  | .ctor .. => some (.major n)
                  | .member mb mi =>
                    match Ix.Kernel.Reader.inductiveAt (storedRecord ixe) (.member mb mi) with
                    | none => some (.major n)
                    | some ind =>
                      if ind.ctors.size == rv.rules.size && rulesAt ixe rv mb mi then none
                      else some (.major n)
                else some (.misfiled n)
        | _, _ => some (.misfiled n)
    | _ => some (.unnamed n)

/-- **Recursors have the shapes Lean gives them**: a stored recursor member that the
recursor index would not file, or two filed at one slot (`recursorSlotError`); otherwise a
published input recursor not filed by its name (`recursorNameError`, input constants read on
tasks), the first met, if any. With none, every stored recursor member is filed at a slot of
its own (`Ix.Cert.RecursorSlotsUnique`) and every published input family recursor at its
family's block and named motive, with its rules' constructors its major premise's
(`Ix.Cert.RecursorShapes`). The index files a recursor by its type, which the compiler
copies; quotient Source reads it by its name. -/
@[expose] def recursorShapeError (env : Ix.Environment) (ixe : Ixon.Env) : Option RecursorShapeError :=
  match recursorSlotError ixe with
  | some e => some e
  | none =>
    (parMap (fun (e : Ix.Name × Ix.ConstantInfo) =>
      match e.2 with
      | .recInfo rv => recursorNameError env ixe e.1 rv
      | _ => none) env.consts.toArray).findSome? id

/-- `recursorSlots` over precomputed `storedRecursorRecords ixe`. -/
@[expose] def recursorSlotsWith (ixe : Ixon.Env)
    (recs : Array (Address × Ixon.Constant)) : List ((Address × Nat) × Option (Address × Nat)) :=
  (parMap (fun (e : Address × Ixon.Constant) =>
    (Ix.Kernel.Reader.recursorMembers e.2).toList.map fun (j, r) =>
      ((e.1, j), recursorSlot? (storedRecord ixe) e.1 e.2 r))
    recs).toList.flatten

/-- `recursorSlotError` over precomputed `storedRecursorRecords ixe`. -/
@[expose] def recursorSlotErrorWith (ixe : Ixon.Env)
    (recs : Array (Address × Ixon.Constant)) : Option RecursorShapeError :=
  let slots := recursorSlotsWith ixe recs
  match slots.find? (·.2.isNone) with
  | some ((o, j), _) => some (.unanalysed o j)
  | none =>
    let filed := slots.filterMap fun (k, s) => s.map (·, k)
    let first : Std.HashMap (Address × Nat) (Address × Nat) := filed.foldl (init := {}) fun m (s, k) =>
      if m.contains s then m else m.insert s k
    filed.findSome? fun (s, k) => if decide (first[s]? = some k) then none else some (.clash s.1 s.2)

/-- `recursorShapeError` over precomputed `storedRecursorRecords ixe`. -/
@[expose] def recursorShapeErrorWith (env : Ix.Environment) (ixe : Ixon.Env)
    (recs : Array (Address × Ixon.Constant))
    (constsArr : Array (Ix.Name × Ix.ConstantInfo) := env.consts.toArray) : Option RecursorShapeError :=
  match recursorSlotErrorWith ixe recs with
  | some e => some e
  | none =>
    (parMap (fun (e : Ix.Name × Ix.ConstantInfo) =>
      match e.2 with
      | .recInfo rv => recursorNameError env ixe e.1 rv
      | _ => none) constsArr).findSome? id

/-- A stored record's definition projection: the member it projects (its block's
address and its index) and the record's address. -/
@[expose] def definitionProjection (e : Address × Ixon.LazyConstant) : Option ((Address × Nat) × Address) :=
  match e.2.get? with
  | some c =>
    match c.info with
    | .dPrj p => some ((p.block, p.idx.toNat), e.1)
    | _ => none
  | none => none

/-- Whether the uncached decoder's first TagN can introduce a definition
projection. This reads the same buffer and offset as `LazyConstant.get?`,
without imposing a window-length check that the decoder itself does not run. -/
@[expose] def definitionProjectionHeader (buf : ByteArray) (off : Nat) : Bool :=
  match (Ixon.getTagN 4).run { idx := off, bytes := buf } with
  | .ok tag _ => tag.flag == Ixon.Constant.FLAG && tag.value == Ixon.ConstantInfo.CONST_DPRJ
  | .error _ _ => false

/-- The same projection as `definitionProjection`, with a header filter before
decoding an uncached record (`ProjectionRead.fast_eq`, on every input). A
cached constant takes precedence over its bytes, as in `LazyConstant.get?`.
Only a possible definition projection needs its complete payload decoded. -/
@[expose] def definitionProjectionFast (e : Address × Ixon.LazyConstant) :
    Option ((Address × Nat) × Address) :=
  match e.2.cache with
  | some _ => definitionProjection e
  | none =>
    if definitionProjectionHeader e.2.buf e.2.off then definitionProjection e else none

/-- A member two stored definition projection records project, if any: its
block's address and its index. The reader takes a definition block member's
hint at its projection record (`Ix.Cert.hintsOf`), so with none the record it
reads the hint at is the member's one projection record
(`Ix.Cert.CtxAgree.hintsOf_projection`'s premise). Every record's first
projection of a member is filed, then each record is compared with its member's
filed one. The cheap header filter skips non-projections, and each candidate
is decoded once before the two passes over projection pairs. -/
@[expose] def projectionCollision (ixe : Ixon.Env) : Option (Address × Nat) :=
  let entries := ixe.consts.toList.filterMap definitionProjectionFast
  let first : Std.HashMap (Address × Nat) Address := entries.foldl (init := {}) fun m (r, a) =>
    if m.contains r then m else m.insert r a
  entries.findSome? fun (r, a) => if decide (first[r]? = some a) then none else some r

/-- Whether stored bytes open with the TagN header of a block record
(`Ixon.Constant.FLAG_MUTS`). Only the first TagN is read. -/
@[expose] def blockHeader (bytes : ByteArray) : Bool :=
  match (Ixon.getTagN 4).run { idx := 0, bytes } with
  | .ok tag _ => tag.flag == Ixon.Constant.FLAG_MUTS
  | .error _ _ => false

/-- The first published input name whose address holds no stored record, or a
block record (`blockHeader`), if any. The reader keys an address only through a
record that resolves to a reference, a singleton or a projection
(`Ix.Kernel.Reader.resolveSource`), never through a block, so a published input
name at such an address would read as no constant. A `Muts` entry's name is not
an input name. -/
@[expose] def unreadablePublished (env : Ix.Environment) (ixe : Ixon.Env) : Option Ix.Name :=
  ixe.named.toList.findSome? fun (n, named) =>
    if env.consts.contains n then
      match ixe.consts.get? named.addr with
      | some lc => if blockHeader lc.rawBytes then some n else none
      | none => some n
    else none

/-- The first published input definition, theorem or opaque whose address has no reducibility
hint in the artifact (`Ixon.Env.anonHints`), if any. The reader takes a definition's hint from
`anonHints` at its address (`Ix.Cert.hintsOf`), as quotient Source does (`fiberHintsMap`), so a
definition without one would be read at no hint. The compile records every definition's hint,
so a real artifact has one at every published definition's address. -/
@[expose] def unhintedDefinition (env : Ix.Environment) (ixe : Ixon.Env) : Option Ix.Name :=
  ixe.named.toList.findSome? fun (n, named) =>
    match env.consts.get? n with
    | some (.defnInfo _) | some (.thmInfo _) | some (.opaqueInfo _) =>
      if ixe.anonHints.contains named.addr then none else some n
    | _ => none

/-- `compileReport`'s twenty-one checks on a compile's result, each an error on
any inconsistency. **Coverage:** every input constant is published or listed
as failed, exactly one of the two. **Authenticity:** every record and blob is
stored at the admission hash of its bytes. **Acyclic references:** no stored
record is on a reference cycle (`referenceCycle`), so the records have an
order in which none precedes a record it references. **Distinct name
hashes:** no two different names among the input's constants and the
published names share a stored hash (`nameHashCollision`). **`Muts` entries
agree with the blocks:** each name a `Muts` entry lists in class `i` is
published at member `i`'s projection of its block (`mutsMismatch`).
**Resolved names are published where they resolve:** each name of the
driver's final resolution map (`cenv.nameToAddr`) is published at the address it resolves
to (`resolutionMismatch`). **Published input names are resolved:** each
published input name is in the resolution map (`unresolvedPublished`). **Input constants carry their names:** each input
constant's own name is spelled as the name it is stored under
(`misnamedInput`). **Input constructors belong to their inductive:** each
constructor an input inductive lists is stored as a constructor of it
(`strayConstructor`). **One projection record per definition member:**
no two stored definition projection records project one member
(`projectionCollision`). **Published input names are readable:** each
published input name's address holds a stored record that is not a block
(`unreadablePublished`). **Blobs and records apart:** no address holds both a
stored blob and a stored record (`blobRecordCollision`). **Indexed recursors
belong to their block's family:** every input name published in an inductive
block the recursor index attaches recursors to has a family, and each of those
recursors is a published recursor of it (`unownedRecursor`). **Bound roles'
records have their kinds:** under the default role table, the stored record at a
bound `Nat` operation's address is a standalone definition, and at a bound axiom
role's address an axiom (`roleRecordKind`). **Literal-support roles are named:**
under the default role table, a role a stored record's literal is checked against
(the `Nat` basis, and the string support for a `String` literal) whose address the
artifact stores a record at is an input constant published at that address
(`literalRoleUnnamed`). **Inductive inputs have Lean's shapes:** every name an
input family lists is an input constant's own name (`unstoredFamilyName`); every input
inductive's `j`-th constructor declares index `j` (`misplacedConstructor`); a
family's members, constructors and recursors share its level-parameter names, a
recursor's of its family's count or one more (`strayLevelParams`); every block of the condensation `blocks` (by default the
compile's, `compileBlocks`) that holds a family member is exactly one family's
types and constructors, or exactly its recursors (`strayFamilyMember`); and every
stored recursor member is filed by the recursor index at a slot of its own, every
published input recursor at the slot its name gives it (`recursorShapeError`). **Published
definitions have hints:** every published input definition, theorem or opaque has a reducibility
hint at its address (`unhintedDefinition`). -/
@[expose] def checkReport (env : Ix.Environment)
    (cenv : Ix.CompileM.CompileEnv) (out : Ixon.Env × Failures)
    (blocks : Ix.CondensedBlocks := compileBlocks env) : Except String Unit :=
  match uncovered env out.1 out.2, unauthentic out.1 with
  | [], [] =>
    match referenceCycle out.1 with
    | none =>
      match nameHashCollision env out.1 with
      | none =>
        match mutsMismatch out.1 with
        | none =>
          match resolutionMismatch cenv.nameToAddr out.1 with
          | none =>
            match unresolvedPublished env cenv.nameToAddr out.1 with
            | none =>
              match misnamedInput env with
              | none =>
                match strayConstructor env with
                | none =>
                  match projectionCollision out.1 with
                  | none =>
                    match unreadablePublished env out.1 with
                    | none =>
                      match blobRecordCollision out.1 with
                      | none =>
                        match unownedRecursor env out.1, roleRecordKind out.1,
                            literalRoleUnnamed env out.1 with
                        | none, none, none =>
                          match unstoredFamilyName env, misplacedConstructor env, strayLevelParams env,
                              strayFamilyMember env blocks, recursorShapeError env out.1 with
                          | none, none, none, none, none =>
                            match unhintedDefinition env out.1 with
                            | none => .ok ()
                            | some n =>
                              .error s!"compileReport: hint check failed: the published definition \
                                {n.pretty} has no reducibility hint at its address"
                          | some (n, a), _, _, _, _ =>
                            .error s!"compileReport: inductive input check failed: the input constant \
                              {n.pretty} lists {a.pretty} in its family, which is not an input \
                              constant's own name"
                          | none, some c, _, _, _ =>
                            .error s!"compileReport: inductive input check failed: the constructor \
                              {c.pretty} of an input inductive declares another index than its position \
                              in the inductive's constructors"
                          | none, none, some x, _, _ =>
                            .error s!"compileReport: inductive input check failed: {x.pretty} does not \
                              have the level parameters of its family (for a recursor: its family's \
                              recursors' list, of its family's count or one more)"
                          | none, none, none, some (_, y), _ =>
                            .error s!"compileReport: inductive input check failed: the compile block of \
                              {y.pretty} is not exactly its family's types and constructors, or its \
                              family's recursors, or the family has 2^63 members and auxiliary motives \
                              or more"
                          | none, none, none, none, some e =>
                            .error s!"compileReport: inductive input check failed: {e.message}"
                        | none, none, some (s, b) =>
                          .error s!"compileReport: literal-role check failed: the artifact stores \
                            a record at {b}, the default role table's address of the literal-support \
                            role {repr s}, which a stored record's literal is checked against, but \
                            {(literalRoleIxName s).pretty} is not an input constant published there"
                        | none, some (r, p), _ =>
                          .error s!"compileReport: role check failed: the record stored at {p}, \
                            the default role table's address of the role {repr r}, is not of its \
                            specification's kind (a standalone definition for a Nat operation, \
                            an axiom for an axiom role)"
                        | some (b, x, none), _, _ =>
                          .error s!"compileReport: recursor check failed: the input name \
                            {x.pretty}, published in the inductive block at {b} that the recursor \
                            index attaches recursors to, is not an inductive, constructor or \
                            recursor of a family"
                        | some (b, x, some r), _, _ =>
                          let pos := match r with
                            | .member _ j => j
                            | .ctor _ i _ => i
                          .error s!"compileReport: recursor check failed: the recursor at member \
                            {pos} of the record {r.block}, indexed under the inductive block at {b}, \
                            is not a published recursor of the family of {x.pretty}, published in \
                            that block"
                      | some a =>
                        .error s!"compileReport: blob check failed: the address {a} holds both \
                          a stored blob and a stored record"
                    | some n =>
                      .error s!"compileReport: readability check failed: the input name \
                        {n.pretty} is published at an address that holds no stored record, \
                        or a block record"
                  | some (b, i) =>
                    .error s!"compileReport: projection check failed: member {i} of the block at \
                      {b} has more than one stored definition projection record"
                | some c =>
                  .error s!"compileReport: constructor check failed: the name {c.pretty}, a \
                    constructor of an input inductive, is not stored as a constructor of it"
              | some n =>
                .error s!"compileReport: name invariant failed: the input constant stored \
                  under {n.pretty} carries another name"
            | some n =>
              .error s!"compileReport: publication check failed: the input name {n.pretty} \
                is published but not resolved"
          | some (n, a, published) =>
            let found := match published with
              | some b => s!"published at {b}"
              | none => "not published"
            .error s!"compileReport: resolution check failed: {n.pretty} resolves to {a} but is {found}"
        | some (entry, i, h) =>
          .error s!"compileReport: Muts check failed: the entry {entry.pretty} lists the name \
            hash {h} in class {i}, which is not published at that member's projection of its block"
      | some (a, b) =>
        .error s!"compileReport: name check failed: {a.pretty} and {b.pretty} are different \
          names with one name hash"
    | some cycle =>
      .error s!"compileReport: reference check failed: {cycle.length} stored record(s) on a \
        reference cycle; first: {cycle.take 5}"
  | n :: rest, _ =>
    .error s!"compileReport: coverage check failed: {rest.length + 1} input constant(s) are \
      published and listed as failed, or neither; first: {n.pretty} \
      ({if out.2.failed n then "published and failed" else "neither published nor failed"})"
  | [], a :: rest =>
    .error s!"compileReport: authenticity check failed: {rest.length + 1} record(s) or \
      blob(s) are not stored at the admission hash of their bytes; first: {a}"

/-! ### `checkReport` on tasks

`checkReport`'s checks are independent. The compiled code of `checkReport` is
`checkReportPar` (`checkReport_eq_par`, a `csimp` lemma proved by `rfl`): every
check is started as a task first, and the results are then read in
`checkReport`'s order, so a refusal is the first failing check's, as before.
The checks are passed to `checkReportOf`, which is not inlined, so that all of
them are started before the first result is read. -/

/-- `checkReport`'s checks, each a task. -/
structure CheckTasks where
  uncovered : Task (List Ix.Name)
  unauthentic : Task (List Address)
  referenceCycle : Task (Option (List Address))
  nameHashCollision : Task (Option (Ix.Name × Ix.Name))
  mutsMismatch : Task (Option (Ix.Name × Nat × Address))
  resolutionMismatch : Task (Option (Ix.Name × Address × Option Address))
  unresolvedPublished : Task (Option Ix.Name)
  misnamedInput : Task (Option Ix.Name)
  strayConstructor : Task (Option Ix.Name)
  projectionCollision : Task (Option (Address × Nat))
  unreadablePublished : Task (Option Ix.Name)
  blobRecordCollision : Task (Option Address)
  unownedRecursor : Task (Option (Address × Ix.Name × Option (Ix.Kernel.ConstRef Address)))
  roleRecordKind : Task (Option (Ix.Kernel.Role × Address))
  literalRoleUnnamed : Task (Option (Ix.Kernel.Role × Address))
  unstoredFamilyName : Task (Option (Ix.Name × Ix.Name))
  misplacedConstructor : Task (Option Ix.Name)
  strayLevelParams : Task (Option Ix.Name)
  strayFamilyMember : Task (Option (Ix.Name × Ix.Name))
  recursorShapeError : Task (Option RecursorShapeError)
  unhintedDefinition : Task (Option Ix.Name)

/-- `checkReport`'s verdict, read from its checks' tasks in `checkReport`'s order. -/
@[noinline, expose] def checkReportOf (out : Ixon.Env × Failures) (ts : CheckTasks) :
    Except String Unit :=
  match ts.uncovered.get, ts.unauthentic.get with
  | [], [] =>
    match ts.referenceCycle.get with
    | none =>
      match ts.nameHashCollision.get with
      | none =>
        match ts.mutsMismatch.get with
        | none =>
          match ts.resolutionMismatch.get with
          | none =>
            match ts.unresolvedPublished.get with
            | none =>
              match ts.misnamedInput.get with
              | none =>
                match ts.strayConstructor.get with
                | none =>
                  match ts.projectionCollision.get with
                  | none =>
                    match ts.unreadablePublished.get with
                    | none =>
                      match ts.blobRecordCollision.get with
                      | none =>
                        match ts.unownedRecursor.get, ts.roleRecordKind.get,
                            ts.literalRoleUnnamed.get with
                        | none, none, none =>
                          match ts.unstoredFamilyName.get, ts.misplacedConstructor.get, ts.strayLevelParams.get,
                              ts.strayFamilyMember.get, ts.recursorShapeError.get with
                          | none, none, none, none, none =>
                            match ts.unhintedDefinition.get with
                            | none => .ok ()
                            | some n =>
                              .error s!"compileReport: hint check failed: the published definition \
                                {n.pretty} has no reducibility hint at its address"
                          | some (n, a), _, _, _, _ =>
                            .error s!"compileReport: inductive input check failed: the input constant \
                              {n.pretty} lists {a.pretty} in its family, which is not an input \
                              constant's own name"
                          | none, some c, _, _, _ =>
                            .error s!"compileReport: inductive input check failed: the constructor \
                              {c.pretty} of an input inductive declares another index than its position \
                              in the inductive's constructors"
                          | none, none, some x, _, _ =>
                            .error s!"compileReport: inductive input check failed: {x.pretty} does not \
                              have the level parameters of its family (for a recursor: its family's \
                              recursors' list, of its family's count or one more)"
                          | none, none, none, some (_, y), _ =>
                            .error s!"compileReport: inductive input check failed: the compile block of \
                              {y.pretty} is not exactly its family's types and constructors, or its \
                              family's recursors, or the family has 2^63 members and auxiliary motives \
                              or more"
                          | none, none, none, none, some e =>
                            .error s!"compileReport: inductive input check failed: {e.message}"
                        | none, none, some (s, b) =>
                          .error s!"compileReport: literal-role check failed: the artifact stores \
                            a record at {b}, the default role table's address of the literal-support \
                            role {repr s}, which a stored record's literal is checked against, but \
                            {(literalRoleIxName s).pretty} is not an input constant published there"
                        | none, some (r, p), _ =>
                          .error s!"compileReport: role check failed: the record stored at {p}, \
                            the default role table's address of the role {repr r}, is not of its \
                            specification's kind (a standalone definition for a Nat operation, \
                            an axiom for an axiom role)"
                        | some (b, x, none), _, _ =>
                          .error s!"compileReport: recursor check failed: the input name \
                            {x.pretty}, published in the inductive block at {b} that the recursor \
                            index attaches recursors to, is not an inductive, constructor or \
                            recursor of a family"
                        | some (b, x, some r), _, _ =>
                          let pos := match r with
                            | .member _ j => j
                            | .ctor _ i _ => i
                          .error s!"compileReport: recursor check failed: the recursor at member \
                            {pos} of the record {r.block}, indexed under the inductive block at {b}, \
                            is not a published recursor of the family of {x.pretty}, published in \
                            that block"
                      | some a =>
                        .error s!"compileReport: blob check failed: the address {a} holds both \
                          a stored blob and a stored record"
                    | some n =>
                      .error s!"compileReport: readability check failed: the input name \
                        {n.pretty} is published at an address that holds no stored record, \
                        or a block record"
                  | some (b, i) =>
                    .error s!"compileReport: projection check failed: member {i} of the block at \
                      {b} has more than one stored definition projection record"
                | some c =>
                  .error s!"compileReport: constructor check failed: the name {c.pretty}, a \
                    constructor of an input inductive, is not stored as a constructor of it"
              | some n =>
                .error s!"compileReport: name invariant failed: the input constant stored \
                  under {n.pretty} carries another name"
            | some n =>
              .error s!"compileReport: publication check failed: the input name {n.pretty} \
                is published but not resolved"
          | some (n, a, published) =>
            let found := match published with
              | some b => s!"published at {b}"
              | none => "not published"
            .error s!"compileReport: resolution check failed: {n.pretty} resolves to {a} but is {found}"
        | some (entry, i, h) =>
          .error s!"compileReport: Muts check failed: the entry {entry.pretty} lists the name \
            hash {h} in class {i}, which is not published at that member's projection of its block"
      | some (a, b) =>
        .error s!"compileReport: name check failed: {a.pretty} and {b.pretty} are different \
          names with one name hash"
    | some cycle =>
      .error s!"compileReport: reference check failed: {cycle.length} stored record(s) on a \
        reference cycle; first: {cycle.take 5}"
  | n :: rest, _ =>
    .error s!"compileReport: coverage check failed: {rest.length + 1} input constant(s) are \
      published and listed as failed, or neither; first: {n.pretty} \
      ({if out.2.failed n then "published and failed" else "neither published nor failed"})"
  | [], a :: rest =>
    .error s!"compileReport: authenticity check failed: {rest.length + 1} record(s) or \
      blob(s) are not stored at the admission hash of their bytes; first: {a}"


/-- `uncovered` computed on tasks (`parMap`). -/
@[expose] def uncoveredPar (env : Ix.Environment) (ixe : Ixon.Env) (failures : Failures)
    (keysArr : Array Ix.Name := env.consts.keys.toArray) :
    List Ix.Name :=
  ((parMap (fun n => if ixe.named.contains n == failures.failed n then some n else none)
    keysArr).filterMap id).toList

private theorem filterMap_if_eq {α : Type} (p : α → Bool) (l : List α) :
    (l.filterMap fun a => if p a then some a else none) = l.filter p := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases p hd <;> simp [ih]

theorem uncoveredPar_eq (env : Ix.Environment) (ixe : Ixon.Env) (failures : Failures) :
    uncoveredPar env ixe failures = uncovered env ixe failures := by
  simp only [uncoveredPar, uncovered, parMap, Ix.Compile.Parallel.map_eq,
    Array.toList_filterMap, Array.toList_map, List.filterMap_map, Function.id_comp]
  exact filterMap_if_eq (fun n => ixe.named.contains n == failures.failed n) env.consts.keys

/-- `unauthentic` computed on tasks (`parMap`). -/
@[expose] def unauthenticPar (ixe : Ixon.Env)
    (constsArr : Array (Address × Ixon.LazyConstant) := ixe.consts.toList.toArray)
    (blobsArr : Array (Address × ByteArray) := ixe.blobs.toList.toArray) : List Address :=
  ((parMap (fun (a, lc) => if a != Address.admissionHash lc.rawBytes then some a else none)
    constsArr).filterMap id).toList ++
  ((parMap (fun (a, bytes) => if a != Address.admissionHash bytes then some a else none)
    blobsArr).filterMap id).toList

private theorem filterMap_fst_eq {α β : Type} (p : α → β → Bool) (l : List (α × β)) :
    (l.filterMap fun (a, b) => if p a b then some a else none) =
      (l.filter fun (a, b) => p a b).map (·.1) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    simp only [List.filterMap_cons, List.filter_cons]
    cases p a b <;> simp [ih]

theorem unauthenticPar_eq (ixe : Ixon.Env) : unauthenticPar ixe = unauthentic ixe := by
  simp only [unauthenticPar, unauthentic, parMap, Ix.Compile.Parallel.map_eq,
    Array.toList_filterMap, Array.toList_map, List.filterMap_map, Function.id_comp]
  congr 1
  · exact filterMap_fst_eq (fun a lc => a != Address.admissionHash lc.rawBytes) ixe.consts.toList
  · exact filterMap_fst_eq (fun a bytes => a != Address.admissionHash bytes) ixe.blobs.toList

/-- `xs.toList.findSome? f` computed on tasks (`parMap`) over `xs`. -/
@[expose] def parFindSomeArr? {α β : Type} (f : α → Option β) (xs : Array α) : Option β :=
  ((parMap f xs).toList).findSome? id

/-- `l.findSome? f` computed on tasks (`parMap`) over `l.toArray`. -/
@[expose] def parFindSome? {α β : Type} (f : α → Option β) (l : List α) : Option β :=
  parFindSomeArr? f l.toArray

private theorem list_findSome?_map_id {α β : Type} (f : α → Option β) (l : List α) :
    (l.map f).findSome? id = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.findSome?_cons, id_eq]
    cases f hd <;> simp [ih]

theorem parFindSome?_eq {α β : Type} (f : α → Option β) (l : List α) :
    parFindSome? f l = l.findSome? f := by
  simp only [parFindSome?, parFindSomeArr?, parMap, Ix.Compile.Parallel.map_eq,
    Array.toList_map, list_findSome?_map_id]

theorem parFindSomeArr?_toArray {α β : Type} (f : α → Option β) (l : List α) :
    parFindSomeArr? f l.toArray = l.findSome? f :=
  parFindSome?_eq f l

/-- Collect only the member name hashes referenced by `.muts` entries (~1% of `namedArr`). -/
@[expose] def mutsNeededHashes (namedArr : Array (Ix.Name × Ixon.Named)) : Std.HashSet Address :=
  namedArr.foldl (init := {}) fun s (_, named) =>
    match named.constMeta.info with
    | .muts all _ => all.foldl (fun s cls => cls.foldl (fun s h => s.insert h) s) s
    | _ => s

/-- `mutsMismatch` computed on tasks (`parFindSomeArr?`), indexing only the hashes
queried by `.muts` entries instead of the entire `ixe.named` table. -/
@[expose] def mutsMismatchPar (ixe : Ixon.Env)
    (namedArr : Array (Ix.Name × Ixon.Named) := ixe.named.toList.toArray) :
    Option (Ix.Name × Nat × Address) :=
  let needed := mutsNeededHashes namedArr
  if needed.isEmpty then none
  else
    let byHash : Std.HashMap Address Ix.Name :=
      ixe.named.fold (init := Std.HashMap.emptyWithCapacity needed.size) fun m n _ =>
        if needed.contains n.getHash then m.insert n.getHash n else m
    parFindSomeArr? (fun (entry, named) =>
      match named.constMeta.info with
      | .muts all _ =>
        all.toList.zipIdx.findSome? fun (cls, i) =>
          (cls.toList.find? fun h => !publishedAtMember ixe byHash named.addr i h).map fun h => (entry, i, h)
      | _ => none) namedArr

private theorem byHash_filtered_foldl_get? (needed : Std.HashSet Address)
    (l : List (Ix.Name × Ixon.Named))
    (m₁ m₂ : Std.HashMap Address Ix.Name) (k : Address) (hk : needed.contains k = true)
    (hm : m₁.get? k = m₂.get? k) :
    (l.foldl (fun (m : Std.HashMap Address Ix.Name) p =>
      if needed.contains p.1.getHash then m.insert p.1.getHash p.1 else m) m₁).get? k =
    (l.foldl (fun (m : Std.HashMap Address Ix.Name) p => m.insert p.1.getHash p.1) m₂).get? k := by
  induction l generalizing m₁ m₂ with
  | nil => exact hm
  | cons p l ih =>
    simp only [List.foldl_cons]
    refine ih _ _ ?_
    by_cases hp : needed.contains p.1.getHash = true
    · simp only [hp, ↓reduceIte, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hm ⊢
      split <;> simp_all
    · have hne : (p.1.getHash == k) = false := by
        cases hbeq : (p.1.getHash == k) with
        | false => rfl
        | true =>
          have heq : p.1.getHash = k := beq_iff_eq.mp hbeq
          rw [heq] at hp
          exact absurd hk hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?,
        Std.HashMap.getElem?_insert, hne] at hm ⊢
      exact hm

private theorem foldl_insert_contains_mono (xs : List Address) (s : Std.HashSet Address)
    (h : Address) (hs : s.contains h = true) :
    (xs.foldl (fun (s : Std.HashSet Address) x => s.insert x) s).contains h = true := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    simp [Std.HashSet.contains_insert, hs]

private theorem foldl_insert_mem_contains (xs : List Address) (s : Std.HashSet Address)
    (h : Address) (hm : h ∈ xs) :
    (xs.foldl (fun (s : Std.HashSet Address) x => s.insert x) s).contains h = true := by
  induction xs generalizing s with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact foldl_insert_contains_mono xs (s.insert h) h (by simp [Std.HashSet.contains_insert])
    · exact ih (s.insert x) hm'

private theorem foldl_cls_contains_mono (clss : List (Array Address)) (s : Std.HashSet Address)
    (h : Address) (hs : s.contains h = true) :
    (clss.foldl (fun s (cls : Array Address) => cls.foldl (fun s x => s.insert x) s) s).contains h = true := by
  induction clss generalizing s with
  | nil => exact hs
  | cons cls clss ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    rw [← Array.foldl_toList]
    exact foldl_insert_contains_mono cls.toList s h hs

private theorem foldl_cls_mem_contains (clss : List (Array Address)) (s : Std.HashSet Address)
    (cls : Array Address) (h : Address) (hcls : cls ∈ clss) (hm : h ∈ cls.toList) :
    (clss.foldl (fun s (cls : Array Address) => cls.foldl (fun s x => s.insert x) s) s).contains h = true := by
  induction clss generalizing s with
  | nil => cases hcls
  | cons c clss ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hcls with rfl | hcls'
    · refine foldl_cls_contains_mono clss _ h ?_
      rw [← Array.foldl_toList]
      exact foldl_insert_mem_contains cls.toList s h hm
    · exact ih _ hcls'

private theorem foldl_named_contains_mono (l : List (Ix.Name × Ixon.Named)) (s : Std.HashSet Address)
    (h : Address) (hs : s.contains h = true) :
    (l.foldl (fun s (p : Ix.Name × Ixon.Named) =>
      match p.2.constMeta.info with
      | .muts all _ => all.foldl (fun s cls => cls.foldl (fun s x => s.insert x) s) s
      | _ => s) s).contains h = true := by
  induction l generalizing s with
  | nil => exact hs
  | cons p l ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    cases p.2.constMeta.info with
    | muts all _ =>
      dsimp only
      rw [← Array.foldl_toList]
      exact foldl_cls_contains_mono all.toList s h hs
    | _ => exact hs

private theorem mem_mutsNeededHashes {l : List (Ix.Name × Ixon.Named)}
    {entry : Ix.Name} {named : Ixon.Named} {all : Array (Array Address)}
    {aux : Option Ixon.AuxLayout} {cls : Array Address} {h : Address}
    (hp : (entry, named) ∈ l) (hi : named.constMeta.info = .muts all aux)
    (hcls : cls ∈ all.toList) (hh : h ∈ cls.toList) :
    (mutsNeededHashes l.toArray).contains h = true := by
  unfold mutsNeededHashes
  rw [← Array.foldl_toList]
  have hto : l.toArray.toList = l := rfl
  rw [hto]
  clear hto
  generalize ({} : Std.HashSet Address) = s
  induction l generalizing s with
  | nil => cases hp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [hi]
      refine foldl_named_contains_mono l _ h ?_
      rw [← Array.foldl_toList]
      exact foldl_cls_mem_contains all.toList s cls h hcls hh
    · exact ih hp' _

private theorem list_find?_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons, h a (List.mem_cons_self ..)]
    cases q a
    · exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    · rfl

private theorem list_findSome?_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons, h a (List.mem_cons_self ..)]
    cases g a
    · exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    · rfl

private theorem mem_of_mem_zipIdx_aux {α : Type} (l : List α) (n : Nat) {a : α} {i : Nat}
    (h : (a, i) ∈ l.zipIdx n) : a ∈ l := by
  induction l generalizing n with
  | nil => simp [List.zipIdx] at h
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (n + 1) h')

private theorem mem_of_mem_zipIdx {α : Type} {l : List α} {a : α} {i : Nat}
    (h : (a, i) ∈ l.zipIdx) : a ∈ l :=
  mem_of_mem_zipIdx_aux l 0 h

theorem mutsMismatchPar_eq (ixe : Ixon.Env) : mutsMismatchPar ixe = mutsMismatch ixe := by
  unfold mutsMismatchPar mutsMismatch
  dsimp only
  cases hempty : (mutsNeededHashes ixe.named.toList.toArray).isEmpty with
  | true =>
    simp only [↓reduceIte]
    symm
    refine List.findSome?_eq_none_iff.mpr fun ⟨entry, named⟩ hp => ?_
    cases hi : named.constMeta.info with
    | muts all aux =>
      refine List.findSome?_eq_none_iff.mpr fun ⟨cls, i⟩ hci => ?_
      have hcls : cls ∈ all.toList := mem_of_mem_zipIdx hci
      have hclsEmpty : cls.toList = [] := by
        cases hcl : cls.toList with
        | nil => rfl
        | cons h _ =>
          have hmem := mem_mutsNeededHashes hp hi hcls (by rw [hcl]; exact List.mem_cons_self ..)
          have hfalse : (mutsNeededHashes ixe.named.toList.toArray).isEmpty = false :=
            Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨h, Std.HashSet.mem_iff_contains.mpr hmem⟩
          rw [hempty] at hfalse
          cases hfalse
      rw [hclsEmpty]; rfl
    | _ => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, parFindSomeArr?_toArray]
    refine list_findSome?_congr_mem fun ⟨entry, named⟩ hp => ?_
    cases hi : named.constMeta.info with
    | muts all aux =>
      refine list_findSome?_congr_mem fun ⟨cls, i⟩ hci => ?_
      have hcls : cls ∈ all.toList := mem_of_mem_zipIdx hci
      congr 1
      refine list_find?_congr_mem fun h hh => ?_
      have hneed : (mutsNeededHashes ixe.named.toList.toArray).contains h = true :=
        mem_mutsNeededHashes hp hi hcls hh
      have hGet := byHash_filtered_foldl_get? (mutsNeededHashes ixe.named.toList.toArray)
        ixe.named.toList
        (Std.HashMap.emptyWithCapacity (mutsNeededHashes ixe.named.toList.toArray).size) {} h hneed
        (by simp [Std.HashMap.get?_eq_getElem?])
      simp only [publishedAtMember, Std.HashMap.fold_eq_foldl_toList]
      rw [hGet]
    | _ => rfl

/-- Pre-sized address-to-index map without allocating `addrs.toList.zipIdx`. -/
@[expose] def buildAddrIndexGo (addrs : Array Address) (i : Nat)
    (acc : Std.HashMap Address Nat) : Std.HashMap Address Nat :=
  if h : i < addrs.size then
    buildAddrIndexGo addrs (i + 1) (acc.insert addrs[i] i)
  else acc
termination_by addrs.size - i

@[expose] def buildAddrIndex (addrs : Array Address) : Std.HashMap Address Nat :=
  buildAddrIndexGo addrs 0 (Std.HashMap.emptyWithCapacity addrs.size)

private theorem buildAddrIndexGo_get? (addrs : Array Address) (i : Nat)
    (m₁ m₂ : Std.HashMap Address Nat) (hm : ∀ k, m₁.get? k = m₂.get? k) :
    ∀ k, (buildAddrIndexGo addrs i m₁).get? k =
      (m₂.insertMany ((addrs.toList.drop i).zipIdx i)).get? k := by
  unfold buildAddrIndexGo
  split
  · next h =>
    have hdrop : addrs.toList.drop i = addrs[i] :: addrs.toList.drop (i + 1) := by
      have hi : i < addrs.toList.length := by simpa using h
      rw [List.drop_eq_getElem_cons hi]
      rfl
    rw [hdrop, List.zipIdx_cons, Std.HashMap.insertMany_cons]
    refine buildAddrIndexGo_get? addrs (i + 1) (m₁.insert addrs[i] i) (m₂.insert addrs[i] i) ?_
    intro k
    have hmk := hm k
    simp only [Std.HashMap.get?_eq_getElem?] at hmk ⊢
    simp only [Std.HashMap.getElem?_insert, hmk]
  · next h =>
    have hge : addrs.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge, List.zipIdx_nil, Std.HashMap.insertMany_nil]
    exact hm
termination_by addrs.size - i

private theorem buildAddrIndex_get? (addrs : Array Address) :
    (buildAddrIndex addrs).get? = (Std.HashMap.ofList addrs.toList.zipIdx).get? := by
  funext k
  unfold buildAddrIndex
  have h := buildAddrIndexGo_get? addrs 0 (Std.HashMap.emptyWithCapacity addrs.size) ∅
    (fun k => by simp [Std.HashMap.get?_eq_getElem?]) k
  rw [Std.HashMap.ofList_eq_insertMany_empty]
  simpa only [List.drop_zero] using h

/-- `recordGraph` reading `ixe.consts.toList` in one pass with a pre-sized address index. -/
@[expose] def recordGraphPar (ixe : Ixon.Env)
    (entries : Array (Address × Ixon.LazyConstant) := ixe.consts.toList.toArray) :
    Array Address × Array (Array Nat) :=
  let addrs := entries.map Prod.fst
  let index : Std.HashMap Address Nat := buildAddrIndex addrs
  let info := recordRefs (entries.map fun (a, lc) => (a, some lc))
  let ownerAt : Address → Option Address := fun r => do
    let j ← index.get? r
    let (_, o) ← (info[j]?).join
    pure o
  let adj := parMap (fun
    | none => #[]
    | some (refs, _) => refs.filterMap fun r => ownerAt r >>= index.get?) info
  (addrs, adj)

theorem recordGraphPar_eq (ixe : Ixon.Env) : recordGraphPar ixe = recordGraph ixe := by
  have hAddrs : ixe.consts.toList.toArray.map Prod.fst = ixe.consts.keys.toArray := by
    rw [List.map_toArray, Std.HashMap.map_fst_toList_eq_keys]
  have hEntries :
      (ixe.consts.toList.toArray.map fun (a, lc) => (a, some lc)) =
        (ixe.consts.keys.toArray.map fun a => (a, ixe.consts.get? a)) := by
    rw [List.map_toArray, List.map_toArray, ← Std.HashMap.map_fst_toList_eq_keys, List.map_map]
    congr 1
    refine List.map_congr_left fun ⟨a, lc⟩ hmem => ?_
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    rw [Std.HashMap.get?_eq_getElem?]
    exact (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem).symm
  simp only [recordGraphPar, recordGraph, hAddrs, hEntries, buildAddrIndex_get?]

/-- `referenceCycle` over `recordGraphPar`. -/
@[expose] def referenceCyclePar (ixe : Ixon.Env)
    (entries : Array (Address × Ixon.LazyConstant) := ixe.consts.toList.toArray) :
    Option (List Address) :=
  let (addrs, adj) := recordGraphPar ixe entries
  let cyclic (c : Array Nat) : Bool :=
    c.size != 1 || c.any fun i => (adj[i]?.getD #[]).contains i
  match Ix.Compile.Canon.condensation adj with
  | none => some []
  | some C => (C.comps.toList.find? cyclic).map fun c => c.toList.filterMap (addrs[·]?)

theorem referenceCyclePar_eq (ixe : Ixon.Env) : referenceCyclePar ixe = referenceCycle ixe := by
  simp only [referenceCyclePar, referenceCycle, recordGraphPar_eq]

/-- `resolutionMismatch` computed on tasks (`parFindSome?`). -/
@[expose] def resolutionMismatchPar (resolved : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
    (ixe : Ixon.Env) : Option (Ix.Name × Address × Option Address) :=
  parFindSome? (fun (n, a) =>
    let published := (ixe.named.get? n).map (·.addr)
    if published = some a then none else some (n, a, published)) resolved.toList

theorem resolutionMismatchPar_eq (resolved : Std.HashMap Ix.Compile.ExactKey.ExactName Address)
    (ixe : Ixon.Env) : resolutionMismatchPar resolved ixe = resolutionMismatch resolved ixe := by
  simp only [resolutionMismatchPar, resolutionMismatch, parFindSome?_eq]

/-- `unresolvedPublished` computed on tasks (`parFindSomeArr?`). -/
@[expose] def unresolvedPublishedPar (env : Ix.Environment)
    (resolved : Std.HashMap Ix.Compile.ExactKey.ExactName Address) (ixe : Ixon.Env)
    (namedArr : Array (Ix.Name × Ixon.Named) := ixe.named.toList.toArray) :
    Option Ix.Name :=
  parFindSomeArr? (fun (n, _) =>
    if env.consts.contains n && !resolved.contains n then some n else none) namedArr

theorem unresolvedPublishedPar_eq (env : Ix.Environment)
    (resolved : Std.HashMap Ix.Compile.ExactKey.ExactName Address) (ixe : Ixon.Env) :
    unresolvedPublishedPar env resolved ixe = unresolvedPublished env resolved ixe := by
  simp only [unresolvedPublishedPar, unresolvedPublished, parFindSomeArr?_toArray]

/-- `misnamedInput` computed on tasks (`parFindSomeArr?`). -/
@[expose] def misnamedInputPar (env : Ix.Environment)
    (constsArr : Array (Ix.Name × Ix.ConstantInfo) := env.consts.toList.toArray) : Option Ix.Name :=
  parFindSomeArr? (fun (n, ci) =>
    if nameCompareExactEqFast ci.getCnst.name n then none else some n) constsArr

theorem misnamedInputPar_eq (env : Ix.Environment) : misnamedInputPar env = misnamedInput env := by
  simp only [misnamedInputPar, misnamedInput, parFindSomeArr?_toArray, nameCompareExactEqFast_eq]
  rfl

/-- `strayConstructor` computed on tasks (`parFindSomeArr?`). -/
@[expose] def strayConstructorPar (env : Ix.Environment)
    (constsArr : Array (Ix.Name × Ix.ConstantInfo) := env.consts.toList.toArray) : Option Ix.Name :=
  parFindSomeArr? (fun (n, ci) =>
    match ci with
    | .inductInfo iv => iv.ctors.toList.find? fun c =>
        match env.consts.get? c with
        | some (.ctorInfo cv) => !(cv.induct == n)
        | _ => true
    | _ => none) constsArr

theorem strayConstructorPar_eq (env : Ix.Environment) :
    strayConstructorPar env = strayConstructor env := by
  simp only [strayConstructorPar, strayConstructor, parFindSomeArr?_toArray]

/-- `projectionCollision` computed on tasks (`parMap`). -/
@[expose] def projectionCollisionPar (ixe : Ixon.Env)
    (constsArr : Array (Address × Ixon.LazyConstant) := ixe.consts.toList.toArray) :
    Option (Address × Nat) :=
  let entries := ((parMap definitionProjectionFast constsArr).filterMap id).toList
  let first : Std.HashMap (Address × Nat) Address := entries.foldl (init := {}) fun m (r, a) =>
    if m.contains r then m else m.insert r a
  entries.findSome? fun (r, a) => if decide (first[r]? = some a) then none else some r

theorem projectionCollisionPar_eq (ixe : Ixon.Env) :
    projectionCollisionPar ixe = projectionCollision ixe := by
  simp only [projectionCollisionPar, projectionCollision, parMap,
    Ix.Compile.Parallel.map_eq, Array.toList_filterMap, Array.toList_map,
    List.filterMap_map, Function.id_comp]

/-- `unreadablePublished` computed on tasks (`parFindSomeArr?`). -/
@[expose] def unreadablePublishedPar (env : Ix.Environment) (ixe : Ixon.Env)
    (namedArr : Array (Ix.Name × Ixon.Named) := ixe.named.toList.toArray) : Option Ix.Name :=
  parFindSomeArr? (fun (n, named) =>
    if env.consts.contains n then
      match ixe.consts.get? named.addr with
      | some lc => if blockHeader lc.rawBytes then some n else none
      | none => some n
    else none) namedArr

theorem unreadablePublishedPar_eq (env : Ix.Environment) (ixe : Ixon.Env) :
    unreadablePublishedPar env ixe = unreadablePublished env ixe := by
  simp only [unreadablePublishedPar, unreadablePublished, parFindSomeArr?_toArray]

/-- `blobRecordCollision` computed on tasks (`parFindSomeArr?`). -/
@[expose] def blobRecordCollisionPar (ixe : Ixon.Env)
    (blobsArr : Array (Address × ByteArray) := ixe.blobs.toList.toArray) : Option Address :=
  parFindSomeArr? (fun (a, _) => if ixe.consts.contains a then some a else none) blobsArr

theorem blobRecordCollisionPar_eq (ixe : Ixon.Env) :
    blobRecordCollisionPar ixe = blobRecordCollision ixe := by
  simp only [blobRecordCollisionPar, blobRecordCollision, parFindSomeArr?_toArray]

/-- `unstoredFamilyName` computed on tasks (`parFindSomeArr?`). -/
@[expose] def unstoredFamilyNamePar (env : Ix.Environment)
    (constsArr : Array (Ix.Name × Ix.ConstantInfo) := env.consts.toList.toArray) :
    Option (Ix.Name × Ix.Name) :=
  parFindSomeArr? (fun (n, ci) =>
    ((familyNamesOf ci).find? fun a =>
      !(env.consts.get? a).any fun ci' => nameCompareExactEqFast ci'.getCnst.name a).map (n, ·))
    constsArr

theorem unstoredFamilyNamePar_eq (env : Ix.Environment) :
    unstoredFamilyNamePar env = unstoredFamilyName env := by
  simp only [unstoredFamilyNamePar, unstoredFamilyName, parFindSomeArr?_toArray, nameCompareExactEqFast_eq]

/-- `misplacedConstructor` computed on tasks (`parFindSomeArr?`). -/
@[expose] def misplacedConstructorPar (env : Ix.Environment)
    (constsArr : Array (Ix.Name × Ix.ConstantInfo) := env.consts.toList.toArray) : Option Ix.Name :=
  parFindSomeArr? (fun (_, ci) =>
    match ci with
    | .inductInfo iv =>
      (iv.ctors.toList.zipIdx.find? fun (c, j) =>
        match env.consts.get? c with
        | some (.ctorInfo cv) => cv.cidx != j
        | _ => false).map (·.1)
    | _ => none) constsArr

theorem misplacedConstructorPar_eq (env : Ix.Environment) :
    misplacedConstructorPar env = misplacedConstructor env := by
  simp only [misplacedConstructorPar, misplacedConstructor, parFindSomeArr?_toArray]

/-- `strayLevelParams` computed on tasks (`parFindSomeArr?`). -/
@[expose] def strayLevelParamsPar (env : Ix.Environment)
    (constsArr : Array (Ix.Name × Ix.ConstantInfo) := env.consts.toList.toArray) : Option Ix.Name :=
  let recLps := recursorLevelParams env
  parFindSomeArr? (fun (n, ci) =>
    match ci with
    | .inductInfo iv =>
      match iv.all.find? (fun m =>
          match env.consts.get? m with
          | some (.inductInfo iv') => !namesEqFast iv'.cnst.levelParams iv.cnst.levelParams
          | _ => false) with
      | some m => some m
      | none =>
        iv.ctors.find? fun c =>
          match env.consts.get? c with
          | some (.ctorInfo cv) => !namesEqFast cv.cnst.levelParams iv.cnst.levelParams
          | _ => false
    | .recInfo rv =>
      match rv.all[0]? with
      | some first =>
        if (recLps[(first : Ix.LeanIngress.TableName)]?).any (namesEqFast · rv.cnst.levelParams) &&
            recursorLevelCountOk env first rv then none
        else some n
      | none => none
    | _ => none) constsArr

theorem strayLevelParamsPar_eq (env : Ix.Environment) :
    strayLevelParamsPar env = strayLevelParams env := by
  simp only [strayLevelParamsPar, strayLevelParams, parFindSomeArr?_toArray, namesEqFast_eq]
  rfl

/-- `strayFamilyMember` computed on tasks (`parFindSome?`) with precomputed `familyRecursors env`. -/
@[expose] def strayFamilyMemberWith (env : Ix.Environment) (blocks : Ix.CondensedBlocks)
    (recs : Std.HashMap Address (Array Ix.Name)) :
    Option (Ix.Name × Ix.Name) :=
  parFindSome? (fun (rep, all) =>
    (all.toList.find? fun y => !familyBlockOk env recs all y).map (rep, ·))
    blocks.blocks.toList

/-- A constructor has exactly the family-block check of its owning input
inductive. Leave all other cases unchanged, including a missing owner. -/
@[expose] def familyBlockSubject (env : Ix.Environment) (y : Ix.Name) : Ix.Name :=
  match env.consts.get? y with
  | some (.ctorInfo cv) =>
    match env.consts.get? cv.induct with
    | some (.inductInfo _) => cv.induct
    | _ => y
  | _ => y

theorem familyBlockSubject_eq (env : Ix.Environment)
    (recs : Std.HashMap Address (Array Ix.Name)) (all : Ix.Set Ix.Name) (y : Ix.Name) :
    familyBlockOk env recs all (familyBlockSubject env y) = familyBlockOk env recs all y := by
  unfold familyBlockSubject
  split
  · next cv hy =>
    split
    · next iv hi => simp only [familyBlockOk, hy, hi]
    · rfl
  · rfl

/-- Answers are indexed by exact source names and carry their defining
equation, so a cache hit never relies on a stored name hash alone. -/
abbrev FamilyBlockCache (env : Ix.Environment)
    (recs : Std.HashMap Address (Array Ix.Name)) (all : Ix.Set Ix.Name) :=
  Std.DHashMap Ix.Compile.ExactKey.ExactName
    (fun y => { answer : Bool // answer = familyBlockOk env recs all y })

/-- Search in the original order while reusing a family's answer for all its
constructors. The returned name is the original failing member, not the cache
key. Only one block's answers are retained at a time. -/
@[expose] def familyBlockFindCached (env : Ix.Environment)
    (recs : Std.HashMap Address (Array Ix.Name)) (all : Ix.Set Ix.Name) :
    (names : List Ix.Name) → FamilyBlockCache env recs all →
    { result : Option Ix.Name // result = names.find? (fun y => !familyBlockOk env recs all y) }
  | [], _ => ⟨none, rfl⟩
  | y :: ys, cache =>
    let key : Ix.Compile.ExactKey.ExactName := familyBlockSubject env y
    let (answer, cache) := match cache.get? key with
      | some answer => (answer, cache)
      | none =>
        let answer := (⟨familyBlockOk env recs all key, rfl⟩ :
          { answer : Bool // answer = familyBlockOk env recs all key })
        (answer, cache.insert key answer)
    have correct : answer.val = familyBlockOk env recs all y :=
      answer.property.trans (familyBlockSubject_eq env recs all y)
    if accepted : answer.val then
      let result := familyBlockFindCached env recs all ys cache
      ⟨result.val, by
        simp only [List.find?_cons, ← correct, accepted, Bool.not_true]
        exact result.property⟩
    else
      ⟨some y, by simp only [List.find?_cons, ← correct, Bool.eq_false_iff.mpr accepted,
        Bool.not_false]⟩

@[expose] def strayFamilyMemberWithCached (env : Ix.Environment) (blocks : Ix.CondensedBlocks)
    (recs : Std.HashMap Address (Array Ix.Name)) : Option (Ix.Name × Ix.Name) :=
  parFindSome? (fun (rep, all) =>
    -- Singleton blocks dominate ordinary inputs and cannot reuse an answer.
    -- Keep their original check without allocating a cache.
    let found := if all.size ≤ 1 then
        all.toList.find? (fun y => !familyBlockOk env recs all y)
      else (familyBlockFindCached env recs all all.toList {}).val
    found.map (rep, ·)) blocks.blocks.toList

@[csimp] theorem strayFamilyMemberWith_eq_cached :
    @strayFamilyMemberWith = @strayFamilyMemberWithCached := by
  funext env blocks recs
  unfold strayFamilyMemberWith strayFamilyMemberWithCached
  congr 1
  funext pair
  obtain ⟨rep, all⟩ := pair
  dsimp only
  split
  · rfl
  · exact congrArg (Option.map (rep, ·))
      (familyBlockFindCached env recs all all.toList {}).property.symm

/-- `strayFamilyMember` computed on tasks (`parFindSome?`). -/
@[expose] def strayFamilyMemberPar (env : Ix.Environment) (blocks : Ix.CondensedBlocks) :
    Option (Ix.Name × Ix.Name) :=
  strayFamilyMemberWith env blocks (familyRecursors env)

theorem strayFamilyMemberPar_eq (env : Ix.Environment) (blocks : Ix.CondensedBlocks) :
    strayFamilyMemberPar env blocks = strayFamilyMember env blocks := by
  simp only [strayFamilyMemberPar, strayFamilyMemberWith, strayFamilyMember, parFindSome?_eq]

/-- `unhintedDefinition` computed on tasks (`parFindSomeArr?`). -/
@[expose] def unhintedDefinitionPar (env : Ix.Environment) (ixe : Ixon.Env)
    (namedArr : Array (Ix.Name × Ixon.Named) := ixe.named.toList.toArray) : Option Ix.Name :=
  parFindSomeArr? (fun (n, named) =>
    match env.consts.get? n with
    | some (.defnInfo _) | some (.thmInfo _) | some (.opaqueInfo _) =>
      if ixe.anonHints.contains named.addr then none else some n
    | _ => none) namedArr

theorem unhintedDefinitionPar_eq (env : Ix.Environment) (ixe : Ixon.Env) :
    unhintedDefinitionPar env ixe = unhintedDefinition env ixe := by
  simp only [unhintedDefinitionPar, unhintedDefinition, parFindSomeArr?_toArray]

/-- `Ix.LeanIngress.sourceAddrs` computed on tasks (`parMap`). -/
@[expose] def sourceAddrsPar (ixe : Ixon.Env) : Std.HashMap Ix.Kernel.Name Address :=
  (parMap (fun (n, named) => (Ix.LeanIngress.ingressName n, named.addr))
    ixe.named.toList.toArray).foldl (fun m (k, addr) => m.insert k addr) {}

@[csimp] theorem sourceAddrs_eq_par : @Ix.LeanIngress.sourceAddrs = @sourceAddrsPar := by
  funext ixe
  simp only [sourceAddrsPar, parMap, Ix.Compile.Parallel.map_eq, Array.foldl_map,
    List.foldl_toArray', Ix.LeanIngress.sourceAddrs, Std.HashMap.fold_eq_foldl_toList]

/-- Spawn `checkReport`'s twenty-one tasks, sharing materialized collection
snapshots across checks. -/
@[expose] def CheckTasks.spawn (env : Ix.Environment)
    (cenv : Ix.CompileM.CompileEnv) (out : Ixon.Env × Failures)
    (blocks : Ix.CondensedBlocks := compileBlocks env) : CheckTasks :=
  let envConstsList := env.consts.toList
  let envConstsArr := envConstsList.toArray
  let envConstsDirectArr := env.consts.toArray
  let envConstsKeys := env.consts.keys
  let envConstsKeysArr := envConstsKeys.toArray
  let ixeConstsList := out.1.consts.toList
  let ixeConstsArr := ixeConstsList.toArray
  let ixeNamedList := out.1.named.toList
  let ixeNamedArr := ixeNamedList.toArray
  let ixeBlobsList := out.1.blobs.toList
  let ixeBlobsArr := ixeBlobsList.toArray
  let recRecords := Task.spawn fun _ => storedRecursorRecords out.1
  let famRecs := Task.spawn fun _ => familyRecursors env
  { uncovered := Task.spawn fun _ => uncoveredPar env out.1 out.2 envConstsKeysArr
    unauthentic := Task.spawn fun _ => unauthenticPar out.1 ixeConstsArr ixeBlobsArr
    referenceCycle := Task.spawn fun _ => referenceCyclePar out.1 ixeConstsArr
    nameHashCollision := Task.spawn fun _ => nameHashCollisionFast env out.1 envConstsKeys
    mutsMismatch := Task.spawn fun _ => mutsMismatchPar out.1 ixeNamedArr
    resolutionMismatch := Task.spawn fun _ => resolutionMismatchPar cenv.nameToAddr out.1
    unresolvedPublished := Task.spawn fun _ => unresolvedPublishedPar env cenv.nameToAddr out.1 ixeNamedArr
    misnamedInput := Task.spawn fun _ => misnamedInputPar env envConstsArr
    strayConstructor := Task.spawn fun _ => strayConstructorPar env envConstsArr
    projectionCollision := Task.spawn fun _ => projectionCollisionPar out.1 ixeConstsArr
    unreadablePublished := Task.spawn fun _ => unreadablePublishedPar env out.1 ixeNamedArr
    blobRecordCollision := Task.spawn fun _ => blobRecordCollisionPar out.1 ixeBlobsArr
    unownedRecursor := Task.spawn fun _ =>
      unownedRecursorWith env out.1 recRecords.get famRecs.get ixeNamedArr
    roleRecordKind := Task.spawn fun _ => roleRecordKindWith out.1 ixeConstsList
    literalRoleUnnamed := Task.spawn fun _ => Ix.Cert.literalRoleUnnamed env out.1
    unstoredFamilyName := Task.spawn fun _ => unstoredFamilyNamePar env envConstsArr
    misplacedConstructor := Task.spawn fun _ => misplacedConstructorPar env envConstsArr
    strayLevelParams := Task.spawn fun _ => strayLevelParamsPar env envConstsArr
    strayFamilyMember := Task.spawn fun _ => strayFamilyMemberWith env blocks famRecs.get
    recursorShapeError := Task.spawn fun _ =>
      recursorShapeErrorWith env out.1 recRecords.get envConstsDirectArr
    unhintedDefinition := Task.spawn fun _ => unhintedDefinitionPar env out.1 ixeNamedArr }

/-- `checkReport` executed in three bounded waves so whole-environment collection
snapshots are reclaimed between waves: Wave 1 runs `env`-indexed checks and frees
`env.consts` snapshots, Wave 2 runs `ixe`/`named`/`blobs` checks and frees their
snapshots, and Wave 3 runs `referenceCyclePar` alone on `ixeConstsArr`. -/
@[expose] def checkReportPar (env : Ix.Environment)
    (cenv : Ix.CompileM.CompileEnv) (out : Ixon.Env × Failures)
    (blocks : Ix.CondensedBlocks := compileBlocks env) : Except String Unit :=
  let (uncoveredRes, misnamedRes, strayCtorRes, unstoredFamRes, misplacedCtorRes,
       strayLpRes, strayFamRes, recShapeRes, nameHashRes, recRecordsVal, famRecsVal) :=
    let envConstsList := env.consts.toList
    let envConstsArr := envConstsList.toArray
    let envConstsDirectArr := env.consts.toArray
    let envConstsKeys := env.consts.keys
    let envConstsKeysArr := envConstsKeys.toArray
    let recRecords := Task.spawn fun _ => storedRecursorRecords out.1
    let famRecs := Task.spawn fun _ => familyRecursors env
    let tUncovered := Task.spawn fun _ => uncoveredPar env out.1 out.2 envConstsKeysArr
    let tNameHash := Task.spawn fun _ => nameHashCollisionFast env out.1 envConstsKeys
    let tMisnamed := Task.spawn fun _ => misnamedInputPar env envConstsArr
    let tStrayCtor := Task.spawn fun _ => strayConstructorPar env envConstsArr
    let tUnstoredFam := Task.spawn fun _ => unstoredFamilyNamePar env envConstsArr
    let tMisplacedCtor := Task.spawn fun _ => misplacedConstructorPar env envConstsArr
    let tStrayLp := Task.spawn fun _ => strayLevelParamsPar env envConstsArr
    let tStrayFam := Task.spawn fun _ => strayFamilyMemberWith env blocks famRecs.get
    let tRecShape := Task.spawn fun _ => recursorShapeErrorWith env out.1 recRecords.get envConstsDirectArr
    (tUncovered.get, tMisnamed.get, tStrayCtor.get, tUnstoredFam.get, tMisplacedCtor.get,
     tStrayLp.get, tStrayFam.get, tRecShape.get, tNameHash.get, recRecords.get, famRecs.get)
  let ixeConstsList := out.1.consts.toList
  let ixeConstsArr := ixeConstsList.toArray
  let (unauthRes, mutsRes, resMisRes, unresPubRes, projColRes, unreadPubRes,
       blobColRes, unownedRecRes, roleKindRes, litRoleRes, unhintedRes) :=
    let ixeNamedList := out.1.named.toList
    let ixeNamedArr := ixeNamedList.toArray
    let ixeBlobsList := out.1.blobs.toList
    let ixeBlobsArr := ixeBlobsList.toArray
    let tUnauth := Task.spawn fun _ => unauthenticPar out.1 ixeConstsArr ixeBlobsArr
    let tMuts := Task.spawn fun _ => mutsMismatchPar out.1 ixeNamedArr
    let tResMis := Task.spawn fun _ => resolutionMismatchPar cenv.nameToAddr out.1
    let tUnresPub := Task.spawn fun _ => unresolvedPublishedPar env cenv.nameToAddr out.1 ixeNamedArr
    let tProjCol := Task.spawn fun _ => projectionCollisionPar out.1 ixeConstsArr
    let tUnreadPub := Task.spawn fun _ => unreadablePublishedPar env out.1 ixeNamedArr
    let tBlobCol := Task.spawn fun _ => blobRecordCollisionPar out.1 ixeBlobsArr
    let tUnownedRec := Task.spawn fun _ =>
      unownedRecursorWith env out.1 recRecordsVal famRecsVal ixeNamedArr
    let tRoleKind := Task.spawn fun _ => roleRecordKindWith out.1 ixeConstsList
    let tLitRole := Task.spawn fun _ => Ix.Cert.literalRoleUnnamed env out.1
    let tUnhinted := Task.spawn fun _ => unhintedDefinitionPar env out.1 ixeNamedArr
    (tUnauth.get, tMuts.get, tResMis.get, tUnresPub.get, tProjCol.get, tUnreadPub.get,
     tBlobCol.get, tUnownedRec.get, tRoleKind.get, tLitRole.get, tUnhinted.get)
  let refCycleRes := referenceCyclePar out.1 ixeConstsArr
  checkReportOf out
    { uncovered := Task.pure uncoveredRes
      unauthentic := Task.pure unauthRes
      referenceCycle := Task.pure refCycleRes
      nameHashCollision := Task.pure nameHashRes
      mutsMismatch := Task.pure mutsRes
      resolutionMismatch := Task.pure resMisRes
      unresolvedPublished := Task.pure unresPubRes
      misnamedInput := Task.pure misnamedRes
      strayConstructor := Task.pure strayCtorRes
      projectionCollision := Task.pure projColRes
      unreadablePublished := Task.pure unreadPubRes
      blobRecordCollision := Task.pure blobColRes
      unownedRecursor := Task.pure unownedRecRes
      roleRecordKind := Task.pure roleKindRes
      literalRoleUnnamed := Task.pure litRoleRes
      unstoredFamilyName := Task.pure unstoredFamRes
      misplacedConstructor := Task.pure misplacedCtorRes
      strayLevelParams := Task.pure strayLpRes
      strayFamilyMember := Task.pure strayFamRes
      recursorShapeError := Task.pure recShapeRes
      unhintedDefinition := Task.pure unhintedRes }

private theorem checkReport_eq_of (env : Ix.Environment)
    (cenv : Ix.CompileM.CompileEnv) (out : Ixon.Env × Failures)
    (blocks : Ix.CondensedBlocks) :
    checkReport env cenv out blocks = checkReportOf out
      { uncovered := Task.pure (uncovered env out.1 out.2)
        unauthentic := Task.pure (unauthentic out.1)
        referenceCycle := Task.pure (referenceCycle out.1)
        nameHashCollision := Task.pure (nameHashCollision env out.1)
        mutsMismatch := Task.pure (mutsMismatch out.1)
        resolutionMismatch := Task.pure (resolutionMismatch cenv.nameToAddr out.1)
        unresolvedPublished := Task.pure (unresolvedPublished env cenv.nameToAddr out.1)
        misnamedInput := Task.pure (misnamedInput env)
        strayConstructor := Task.pure (strayConstructor env)
        projectionCollision := Task.pure (projectionCollision out.1)
        unreadablePublished := Task.pure (unreadablePublished env out.1)
        blobRecordCollision := Task.pure (blobRecordCollision out.1)
        unownedRecursor := Task.pure (unownedRecursor env out.1)
        roleRecordKind := Task.pure (roleRecordKind out.1)
        literalRoleUnnamed := Task.pure (Ix.Cert.literalRoleUnnamed env out.1)
        unstoredFamilyName := Task.pure (unstoredFamilyName env)
        misplacedConstructor := Task.pure (misplacedConstructor env)
        strayLevelParams := Task.pure (strayLevelParams env)
        strayFamilyMember := Task.pure (strayFamilyMember env blocks)
        recursorShapeError := Task.pure (recursorShapeError env out.1)
        unhintedDefinition := Task.pure (unhintedDefinition env out.1) } := by
  unfold checkReport checkReportOf
  cases uncovered env out.1 out.2 with
  | cons _ _ => rfl
  | nil =>
  cases unauthentic out.1 with
  | cons _ _ => rfl
  | nil =>
  cases referenceCycle out.1 with
  | some _ => rfl
  | none =>
  cases nameHashCollision env out.1 with
  | some _ => rfl
  | none =>
  cases mutsMismatch out.1 with
  | some _ => rfl
  | none =>
  cases resolutionMismatch cenv.nameToAddr out.1 with
  | some _ => rfl
  | none =>
  cases unresolvedPublished env cenv.nameToAddr out.1 with
  | some _ => rfl
  | none =>
  cases misnamedInput env with
  | some _ => rfl
  | none =>
  cases strayConstructor env with
  | some _ => rfl
  | none =>
  cases projectionCollision out.1 with
  | some _ => rfl
  | none =>
  cases unreadablePublished env out.1 with
  | some _ => rfl
  | none =>
  cases blobRecordCollision out.1 with
  | some _ => rfl
  | none =>
  cases unownedRecursor env out.1 with
  | some v => rcases v with ⟨_, _, _ | _⟩ <;> rfl
  | none =>
  cases roleRecordKind out.1 with
  | some _ => rfl
  | none =>
  cases Ix.Cert.literalRoleUnnamed env out.1 with
  | some _ => rfl
  | none =>
  cases unstoredFamilyName env with
  | some _ => rfl
  | none =>
  cases misplacedConstructor env with
  | some _ => rfl
  | none =>
  cases strayLevelParams env with
  | some _ => rfl
  | none =>
  cases strayFamilyMember env blocks with
  | some _ => rfl
  | none =>
  cases recursorShapeError env out.1 with
  | some _ => rfl
  | none =>
  cases unhintedDefinition env out.1 with
  | some _ => rfl
  | none => rfl

/-- **`checkReport` runs as `checkReportPar`**: a spawned task's value is its
function's (`Task.spawn`), so the two are the same function. -/
@[csimp] theorem checkReport_eq_par : @checkReport = @checkReportPar := by
  funext env cenv out blocks
  rw [checkReport_eq_of, checkReportPar]
  apply congrArg (checkReportOf out)
  congr 1
  · exact congrArg Task.pure (uncoveredPar_eq env out.1 out.2).symm
  · exact congrArg Task.pure (unauthenticPar_eq out.1).symm
  · exact congrArg Task.pure (referenceCyclePar_eq out.1).symm
  · exact congrArg Task.pure (nameHashCollisionFast_eq env out.1).symm
  · exact congrArg Task.pure (mutsMismatchPar_eq out.1).symm
  · exact congrArg Task.pure (resolutionMismatchPar_eq cenv.nameToAddr out.1).symm
  · exact congrArg Task.pure (unresolvedPublishedPar_eq env cenv.nameToAddr out.1).symm
  · exact congrArg Task.pure (misnamedInputPar_eq env).symm
  · exact congrArg Task.pure (strayConstructorPar_eq env).symm
  · exact congrArg Task.pure (projectionCollisionPar_eq out.1).symm
  · exact congrArg Task.pure (unreadablePublishedPar_eq env out.1).symm
  · exact congrArg Task.pure (blobRecordCollisionPar_eq out.1).symm
  · exact congrArg Task.pure (unownedRecursorWith_eq env out.1).symm
  · exact congrArg Task.pure (unstoredFamilyNamePar_eq env).symm
  · exact congrArg Task.pure (misplacedConstructorPar_eq env).symm
  · exact congrArg Task.pure (strayLevelParamsPar_eq env).symm
  · exact congrArg Task.pure (strayFamilyMemberPar_eq env blocks).symm
  · exact congrArg Task.pure (unhintedDefinitionPar_eq env out.1).symm

/-- `checkReport` reads only `cenv.nameToAddr` from the compile environment. -/
theorem checkReport_slimCenv (env : Ix.Environment) (cenv : Ix.CompileM.CompileEnv)
    (out : Ixon.Env × Failures) (blocks : Ix.CondensedBlocks) :
    checkReport env { Ix.CompileM.CompileEnv.new { consts := {} } with nameToAddr := cenv.nameToAddr } out blocks =
      checkReport env cenv out blocks := by
  unfold checkReport
  rfl

/-- **The pure compiler, with its failures.** A block that fails to compile
is recorded, with its dependents, and left out of the environment; the
result is an error when the driver itself fails (a refused input, or a
condensation it cannot schedule). It ends with twenty-one checks (`checkReport`):
every input constant is published or reported as failed, exactly one of the
two; every record and blob is stored at the admission hash of its bytes; no
stored record is on a reference cycle; no two different input or
published names share a name hash; every `Muts` entry lists in class `i`
only names published at member `i`'s projection of its block; every name
the driver resolves is published at the address it resolves to; every
published input name is resolved; every input constant carries the name it
is stored under; every constructor an input inductive lists is stored as a
constructor of it; no two stored definition projection records project one
member; every published input name's address holds a stored
record that is not a block; no address holds both a stored blob and a stored
record; every input name published in an inductive block the recursor index
attaches recursors to has a family, and each of those recursors is a published
recursor of it;
under the default role table, the stored record at a bound `Nat` operation's
address is a standalone definition and at a bound axiom role's address an
axiom, and a role a stored record's literal is checked against whose address holds
a stored record is an input constant published there; and inductive inputs have
Lean's shapes: family names are input keys, constructor indices are positions, a
family shares its level-parameter names, each compile block holding a family member is exactly
that family's types and constructors or its recursors, and recursors are filed
by the recursor index at slots of their own, each published input recursor at
the one its name gives it; and every published input definition has a reducibility
hint at its address. Any inconsistency is an error, and no artifact is
returned. So coverage, authenticity, an order of the records in which none
precedes a record it references, distinct name hashes, `Muts` entries that agree
with their blocks, resolved names published where they resolve, resolved
published input names, readable published records, blobs apart from records, indexed recursors of their blocks' families, bound roles'
records of their kinds, named literal-support roles and Lean's inductive shapes
hold by construction (`Ix.Cert.compileCovers`, `Ix.Cert.compileAuthentic`,
`Ix.Cert.ClosureOrder`'s existence, `Ix.Cert.nameHashes_distinct`,
`Ix.Cert.mutsMismatch_none`, `Ix.Cert.resolvedPublished`, `Ix.Cert.publishedResolved`,
`Ix.Cert.publishedReadable`, `Ix.Cert.blobsApart`, `Ix.Cert.recursorsOwned`,
`Ix.Cert.roleRecordKinds`, `Ix.Cert.literalRolesNamed`,
`Ix.Cert.familyNamesStored`, `Ix.Cert.constructorIndices`, `Ix.Cert.familyLevelParams`,
`Ix.Cert.familyBlocks`, `Ix.Cert.recursorSlotsUnique`,
`Ix.Cert.recursorShapes`); on a consistent run the result is
`compileUnchecked`'s environment and failures, byte for byte. -/
@[expose] def compileReport (env : Ix.Environment) : Except String (Ixon.Env × Failures) := do
  let (ixe, failures, cenv) ← compileUnchecked env
  checkReport env cenv (ixe, failures)
  pure (ixe, failures)

/-- `compileUnchecked` on a ground split and a condensation the caller has
computed: `compileUnchecked env` is this at `groundSplit` of `env`'s map and
that split's condensation (`compileBlocks env`). -/
@[expose] def compileUncheckedWith (env : Ix.Environment)
    (split : Ix.Map Ix.Name (Ix.Set Ix.Name) × Ix.Map Ix.Name Ix.GroundError)
    (blocks : Ix.CondensedBlocks) :
    Except String (Ixon.Env × Failures × Ix.CompileM.CompileEnv) := do
  let env : Ix.Environment := env.materialized
  let (ixe, _, cenv) ← Ix.CompileM.compileEnvFold env blocks
  let ungrounded := split.2.fold (init := {}) fun m n e =>
    m.insert n (e.refusal split.2.contains)
  pure (ixe, { ungrounded, blocks := cenv.ungrounded }, cenv)

/-- `compileReport` with the ground split and the condensation computed once:
its checks read the compile's condensation (`compileBlocks env`, the default
of `checkReport`), which the compile has computed already. -/
@[expose] def compileReportShared (env : Ix.Environment) :
    Except String (Ixon.Env × Failures) := do
  let split := groundSplit env.materialized
  let blocks := Ix.CondenseM.run split.1
  let (ixe, failures, cenv) ← compileUncheckedWith env split blocks
  checkReport env cenv (ixe, failures) blocks
  pure (ixe, failures)

/-- **`compileReport` runs as `compileReportShared`**: the two are the same
function, the condensation `compileReport`'s checks recompute being the one its
compile computed. -/
@[csimp] theorem compileReport_eq_shared : @compileReport = @compileReportShared := rfl

/-- **The pure compiler.** `compileReport`'s environment: a block that fails
to compile is left out of it, with its dependents (`compileReport` names
them). -/
@[expose] def compile (env : Ix.Environment) : Except String Ixon.Env :=
  Prod.fst <$> compileReport env

/-- The failure policy that makes every failure an error: the environment
when nothing failed, otherwise an error naming the least failing constant
(`Ix.nameCompare`), its reason, and the number of failures. -/
@[expose] def requireComplete (out : Ixon.Env × Failures) : Except String Ixon.Env :=
  let all := out.2.toMap
  match (all.toArray.qsort fun a b => Ix.nameCompare a.1 b.1 == .lt)[0]? with
  | none => .ok out.1
  | some (n, why) => .error s!"{all.size} constant(s) failed to compile; {n.pretty}: {why}"

/-- `compileReport` under `requireComplete`: the compile fails if any
constant fails. -/
@[expose] def compileComplete (env : Ix.Environment) : Except String Ixon.Env :=
  compileReport env >>= requireComplete

end Ix.Cert

end
