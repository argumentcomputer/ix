module
public import Aiur.Ixon
public import Ix.Aiur.Protocol
public import Ix.Ixon
public import Ix.Claim
public import Ix.AssumptionTree
public import Ix.CompileCertified
public import Ix.Common
public import Ix.PrimAddrs
public import Ix.ClaimContext
public import Ix.IxVM.ClaimSeeds

public section

/-!
# IxVM Claim harness

Lean-side glue between `Ix.Claim` and the IxVM `verify_claim` /
`verify_const` entrypoints.
-/
namespace IxVM.ClaimHarness

/-- Resolve a Lean name to its `Ixon.Env` `Address`, or fail with a
    descriptive `IO` error. Used by every claim/witness builder that
    starts from a Lean name. -/
def lookupAddr (ixonEnv : Ixon.Env) (name : Lean.Name) : IO Address :=
  match ixonEnv.getAddr? (Ix.Name.fromLeanName name) with
  | some addr => pure addr
  | none => throw <| IO.userError s!"{name} not found in Ixon environment"

/-- Nat / Bool constants the kernel's primitive dispatch synthesizes at
    reduction time (nat literal → succ chain, nat_beq/ble → Bool.true/
    false). Bytes for these MUST live in ch 2 for the kernel's `get_ci` to
    load them — but they may not be dependencies of the target's proof
    body. Seed them into the compile list. -/
def synthesizedPrimNames : Array Lean.Name :=
  #[`Bool.true, `Bool.false, `Nat.zero, `Nat.succ, `Bool,
    -- String-literal ctor expansion (str_lit_to_ctor): the def_eq
    -- Tier 1c / proj-head expansion fabricates Consts of these.
    `String, `String.ofList, `Char, `Char.ofNat, `List.nil, `List.cons]

/-- The Lean names of the roles' constants (`Ix.Kernel.Role.leanName`). Test
    environments compile them with their closures, so a claim finds the record
    of every role the default table binds when it validates the role's group. -/
def roleNames : Array Lean.Name :=
  Ix.Kernel.Role.all.toArray.map fun r => r.leanName.toString.toName

/-- The records, blobs and hints the default role table's roles and evidence
    are validated against (`IxCK/Kernel/Ixon/RoleData.lean`): the prelude's
    basis records, the evidence theorems and the well-founded operations'
    dependency closure in the compiled `Init`. -/
def defaultTableSupport : Except String (Array (Address × Ixon.Constant) ×
    Array (Address × ByteArray) × Array (Address × Lean.ReducibilityHints)) := do
  let closure := Ix.Kernel.Reader.RoleData.closure
  let records := (← Ix.Kernel.Reader.preludeRecords) ++ (← Ix.Kernel.Reader.evidenceRecords)
    ++ (← Ix.Kernel.Reader.decodeCommitted "closure" closure)
    ++ (← Ix.Kernel.Reader.decodeCommitted "inert" Ix.Kernel.Reader.RoleData.inert)
  let blobs ← (Ix.Kernel.Reader.RoleData.blobs ++ Ix.Kernel.Reader.RoleData.closureBlobs).mapM
    fun (hex, bytes) => do
      let some a := Ix.Kernel.Reader.addressOfHex hex
        | throw s!"default table blob: bad address {hex}"
      let some b := bytesOfHex bytes | throw s!"default table blob: bad bytes at {hex}"
      pure (a, b)
  let hints ← Ix.Kernel.Reader.RoleData.closureHints.mapM fun (hex, h) => do
    let some a := Ix.Kernel.Reader.addressOfHex hex
      | throw s!"default table hint: bad address {hex}"
    let hint : Lean.ReducibilityHints ← match h with
      | "opaque" => pure .opaque
      | "abbrev" => pure .abbrev
      | n => match n.toNat? with
        | some k => pure (.regular k.toUInt32)
        | none => throw s!"default table hint: bad hint {n} at {hex}"
    pure (a, hint)
  pure (records, blobs, hints)

/-- `env` bound to the role table `bytes` (its binding section), together with
    the records the default table's roles and evidence are validated against
    (`defaultTableSupport`, each with the projection records of its blocks)
    wherever `env` lacks them. A table that rebinds roles among those
    constants needs no other support. -/
def withRoleTable (env : Ixon.Env) (bytes : ByteArray) : Except String Ixon.Env := do
  let (records, blobs, hints) ← defaultTableSupport
  let table? := Ix.Kernel.RoleTable.ofBytes bytes
  let mut env := { env.clearModels with roleBinding := some { address := Address.blake3 bytes, bytes } }
  let wrapper (info : Ixon.ConstantInfo) : Address × Ixon.Constant :=
    let c : Ixon.Constant := ⟨info, #[], #[], #[], #[]⟩
    (Address.blake3 (Ixon.ser c), c)
  for (a, c) in records do
    if let .axio _ := c.info then
      if let some table := table? then
        if !table.bound.any (·.2 == a) then continue
    let mut entries : Array (Address × Ixon.Constant) := #[(a, c)]
    if let .muts members := c.info then
      for (m, i) in members.zipIdx do
        let i := i.toUInt64
        match m with
        | .defn _ => entries := entries.push (wrapper (.dPrj ⟨i, a⟩))
        | .recr _ => entries := entries.push (wrapper (.rPrj ⟨i, a⟩))
        | .indc ind =>
          entries := entries.push (wrapper (.iPrj ⟨i, a⟩))
          for (_, cidx) in ind.ctors.zipIdx do
            entries := entries.push (wrapper (.cPrj ⟨i, cidx.toUInt64, a⟩))
    for (addr, record) in entries do
      unless env.consts.contains addr do
        env := env.storeConst addr record
  for (a, b) in blobs do
    unless env.blobs.contains a do
      env := { env with blobs := env.blobs.insert a b }
  for (a, h) in hints do
    unless env.anonHints.contains a do
      env := { env with anonHints := env.anonHints.insert a h }
  return env

/-- `env` with the default role table (`Ix.Kernel.Reader.defaultTable`) as its
    role binding when it carries none (`withRoleTable`), without attaching
    prover-side `IxVM.Model` witness data. -/
def withDefaultRoleBindingVerify (env : Ixon.Env) : Except String Ixon.Env := do
  if env.roleBinding.isSome then pure env
  else withRoleTable env (← Ix.Kernel.Reader.defaultTableBytes)

/-- What a witness carries for inductive blocks, by the program that reads it.
    Mirrors Rust `ixon::witness::ModelForm`. -/
inductive ModelForm where
  /-- IxVM-A receives one address-only hint for each installed family. -/
  | locators
  /-- IxVM-C derives the reverse index from ordinary records. -/
  | recordsOnly
  deriving Inhabited, BEq, Repr

/-- Both checkers use ordinary content-addressed declarations. -/
def withDefaultRoleBinding (env : Ixon.Env) (_form : ModelForm := .locators) :
    Except String Ixon.Env := do
  return (← withDefaultRoleBindingVerify env).clearModels

/-- Close `roots` under `Lean.collectDependenciesMany` and every collected
    inductive's recursors (`<ind>.rec` and nested `<all0>.rec_N`) so
    `Ix.Cert.compileReport`'s `unownedRecursor` check sees every inductive
    family's recursors when two families share an anonymous Ixon block
    (e.g., `Lean.Doc.MathMode` and `Bool`). -/
private def dedupConstList (entries : List (Lean.Name × Lean.ConstantInfo)) :
    List (Lean.Name × Lean.ConstantInfo) := Id.run do
  let mut seen : Lean.NameSet := {}
  let mut out : Array (Lean.Name × Lean.ConstantInfo) := #[]
  for entry in entries do
    if !seen.contains entry.1 then
      seen := seen.insert entry.1
      out := out.push entry
  return out.toList

/-- The dependency closure of `roots` with the recursors of every inductive in it (and
of the inductives those bring in): the compile input on which the binder-data
annotator can install every inductive block, which IxCK installs only with its
recursor. A definition typed over a block the annotator could not install gets
undecided data. -/
def collectCertifiedClosure (roots : Array Lean.Name)
    (leanEnv : Lean.Environment) : List (Lean.Name × Lean.ConstantInfo) := Id.run do
  let mut seeds := roots.filter leanEnv.constants.contains
  let mut deps := dedupConstList (Lean.collectDependenciesMany seeds leanEnv.constants)
  for _ in [0:4] do
    let mut seen : Lean.NameSet := {}
    for (n, _) in deps do seen := seen.insert n
    let recs := deps.foldl (init := #[]) fun acc (_, ci) =>
      match ci with
      | .inductInfo v =>
        let names := (Lean.mkRecName v.name) ::
          (List.range v.numNested).map fun i =>
            Lean.Name.mkStr (v.all.headD v.name) s!"rec_{i + 1}"
        acc ++ (names.filter fun r =>
          leanEnv.constants.contains r && !seen.contains r && !acc.contains r).toArray
      | _ => acc
    if recs.isEmpty then break
    seeds := seeds ++ recs
    deps := dedupConstList (Lean.collectDependenciesMany seeds leanEnv.constants)
  return deps

/-- Nested families can require a container's recursor even when no
    ordinary reference in the target mentions it. -/
def withFamilyRecursors (roots : Array Lean.Name) (leanEnv : Lean.Environment) :
    Array Lean.Name := Id.run do
  let mut roots := roots
  for _ in [0:6] do
    let deps := Lean.collectDependenciesMany roots leanEnv.constants
    let hasFamilies := deps.any fun (_, ci) => match ci with
      | .inductInfo v => v.all.length > 1 || v.numNested > 0
      | _ => false
    unless hasFamilies do break
    let mut more : Array Lean.Name := #[]
    for (_, ci) in deps do
      if let .inductInfo v := ci then
        let names := v.all.map Lean.mkRecName ++
          (List.range v.numNested).map fun i => Lean.Name.mkStr (v.all.headD v.name) s!"rec_{i + 1}"
        for r in names do
          if leanEnv.constants.contains r && !roots.contains r && !more.contains r then
            more := more.push r
    if more.isEmpty then break
    roots := roots ++ more
  return roots

/-- `env`, a canonicalized compile input (`Ix.CompileM.canonInput`), with the compile's
binder-data annotator over it, installed as `Ix.CompileM.compileCertifiedPrepared` installs
it: a compile of `env` (`Ix.Cert.compileUnchecked`, `compileReport`) then writes each
record's binder data, as `ix compile` does. Fails if IxCK's environment does not install. -/
def withKernelAnnotator (env : Ix.Environment) (workers : Nat := 32) : IO Ix.Environment := do
  let pre ← match Ix.Compile.KernelAnnotate.prelude? with
    | .ok pre => pure pre
    | .error e => throw (IO.userError s!"binder data: IxCK's prelude is not installed: {e}")
  match ← Ix.Compile.KernelAnnotate.installInput env pre workers with
  | .ok installed =>
    pure { env with
      binderAnnotator? := some (Ix.Compile.KernelAnnotate.annotator env (Task.pure (.ok installed))) }
  | .error e => throw (IO.userError s!"binder data: IxCK's environment is not installed: {e}")

/-- Variant of loadIxonEnv: also seeds the constants the kernel
    fabricates during reduction (Bool.true/false + Nat.zero/succ), so
    their bytes are always in ch 2 even when the target's proof body
    doesn't textually reference them. -/
def loadIxonEnv (name : Lean.Name) (leanEnv : Lean.Environment)
    (form : ModelForm := .locators) : IO Ixon.Env := do
  let roots := withFamilyRecursors
    ((#[name] ++ synthesizedPrimNames ++ roleNames).filter leanEnv.constants.contains) leanEnv
  let initial := dedupConstList (Lean.collectDependenciesMany roots leanEnv.constants)
  let res ← match ← Ix.CompileM.compileCertified leanEnv initial 32 with
    | .ok out => pure (.ok out)
    | .error _ => Ix.CompileM.compileCertified leanEnv (collectCertifiedClosure roots leanEnv) 32
  match res with
  | .error e => throw (IO.userError s!"the certified Lean compile of {name}'s closure failed: {e}")
  | .ok out =>
    unless out.failures.isEmpty do
      let fMap := out.failures.toMap
      throw (IO.userError s!"the certified Lean compile of {name}'s closure: \
        {fMap.size} constant(s) failed to compile: \
        {Ix.CompileM.recordedFailures fMap}")
    IO.ofExcept (withDefaultRoleBinding out.env form)

/-- Compile the union of `names`'s transitive closures into one shared
    Ixon env. -/
def loadSharedIxonEnv (names : Array Lean.Name) (leanEnv : Lean.Environment)
    (form : ModelForm := .locators) : IO Ixon.Env := do
  let roots := withFamilyRecursors
    ((names ++ synthesizedPrimNames ++ roleNames).filter leanEnv.constants.contains) leanEnv
  let initial := dedupConstList (Lean.collectDependenciesMany roots leanEnv.constants)
  let res ← match ← Ix.CompileM.compileCertified leanEnv initial 32 with
    | .ok out => pure (.ok out)
    | .error _ => Ix.CompileM.compileCertified leanEnv (collectCertifiedClosure roots leanEnv) 32
  match res with
  | .error e => throw (IO.userError s!"the certified Lean compile of shared closure failed: {e}")
  | .ok out =>
    unless out.failures.isEmpty do
      let fMap := out.failures.toMap
      throw (IO.userError s!"the certified Lean compile of shared closure: \
        {fMap.size} constant(s) failed to compile: \
        {Ix.CompileM.recordedFailures fMap}")
    IO.ofExcept (withDefaultRoleBinding out.env form)

/-- Precomputed per-constant adjacency lists for fast sharded witness construction
without re-deserializing `LazyConstant`s per shard. -/
structure EnvGraph where
  walkEdges : Std.HashMap Address (Array Address) := {}
  closureRefs : Std.HashMap Address (Array Address) := {}
  deriving Inhabited

/-- Walk the Constant ref-graph from `roots` using a precomputed `EnvGraph`. -/
def closureFromRootsWithGraph (_env : Ixon.Env) (graph : EnvGraph) (roots : Array Address) :
    Std.HashSet Address := Id.run do
  let mut visited : Std.HashSet Address := Std.HashSet.emptyWithCapacity (max 64 (roots.size * 4))
  let mut worklist : Array Address := roots
  while !worklist.isEmpty do
    let addr := worklist.back!
    worklist := worklist.pop
    if visited.contains addr then continue
    visited := visited.insert addr
    if let some refs := graph.closureRefs[addr]? then
      for r in refs do worklist := worklist.push r
  return visited

/-- `visited` extended with everything `worklist` reaches along the edges of
    `closureFromRoots` without entering an address `skip` holds, with the
    addresses it adds. -/
partial def closureExtend (env : Ixon.Env) (visited : Std.HashSet Address)
    (worklist : Array Address) (skip : Address → Bool := fun _ => false)
    :
    Std.HashSet Address × Array Address := Id.run do
  let mut visited := visited
  let mut worklist := worklist
  let mut added : Array Address := #[]
  while !worklist.isEmpty do
    let addr := worklist.back!
    worklist := worklist.pop
    if skip addr || visited.contains addr then continue
    visited := visited.insert addr
    added := added.push addr
    let some c := env.getConst? addr | continue
    for r in c.refs do worklist := worklist.push r
    match c.info with
    | .iPrj p | .cPrj p => worklist := worklist.push p.block
    | _ => pure ()
    match c.info with
    | .rPrj p | .dPrj p => worklist := worklist.push p.block
    | _ => pure ()
    if let .muts members := c.info then
      let mut i : UInt64 := 0
      for m in members do
        let info : Ixon.ConstantInfo := match m with
          | .defn _ => .dPrj ⟨i, addr⟩
          | .indc _ => .iPrj ⟨i, addr⟩
          | .recr _ => .rPrj ⟨i, addr⟩
        worklist := worklist.push (projWrapperAddr info)
        if let .indc ind := m then
          let mut cidx : UInt64 := 0
          for _ in ind.ctors do
            worklist := worklist.push (projWrapperAddr (.cPrj ⟨i, cidx, addr⟩))
            cidx := cidx + 1
        i := i + 1
  return (visited, added)

/-- Walk the Constant ref-graph from `roots` to compute the set of
    addresses needed to type-check them. It follows references, so it never
    reaches a recursor nothing names; `scopeFromRoots` adds them. -/
partial def closureFromRoots (env : Ixon.Env) (roots : Array Address) :
    Std.HashSet Address :=
  (closureExtend env {} roots).1

/-- Whether `c` is an inductive block with no unsafe member. -/
def isSafeInductiveBlock (c : Ixon.Constant) : Bool :=
  match c.info with
  | .muts ms =>
    let inds := ms.filterMap fun | .indc ind => some ind | _ => none
    !inds.isEmpty && inds.all (!·.isUnsafe)
  | _ => false

/-- The recursor records of `env` by the inductive block they eliminate, as
    `Ix.Kernel.Reader.buildIndex` analyses them (canonical recursors and twins
    alike), each block's in address order. A record with an unsafe recursor
    member is left out. A recursor references its inductive and never the
    reverse, so no edge of `closureFromRoots` leads from a block to its
    recursors. Mirrors Rust `ixon::shard::RecursorIndex`. -/
def recursorOwnersByBlock (env : Ixon.Env) : Std.HashMap Address (Array Address) := Id.run do
  let mut records : Array (Address × Ixon.Constant) := #[]
  for (a, lc) in env.consts do
    match lc.peekTag with
    | .ok .recr | .ok .muts =>
      if let some c := lc.get? then
        let rs := Ix.Kernel.Reader.recursorMembers c
        if !rs.isEmpty && rs.all (!·.2.isUnsafe) then records := records.push (a, c)
    | _ => pure ()
  let idx := Ix.Kernel.Reader.buildIndex env.getConst? records
  let mut out : Std.HashMap Address (Array Address) := {}
  for (ref, entry) in idx.recs.toList ++ idx.twins.toList do
    if let .member owner _ := ref then
      let owners := out.getD entry.block #[]
      unless owners.contains owner do out := out.insert entry.block (owners.push owner)
  return out.map fun _ owners =>
    owners.qsort fun a b => a.hash.data.toList < b.hash.data.toList

private def record? (env : Ixon.Env) (a : Address) : Option Ixon.Constant := do
  let lc ← env.consts[a]?
  let bytes := lc.rawBytes
  guard (Address.blake3 bytes == a)
  (Ixon.deConstantAtWithin bytes 0 bytes.size Ixon.loadMaxDepth).toOption

private def domain? (c : Ixon.Constant) : Nat → Ixon.Expr → Option Ixon.Expr
  | 0, e => do
    let .all dom _ := Ix.Kernel.Reader.unshare c e | none
    return dom
  | n + 1, e => do
    let .all _ body := Ix.Kernel.Reader.unshare c e | none
    domain? c n body

private def carrier? (c : Ixon.Constant) : Nat → Ixon.Expr → Option Ixon.Expr
  | 0, _ => none
  | n + 1, .share i => do carrier? c n (← c.sharing[i.toNat]?)
  | n + 1, .all dom body =>
    match Ix.Kernel.Reader.unshare c body with
    | .all .. => carrier? c n body
    | _ => some dom
  | _, _ => none

/-- The first motive identifies the family even when a nested auxiliary
    recursor's major premise names a different inductive. -/
def familyOwner? (env : Ixon.Env) (a : Address) : Option Address := do
  let c ← record? env a
  let r : Ixon.Recursor ← match c.info with
    | .recr r => if r.isUnsafe then none else some r
    | .muts ms => do
      let some (Ixon.MutConst.recr r) := ms[0]? | none
      guard (ms.all fun | .recr x => !x.isUnsafe | _ => false)
      some r
    | _ => none
  let fuel := 65 + c.sharing.size
  let head (e : Ixon.Expr) : Option Address := do
    let .ref i _ := Ix.Kernel.Reader.appHead c fuel e | none
    c.refs[i.toNat]?
  let motive := (domain? c r.params.toNat r.typ).bind (carrier? c fuel) |>.bind head
  let major := r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat
  let ref ← motive <|> (domain? c major r.typ).bind head
  let .iPrj proj := (← record? env ref).info | none
  some proj.block

/-- A 33-field transport key with a non-byte prefix. The hand-written
    program sees the block address alone under `ixvm.io.family`. -/
def locatorKey (block : Address) : Array Aiur.G :=
  #[Aiur.G.ofNat 256] ++ block.hash.data.map Aiur.G.ofUInt8

theorem locatorKey_ne_tag {block addr : Address} (b : block.hash.size = 32)
    (a : addr.hash.size = 32) :
    locatorKey block ≠ addr.hash.data.map Aiur.G.ofUInt8 := by
  intro same
  have eq := congrArg Array.size same
  simp only [locatorKey, Array.size_append, Array.size_map] at eq
  change block.hash.data.size = 32 at b
  change addr.hash.data.size = 32 at a
  rw [b, a] at eq
  cases eq

/-- Ordinary byte scope and the address-only reverse lookup used by IxVM-A. -/
structure WitnessScope where
  addrs : Std.HashSet Address
  /-- The least authenticated recursor address for each installed family. -/
  heads : Std.HashMap Address Address := {}
  form : ModelForm := .locators

/-- `closure`, the closure of `roots` under the edges of `closureFromRoots`,
    extended for the blocks the claim's checker installs: the safe inductive
    blocks reached from `roots` without entering an address of `assumed`. Each brings every
    recursor record that eliminates it (`recursorOwnersByBlock`), closed again;
    what a recursor reaches outside `assumed` is installed in turn, to a fixed
    point. The address hint is selected in lexicographic byte order.
    An assumed block is not installed. Unsafe blocks receive no hint. The index is built only when a
    safe inductive block is installed. Mirrors Rust
    `ixon::witness::witness_scope`. -/
partial def withRecursors (env : Ixon.Env) (closure : Std.HashSet Address)
    (roots : Array Address) (assumed : Std.HashSet Address := {})
    (form : ModelForm := .locators) : WitnessScope := Id.run do
  let isBlock (a : Address) : Bool :=
    match env.consts.get? a with
    | some lc => match lc.peekTag with
      | .ok .muts => (lc.get?.map isSafeInductiveBlock).getD false
      | _ => false
    | none => false
  let skip (a : Address) : Bool := assumed.contains a
  let (installed0, reached) :=
    if assumed.isEmpty then (closure, closure.toArray)
    else closureExtend env {} roots skip
  let mut installed := installed0
  let mut pending := reached.filter isBlock
  if pending.isEmpty then return { addrs := closure, form }
  let index := recursorOwnersByBlock env
  let mut closure := closure
  let mut heads : Std.HashMap Address Address := {}
  while !pending.isEmpty do
    let mut recs : Array Address := #[]
    for b in pending do
      let owners := index.getD b #[]
      if form == .locators then
        if let some first := owners.find? (fun a => familyOwner? env a == some b) then
          heads := heads.insert b first
      recs := recs ++ owners
    closure :=
      (closureExtend env closure (recs.filter (!closure.contains ·))).1
    let (installed', added) := closureExtend env installed recs skip
    installed := installed'
    pending := added.filter isBlock
  return { addrs := closure, heads, form }

/-- The witness scope for `roots` under the assumption leaves `assumed`, in
    `form`: `closureFromRoots`
    extended by `withRecursors`. -/
partial def witnessScope (env : Ixon.Env) (roots : Array Address)
    (assumed : Std.HashSet Address := {}) (form : ModelForm := .locators) : WitnessScope :=
  withRecursors env (closureExtend env {} roots).1 roots
    assumed form

/-- The byte scope of a witness for `roots` with no assumptions
    (`witnessScope`). -/
partial def scopeFromRoots (env : Ixon.Env) (roots : Array Address) :
    Std.HashSet Address :=
  (witnessScope env roots).addrs

/-- Build the `ixon_serde_test` / `ixon_serde_blake3_bench` IOBuffer. -/
def buildSerdeIOBuffer (ixonEnv : Ixon.Env) : Aiur.IOBuffer × Nat :=
  ixonEnv.consts.valuesIter.fold (init := (default, 0)) fun (ioBuffer, i) lc =>
    let bytes := lc.rawBytes
    (ioBuffer.extend 0 #[.ofNat i] (bytes.data.map .ofUInt8), i + 1)

/-- Encode a `Lean.ReducibilityHints` as a single `G` per the convention
    `load_constant_hint` decodes (opaque → 0, abbrev → 0xFFFFFFFF,
    regular n → clamp(1 + n, 0xFFFFFFFE)). -/
private def hintToG : Lean.ReducibilityHints → Aiur.G
  | .opaque => .ofNat 0
  | .abbrev => .ofNat 0xFFFFFFFF
  | .regular n => .ofNat (min (1 + n.toNat) 0xFFFFFFFE)

/-- Populate the ordinary address-keyed streams. Family locators are
    transported separately from the 32-field numeric hint keys. -/
def addScopedEntries (env : Ixon.Env) (scope : Std.HashSet Address) (io : Aiur.IOBuffer)
    (heads : Std.HashMap Address Address := {}) (form : ModelForm := .locators) :
    Aiur.IOBuffer := Id.run do
  let mut io := io
  for a in scope do
    let key := a.hash.data.map Aiur.G.ofUInt8
    if let some lc := env.consts[a]? then
      io := io.extend 2 key (lc.rawBytes.data.map .ofUInt8)
    if let some h := env.anonHints[a]? then
      io := io.extend 3 key #[hintToG h]
    if let some bytes := env.blobs[a]? then
      io := io.extend 4 key (bytes.data.map .ofUInt8)
    if form == .locators then
      if let some recBlock := heads[a]? then
        io := io.extend 3 (locatorKey a) (recBlock.hash.data.map .ofUInt8)
  return io

def addWitnessScope (env : Ixon.Env) (scope : WitnessScope) (io : Aiur.IOBuffer) :
    Aiur.IOBuffer :=
  addScopedEntries env scope.addrs io scope.heads scope.form

def addEntries (env : Ixon.Env) (keep : Address → Bool) (io : Aiur.IOBuffer)
    (form : ModelForm := .locators) : Aiur.IOBuffer := Id.run do
  let mut scope : Std.HashSet Address := {}
  for a in env.consts.keys do
    if keep a then scope := scope.insert a
  for a in env.blobs.keys do
    if keep a then scope := scope.insert a
  for a in env.anonHints.keys do
    if keep a then scope := scope.insert a
  let mut heads : Std.HashMap Address Address := {}
  if form == .locators then
    for (block, owners) in recursorOwnersByBlock env do
      if keep block then
        if let some first := owners.find? (fun x => keep x && familyOwner? env x == some block) then
          heads := heads.insert block first
  return addScopedEntries env scope io heads form

/-- A ready-to-run Aiur invocation: function name to dispatch, public
    input (`Array G`), and the IOBuffer pre-populated with every
    blake3-keyed witness payload the entrypoint will demand. -/
structure ClaimWitness where
  funcName      : Lean.Name
  input         : Array Aiur.G
  inputIOBuffer : Aiur.IOBuffer
  deriving Inhabited

/-- Convert an `Address` to its `Array G` IOBuffer-key form. -/
@[inline] private def addrKey (a : Address) : Array Aiur.G :=
  a.hash.data.map .ofUInt8

/-- An `Address` as 8 packed-4-LE-byte field elements: the `verify_claim`
    public-input (and ch-0 key) form. Must match the in-circuit `b3_pack`. -/
@[inline] def packedDigestKey (a : Address) : Array Aiur.G :=
  let h := a.hash.data
  (Array.range 8).map fun i =>
    .ofNat (h[4*i]!.toNat + 256 * h[4*i+1]!.toNat
      + 65536 * h[4*i+2]!.toNat + 16777216 * h[4*i+3]!.toNat)

/-- Look up the `AssumptionTree` at `root` in the caller-supplied
    `trees` map and seed its serialized bytes at key=`root` in
    `ioBuffer`. -/
private def seedTreeAt (root : Address)
    (trees : Std.HashMap Address Ix.AssumptionTree)
    (ioBuffer : Aiur.IOBuffer) : Except String Aiur.IOBuffer :=
  match trees.get? root with
  | some tree =>
    let bytes := Ix.AssumptionTree.ser tree
    .ok (ioBuffer.extend 1 (addrKey tree.root) (bytes.data.map .ofUInt8))
  | none => .error s!"no assumption tree supplied for root {root}"

/-- The constants the role binding names: every bound role and (when
    `!assumeBinding`) every proof evidence theorem the environment carries. -/
def bindingRoots (env : Ixon.Env) (assumeBinding : Bool := false) : Array Address := Id.run do
  let some binding := env.roleBinding | return #[]
  let some table := Ix.Kernel.RoleTable.ofBytes binding.bytes | return #[]
  let mut roots := table.bound.map (·.2)
  unless assumeBinding do
    for (_, entries) in table.evidence do
      for e in entries do
        if let .proof a := e then roots := roots.push a
  return roots.filter env.consts.contains

/-- Seed the environment's role binding on channel 6, keyed by its hash: the
    circuit reads a claim's roles there. -/
def seedBinding (env : Ixon.Env) (ioBuffer : Aiur.IOBuffer) : Aiur.IOBuffer :=
  match env.roleBinding with
  | some binding =>
    ioBuffer.extend 6 (addrKey binding.address) (binding.bytes.data.map .ofUInt8)
  | none => ioBuffer

/-- The witness scope for `target` with no assumptions (`witnessScope`): the
    closure of `target` together with every primitive address present in
    `env`, the role binding's constants (`bindingRoots`) and user axioms, all
    as walk ROOTS. -/
def closureScopeFrom (env : Ixon.Env) (target : Address)
    (assumeBinding : Bool := false) (form : ModelForm := .locators) : WitnessScope :=
  witnessScope env
    (#[target] ++ Ix.primAddrSet.toArray.filter env.consts.contains
      ++ bindingRoots env assumeBinding ++ Ix.ClaimContext.userAxioms env) {} form

/-- The full witness byte scope for `target` (`closureScopeFrom`): the closure
    of `target` together with every primitive address present in `env`, the
    role binding's constants (`bindingRoots`) and user axioms, all as walk
    ROOTS, with every safe inductive block's recursors. -/
def closureFrom (env : Ixon.Env) (target : Address)
    (assumeBinding : Bool := false) : Std.HashSet Address :=
  (closureScopeFrom env target assumeBinding).addrs

/-- Seed on channel 1 every assumption tree a run of `claim` reads
    (`KernelClaim::load_assumption_tree`), each under its root, in this order: a
    `checkEnv` claim's owned tree or a `contains` claim's tree; the axioms tree of a
    typing claim's context, which `KernelRoles::load_role_ctx` reads; the claim's
    assumption tree. Each comes from `trees`; the axioms tree, when `trees` lacks it, is
    the environment's own (`Ix.ClaimContext.userAxiomTree` of `env`, which must be bound)
    when its root is the context's. `buildClaimWitness` and the distributed route of
    `ix prove` (`Ix.Cli.FormalAiur.distributedStreams`) seed a claim's trees here. -/
def seedClaimTrees (env : Ixon.Env) (claim : Ix.Claim)
    (trees : Std.HashMap Address Ix.AssumptionTree) (ioBuffer : Aiur.IOBuffer) :
    Except String Aiur.IOBuffer := do
  let seedAsm asm buf := match asm with
    | some r => seedTreeAt r trees buf
    | none => .ok buf
  let seedAxioms (ctx : Ix.ClaimContext) (buf : Aiur.IOBuffer) : Except String Aiur.IOBuffer :=
    match ctx.axioms with
    | none => .ok buf
    | some axRoot =>
      if trees.contains axRoot then
        seedTreeAt axRoot trees buf
      else match Ix.ClaimContext.userAxiomTree env with
      | some axTree =>
        if axTree.root == axRoot then
          let bytes := Ix.AssumptionTree.ser axTree
          .ok (buf.extend 1 (addrKey axTree.root) (bytes.data.map .ofUInt8))
        else .error s!"no assumption tree supplied for axioms root {axRoot}"
      | none => .error s!"no assumption tree supplied for axioms root {axRoot}"
  match claim with
  | .check ctx _ asm | .eval ctx _ _ asm => seedAsm asm (← seedAxioms ctx ioBuffer)
  | .checkEnv ctx root asm => seedAsm asm (← seedAxioms ctx (← seedTreeAt root trees ioBuffer))
  | .contains tree _ => seedTreeAt tree trees ioBuffer
  | .reveal .. | .catalog .. | .binding .. | .compile .. | .elab .. => pure ioBuffer

/-- Serializes `claim`, seeds its bytes at `key = blake3(claim)`, and
    populates the IOBuffer with the `closureFrom` byte scope of every
    address the claim variant names, then the assumption trees its run reads
    (`seedClaimTrees`, from the caller-supplied `trees`). -/
def buildClaimWitness (env : Ixon.Env) (claim : Ix.Claim)
    (trees : Std.HashMap Address Ix.AssumptionTree := {}) (form : ModelForm := .locators) :
    Except String ClaimWitness := do
  let env ← withDefaultRoleBinding env form
  let claimBytes := Ix.Claim.ser claim
  let digestKey := packedDigestKey (Address.blake3 claimBytes)
  let mut ioBuffer : Aiur.IOBuffer := seedBinding env default
  ioBuffer := ioBuffer.extend 0 digestKey (claimBytes.data.map .ofUInt8)
  let customAxiomsOf (ctx : Ix.ClaimContext) : Array Address :=
    (ctx.axioms.bind trees.get?).map (·.leaves) |>.getD #[]
  let assumedOf (asm : Option Address) : Std.HashSet Address :=
    (asm.bind trees.get?).map (·.leaves.foldl (·.insert ·) {}) |>.getD {}
  match claim with
  | .check ctx addr asm =>
    let roots := #[addr]
      ++ Ix.primAddrSet.toArray.filter env.consts.contains
      ++ bindingRoots env ctx.bindingAssumed
      ++ Ix.ClaimContext.userAxioms env
      ++ customAxiomsOf ctx
    ioBuffer := addWitnessScope env (witnessScope env roots (assumedOf asm) form) ioBuffer
  | .eval ctx input output asm =>
    -- `.eval` always validates the role binding (validator 3, ignoring `ctx.bindingAssumed`),
    -- so its witness must always include role-binding evidence (`bindingRoots env false`).
    let roots := #[input, output]
      ++ Ix.primAddrSet.toArray.filter env.consts.contains
      ++ bindingRoots env false
      ++ Ix.ClaimContext.userAxioms env
      ++ customAxiomsOf ctx
    ioBuffer := addWitnessScope env (witnessScope env roots (assumedOf asm) form) ioBuffer
  | .checkEnv ctx root asm =>
    let some ownedTree := trees.get? root
      | throw s!"no assumption tree supplied for root {root}"
    let roots := ownedTree.leaves
      ++ Ix.primAddrSet.toArray.filter env.consts.contains
      ++ bindingRoots env ctx.bindingAssumed
      ++ Ix.ClaimContext.userAxioms env
      ++ customAxiomsOf ctx
    ioBuffer := addWitnessScope env (witnessScope env roots (assumedOf asm) form) ioBuffer
  | .reveal comm _info _binders =>
    ioBuffer := addWitnessScope env (closureScopeFrom env comm (form := form)) ioBuffer
  | .contains .. => pure ()
  | .binding _ bound =>
    unless env.roleBinding.map (·.address) == some bound do
      throw s!"the environment's role binding is not {bound}"
    let roots := Ix.primAddrSet.toArray.filter env.consts.contains ++ bindingRoots env
    ioBuffer := addWitnessScope env (witnessScope env roots {} form) ioBuffer
  | .catalog .. =>
    throw "catalog claims have no single-run witness; they are formed by \
aggregating their members' check-env claims"
  | .compile .. =>
    -- A compile claim is formed and verified by the IxCC certificate checker
    -- (`compile-v2`), never by an IxVM circuit run.
    throw "compile claims have no IxVM witness; they are verified by the \
IxCC certificate checker"
  | .elab .. =>
    -- An elaboration claim is proved and verified by one of the four certified
    -- frontend circuits (`Ix.Frontend.Circuit.Witness`), never by IxVM.
    throw "elab claims have no IxVM witness; use `ix prove elab` with a certified frontend circuit"
  ioBuffer ← seedClaimTrees env claim trees ioBuffer
  return { funcName := `verify_claim
           input := digestKey, inputIOBuffer := ioBuffer }

/-- The owned constants a shard claim may name: `owned` without those outside
    Lean's logic (unsafe or partial, or projected from such a block;
    `Ixon.Env.outsideLogicAt`) and those that use an inert axiom (`inertUsers`),
    which IxVM refuses as seeds or on their walks. The rest stays closed under
    the claim walk: a safe constant references no unsafe one
    (`KernelCheck::assert_safety`), and a constant that uses no inert axiom
    references none that does, so no walk from it reaches what is left out.
    `inert` must be `inertUsers env`. -/
def claimableOwned (env : Ixon.Env) (owned : Array Address)
    (inert : Std.HashSet Address := inertUsers env) : Except String (Array Address) := do
  if owned.isEmpty then throw "shardCheckEnvClaim: empty owned set"
  let kept := dropUnclaimable env owned inert
  if kept.isEmpty then
    throw s!"shardCheckEnvClaim: all {owned.size} owned constant(s) are unsafe or partial, \
      outside Lean's logic, or use an inert axiom; IxVM certifies none of them"
  pure kept

/-- The assumption leaves of a `checkEnv` claim, from its tree in `trees`. -/
def claimAssumed (claim : Ix.Claim) (trees : Std.HashMap Address Ix.AssumptionTree) :
    Std.HashSet Address :=
  match claim with
  | .checkEnv _ _ (some asm) =>
    (trees.get? asm).map (·.leaves.foldl (·.insert ·) {}) |>.getD {}
  | _ => {}

/-- The shard claim over `owned`, already `claimableOwned`, under the bound
    `env`. -/
private def shardTrees (env : Ixon.Env) (owned : Array Address)
    (ctx : Ix.ClaimContext) (axioms : Option Ix.AssumptionTree) :
    Except String (Ix.Claim × Std.HashMap Address Ix.AssumptionTree) := do
  let ownedSet : Std.HashSet Address := owned.foldl (·.insert ·) {}
  let litIdx := LitRoleIndex.ofEnv env
  let frontier : Array Address := Id.run do
    let mut fs : Std.HashSet Address := {}
    for o in owned do
      match env.getConst? o with
      | none => pure ()
      | some c =>
        for r in walkEdgesWithLits o c litIdx do
          if !ownedSet.contains r && env.consts.contains r then fs := fs.insert r
    return fs.toArray
  let some ownedTree := Ix.AssumptionTree.canonical owned
    | .error "shardCheckEnvClaim: empty owned set"
  let asmTree? := Ix.AssumptionTree.canonical frontier
  let claim := Ix.Claim.checkEnv ctx ownedTree.root (asmTree?.map (·.root))
  let mut trees : Std.HashMap Address Ix.AssumptionTree :=
    ({} : Std.HashMap Address Ix.AssumptionTree).insert ownedTree.root ownedTree
  if let some axTree := axioms then
    trees := trees.insert axTree.root axTree
  match asmTree? with
  | some asmTree => trees := trees.insert asmTree.root asmTree
  | none => pure ()
  pure (claim, trees)

/-- Data shared by all shard claims under the same binding policy. -/
structure ShardWitnessInputs where
  context : Ix.ClaimContext
  axioms : Option Ix.AssumptionTree
  commonRoots : Array Address

def ShardWitnessInputs.ofEnv (env : Ixon.Env) (assumeBinding : Bool) :
    Except String ShardWitnessInputs := do
  let some binding := env.roleBinding | throw "claim context: the environment carries no role binding"
  let ax := Ix.ClaimContext.userAxioms env
  let tree := Ix.AssumptionTree.canonical ax
  let ctx ← Ix.ClaimContext.ofBinding binding.address assumeBinding
  return { context := { ctx with axioms := tree.map (·.root) }, axioms := tree,
           commonRoots := Ix.primAddrSet.toArray.filter env.consts.contains ++ bindingRoots env assumeBinding ++ ax }

def shardCheckEnvClaimTreesOf (env : Ixon.Env) (owned : Array Address) (assumeBinding : Bool) :
    Except String (Ix.Claim × Std.HashMap Address Ix.AssumptionTree) := do
  let inputs ← ShardWitnessInputs.ofEnv env assumeBinding
  shardTrees env owned inputs.context inputs.axioms

/-- The kernel shard claim and its canonical subject/assumption trees, without
    constructing the witness byte closure. Its owned tree holds the
    `claimableOwned` constants of `owned`. `inert` must be `inertUsers env`
    (binding `env` to the default role table does not change it); a caller
    building many shard claims over one environment computes it once. -/
def shardCheckEnvClaimTrees (env : Ixon.Env) (owned : Array Address)
    (assumeBinding : Bool := false) (inert : Std.HashSet Address := inertUsers env) :
    Except String (Ix.Claim × Std.HashMap Address Ix.AssumptionTree) := do
  let env ← withDefaultRoleBindingVerify env
  shardCheckEnvClaimTreesOf env (← claimableOwned env owned inert) assumeBinding

/-- Claim/tree construction plus the byte closure needed by a Lean-built shard
    witness. -/
def shardCheckEnvClaim (env : Ixon.Env) (owned : Array Address)
    (assumeBinding : Bool := false) (inert : Std.HashSet Address := inertUsers env)
    (form : ModelForm := .locators) :
    Except String (Ix.Claim × Std.HashSet Address × Std.HashMap Address Ix.AssumptionTree) := do
  let env ← withDefaultRoleBinding env form
  let owned ← claimableOwned env owned inert
  let (claim, trees) ← shardCheckEnvClaimTreesOf env owned assumeBinding
  let primitiveRoots := Ix.primAddrSet.toArray.filter env.consts.contains
  let closure := witnessScope env
    (owned ++ primitiveRoots ++ bindingRoots env assumeBinding ++ Ix.ClaimContext.userAxioms env)
    (claimAssumed claim trees) form
  pure (claim, closure.addrs, trees)

@[inline] private def pushByteAsTagN0 (out : ByteArray) (b : UInt8) : ByteArray :=
  if b < 128 then out.push b
  else (out.push 128).push (b - 128)

private def pushByteSliceAsTagN0 (out : ByteArray) (buf : ByteArray) (off len : Nat) : ByteArray := Id.run do
  let mut out := Aiur.Ixon.tagN0 out len.toUInt64
  for i in [off : off + len] do
    out := pushByteAsTagN0 out (buf.get! i)
  return out

private def pushBytesAsTagN0 (out : ByteArray) (bs : ByteArray) : ByteArray :=
  pushByteSliceAsTagN0 out bs 0 bs.size

private def pushAddrKeyAsTagN0 (out : ByteArray) (a : Address) : ByteArray :=
  pushByteSliceAsTagN0 out a.hash 0 a.hash.size

private def pushGsAsTagN0 (out : ByteArray) (xs : Array Aiur.G) : ByteArray :=
  xs.foldl (fun o x => Aiur.Ixon.tagN0 o x.val) (Aiur.Ixon.tagN0 out xs.size.toUInt64)

private def shardTreesWithGraph (env : Ixon.Env) (graph : EnvGraph) (owned : Array Address)
    (ctx : Ix.ClaimContext) (axioms : Option Ix.AssumptionTree) :
    Except String (Ix.Claim × Std.HashMap Address Ix.AssumptionTree) := do
  let ownedSet : Std.HashSet Address := owned.foldl (·.insert ·) {}
  let frontier : Array Address := Id.run do
    let mut fs : Std.HashSet Address := {}
    for o in owned do
      for r in graph.walkEdges.getD o #[] do
        if !ownedSet.contains r && env.consts.contains r then fs := fs.insert r
    return fs.toArray
  let some ownedTree := Ix.AssumptionTree.canonical owned
    | .error "shardCheckEnvClaim: empty owned set"
  let asmTree? := Ix.AssumptionTree.canonical frontier
  let claim := Ix.Claim.checkEnv ctx ownedTree.root (asmTree?.map (·.root))
  let mut trees : Std.HashMap Address Ix.AssumptionTree :=
    ({} : Std.HashMap Address Ix.AssumptionTree).insert ownedTree.root ownedTree
  if let some axTree := axioms then
    trees := trees.insert axTree.root axTree
  match asmTree? with
  | some asmTree => trees := trees.insert asmTree.root asmTree
  | none => pure ()
  pure (claim, trees)

/-- Build a shard's `IXAIURI\0` invocation bytes directly from raw `LazyConstant` slices
using the precomputed `EnvGraph`, avoiding per-shard deserialization and `Array Aiur.G`
materialization. -/
def buildOwnedShardInvocation (env : Ixon.Env) (graph : EnvGraph) (inputs : ShardWitnessInputs)
    (owned : Array Address) (form : ModelForm := .locators) : Except String (Ix.Claim × ByteArray) := do
  let (claim, trees) ← shardTreesWithGraph env graph owned inputs.context inputs.axioms
  let roots := owned ++ inputs.commonRoots
  let scope := withRecursors env (closureFromRootsWithGraph env graph roots) roots (claimAssumed claim trees) form
  let closure := scope.addrs
  let claimBytes := Ix.Claim.ser claim
  let digestKey := packedDigestKey (Address.blake3 claimBytes)
  -- Pre-count streams and estimate byte capacity to avoid reallocations.
  let mut streamCount : Nat := 1 + trees.size + (if env.roleBinding.isSome then 1 else 0)
  let mut estBytes : Nat := 1024 + claimBytes.size * 2
  for a in closure do
    if let some lc := env.consts[a]? then
      streamCount := streamCount + 1
      estBytes := estBytes + 48 + lc.len + (lc.len / 2)
    if env.anonHints.contains a then
      streamCount := streamCount + 1
      estBytes := estBytes + 48
    if let some bs := env.blobs[a]? then
      streamCount := streamCount + 1
      estBytes := estBytes + 48 + bs.size + (bs.size / 2)
    if let some recBlock := scope.heads[a]? then
      streamCount := streamCount + 1
      estBytes := estBytes + 52 + recBlock.hash.size * 2
  let entry := "IxVM::verify_claim".toUTF8
  let mut out := ByteArray.emptyWithCapacity estBytes
  out := out.append "IXAIURI\x00".toUTF8
  out := Aiur.Ixon.tagN0 out 1
  out := (Aiur.Ixon.tagN0 out entry.size.toUInt64).append entry
  out := pushGsAsTagN0 out digestKey
  out := Aiur.Ixon.tagN0 out streamCount.toUInt64
  -- Channel 6: role binding
  if let some binding := env.roleBinding then
    out := Aiur.Ixon.tagN0 out 6
    out := pushAddrKeyAsTagN0 out binding.address
    out := pushBytesAsTagN0 out binding.bytes
  -- Channel 0: claim bytes
  out := Aiur.Ixon.tagN0 out 0
  out := pushGsAsTagN0 out digestKey
  out := pushBytesAsTagN0 out claimBytes
  -- Channel 1: assumption / owned / axiom trees
  for (root, tree) in trees do
    let bytes := Ix.AssumptionTree.ser tree
    out := Aiur.Ixon.tagN0 out 1
    out := pushAddrKeyAsTagN0 out root
    out := pushBytesAsTagN0 out bytes
  for a in closure do
    if let some lc := env.consts[a]? then
      out := Aiur.Ixon.tagN0 out 2
      out := pushAddrKeyAsTagN0 out a
      out := pushByteSliceAsTagN0 out lc.buf lc.off lc.len
    if let some h := env.anonHints[a]? then
      out := Aiur.Ixon.tagN0 out 3
      out := pushAddrKeyAsTagN0 out a
      out := Aiur.Ixon.tagN0 out 1
      out := Aiur.Ixon.tagN0 out (hintToG h).val
    if let some bytes := env.blobs[a]? then
      out := Aiur.Ixon.tagN0 out 4
      out := pushAddrKeyAsTagN0 out a
      out := pushBytesAsTagN0 out bytes
    if let some recBlock := scope.heads[a]? then
      out := Aiur.Ixon.tagN0 out 3
      out := pushGsAsTagN0 out (locatorKey a)
      out := pushAddrKeyAsTagN0 out recBlock
  return (claim, out)

/-- Build a shard already partitioned by `ownedConstsPer` under the same bound
environment. A split inherits its parent's filtered owned addresses. -/
def buildOwnedShardWitness (env : Ixon.Env) (inputs : ShardWitnessInputs) (owned : Array Address)
    (form : ModelForm := .locators) :
    Except String (Ix.Claim × ClaimWitness) := do
  let (claim, trees) ← shardTrees env owned inputs.context inputs.axioms
  let scope := witnessScope env (owned ++ inputs.commonRoots) (claimAssumed claim trees) form
  let claimBytes := Ix.Claim.ser claim
  let digestKey := packedDigestKey (Address.blake3 claimBytes)
  let mut ioBuffer := seedBinding env default
  ioBuffer := ioBuffer.extend 0 digestKey (claimBytes.data.map .ofUInt8)
  ioBuffer := addWitnessScope env scope ioBuffer
  for (root, _) in trees do
    ioBuffer ← seedTreeAt root trees ioBuffer
  return (claim, { funcName := `verify_claim, input := digestKey, inputIOBuffer := ioBuffer })

/-- Variant of `buildShardCheckEnvWitness` when `env` already carries its role
    binding (`withDefaultRoleBinding`) and `owned` is already `claimableOwned`
    (e.g. from one-pass shard partitioning or `Ix.Shard.partitionOwned`). -/
def buildShardCheckEnvWitnessOf (env : Ixon.Env) (owned : Array Address)
    (assumeBinding : Bool := false) (form : ModelForm := .locators) :
    Except String (Ix.Claim × ClaimWitness) := do
  buildOwnedShardWitness env (← ShardWitnessInputs.ofEnv env assumeBinding) owned form

/-- Variant of `buildShardCheckEnvWitness`: THIN frontier asm (see
    `shardCheckEnvClaimTrees`) with the `closureFrom` byte scope. -/
def buildShardCheckEnvWitness (env : Ixon.Env) (owned : Array Address)
    (assumeBinding : Bool := false) (inert : Std.HashSet Address := inertUsers env)
    (form : ModelForm := .locators) :
    Except String (Ix.Claim × ClaimWitness) := do
  let env ← withDefaultRoleBinding env form
  let owned ← claimableOwned env owned inert
  buildOwnedShardWitness env (← ShardWitnessInputs.ofEnv env assumeBinding) owned form

/-- Canonical merkle tree over every const address of `env` a claim may name
    (`claimableConsts`): the owned tree of a `checkEnv` claim on the whole of
    `env`, which leaves out the unsafe and partial constants and those that use
    an inert axiom, which IxVM refuses. -/
def envCanonicalTree (env : Ixon.Env) : Option Ix.AssumptionTree :=
  Ix.AssumptionTree.canonical (claimableConsts env)

/-- Subject-only `verify_const` witness. -/
def buildVerifyConst (env : Ixon.Env) (target : Address) (form : ModelForm := .locators) :
    Except String ClaimWitness := do
  let env ← withDefaultRoleBinding env form
  let some binding := env.roleBinding
    | throw "verify_const: the environment carries no role binding"
  let ioBuffer :=
    addWitnessScope env (closureScopeFrom env target (form := form)) (seedBinding env default)
  return { funcName := `verify_const
           input := addrKey binding.address ++ addrKey target, inputIOBuffer := ioBuffer }

end IxVM.ClaimHarness

end
