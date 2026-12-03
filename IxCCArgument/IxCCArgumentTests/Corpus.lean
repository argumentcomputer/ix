import IxCCArgument.EnvAdmission
import Ix.IxVM.ClaimHarness

/-!
# Lemma B's data hypotheses on the committed corpus (`IxCCArgumentTests.Corpus`)

For a committed role-bound closure, the data an honest IxVM `checkEnv` run would be given meets
every hypothesis of `IxCC.Argument.admits_of_ixvm` that is a fact about data, checked here by
computation (`nonVacuity`):

* the IxCC side: the bytes decode (`decodeAnonymousEnv`), the binding admits a table (`EnvTable`),
  `readEnv` reads the closure, and the reading keys the closure's main constant;
* the claims: IxVM's own claim builder (`IxVM.ClaimHarness.shardCheckEnvClaimTrees`, over every
  record of the closure, loaded by the root package's `Ixon.deEnv`) builds a `checkEnv` claim that
  is in scope (`InScopeTyping`: no user axioms, no assumption tree, not a literal class), whose
  context names the closure's binding address, and which round-trips through the claim codec; the
  `binding` claim at that address round-trips too;
* the seeds: the claim's owned leaves are exactly `seedList` and inert use is silent with the
  record kinds (`inertUseSilentB`; so `SeedsAre`, by `seedsAre_iff_seedList`), the leaves are IxVM's
  `claimableConsts`, and the root package's `inertUsers` agrees with IxVM's view;
* the view `{ env := ixonEnvOf env, trees := [owned tree] }` satisfies `ClaimSeeds` (the tree's
  root is the claim's), `ViewHolds` and `SelfHashed`.

What is not checked here: the two `IxVMAccepts` hypotheses (that IxVM's circuit accepts the two
claims, a prover run), and the two `Prop` hypotheses `CircuitComposedWith X` and
`IxVMReadsIxCC X` (theorems to be proved, not data).

`census` reports what IxCK's reading installs at derived keys (`Key.aux`): the in-process modeller's
families, the projection functions of modeled structures, and the projection tables.

`IxCCArgumentTests.NonVacuity` runs `nonVacuity` on `fib` at elaboration; the executable
`argument-corpus` (`IxCCArgumentTests.CorpusMain`) runs the census and `nonVacuity` over every
committed closure.
-/

set_option autoImplicit false

namespace IxCC.Argument.Tests

open IxCC.Argument

/-- The fixture's bytes, found from the repository root or the package directory. -/
def loadFixture (rel : String) : IO ByteArray := do
  for base in ["", "../", "../../"] do
    let p : System.FilePath := base ++ rel
    if ← p.pathExists then return ← IO.FS.readBinFile p
  throw (IO.userError s!"fixture not found: {rel}")

def check (what : String) (ok : Bool) : IO Unit := do
  if ok then IO.println s!"  ok   {what}"
  else throw (IO.userError s!"FAILED {what}")

/-- Two address lists hold the same addresses. -/
def sameSet (xs ys : List _root_.Address) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

def claimRoundTrips (c : Ix.Claim) : Bool :=
  match Ix.Claim.de (Ix.Claim.ser c) with
  | .ok c' => c' == c
  | .error _ => false

/-- A record's kind, as `SilentKind` reads it. -/
def kindWord (c : _root_.Ixon.Constant) : String :=
  match c.info with
  | .axio a => if a.isUnsafe then "unsafe axiom" else "axiom"
  | .defn d => match d.kind with
    | .opaq => "opaque"
    | .thm => "theorem"
    | .defn => "definition"
  | .quot _ => "quotient"
  | .recr _ => "recursor"
  | .muts _ => "block"
  | _ => "projection"

/-- A silent role's binding: unbound, or the kind of its record, whether that kind is silent
there, and whether the record uses an inert axiom. -/
def silentRoleLine (env : IxCC.Ixon.V3.Env) (t : Ix.Kernel.RoleTable) (r : Ix.Kernel.Role) :
    String :=
  match t.addressOf? r with
  | none => s!"{repr r} unbound"
  | some x =>
    let use := if (inertUsersOf env).contains x then "inert user" else "seed"
    match IxVM.Consistency.recordOf (ixonEnvOf env) x with
    | none => s!"{repr r} no record"
    | some c =>
      s!"{repr r} {kindWord c} ({if silentKindB r c then "silent kind" else "NOT a silent kind"}, \
        {use})"

/-- **The non-vacuity check on one closure.** -/
def nonVacuity (rel : String) : IO Unit := do
  IO.println s!"non-vacuity: {rel}"
  let bytes ← loadFixture rel
  -- the IxCC side
  let env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv bytes)
  let some b := env.binding | throw (IO.userError "the closure is not role-bound")
  let t ← match Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash
      { address := IxCC.Src.KernelFront.kaddr b.address, bytes := b.bytes } with
    | .ok t => pure t
    | .error _ => throw (IO.userError "the binding does not admit")
  check "EnvTable: the binding admits a table" true
  let r ← match IxCC.Correct.readEnv env IxCC.Src.KernelFront.defaultLimits with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"readEnv refused: {e}")
  check s!"readEnv reads the closure ({r.kenv.consts.length} constants)" true
  match env.main with
  | some m => check "the reading keys the main constant" (r.keyAt m).isSome
  | none => IO.println "  --   no main constant recorded; keyAt not checked"
  -- the claims, by IxVM's own builder over the root package's load of the same bytes
  let rootEnv ← IO.ofExcept (_root_.Ixon.deEnv bytes)
  let records := (IxCC.Src.KernelFront.recordsOf env).toList.map Prod.fst
  check s!"the root package loads the same {records.length} records"
    (sameSet records (rootEnv.consts.toList.map Prod.fst))
  let (cA, trees) ← IO.ofExcept
    (IxVM.ClaimHarness.shardCheckEnvClaimTrees rootEnv (rootEnv.consts.toArray.map Prod.fst))
  let .checkEnv ctx root asm := cA | throw (IO.userError "the builder did not build a checkEnv claim")
  check "InScopeTyping: no user axioms" ctx.axioms.isNone
  check "InScopeTyping: no assumption tree" asm.isNone
  check "InScopeTyping: not a literal class" (!ctx.literalClass)
  check "the context names the closure's binding address"
    (ctx.binding == IxCC.Src.KernelFront.kaddr b.address)
  check "the checkEnv claim round-trips (Claim.de (Claim.ser c) = .ok c)" (claimRoundTrips cA)
  check "the binding claim round-trips" (claimRoundTrips (.binding ctx.spec ctx.binding))
  let some owned := trees[root]? | throw (IO.userError "no owned tree at the claim's root")
  check "ClaimSeeds: the owned tree's root is the claim's" (IxVM.Refinement.treeRoot owned == root)
  let seeds := IxVM.Refinement.treeLeaves owned
  -- the seeds
  let computed := seedList env
  check s!"SeedsAre: the owned leaves ({seeds.length}) are seedList ({computed.length})"
    (sameSet seeds computed)
  IO.println s!"  --   silent roles: {", ".intercalate (silentRoles.map (silentRoleLine env t))}"
  check "SeedsAre: inert use is silent, with the record kinds (InertUseSilent)"
    (inertUseSilentB env t)
  let claimable := (IxVM.ClaimHarness.claimableConsts rootEnv).toList
  check s!"the owned leaves are IxVM's claimableConsts ({claimable.length})"
    (sameSet seeds claimable)
  let inert := inertUsersOf env
  check "inertUsers agrees between the root package's load and IxVM's view"
    ((IxVM.ClaimHarness.inertUsers rootEnv).size == inert.size)
  let outside := records.filter (ixonEnvOf env).outsideLogicAt
  let silent := records.filter fun x => silentRoles.any fun r => t.addressOf? r == some x
  IO.println s!"  --   left out: {outside.length} outside Lean's logic, {inert.size} inert users \
    ({silent.length} records at silent roles)"
  -- the view
  let V : IxVM.Refinement.View := { env := ixonEnvOf env, trees := [owned] }
  let recOk := (IxCC.Src.KernelFront.recordsOf env).toList.all fun (x, bs) =>
    match V.env.consts.get? x with
    | some lc => lc.rawBytes == bs
    | none => false
  let blobOk := (IxCC.Src.KernelFront.blobsOf env).all fun (x, bs) => V.env.blobs.get? x == some bs
  let bindOk := match V.env.roleBinding with
    | some rb => rb.address == IxCC.Src.KernelFront.kaddr b.address && rb.bytes == b.bytes
    | none => false
  check "ViewHolds: records" recOk
  check "ViewHolds: blobs" blobOk
  check "ViewHolds: the binding" bindOk
  let selfRec := V.env.consts.toList.all fun (x, lc) => _root_.Address.blake3Pure lc.rawBytes == x
  let selfBlob := V.env.blobs.toList.all fun (x, bs) => _root_.Address.blake3Pure bs == x
  let selfBind := match V.env.roleBinding with
    | some rb => _root_.Address.blake3Pure rb.bytes == rb.address
    | none => true
  check "SelfHashed: records, blobs and the binding" (selfRec && selfBlob && selfBind)

/-! ## Over every committed closure -/

/-- The fixtures directory, from the repository root or the package directory. -/
def fixturesDir : IO System.FilePath := do
  for base in ["", "../", "../../"] do
    let p : System.FilePath := base ++ "IxCC/fixtures"
    if ← p.isDir then return p
  throw (IO.userError "fixtures not found")

/-- The derived shape of a key, if it is a derived key. -/
def derivedOf : Ix.Kernel.Key .anon → Option (Ix.Kernel.Key .anon × Ix.Kernel.Derived)
  | .aux b d => some (b, d)
  | _ => none

/-- One closure's census line, or why it has none. -/
def census (p : System.FilePath) : IO (Option (Nat × Nat × Nat)) := do
  let bytes ← IO.FS.readBinFile p
  let .ok env := IxCC.Ixon.V3.decodeAnonymousEnv bytes
    | IO.println s!"  {p}: does not decode"; return none
  if env.binding.isNone then IO.println s!"  {p}: unbound"; return none
  match IxCC.Correct.readEnv env IxCC.Src.KernelFront.defaultLimits with
  | .error e => IO.println s!"  {p}: readEnv refuses ({e.stage.word})"; return none
  | .ok r =>
    let aux := r.kenv.consts.filterMap fun c => derivedOf c.name
    let projFns := aux.filter fun (_, d) => d matches .projFn _
    let modeledStructs := (projFns.map (·.1)).eraseDups
    let families := aux.filter fun (_, d) => !(d matches .projFn _) && !(d matches .projTable)
    let tables := r.kenv.consts.filter fun c => c matches .projInfo _
    IO.println s!"  {p}: {(IxCC.Src.KernelFront.recordsOf env).size} records, \
      {r.kenv.consts.length} constants; {families.length} model-family constants, \
      {modeledStructs.length} modeled structures ({projFns.length} projection functions), \
      {tables.length} projection tables"
    return some (families.length, modeledStructs.length, tables.length)

/-- Every `.ixe` under the fixtures directory, sorted. -/
def allClosures : IO (Array System.FilePath) := do
  let dir ← fixturesDir
  let files ← dir.walkDir
  return (files.filter (·.extension == some "ixe")).qsort (·.toString < ·.toString)

/-! ## How far `readEnv` is from IxVM's stored forms (`plans/BRIDGE-V3.md`)

IxVM's consistency statement stores each claimed constant as the reader declares it, up to binder
data and ζ (`IxVM.Consistency.StoredAs`, `Annotates`). `storedCensus` decides, constant by constant,
whether IxCK's reading `r.kenv` stores what the reader declares in that sense: where it does not,
the aligned reading of BRIDGE-V3 changes the constant beyond its binder data. -/

/-- `Annotates t' t`, decided (depth-bounded by `fuel`). -/
def annB : Nat → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon → Bool
  | 0, _, _ => false
  | n + 1, t', t =>
    match t with
    | .letE _ v b _ => annB n t' (b.instantiate1Lift v)
    | _ =>
      match t', t with
      | .bvar i, .bvar j => i == j
      | .fvar i ty', .fvar j ty => i == j && annB n ty' ty
      | .sort l, .sort l' => decide (l = l')
      | .const k us, .const k' us' => decide (k = k') && decide (us = us')
      | .lit l, .lit l' => decide (l = l')
      | .app f' a', .app f a => annB n f' f && annB n a' a
      | .lam ty' b' _, .lam ty b _ => annB n ty' ty && annB n b' b
      | .forallE ty' b' _, .forallE ty b _ => annB n ty' ty && annB n b' b
      | .proj s i e', .proj s' i' e => decide (s = s') && i == i' && annB n e' e
      | _, _ => false

def annFuel : Nat := 100000

/-- Why `ci` does not store `ci₀` in `StoredAs`'s sense, or `none`. -/
def storedAsWhy (ci ci₀ : Ix.Kernel.ConstantInfo .anon) : Option String :=
  let cv := ci.toConstantVal
  let cv₀ := ci₀.toConstantVal
  if !(decide (cv.name = cv₀.name) && decide (cv.levelParams = cv₀.levelParams)) then
    some "header"
  else if !annB annFuel cv.type cv₀.type then some "type"
  else
    match ci, ci₀ with
    | .axiomInfo _, .axiomInfo _ => none
    | .defnInfo _ v h, .defnInfo _ v₀ h₀ =>
      if !annB annFuel v v₀ then some "value" else if !decide (h = h₀) then some "hint" else none
    | .thmInfo _ v, .thmInfo _ v₀ => if annB annFuel v v₀ then none else some "value"
    | .indInfo _ _, .indInfo _ _ => none
    | .ctorInfo _ nP nF, .ctorInfo _ nP₀ nF₀ => if nP == nP₀ && nF == nF₀ then none else some "counts"
    | .recInfo _ mI rP rules, .recInfo _ mI₀ rP₀ rules₀ =>
      if !(mI == mI₀ && rP == rP₀ && rules.length == rules₀.length) then some "counts"
      else if (rules.zip rules₀).all fun (rl, rl₀) =>
          decide (rl.ctor = rl₀.ctor) && rl.nfields == rl₀.nfields && annB annFuel rl.rhs rl₀.rhs
      then none else some "rules"
    | _, _ => some "kind"

def kindOf : Ix.Kernel.ConstantInfo .anon → String
  | .axiomInfo _ => "axiom" | .defnInfo .. => "defn" | .thmInfo .. => "thm"
  | .indInfo .. => "ind" | .ctorInfo .. => "ctor" | .recInfo .. => "rec" | .projInfo _ => "table"

/-- **One closure: the constants of `r.kenv` that do not store what the reader declares**, by kind
and reason (`storedAsWhy`), over every constant a declaration of the reader's stream installs
(`IxVM.Consistency.installs`). -/
def storedCensus (p : System.FilePath) : IO (Option (Nat × Nat)) := do
  let bytes ← IO.FS.readBinFile p
  let .ok env := IxCC.Ixon.V3.decodeAnonymousEnv bytes | return none
  if env.binding.isNone then return none
  let limits := IxCC.Src.KernelFront.defaultLimits
  let .ok r := IxCC.Correct.readEnv env limits | return none
  let .ok pr := IxCC.Src.KernelFront.prepare env limits | return none
  let .ok constants := Ix.Kernel.Admission.decodeWithin limits pr.records | return none
  let hints := IxCC.Src.KernelFront.HintTable.of env.hints constants
  let blobs := IxCC.Src.KernelFront.blobsOf env
  let logical := (Ix.Kernel.Admission.partitionTier constants).1
  let .ok (_, decls) := Ix.Kernel.Admission.readStream IxCC.Src.KernelFront.hash pr.table pr.pre
      logical blobs hints.lookup | return none
  let mut total := 0
  let mut tally : Std.HashMap String Nat := {}
  let mut examples : Array String := #[]
  for d in decls do
    for ci₀ in IxVM.Consistency.installs d do
      total := total + 1
      let why := match r.kenv.find? ci₀.name with
        | none => some "absent"
        | some ci => storedAsWhy ci ci₀
      if let some w := why then
        let k := s!"{kindOf ci₀}/{w}"
        tally := tally.insert k (tally.getD k 0 + 1)
        if examples.size < 3 then examples := examples.push s!"{repr ci₀.name} ({k})"
  let bad := tally.fold (fun acc _ n => acc + n) 0
  let parts := tally.toList.map fun (k, n) => s!"{k} {n}"
  IO.println s!"  {p}: {total} declared constants, {bad} not stored as declared \
    [{", ".intercalate parts}] e.g. {", ".intercalate examples.toList}"
  return some (total, bad)

/-- **The stored-form census over every committed closure** (`storedCensus`). A measurement, not
a check: exit code 0. -/
def storedRun : IO UInt32 := do
  let files ← allClosures
  IO.println s!"stored forms: IxCK's reading against the reader's declarations (StoredAs)"
  let mut sTotal := 0
  let mut sBad := 0
  let mut sClosures := 0
  for p in files do
    if let some (t, b) ← storedCensus p then
      sTotal := sTotal + t
      sBad := sBad + b
      if b > 0 then sClosures := sClosures + 1
  IO.println s!"stored forms: {sBad} of {sTotal} declared constants not stored as declared, in \
    {sClosures} closures"
  return 0

/-- **The census and the non-vacuity check over every committed closure**: per closure, the
census line and every check of `nonVacuity`; a closure that fails a check is reported with the
check, and does not stop the run. Exit code 0 when every closure passes. -/
def corpusRun : IO UInt32 := do
  let files ← allClosures
  IO.println s!"census of {files.size} committed closures"
  let mut read := 0
  let mut withFamilies := 0
  let mut withModeledStructs := 0
  for p in files do
    if let some (fam, ms, _) ← census p then
      read := read + 1
      if fam > 0 then withFamilies := withFamilies + 1
      if ms > 0 then withModeledStructs := withModeledStructs + 1
  IO.println s!"census: readEnv reads {read} of {files.size}; {withFamilies} have a mutual or \
    nested block (model-family constants); {withModeledStructs} have a modeled structure"
  let mut passed : Array String := #[]
  let mut failed : Array (String × String) := #[]
  for p in files do
    try
      nonVacuity p.toString
      passed := passed.push p.toString
    catch e =>
      failed := failed.push (p.toString, toString e)
  IO.println s!"non-vacuity over the corpus: {passed.size} pass, {failed.size} do not"
  for (p, e) in failed do IO.println s!"  {p}: {e}"
  return (if failed.isEmpty then 0 else 1)

end IxCC.Argument.Tests
