import Ix.Ixon.Authenticated
import Ix.CompileCertified
import Ix.Meta
import Benchmarks.Kernel.CheckIxeStep
import Tests.Ix.Kernel.EntryCaseDefs

/-! # Host-compiled cases of the certified entry (`kernel-entry-cases`)

Each case names Lean declarations of `Tests.Ix.Kernel.EntryCaseDefs`. The
harness loads that module's environment, takes the dependency closure of
the seeds (with the recursors of every inductive in it, which the reader
requires), compiles it with Ix's compiler (`Ix.CompileM.compileCertified`),
loads the serialized environment with the host codec, orders the primary
records as the environment check does (`Benchmarks.Kernel.CheckIxeStep`: dependencies,
`Nat`-operation grounds and literal edges first; projections last), and
submits canonical record bytes, the literal blobs and the compiler's
reducibility hints to the certified entry at BLAKE3,
`Ixon.Authenticated.checkBytes` (`Ix.Kernel.Admission.checkBytes` at the
admission hash). Some cases first alter the input (bytes, keys, a recursor
header); an altered record or blob under its original key is refused at
authentication.

Every case has an exact expected verdict: accepted with each seed installed
under its reader name, or the entry's error at a named stage with the
classification of `Ix.Kernel.Admission.Error.outcome`. The compiler, loader, order
and hints are untrusted producers of the input; only the verdict of
`checkBytes` is under test. One JSON row per case goes to stdout. -/

open Ix.Kernel.Reader
open Benchmarks.Kernel.CheckIxeStep (RecordStore Hints setup)

namespace Tests.Ix.Kernel.EntryCases

/-! ## The closure of a case's seeds -/

/-- The constants a declaration names, including an inductive's
constructors, block and recursors (every recursor of the block, the
auxiliary ones of a nested block included) and a recursor's block and rule
right-hand sides. -/
def references (env : Lean.Environment) (ci : Lean.ConstantInfo) : Array Lean.Name := Id.run do
  let mut out : Array Lean.Name := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => out := out ++ v.value.getUsedConstants
  | .thmInfo v => out := out ++ v.value.getUsedConstants
  | .opaqueInfo v => out := out ++ v.value.getUsedConstants
  | .inductInfo v =>
    out := out ++ v.ctors.toArray ++ v.all.toArray
    for t in v.all do out := out.push (t ++ `rec)
    if let some first := v.all.head? then
      for i in [1:v.numNested + 1] do
        out := out.push (first.str s!"rec_{i}")
  | .ctorInfo v => out := out.push v.induct
  | .recInfo v =>
    out := out ++ v.all.toArray
    for rule in v.rules do out := out ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return out.filter (env.contains ·)

/-- The seeds and everything they reach. -/
def closure (env : Lean.Environment) (seeds : List Lean.Name) :
    Except String (List (Lean.Name × Lean.ConstantInfo)) := do
  let mut seen : Lean.NameSet := {}
  let mut todo := seeds.toArray
  let mut out : Array (Lean.Name × Lean.ConstantInfo) := #[]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw s!"missing declaration {n}"
    out := out.push (n, ci)
    todo := todo ++ references env ci
  return out.toList

/-! ## The input -/

structure Input where
  constants : List (Address × Ixon.Constant)
  blobs : List (Address × ByteArray)
  hints : Hints
  /-- the reader's context over the compiled records and the prelude (for
  the names of installed seeds) -/
  cx : Ctx .anon
  /-- the seeds' addresses -/
  seeds : List (Lean.Name × Address)
  /-- every compiled name's address -/
  named : Lean.Name → Option Address
  /-- the environment check's view of the same records (store, reader context, order) -/
  step : Benchmarks.Kernel.CheckIxeStep.Setup

def owner (address : Address) (source : Ixon.Constant) : Address :=
  Benchmarks.Kernel.CheckIxeStep.owner address source

/-- Compile the seeds' closure and order its records: primaries in the
check order (without the prelude's own records, which the entry supplies),
then projections by address. -/
def prepare (leanEnv : Lean.Environment) (seeds : List Lean.Name) : IO Input := do
  let closed ← IO.ofExcept (closure leanEnv seeds)
  let compiled ← match ← Ix.CompileM.compileCertified leanEnv closed 1 with
    | .ok out => pure out
    | .error e => throw (IO.userError s!"compilation failed: {e}")
  unless compiled.failures.isEmpty do
    throw (IO.userError s!"{compiled.failures.toMap.size} constants are ungrounded")
  let bytes ← IO.ofExcept (Ixon.serEnv compiled.env)
  let env ← IO.ofExcept (Ixon.deEnv bytes)
  let mut store : RecordStore := {}
  for (address, lazy) in env.consts.toList do
    store := store.insert address (← IO.ofExcept lazy.get)
  let table ← IO.ofExcept defaultTable
  let pre ← IO.ofExcept (preludeFor table)
  let hints := Hints.ofStore store env.anonHints
  let s := setup store (env.blobs[·]?) table pre hints.lookup
  let primaries := s.ordered.filterMap fun a => (store[a]?).map (a, ·)
  let projections := (store.toArray.filter fun (a, c) => owner a c != a).qsort
    fun x y => x.1.cmpBytes y.1 == .lt
  let named (n : Lean.Name) : Option Address := (env.named[Ix.Name.fromLeanName n]?).map (·.addr)
  let seedAddrs ← seeds.mapM fun n => do
    let some a := named n | throw (IO.userError s!"seed {n} was not compiled")
    pure (n, a)
  let blobs := (env.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
  return { constants := (primaries ++ projections).toList, blobs, hints, cx := s.cx,
           seeds := seedAddrs, named, step := s }

/-! ## Cases -/

inductive Expected where
  | accept
  /-- the classification, the stage, and what the error must be -/
  | fail (outcome : Ix.Kernel.Admission.Outcome) (stage : String)
      (check : Input → Ix.Kernel.Admission.Error → Bool)

def Expected.label : Expected → String
  | .accept => "accept"
  | .fail .rejected stage _ => s!"reject ({stage})"
  | .fail .declined stage _ => s!"decline ({stage})"

/-- The records and blobs submitted, after a case's alteration. -/
structure Submission where
  records : Ix.Kernel.Admission.Records
  blobs : List (Address × ByteArray)

def encode (input : Input) : Submission :=
  { records := input.constants.map fun (a, c) => (a, Ixon.serConstant c), blobs := input.blobs }

structure Case where
  label : String
  seeds : List Lean.Name
  expected : Expected
  alter : Input → Except String Submission := fun input => pure (encode input)

def seed (n : String) : Lean.Name := `Tests.Ix.Kernel.EntryCaseDefs ++ n.toName

/-- The record of a compiled name, replaced. -/
def alterRecord (input : Input) (name : Lean.Name) (f : Ixon.Constant → Except String Ixon.Constant) :
    Except String Submission := do
  let some a := input.named name | throw s!"{name} was not compiled"
  unless input.constants.any (·.1 == a) do throw s!"{name} has no record of its own"
  let constants ← input.constants.mapM fun (b, c) => do
    if b == a then pure (b, ← f c) else pure (b, c)
  pure (encode { input with constants })

/-- The position of a compiled name's record (or its block's) in the
submitted order. -/
def positionOf (input : Input) (name : Lean.Name) : Option Nat := do
  let a ← input.named name
  let c ← (input.constants.find? (·.1 == a)).map (·.2)
  input.constants.findIdx? (·.1 == owner a c)

/-- The position of a compiled name's own record in the submitted order. -/
def positionOfRecord (input : Input) (name : Lean.Name) : Option Nat := do
  let a ← input.named name
  input.constants.findIdx? (·.1 == a)

/-- A payload without its last byte. -/
def truncated (bytes : ByteArray) : ByteArray := bytes.extract 0 (bytes.size - 1)

/-- The reader's name of a compiled singleton record. -/
def keyOf (input : Input) (name : Lean.Name) : Option String :=
  (input.named name).map fun a => toString (Ix.Kernel.Key.id (md := .anon) a)

def cases : List Case := [
  -- accepted
  { label := "definition", seeds := [seed "twice"], expected := .accept },
  { label := "theorem", seeds := [seed "twiceId"], expected := .accept },
  { label := "inductive-with-recursor", seeds := [seed "Color", seed "Color.nextRed"],
    expected := .accept },
  { label := "structure-with-projection", seeds := [seed "Point", seed "Point.x", seed "Point.xMk"],
    expected := .accept },
  { label := "quotient", seeds := [seed "quotLiftMk"], expected := .accept },
  { label := "nat-literal", seeds := [seed "natLit"], expected := .accept },
  { label := "nat-operation", seeds := [seed "natAdd"], expected := .accept },
  { label := "string-literal", seeds := [seed "strLit"], expected := .accept },
  { label := "nested-inductive", seeds := [seed "Tree"], expected := .accept },
  -- nested through a container that is itself nested, with the container
  -- family's instance before its head in Lean's motive order (the modeller
  -- must not declare its `pack_0` twice)
  { label := "nested-through-nested", seeds := [seed "LTree"], expected := .accept },
  -- `Lean.Elab.InfoTree`'s shape and auxiliary order (the modeller must not
  -- declare its `pack_1` twice)
  { label := "nested-through-nested-structure", seeds := [seed "ITree"], expected := .accept },
  { label := "mutual-inductive", seeds := [seed "Tm", seed "Args"], expected := .accept },
  -- structural recursion over the mutual block, through its `brecOn`s, and
  -- a reduction through it
  { label := "mutual-structural-recursion",
    seeds := [seed "Tm.size", seed "Args.size", seed "Tm.sizeApp"], expected := .accept },
  { label := "mutual-nested-inductive", seeds := [seed "MTm", seed "MArg"], expected := .accept },
  -- nested blocks whose index domain mentions a parameter, with an ι
  -- reduction through both recursors
  { label := "nested-parameter-index", seeds := [seed "NB", seed "NB4", seed "nb4Iota"],
    expected := .accept },
  -- nested blocks with a reflexive field into a member (in a constructor of
  -- the block, and in a container pinned at a function into it), with ι
  -- reductions through the reflexive hypotheses
  { label := "nested-reflexive", seeds := [seed "RA1", seed "RA3", seed "ra1Iota", seed "ra3Iota"],
    expected := .accept },
  -- nested blocks with a recursive occurrence behind a definition (`Id' T`, in a
  -- constructor of the block and in a container's), with ι reductions through
  -- the fields' hypotheses
  { label := "nested-behind-definition", seeds := [seed "BD1", seed "BD2", `bd1Iota, `bd2Iota],
    expected := .accept },
  -- a nested block whose field mentions a member only where whnf erases it
  -- (`KE Nat (EA α)`, the member under-applied): legacy host `InModel.substMembers`
  -- wraps `aux` in `(λ α' x => aux α' ...)`, which the uniform checked inductive
  -- installer's Gate G2 (`nestUniform`) conservatively declines before `whnf` erases
  -- `KE` (host `InModel` retirement is deferred to 0.5.1).
  { label := "nested-erased", seeds := [seed "EA", seed "eaIota"],
    expected := .fail .declined "checker" fun _ e => match e with
      | .kernel (.invalid m) _ =>
        let msg := Ix.Kernel.Msg.render toString m
        msg.startsWith "invalid occurrence of a datatype being declared in the type of " &&
          msg.endsWith "._model._impl.aux.0.ctor_1: it must be applied to the parameters and universe levels of the mutual declaration"
      | _ => false },
  -- formers declared at a definition (a nested block's sort and index telescope; a mutual
  -- block's sorts), read after whnf, with ι reductions through their recursors
  { label := "former-at-definition", seeds := [seed "GA", seed "GI", seed "GE", `gaIota, `giIota, `geIota],
    expected := .accept },
  { label := "partial-definition-face", seeds := [seed "loop"], expected := .accept },
  -- an equation over a `Subtype` whose levels Ix's compiler stores in
  -- canonical form, equal at every valuation (only the Géran fallback of the
  -- level comparison equates them; the shape of `RatFunc.liftOn_def`)
  { label := "level-comparison", seeds := [seed "levelCanon"], expected := .accept },
  -- cheap projection of an expensive structure (`whnfCore true` + lazy delta)
  { label := "proj-cheap-struct", seeds := [seed "projCheapStruct"], expected := .accept },
  -- lazy delta projection reduction on distinct-body scrutinees (`lazyDeltaProjReduction` + `reduceProjCore`)
  { label := "proj-lazy-struct-distinct", seeds := [seed "projLazyStructDistinct"], expected := .accept },
  -- verbatim identical-body `proj_lazy_struct`: Ixon content-addressing merges
  -- `projLazyP` and `projLazyQ` to the same constant address, so `lazyDeltaStep`'s
  -- same-head argument check unfolds `projLazySlow 100000 =?= projLazySlow 100001`
  -- and exhausts `checkFuel = 100_000` (distinct from `defeqLoopFuel = 2^62`).
  { label := "proj-lazy-struct-verbatim", seeds := [seed "projLazyStructVerbatim"],
    expected := .fail .declined "checker" fun _ e => match e with
      | .kernel (.internal m) _ => Ix.Kernel.Msg.render toString m == "fuel exhausted: whnfCore"
      | _ => false },
  -- rejected: malformed input
  -- a truncated record under its own hash: it fails to decode
  { label := "malformed-bytes", seeds := [seed "twiceId"],
    expected := .fail .rejected "decode" fun input e => match e with
      | .decode p a r =>
        p + 1 == input.constants.length && some a == (input.constants.getLast?.map fun (_, c) =>
          Address.admissionHash (truncated (Ixon.serConstant c))) && r == "EOF"
      | _ => false,
    alter := fun input =>
      let s := encode input
      pure { s with records := s.records.dropLast ++
        s.records.getLast?.toList.map fun (_, b) => (Address.admissionHash (truncated b), truncated b) } },
  -- the same truncation under the record's original address: its key is no
  -- longer the hash of its bytes
  { label := "unauthentic-record", seeds := [seed "twiceId"],
    expected := .fail .rejected "authentication" fun input e => match e with
      | .mismatch .records p a => p + 1 == input.constants.length && some a == input.constants.getLast?.map (·.1)
      | _ => false,
    alter := fun input =>
      let s := encode input
      pure { s with records := s.records.dropLast ++
        s.records.getLast?.toList.map fun (a, b) => (a, truncated b) } },
  -- a literal's blob with another value under the original blob's address
  { label := "unauthentic-blob", seeds := [seed "natLit"],
    expected := .fail .rejected "authentication" fun input e => match e with
      | .mismatch .blobs 0 a => some a == input.blobs.head?.map (·.1)
      | _ => false,
    alter := fun input =>
      let s := encode input
      pure { s with blobs := (s.blobs.take 1).map (fun (a, b) => (a, b.push 1)) ++ s.blobs.drop 1 } },
  { label := "duplicate-constant", seeds := [seed "twiceId"],
    expected := .fail .rejected "duplicate record" fun input e => match e with
      | .duplicate .records p a => p == input.constants.length && some a == input.constants.head?.map (·.1)
      | _ => false,
    alter := fun input =>
      let s := encode input
      pure { s with records := s.records ++ s.records.take 1 } },
  { label := "duplicate-blob", seeds := [seed "natLit"],
    expected := .fail .rejected "duplicate blob" fun input e => match e with
      | .duplicate .blobs p a => p == input.blobs.length && some a == input.blobs.head?.map (·.1)
      | _ => false,
    alter := fun input =>
      let s := encode input
      pure { s with blobs := s.blobs ++ s.blobs.take 1 } },
  -- `Nat.rec`, the recursor of the pinned `Nat` block, under its own
  -- address with its K flag set: the address is not the altered record's
  -- hash, so the entry refuses it before the reader would read the header
  { label := "wrong-shaped-pinned-recursor", seeds := [seed "natLit"],
    expected := .fail .rejected "authentication" fun input e => match e with
      | .mismatch .records p a => some a == input.named `Nat.rec && some p == positionOfRecord input `Nat.rec
      | _ => false,
    alter := fun input => alterRecord input `Nat.rec fun c => match c.info with
      | .recr r => pure { c with info := .recr { r with k := true } }
      | _ => throw "Nat.rec is not a recursor record" },
  -- `Nat.add`, a pinned `Nat` operation, under its own address with the
  -- value `fun n m => n`: the address is not the altered record's hash, so
  -- the entry refuses it before the checker would compare the pin
  { label := "wrong-valued-pinned-operation", seeds := [seed "natAdd"],
    expected := .fail .rejected "authentication" fun input e => match e with
      | .mismatch .records p a => some a == input.named `Nat.add && some p == positionOfRecord input `Nat.add
      | _ => false,
    alter := fun input => alterRecord input `Nat.add fun c => match c.info with
      | .defn d => pure { c with info := .defn { d with value := .leanLam (.ref 0 #[]) (.leanLam (.ref 0 #[]) (.var 1)) } }
      | _ => throw "Nat.add is not a definition record" },
  -- declined
  { label := "partial-definition", seeds := [seed "loop._unsafe_rec"],
    expected := .fail .declined "reader: safety" fun input e => match e with
      | .read p (.declined m) => some p == positionOf input (seed "loop._unsafe_rec") &&
        m == "definition with safety 'partial'"
      | _ => false },
  { label := "axiom", seeds := [seed "someAxiom"],
    expected := .fail .declined "checker" fun input e => match e, keyOf input (seed "someAxiom") with
      | .kernel (.notImplemented m) _, some key => Ix.Kernel.Msg.render toString m == s!"non-standard axiom ({key})"
      | _, _ => false },
  -- an equation at the wrong universe level, installed in Lean unchecked
  { label := "wrong-universe-level", seeds := [seed "levelWrong"],
    expected := .fail .declined "checker" fun _ e => match e with
      | .kernel (.invalid m) _ => Ix.Kernel.Msg.render toString m == "application type mismatch"
      | _ => false },
  -- `bad_thm` declares its name at the root
  { label := "false-theorem", seeds := [`falseThm],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `falseThm with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  -- a false ι equation and a false constructor equation at the nested
  -- block `NB4` (`bad_thm` declares their names at the root)
  { label := "nested-parameter-index-false-iota", seeds := [`nb4IotaFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `nb4IotaFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "nested-parameter-index-false-constructor", seeds := [`nb4CtorFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `nb4CtorFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  -- false ι equations through the reflexive fields of `RA1` and `RA3`, and a
  -- false constructor equation at `RA3`
  { label := "nested-reflexive-false-iota", seeds := [`ra1IotaFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `ra1IotaFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "nested-reflexive-container-false-iota", seeds := [`ra3IotaFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `ra3IotaFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "nested-reflexive-container-false-constructor", seeds := [`ra3CtorFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `ra3CtorFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  -- a false ι equation through `BD1`'s field behind `Id'`, and a false
  -- constructor equation at `BD2`
  { label := "nested-behind-definition-false-iota", seeds := [`bd1IotaFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `bd1IotaFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "nested-behind-definition-false-constructor", seeds := [`bd2CtorFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `bd2CtorFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  -- a false ι equation through `EA`'s erasing field (declined fail-closed at
  -- `EA`'s legacy `InModel` auxiliary block by Gate G2 `nestUniform` before reaching
  -- `eaIotaFalse`; host `InModel` retirement is deferred to 0.5.1)
  { label := "nested-erased-false-iota", seeds := [`eaIotaFalse],
    expected := .fail .declined "checker" fun _ e => match e with
      | .kernel (.invalid m) _ =>
        let msg := Ix.Kernel.Msg.render toString m
        msg.startsWith "invalid occurrence of a datatype being declared in the type of " &&
          msg.endsWith "._model._impl.aux.0.ctor_1: it must be applied to the parameters and universe levels of the mutual declaration"
      | _ => false },
  -- false ι equations at formers declared at a definition (nested; mutual)
  { label := "former-at-definition-false-iota", seeds := [`gaIotaFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `gaIotaFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "former-at-definition-index-false-iota", seeds := [`giIotaFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `giIotaFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "former-at-definition-mutual-false-iota", seeds := [`geIotaFalse],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `geIotaFalse with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  -- adversarial projection mismatches: differing projected fields or swapped slots
  { label := "proj-lazy-field-diff", seeds := [`projLazyFieldDiff],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `projLazyFieldDiff with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "proj-lazy-same-def-diff", seeds := [`projLazySameDefDiff],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `projLazySameDefDiff with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "proj-lazy-swapped-slot", seeds := [`projLazySwappedSlot],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `projLazySwappedSlot with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false },
  { label := "proj-cheap-swapped-field", seeds := [`projCheapSwappedField],
    expected := .fail .declined "checker" fun input e => match e, keyOf input `projCheapSwappedField with
      | .kernel (.invalid m) _, some key => Ix.Kernel.Msg.render toString m == s!"type mismatch in theorem {key}"
      | _, _ => false } ]

def limits : Ix.Kernel.Admission.Limits :=
  { maxRecords := 1 <<< 14, maxBlobs := 1 <<< 14, maxTotalBytes := 1 <<< 26,
    maxRecordBytes := 1 <<< 22, maxRecordUnivNodes := 1 <<< 20 }

/-- The names the seeds are installed under. -/
def seedNames (input : Input) : List (Lean.Name × Option (CName .anon)) :=
  input.seeds.map fun (n, a) => (n, (input.cx.keyAt a).toOption)

def run (leanEnv : Lean.Environment) (test : Case) : IO Bool := do
  let started ← IO.monoMsNow
  let input ← prepare leanEnv test.seeds
  let submission ← IO.ofExcept (test.alter input)
  let binding ← IO.ofExcept Ix.Kernel.Admission.defaultBinding
  let result := Ixon.Authenticated.checkBytes binding limits submission.records submission.blobs input.hints.lookup
  let (outcome, detail, passed) := match result, test.expected with
    | .ok env, .accept =>
      let missing : List Lean.Name := (seedNames input).filterMap fun (seed, n) => match n with
        | some n => if env.consts.any (·.name == n) then none else some seed
        | none => some seed
      ("accept", if missing.isEmpty then "" else s!"not installed: {missing}", missing.isEmpty)
    | .ok _, .fail .. => ("accept", "", false)
    | .error e, expected =>
      let o := e.outcome
      let label := match o with | .rejected => "reject" | .declined => "decline"
      let ok := match expected with
        | .accept => false
        | .fail o' _ check => o == o' && check input e
      (label, toString e, ok)
  let ms := (← IO.monoMsNow) - started
  IO.println (Lean.Json.mkObj [
    ("case", Lean.toJson test.label), ("expected", Lean.toJson test.expected.label),
    ("outcome", Lean.toJson outcome), ("detail", Lean.toJson detail),
    ("passed", Lean.toJson passed), ("records", Lean.toJson submission.records.length),
    ("blobs", Lean.toJson submission.blobs.length), ("ms", Lean.toJson ms),
    ("leanVersion", Lean.toJson Lean.versionString)]).compress
  unless passed do
    IO.eprintln s!"{test.label}: expected {test.expected.label}, got {outcome}: {detail}"
  return passed

/-! ## The tiered entry

`Ixon.Authenticated.checkBytesTiered` (the logical check, then the typing
tier) on host-compiled records: a partial definition, a mutual partial block
of three, a partial definition of `False`, an unsafe definition, an unsafe
opaque, and an unsafe axiom of `False` with an unsafe definition of `False`
by it are typed, each seed's key among the tier constants and none in the
logical environment; a partial definition that types only by unfolding
another declines at the tier. Over decoded
records (`Admission.checkConstantsTiered`, where an altered record keeps its
key without failing authentication): a block that mixes safeties and a
theorem with safety `partial` decline at the tier reader. `checkBytes`
still declines a partial definition (`partial-definition` above). -/

inductive TierExpected where
  | typed
  | fail (outcome : Ix.Kernel.Admission.Outcome)
      (check : Input → Ix.Kernel.Admission.TierError → Bool)

def TierExpected.label : TierExpected → String
  | .typed => "typed"
  | .fail .rejected _ => "reject"
  | .fail .declined _ => "decline"

structure TierCase where
  label : String
  seeds : List Lean.Name
  expected : TierExpected
  /-- an alteration of the decoded records; the case then runs over decoded
  records (`checkConstantsTiered`) -/
  alter : Option (Input → Except String (List (Address × Ixon.Constant))) := none

/-- The decoded records with a compiled name's record replaced, under its key. -/
def alterConstant (input : Input) (name : Lean.Name) (f : Ixon.Constant → Except String Ixon.Constant) :
    Except String (List (Address × Ixon.Constant)) := do
  let some a := input.named name | throw s!"{name} was not compiled"
  let c ← match input.constants.find? (·.1 == a) with
    | some (_, c) => pure c
    | none => throw s!"{name} has no record of its own"
  let o := owner a c
  input.constants.mapM fun (b, c) => do if b == o then pure (b, ← f c) else pure (b, c)

def tierCases : List TierCase := [
  { label := "tier-partial-definition", seeds := [seed "loop._unsafe_rec"], expected := .typed },
  { label := "tier-partial-block",
    seeds := [seed "ping._unsafe_rec", seed "pong._unsafe_rec", seed "pang._unsafe_rec"],
    expected := .typed },
  { label := "tier-partial-false", seeds := [seed "badFalse"], expected := .typed },
  { label := "tier-unsafe-definition", seeds := [seed "unsafeSucc"], expected := .typed },
  { label := "tier-unsafe-opaque", seeds := [seed "unsafeOpq"], expected := .typed },
  { label := "tier-unsafe-false", seeds := [seed "unsafeAx", seed "unsafeFalse"], expected := .typed },
  { label := "tier-needs-delta", seeds := [seed "deltaUse"],
    expected := .fail .declined fun input e => match e, keyOf input (seed "deltaUse") with
      | .tier (.invalid m) p, some key => some p == positionOf input (seed "deltaUse") &&
        Ix.Kernel.Msg.render toString m == s!"type mismatch in definition {key}"
      | _, _ => false },
  { label := "tier-mixed-safety-block", seeds := [seed "ping._unsafe_rec"],
    expected := .fail .declined fun input e => match e with
      | .read p (.declined m) => some p == positionOf input (seed "ping._unsafe_rec") &&
        m == "tier: a partial block with a member of safety 'safe'"
      | _ => false,
    alter := some fun input => alterConstant input (seed "ping._unsafe_rec") fun c => match c.info with
      | .muts ms => match ms[1]? with
        | some (Ixon.MutConst.defn d) => pure { c with info := .muts (ms.set! 1 (.defn { d with safety := .safe })) }
        | _ => throw "the block's second member is not a definition"
      | _ => throw "the partial block is not a muts record" },
  { label := "tier-partial-theorem", seeds := [seed "loop._unsafe_rec"],
    expected := .fail .declined fun input e => match e with
      | .read p (.declined m) => some p == positionOf input (seed "loop._unsafe_rec") &&
        m == "tier: a theorem or an opaque with safety 'partial'"
      | _ => false,
    alter := some fun input => alterConstant input (seed "loop._unsafe_rec") fun c => match c.info with
      | .defn d => pure { c with info := .defn { d with kind := .thm } }
      | _ => throw "loop._unsafe_rec is not a definition record" } ]

/-! ## Forged records of a modeled block

Hand-built records Lean cannot produce, at the nested blocks the in-process
modeller models (`NB4`, whose index domain mentions a parameter; `RA1` and
`RA3`, with a reflexive field into a member; `BD1` and `BD2`, with a member behind a
definition; `EA`, with a member only where whnf erases it): the blocks'
recursor records altered over the decoded records, each under its key, and
checked by the logical entry (`Admission.checkConstants`). Each must be
refused, by the reader or the checker (a K flag on a nested block by the reader).
The labels name the shape and the forgery (`modeled-<shape>-forged-<what>`). -/

structure ForgedCase where
  label : String
  seeds : List Lean.Name
  /-- the forgery of a recursor record of the block (every recursor of a
  record of several) -/
  forge : Ixon.Recursor → Ixon.Recursor
  /-- the record to forge, by a name of its block's recursors -/
  target : Lean.Name
  /-- the refusal expected, by its message (any refusal by default) -/
  refusal : String → Bool := fun _ => true

/-- `s` contains `piece`. -/
def hasInfix (s piece : String) : Bool := (s.splitOn piece).length > 1

/-- A recursor record, or a record of recursors, with `f` applied to each. -/
def forgeRecursors (f : Ixon.Recursor → Ixon.Recursor) (c : Ixon.Constant) : Except String Ixon.Constant :=
  match c.info with
  | .recr r => pure { c with info := .recr (f r) }
  | .muts ms =>
    if ms.all (fun | .recr _ => true | _ => false) then
      pure { c with info := .muts (ms.map fun | .recr r => .recr (f r) | m => m) }
    else throw "the record is not a record of recursors"
  | _ => throw "the record is not a recursor record"

/-- The right-hand sides of the first two rules exchanged. -/
def swapRules (r : Ixon.Recursor) : Ixon.Recursor :=
  match r.rules[0]?, r.rules[1]? with
  | some a, some b => { r with rules := (r.rules.set! 0 { a with rhs := b.rhs }).set! 1 { b with rhs := a.rhs } }
  | _, _ => r

def forgedCases : List ForgedCase := [
  { label := "modeled-nested-parameter-index-forged-rule", seeds := [seed "NB4"],
    target := seed "NB4.rec", forge := swapRules },
  { label := "modeled-nested-parameter-index-forged-motives", seeds := [seed "NB4"],
    target := seed "NB4.rec", forge := fun r => { r with motives := r.motives + 1 } },
  { label := "modeled-nested-parameter-index-forged-fields", seeds := [seed "NB4"],
    target := seed "NB4.rec", forge := fun r => match r.rules[1]? with
      | some b => { r with rules := r.rules.set! 1 { b with fields := b.fields + 1 } }
      | none => r },
  { label := "modeled-nested-parameter-index-forged-k", seeds := [seed "NB4"],
    target := seed "NB4.rec", forge := fun r => { r with k := true },
    refusal := (hasInfix · "of a nested block declares k := true") },
  -- a reflexive field into a member: in a constructor of the block (`RA1`),
  -- and in a container pinned at a function into it (`RA3`)
  { label := "modeled-nested-reflexive-forged-rule", seeds := [seed "RA1"],
    target := seed "RA1.rec", forge := swapRules },
  { label := "modeled-nested-reflexive-forged-fields", seeds := [seed "RA1"],
    target := seed "RA1.rec", forge := fun r => match r.rules[1]? with
      | some b => { r with rules := r.rules.set! 1 { b with fields := b.fields + 1 } }
      | none => r },
  { label := "modeled-nested-reflexive-container-forged-rule", seeds := [seed "RA3"],
    target := seed "RA3.rec", forge := swapRules },
  -- a recursive occurrence behind a definition (`BD1`, `BD2`)
  { label := "modeled-nested-behind-definition-forged-rule", seeds := [seed "BD1"],
    target := seed "BD1.rec", forge := swapRules },
  { label := "modeled-nested-behind-definition-container-forged-rule", seeds := [seed "BD2"],
    target := seed "BD2.rec", forge := swapRules },
  -- a field that mentions a member only where whnf erases it (`EA`)
  { label := "modeled-nested-erased-forged-rule", seeds := [seed "EA"],
    target := seed "EA.rec", forge := swapRules },
  -- formers declared at a definition (`GA`; the mutual `GE`)
  { label := "modeled-former-at-definition-forged-rule", seeds := [seed "GA"],
    target := seed "GA.rec", forge := swapRules },
  { label := "modeled-former-at-definition-index-forged-rule", seeds := [seed "GI"],
    target := seed "GI.rec", forge := swapRules },
  { label := "modeled-former-at-definition-mutual-forged-rule", seeds := [seed "GE"],
    target := seed "GE.rec", forge := swapRules } ]

def runForged (leanEnv : Lean.Environment) (test : ForgedCase) : IO Bool := do
  let started ← IO.monoMsNow
  let input ← prepare leanEnv test.seeds
  let constants ← IO.ofExcept (alterConstant input test.target (forgeRecursors test.forge))
  let table ← IO.ofExcept defaultTable
  let result := Ix.Kernel.Admission.checkConstants Address.blake3 table constants input.blobs input.hints.lookup
  let (outcome, detail, passed) := match result with
    | .ok _ => ("accept", "", false)
    | .error e => (match e.outcome with | .rejected => "reject" | .declined => "decline", toString e,
        test.refusal (toString e))
  let ms := (← IO.monoMsNow) - started
  IO.println (Lean.Json.mkObj [
    ("case", Lean.toJson test.label), ("expected", Lean.toJson "refuse"),
    ("outcome", Lean.toJson outcome), ("detail", Lean.toJson detail),
    ("passed", Lean.toJson passed), ("records", Lean.toJson constants.length), ("ms", Lean.toJson ms),
    ("leanVersion", Lean.toJson Lean.versionString)]).compress
  unless passed do
    IO.eprintln s!"{test.label}: expected a refusal, got {outcome}: {detail}"
  return passed

def runTier (leanEnv : Lean.Environment) (test : TierCase) : IO Bool := do
  let started ← IO.monoMsNow
  let input ← prepare leanEnv test.seeds
  let result ← match test.alter with
    | none =>
      let submission := encode input
      let binding ← IO.ofExcept Ix.Kernel.Admission.defaultBinding
      pure (Ixon.Authenticated.checkBytesTiered binding limits submission.records submission.blobs
        input.hints.lookup)
    | some alter =>
      let constants ← IO.ofExcept (alter input)
      let table ← IO.ofExcept defaultTable
      let pre ← IO.ofExcept (preludeFor table)
      pure (Ix.Kernel.Admission.checkConstantsTiered Address.blake3 table pre constants input.blobs
        input.hints.lookup)
  let (outcome, detail, passed) := match result, test.expected with
    | .ok (env, ts), .typed =>
      let missing : List Lean.Name := (seedNames input).filterMap fun (seed, n) => match n with
        | some n => if ts.any (·.cv.name == n) && !env.consts.any (·.name == n) then none else some seed
        | none => some seed
      ("typed", if missing.isEmpty then s!"{ts.length} tier constants" else s!"not typed: {missing}",
        missing.isEmpty)
    | .ok _, .fail .. => ("typed", "", false)
    | .error e, expected =>
      let o := e.outcome
      let label := match o with | .rejected => "reject" | .declined => "decline"
      let ok := match expected with
        | .typed => false
        | .fail o' check => o == o' && check input e
      (label, toString e, ok)
  let ms := (← IO.monoMsNow) - started
  IO.println (Lean.Json.mkObj [
    ("case", Lean.toJson test.label), ("expected", Lean.toJson test.expected.label),
    ("outcome", Lean.toJson outcome), ("detail", Lean.toJson detail),
    ("passed", Lean.toJson passed), ("records", Lean.toJson input.constants.length), ("ms", Lean.toJson ms),
    ("leanVersion", Lean.toJson Lean.versionString)]).compress
  unless passed do
    IO.eprintln s!"{test.label}: expected {test.expected.label}, got {outcome}: {detail}"
  return passed

/-! ## The environment check's classification

The environment check (`Benchmarks.Kernel.CheckIxeStep.checkLoop`) runs the same
reader and checker one record at a time and classifies each verdict: a
checker `invalid` is a reject. These cases run the environment check over a case's
records and check the seed's row: `levelCanon` is accepted by the
environment check as by the entry. -/

structure StepCase where
  label : String
  seed : Lean.Name
  outcome : String
  reason : String → Bool

def stepCases : List StepCase := [
  { label := "step-level-comparison", seed := seed "levelCanon", outcome := "accept",
    reason := (· == "") },
  { label := "step-wrong-universe-level", seed := seed "levelWrong", outcome := "reject",
    reason := (· == "application type mismatch") },
  { label := "step-false-theorem", seed := `falseThm, outcome := "reject",
    reason := (·.startsWith "type mismatch in theorem") } ]

def runStep (leanEnv : Lean.Environment) (test : StepCase) : IO Bool := do
  let input ← prepare leanEnv [test.seed]
  let rows ← IO.mkRef (#[] : Array Benchmarks.Kernel.CheckIxeStep.Row)
  let _ ← Benchmarks.Kernel.CheckIxeStep.checkLoop input.step (fun _ => #[])
    input.step.ordered {} (emit := fun row => rows.modify (·.push row))
  let some a := input.named test.seed | throw (IO.userError s!"seed {test.seed} was not compiled")
  let row := (← rows.get).find? (·.address == a)
  let passed := match row with
    | some r => r.outcome == test.outcome && test.reason r.reason
    | none => false
  IO.println (Lean.Json.mkObj [
    ("case", Lean.toJson test.label), ("expected", Lean.toJson test.outcome),
    ("outcome", Lean.toJson ((row.map (·.outcome)).getD "none")),
    ("detail", Lean.toJson ((row.map (·.reason)).getD "")),
    ("passed", Lean.toJson passed), ("records", Lean.toJson (← rows.get).size),
    ("leanVersion", Lean.toJson Lean.versionString)]).compress
  unless passed do
    IO.eprintln s!"{test.label}: expected {test.outcome}, got {row.map (·.outcome)}: {row.map (·.reason)}"
  return passed

/-! ## Producing the records of `Tests.Ix.Kernel.Reader`

`kernel-entry-cases --records <case>` prints the records a case submits, as
the `(address, canonical record bytes)` list of hex strings that
`Tests/Ix/Kernel/Reader.lean` freezes (`lTreeRecords` is
`--records nested-through-nested`, `levelRecords` is
`--records level-comparison`), and runs no case. The prelude's own records
(here `Eq`, `Eq.rec` and their projections, which a case submits when its
closure reaches them) are left out: the entry supplies them, and the frozen
lists hold only the case's own records. -/

def hex (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun acc b =>
    let digit (n : UInt8) : Char := "0123456789abcdef".toList[n.toNat]!
    acc.push (digit (b / 16)) |>.push (digit (b % 16))

/-- `s` in pieces of at most `n` characters. -/
partial def chunks (n : Nat) (s : String) : List String :=
  if s.length ≤ n then [s] else (s.take n).toString :: chunks n (s.drop n).toString

def recordsSource (submission : Submission) : String :=
  let entry (address : Address) (bytes : ByteArray) : String :=
    let pieces := (chunks 72 (hex bytes)).map fun piece => s!"\"{piece}\""
    s!"  (\"{hex address.hash}\",\n    " ++ " ++\n    ".intercalate pieces ++ ")"
  "[\n" ++ ",\n".intercalate (submission.records.map fun (a, b) => entry a b) ++ "]"

def main (args : List String) : IO UInt32 := do
  let leanEnv ← getCompileEnv #[`Tests.Ix.Kernel.EntryCaseDefs]
  if let ["--records", label] := args then
    let some test := cases.find? (·.label == label)
      | IO.eprintln s!"no case {label}"; return 2
    let input ← prepare leanEnv test.seeds
    let pre ← IO.ofExcept (builtinPrelude (md := .anon))
    let submission ← IO.ofExcept (test.alter input)
    let own := submission.records.filter fun (a, _) => !pre.records.any (·.1 == a)
    IO.println (recordsSource { submission with records := own })
    -- which compiled name each record holds, for the hand-written addresses
    -- beside the list (`lTreeBlock`, `levelTheorem`, ...)
    for (n, _) in ← IO.ofExcept (closure leanEnv test.seeds) do
      if let some a := input.named n then
        if own.any (·.1 == a) then IO.println s!"-- {n} {hex a.hash}"
    return 0
  let mut failed := 0
  for test in cases do
    let passed ← try run leanEnv test catch e => do
      IO.eprintln s!"{test.label}: harness error: {e}"
      pure false
    unless passed do failed := failed + 1
  for test in stepCases do
    let passed ← try runStep leanEnv test catch e => do
      IO.eprintln s!"{test.label}: harness error: {e}"
      pure false
    unless passed do failed := failed + 1
  for test in tierCases do
    let passed ← try runTier leanEnv test catch e => do
      IO.eprintln s!"{test.label}: harness error: {e}"
      pure false
    unless passed do failed := failed + 1
  for test in forgedCases do
    let passed ← try runForged leanEnv test catch e => do
      IO.eprintln s!"{test.label}: harness error: {e}"
      pure false
    unless passed do failed := failed + 1
  let total := cases.length + stepCases.length + tierCases.length + forgedCases.length
  IO.eprintln s!"Certified entry, host-compiled cases: {total - failed}/{total} passed."
  return if failed == 0 then 0 else 1

end Tests.Ix.Kernel.EntryCases

def main (args : List String) : IO UInt32 := Tests.Ix.Kernel.EntryCases.main args
