import Ix.IxVM.ClaimHarness
import IxCCAiur.IxVM.PureVerify

/-! # Producer-built `VerifyParams` through the shipped IxVM-C verifier

Elaborates a set of ordinary Lean declarations (nested, mutual and structure inductives, a
projection used by a definition and by an `rfl` proof, users of `Bool` and `Ordering`), compiles
their shared closure with the claim producer (`IxVM.ClaimHarness.loadSharedIxonEnv`, which attaches
the prover-side model advice of `IxVM.Model`), builds each claim's witness with
`IxVM.ClaimHarness.buildClaimWitness`, and converts the witness's channels into the pure
verifier's `IxCCAiur.IxVM.VerifyParams`:

| channel | `VerifyParams` field |
| --- | --- |
| 0 | `claim` (the witness's public input is the packed claim digest) |
| 1 | `trees` |
| 2 | `consts` |
| 3 | `hints` |
| 4 | `blobs` |
| 6 | `roles` |
| 7 | `advice` |

It then runs `IxCCAiur.IxVM.verify` on those parameters with the producer's digest words and
prints the verdict and wall time of every claim. A rejected claim is followed by a stage
report: whether `prepareCheckStore` / `prepareCheckEnvStore` produced a kernel input, and on the
self-contained route the index of the first declaration at which the trie-final kernel
(`checkDeclsTrieFinalWithFinal`) fails, found by checking prefixes.

Run from the repository root (the Rust BLAKE3 backend the producer hashes with is loaded as a
shared library, since the interpreter cannot link `Blake3.Rust`'s externs otherwise):

```
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/ParamsOfEnv.lean
```

`E1_VALIDATOR=assumed` builds the claims with an assumed role binding (validator 4) instead of a
validated one (validator 3). `E1_SUBJECTS` (comma-separated short names) restricts the `Check`
claims to those subjects. -/

namespace E1Subjects

/-- A `List`-nested inductive. -/
inductive PTree where
  | node : Nat → List PTree → PTree

def PTree.root : PTree → Nat
  | .node n _ => n


/-- An `Array`-nested inductive. -/
inductive ATree where
  | node : Nat → Array ATree → ATree

def ATree.root : ATree → Nat
  | .node n _ => n

-- A mutual pair.
mutual
  inductive PEv where
    | zero : PEv
    | succ : POd → PEv
  inductive POd where
    | succ : PEv → POd
end

mutual
  def PEv.toNat : PEv → Nat
    | .zero => 0
    | .succ o => o.toNat + 1
  def POd.toNat : POd → Nat
    | .succ e => e.toNat + 1
end

/-- A nested structure. -/
structure S where
  n : Nat
  xs : List S

def S.getN (s : S) : Nat := s.n

theorem S.n_mk (n : Nat) (xs : List S) : (S.mk n xs).n = n := rfl

-- A non-recursive mutual pair with a structure member.
mutual
  structure MA where
    a : Nat
    b : Bool
  inductive MB where
    | x : MA → MB
    | y : Nat → MB
end

def MB.val : MB → Nat
  | .x m => m.a
  | .y n => n

def MA.getA (m : MA) : Nat := m.a

theorem MA.a_mk (a : Nat) (b : Bool) : (MA.mk a b).a = a := rfl

def boolUser (b : Bool) : Nat := if b then 1 else 0

def ordUser (o : Ordering) : Nat :=
  match o with
  | .lt => 0
  | .eq => 1
  | .gt => 2

def ordCmp (x y : Nat) : Ordering := compare x y

/-- A non-recursive structure, which the native route checks without model advice. -/
structure Pt where
  x : Nat
  y : Nat

def Pt.sum (p : Pt) : Nat := p.x + p.y

/-! Literal-reduction subjects for the native-primitive timing (`E1_TIMING=1`). -/

theorem strLit : "ab" ++ "c" = "abc" := rfl
theorem intLit : (2 : Int) * (-3) + 10 = 4 := rfl
theorem bvLit : (200#8) + (100#8) = 44#8 := rfl

end E1Subjects

namespace E1ParamsOfEnv

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify

/-- Print `s`, and append it to the file `$E1_LOG` when that is set (`#eval` output appears
only once the command finishes). -/
def say (s : String) : IO Unit := do
  IO.println s
  if let some path ← IO.getEnv "E1_LOG" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s
    h.flush

/-- The subjects, by short name. -/
def subjects : Array String := #[
  "PTree", "PTree.root",
  "ATree", "ATree.root",
  "PEv", "POd", "PEv.toNat", "POd.toNat",
  "S", "S.n", "S.xs", "S.getN", "S.n_mk",
  "MA", "MA.a", "MB", "MB.val", "MA.getA", "MA.a_mk",
  "boolUser", "ordUser", "ordCmp", "Pt", "Pt.sum"]

def subjectName (s : String) : Lean.Name :=
  s.splitOn "." |>.foldl Lean.Name.mkStr `E1Subjects

/-- The bytes of a channel entry (each element a byte-valued field element). -/
def bytesOfGs (xs : Array Aiur.G) : ByteList :=
  byteListOfNatList (xs.toList.map (·.val.toNat))

/-- A 32-element address key as digest words. -/
def wordsOfKey (key : Array Aiur.G) : DigestWords :=
  digestWordsOfByteList (bytesOfGs key)

/-- The entries of channel `ch` of `io`, as `(key, value)` arrays. -/
def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

/-- The `VerifyParams` a witness's channels carry, and the claim digest words of its public
input (eight packed little-endian words). -/
def paramsOfWitness (w : _root_.IxVM.ClaimHarness.ClaimWitness) :
    VerifyParams × List Nat :=
  let io := w.inputIOBuffer
  let blobCh (ch : Nat) := (channelEntries io ch).map fun (k, v) => (wordsOfKey k, bytesOfGs v)
  let claim := match (channelEntries io 0).head? with
    | some (_, v) => bytesOfGs v
    | none => .nil
  ({ claim
     trees := blobCh 1
     consts := blobCh 2
     hints := (channelEntries io 3).map fun (k, v) => (wordsOfKey k, (v.getD 0 (.ofNat 0)).val.toNat)
     blobs := blobCh 4
     roles := blobCh 6
     advice := blobCh 7 },
   w.input.toList.map (·.val.toNat))

/-- `IxCCAiur.IxVM.verify` on `p` at the digest words `d`. -/
def runVerify (p : VerifyParams) (d : List Nat) : Nat :=
  IxCCAiur.IxVM.verify p (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0)
    (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0)

/-- The first index `k` at which the trie-final kernel rejects `ds.take (k+1)`, if any. -/
def firstFailingDecl (preOk : Bool) (ev : Ix.Kernel.Evidences .anon)
    (ds : List (Ix.Kernel.Declaration .anon)) : Option Nat := Id.run do
  let ok (k : Nat) : Bool :=
    let pre := ds.take k
    match planDeclsFinalFrom preOk Ix.Kernel.KeyTrie.empty Ix.Kernel.Env.empty pre with
    | none => false
    | some planned =>
      match Ix.Kernel.checkDeclsTrieFinalWithFinal claimKernelFuel preOk ev planned pre with
      | .ok _ => true
      | .error _ => false
  if ok ds.length then return none
  -- binary search for the smallest failing prefix length
  let mut lo := 0
  let mut hi := ds.length
  while hi - lo > 1 do
    let mid := (lo + hi) / 2
    if ok mid then lo := mid else hi := mid
  return some (hi - 1)

def declKind : Ix.Kernel.Declaration .anon → String
  | .axiomDecl .. => "axiom"
  | .defnDecl .. => "defn"
  | .thmDecl .. => "thm"
  | .opaqueDecl .. => "opaque"
  | .quotDecl .. => "quot"
  | .indDecl b _ => s!"ind({b.length})"
  | .basisDecl _ => "basis"

/-- A report of where a claim stops on the shipped route. -/
def stageReport (p : VerifyParams) (d : List Nat) : String := Id.run do
  let s := p.index
  let some claimBytes := s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | return "readClaim: none"
  let hdr := parseClaimHeader claimBytes
  if !hdr.ok then return "parseClaimHeader: not ok"
  let prep := match hdr.kind with
    | .check => prepareCheckStore s hdr.validator hdr.rest
    | .checkEnv => prepareCheckEnvStore s hdr.validator hdr.rest
    | _ => none
  match prep with
  | none => return s!"prepare: none (validator {hdr.validator})"
  | some (.compositional rt st seeds) =>
    match runInterleavedWith (validatorAllowsNativePrims hdr.validator) rt blake3PureWords st with
    | none => return s!"compositional: runInterleavedWith none (order {st.order.length})"
    | some res =>
      return s!"compositional: kernel ok, seedsStored {seedsStored rt blake3PureWords st res.1.trie seeds}"
  | some (.selfContained rt st seeds ds ev preOk) =>
    match runCertifiedKernelTrie preOk ev ds with
    | some res =>
      return s!"selfContained: kernel ok ({ds.length} decls), seedsStored {seedsStored rt blake3PureWords st res.1.trie seeds}"
    | none =>
      match planDeclsFinalFrom preOk Ix.Kernel.KeyTrie.empty Ix.Kernel.Env.empty ds with
      | none => return s!"selfContained: planDeclsFinalFrom none ({ds.length} decls, preOk {preOk})"
      | some _ =>
        match firstFailingDecl preOk ev ds with
        | none => return "selfContained: kernel none but every prefix passes"
        | some k =>
          let dk := (ds[k]?).map declKind |>.getD "?"
          return s!"selfContained: kernel rejects at decl {k}/{ds.length} ({dk}), preOk {preOk}"

/-- On a self-contained claim, both kernel drivers on the one prepared input: the trie driver
`runCertifiedKernelTrie` (what `verify` runs) and `runInterleavedWith`, with their verdicts and
the keys on which their final environments differ. -/
def driverReport (p : VerifyParams) (d : List Nat) : IO String := do
  let s := p.index
  let some claimBytes := s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | return "readClaim none"
  let hdr := parseClaimHeader claimBytes
  let prep := match hdr.kind with
    | .check => prepareCheckStore s hdr.validator hdr.rest
    | .checkEnv => prepareCheckEnvStore s hdr.validator hdr.rest
    | _ => none
  match prep with
  | some (.selfContained rt st _ ds ev preOk) =>
    let t0 ← IO.monoMsNow
    let a ← IO.lazyPure fun _ => runCertifiedKernelTrie preOk ev ds
    let t1 ← IO.monoMsNow
    let b ← IO.lazyPure fun _ => runInterleavedWith (validatorAllowsNativePrims hdr.validator) rt blake3PureWords st
    let t2 ← IO.monoMsNow
    let cmp := match a, b with
      | some ra, some rb =>
        let ka := ra.2.consts
        let kb := rb.2.consts
        let onlyA := ka.filter fun (c : Ix.Kernel.ConstantInfo .anon) => (rb.2.find? c.name).isNone
        let onlyB := kb.filter fun (c : Ix.Kernel.ConstantInfo .anon) => (ra.2.find? c.name).isNone
        let differ := ka.filter fun (c : Ix.Kernel.ConstantInfo .anon) => match rb.2.find? c.name with
          | some c' => c != c'
          | none => false
        let shw (cs : List (Ix.Kernel.ConstantInfo .anon)) : String :=
          toString ((cs.take 5).map fun (c : Ix.Kernel.ConstantInfo .anon) => ((reprStr c.name).take 70).toString)
        s!"keys {ka.length}/{kb.length}, onlyTrie {onlyA.length} {shw onlyA}, onlyInterleaved {onlyB.length} {shw onlyB}, differ {differ.length} {shw differ}, hasNat {ra.1.hasNat}/{rb.1.hasNat}"
      | _, _ => "n/a"
    return s!"trie {a.isSome} ({t1 - t0} ms), interleaved {b.isSome} ({t2 - t1} ms); {cmp}"
  | some (.compositional ..) => return "compositional (not compared)"
  | none => return "prepare none"

def wInfoTag : WConstInfo → String
  | .defn d => s!"defn(kind {reprStr d.kind})"
  | .recr _ => "recr"
  | .axio _ => "axio"
  | .quot _ => "quot"
  | .cPrj i c _ => s!"cPrj {i} {c}"
  | .rPrj i _ => s!"rPrj {i}"
  | .iPrj i _ => s!"iPrj {i}"
  | .dPrj i _ => s!"dPrj {i}"
  | .muts ms => s!"muts({ms.length})"

/-- The Lean name the environment records for `a`, or its hex. -/
def nameOfWords (env : Ixon.Env) (a : DigestWords) : String :=
  let addr := addressOfDigestWords a
  match env.addrToName.get? addr with
  | some n => toString n
  | none => toString addr

/-- Where `runInterleavedWith` stops. The planning loop is a copy of `planInterleavedLoop`
(`ClaimVerify.lean`) that reports the address and stage of the first failure instead of
`none`; the execution loop is a copy of `execInterleavedFinalLoop` that reports the failing
step. -/
def diagInterleaved (env : Ixon.Env) (allowNativePrims : Bool) (rt : WRoleTable) (st : LoadedEnv) :
    String := Id.run do
  let evRes := resolveEvEntries rt blake3PureWords st rt.evidence
  let mut emitted : AddrNatTrie := .empty
  let mut acc : PlanAcc := { trie := Ix.Kernel.KeyTrie.empty, env := Ix.Kernel.Env.empty, revPlanned := [],
                             natOps := true, natAssumed := allowNativePrims }
  let mut revSteps : List InterleavedStep := []
  let mut i := 0
  for addr in st.order do
    let kind := match constTrieLookup st.consts addr with
      | some lc => wInfoTag lc.c.info
      | none => "not loaded"
    let where_ := s!"order[{i}] {nameOfWords env addr} ({kind})"
    if isAssumedStepNode blake3PureWords st addr then
      match stepAssumedAt rt blake3PureWords st emitted addr acc.trie acc.natOps acc.natAssumed with
      | none => return s!"plan: stepAssumedAt none at assumed {where_}"
      | some (emitted', cis) =>
        let acc1 := planPushCisIdemp acc cis
        acc := if !acc1.natAssumed && Ix.Kernel.listHasNatOpRoleFO cis then { acc1 with natOps := false } else acc1
        emitted := emitted'
        if !cis.isEmpty then revSteps := .assumed cis :: revSteps
    else
      match buildOwnedDeclsAt rt blake3PureWords st emitted addr acc.trie acc.natOps with
      | none => return s!"plan: buildOwnedDeclsAt none at owned {where_}"
      | some (emitted', ds, preOk) =>
        let effPre := effPreForDecls preOk evRes.2 ds
        match planDeclsFinalLoop effPre acc ds with
        | none => return s!"plan: planDeclsFinalLoop none at owned {where_} ({ds.length} decls, effPre {effPre})"
        | some acc' =>
          if !effPre && !checkOwnedPreSlotsAt rt blake3PureWords st acc.trie acc'.trie acc.natOps addr then
            return s!"plan: checkOwnedPreSlotsAt false at owned {where_}"
          acc := acc'
          emitted := emitted'
          if !ds.isEmpty then revSteps := .owned ds effPre :: revSteps
    i := i + 1
  let planned := acc.revPlanned.reverse
  let steps := revSteps.reverse
  let final := Ix.Kernel.mkFinalTrie planned
  let prim := if allowNativePrims then primEnableForPlan final steps else Ix.Kernel.PrimEnable.none
  let mut cur := (Ix.Kernel.mkFinalEnvWithPrim prim final 0, 0, Ix.Kernel.Env.empty)
  let mut j := 0
  for step in steps do
    match step with
    | .assumed cis =>
      match Ix.Kernel.advanceAssumedListFinal cur cis with
      | none => return s!"exec: advanceAssumedListFinal none at step {j} ({cis.length} cis: {(cis.take 3).map fun c => ((reprStr c.name).take 60).toString})"
      | some c => cur := c
    | .owned ds effPre =>
      match Ix.Kernel.checkDeclsTrieFinalLoop claimKernelFuel effPre evRes.1 cur ds with
      | .error _ => return s!"exec: kernel rejects owned step {j} ({ds.map declKind}, effPre {effPre})"
      | .ok c => cur := c
    j := j + 1
  if cur.2.1 != planned.length then
    return s!"exec: limit {cur.2.1} ≠ planned {planned.length}"
  return "runs to completion"

/-- Build, run and report one claim. -/
def runClaim (label : String) (env : Ixon.Env) (claim : Ix.Claim)
    (trees : Std.HashMap Address Ix.AssumptionTree := {}) : IO (String × Nat × Nat) := do
  let w ← IO.ofExcept (_root_.IxVM.ClaimHarness.buildClaimWitness env claim trees)
  let (p, d) := paramsOfWitness w
  let digestOk := (blake3PureWords p.claim) == ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩
  say s!"    (running {label}: consts={p.consts.length})"
  let t0 ← IO.monoMsNow
  let v ← IO.lazyPure fun _ => runVerify p d
  let t1 ← IO.monoMsNow
  let line := s!"| {label} | {if v == 1 then "accept" else "REJECT"} | {t1 - t0} | consts={p.consts.length} advice={p.advice.length} digestOk={digestOk} |"
  say line
  if v != 1 then
    say s!"    stage: {stageReport p d}"
  if (← IO.getEnv "E1_DRIVERS") == some "1" then
    say s!"    drivers: {← driverReport p d}"
  return (label, v, t1 - t0)

/-! ## Advice mutations

Each mutation edits the model advice of one modeled block (the payload `IxVM.Model.Payload`
on channel 7, and the model records it names) or the witness's records, rebuilds the witness
with the producer, and runs the same `Check` claim as the honest case. -/

/-- The block of an inductive's projection record. -/
def blockOf (env : Ixon.Env) (a : Address) : IO Address := do
  let some c := env.getConst? a | throw (IO.userError s!"{a} is not stored")
  match c.info with
  | .iPrj p => pure p.block
  | .cPrj p => pure p.block
  | _ => throw (IO.userError s!"{a} is not a member of an inductive block")

/-- `env` with the payload of block `b` replaced by `l`, and the model records `extra` served
with the block's advice. -/
def withPayload (env : Ixon.Env) (b : Address) (l : _root_.IxVM.Model.Payload)
    (extra : Array (Address × Ixon.Constant) := #[]) : Ixon.Env :=
  { env with
    models := env.models.insert b l.ser
    modelRecords := extra.foldl (fun m (a, c) => m.insert a c) env.modelRecords
    modelHints := extra.foldl (fun m (a, c) => match c.info with
      | .defn _ => m.insert a (.regular 0)
      | _ => m) env.modelHints
    modelDeps := env.modelDeps.insert b ((env.modelDeps.getD b #[]) ++ extra.map (·.1)) }

def swapAt {α} (xs : Array α) (i j : Nat) : Option (Array α) :=
  match xs[i]?, xs[j]? with
  | some a, some b => some ((xs.set! i b).set! j a)
  | _, _ => none

/-- `c` with every occurrence of `old` in its reference table replaced by `new`. -/
def replaceRef (c : Ixon.Constant) (old new : Address) : Ixon.Constant :=
  { c with refs := c.refs.map fun r => if r == old then new else r }

/-- A definition record of type `∀ x : D, C` retyped to `∀ x : D, D` (value unchanged). -/
def retypeCodToDom (c : Ixon.Constant) : Option Ixon.Constant :=
  match c.info with
  | .defn d =>
    match d.typ with
    | .all dom _ => some { c with info := .defn { d with typ := .all dom (_root_.IxVM.Model.ixonLift 1 0 dom) } }
    | _ => none
  | _ => none

def addrOfConst (c : Ixon.Constant) : Address := Address.blake3 (Ixon.serConstant c)

/-- The final kernel environment of a claim: the trie driver on a self-contained claim, `runInterleavedWith` on a compositional one. -/
def finalEnvOf (p : VerifyParams) (d : List Nat) : Option (Ix.Kernel.Env .anon) := do
  let s := p.index
  let claimBytes ← s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩
  let hdr := parseClaimHeader claimBytes
  let prep ← match hdr.kind with
    | .check => prepareCheckStore s hdr.validator hdr.rest
    | .checkEnv => prepareCheckEnvStore s hdr.validator hdr.rest
    | _ => none
  match prep with
  | .selfContained _ _ _ ds ev preOk => (runCertifiedKernelTrie preOk ev ds).map (·.2)
  | .compositional rt st _ =>
    (runInterleavedWith (validatorAllowsNativePrims hdr.validator) rt blake3PureWords st).map (·.2)

/-- The constructor of a kernel constant, as a word. -/
def ciKind : Ix.Kernel.ConstantInfo .anon → String
  | .axiomInfo .. => "axiom" | .defnInfo .. => "defn" | .thmInfo .. => "thm"
  | .indInfo .. => "ind" | .ctorInfo .. => "ctor" | .recInfo .. => "rec" | .projInfo .. => "projTable"

/-- The derived constants of a final environment whose key names a projection model, a
projection iota, a projection function, a projection table or an eta theorem. -/
def auxSummary (e : Ix.Kernel.Env .anon) : List String :=
  (e.consts.filter fun (c : Ix.Kernel.ConstantInfo .anon) =>
    let s := toString c.name
    (s.splitOn "proj").length > 1 || (s.splitOn "eta").length > 1).map
    fun (c : Ix.Kernel.ConstantInfo .anon) => s!"{ciKind c} {c.name}"

/-- The keys on which two final environments differ, with the differing names. -/
def envDiff (a b : Ix.Kernel.Env .anon) : String :=
  let onlyA := a.consts.filter fun (c : Ix.Kernel.ConstantInfo .anon) => (b.find? c.name).isNone
  let onlyB := b.consts.filter fun (c : Ix.Kernel.ConstantInfo .anon) => (a.find? c.name).isNone
  let differ := a.consts.filter fun (c : Ix.Kernel.ConstantInfo .anon) => match b.find? c.name with
    | some c' => c != c'
    | none => false
  let shw (cs : List (Ix.Kernel.ConstantInfo .anon)) : String :=
    toString ((cs.take 6).map fun (c : Ix.Kernel.ConstantInfo .anon) => s!"{ciKind c} {c.name}")
  s!"keys {a.consts.length}/{b.consts.length}, only honest {onlyA.length} {shw onlyA}, \
    only mutated {onlyB.length} {shw onlyB}, differ {differ.length} {shw differ}"

def honestEnvOf (env : Ixon.Env) (claim : Ix.Claim) : Option (Ix.Kernel.Env .anon) :=
  match _root_.IxVM.ClaimHarness.buildClaimWitness env claim {} with
  | .error _ => none
  | .ok w => let (p, d) := paramsOfWitness w; finalEnvOf p d

/-- The verdict of `verify` on the witness the producer builds for `claim` over `env`, edited
by `edit`. On a reject it names the stage; on an accept with `honest` given, it compares the
final kernel environment with `honest`. -/
def verdictOf (env : Ixon.Env) (claim : Ix.Claim)
    (trees : Std.HashMap Address Ix.AssumptionTree := {})
    (edit : VerifyParams → VerifyParams := id)
    (honest : Option (Ix.Kernel.Env .anon) := none) : IO String := do
  match _root_.IxVM.ClaimHarness.buildClaimWitness env claim trees with
  | .error e => return s!"producer error: {e}"
  | .ok w =>
    let (p, d) := paramsOfWitness w
    let p := edit p
    let t0 ← IO.monoMsNow
    let v ← IO.lazyPure fun _ => runVerify p d
    let t1 ← IO.monoMsNow
    let stage := if v == 1 then "" else s!" [{stageReport p d}]"
    let diff := match v == 1, honest with
      | true, some h => match finalEnvOf p d with
        | some m => s!" [final env vs honest: {envDiff h m}]"
        | none => " [final env unavailable]"
      | _, _ => ""
    return s!"{if v == 1 then "ACCEPT" else "reject"} ({t1 - t0} ms){stage}{diff}"

def runMutations (env0 : Ixon.Env) (assumed : Bool) : IO Unit := do
  let bare := { env0 with models := {}, modelRecords := {}, modelHints := {}, modelBlobs := {},
                          modelDeps := {}, modelsAttached := false }
  let (env, rep) ← IO.ofExcept (_root_.IxVM.Model.generateReport bare)
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env assumed)
  let lk (s : String) := _root_.IxVM.ClaimHarness.lookupAddr env (subjectName s)
  let natA ← _root_.IxVM.ClaimHarness.lookupAddr env ``Nat
  let cases : List (String × String) :=
    [("PTree", "PTree.root"), ("ATree", "ATree.root"), ("PEv", "PEv.toNat"),
     ("S", "S.n_mk"), ("S", "S.n"), ("S", "S.getN"), ("MA", "MB.val"), ("MA", "MA.a_mk")]
  let layoutOf (b : Address) : Option _root_.IxVM.Model.Payload :=
    (rep.advice.find? (·.1 == b)).map (·.2.layout)
  let blocks ← ["PTree", "ATree", "PEv", "S", "MA"].mapM fun s => do pure (s, ← blockOf env (← lk s))
  say s!"modeled blocks with advice: {blocks.map fun (s, b) => (s, (layoutOf b).isSome)}"
  say "| block | claim | mutation | verdict |"
  say "| --- | --- | --- | --- |"
  for (blkS, claimS) in cases do
    let b ← blockOf env (← lk blkS)
    let target ← lk claimS
    let claim := Ix.Claim.check ctx target none
    let row (m : String) (v : String) := say s!"| {blkS} | {claimS} | {m} | {v} |"
    let h := honestEnvOf env claim
    row "honest" (← verdictOf (honest := h) env claim)
    let some l := layoutOf b | row "(no layout in report)" "-"; continue
    say s!"    layout: types {l.typeModels.size} ctors {l.ctorModels.size} recs {l.recModels.size} \
      iotas {l.iotas.size} projModels {l.projModels.size} advice {l.advice.size} witnesses {l.witnesses.size}"
    row "drop the payload" (← verdictOf (honest := h) { env with models := env.models.erase b } claim)
    row "empty payload" (← verdictOf (honest := h) { env with models := env.models.insert b ByteArray.empty } claim)
    row "typeModels[0] := Nat's record" (← verdictOf (honest := h) (withPayload env b { l with typeModels := l.typeModels.set! 0 natA }) claim)
    row "typeModels[0] := the block's own iPrj" (← verdictOf (honest := h) (withPayload env b { l with typeModels := l.typeModels.set! 0 (← lk blkS) }) claim)
    row "ctorModels[0] := the claim target" (← verdictOf (honest := h) (withPayload env b { l with ctorModels := l.ctorModels.set! 0 target }) claim)
    match swapAt l.ctorModels 0 1 with
    | some cs => row "swap ctorModels[0],[1]" (← verdictOf (honest := h) (withPayload env b { l with ctorModels := cs }) claim)
    | none => pure ()
    match swapAt l.iotas 0 1 with
    | some is => row "swap iotas[0],[1]" (← verdictOf (honest := h) (withPayload env b { l with iotas := is }) claim)
    | none => pure ()
    match swapAt l.typeModels 0 1 with
    | some ts => row "swap typeModels[0],[1]" (← verdictOf (honest := h) (withPayload env b { l with typeModels := ts }) claim)
    | none => pure ()
    match l.typeModels[0]?, l.ctorModels[0]? with
    | some t, some c =>
      row "swap typeModels[0] with ctorModels[0]" (← verdictOf (honest := h) (withPayload env b
        { l with typeModels := l.typeModels.set! 0 c, ctorModels := l.ctorModels.set! 0 t }) claim)
    | _, _ => pure ()
    match swapAt l.projModels 0 1 with
    | some ps => row "swap projModels[0],[1]" (← verdictOf (honest := h) (withPayload env b { l with projModels := ps }) claim)
    | none => pure ()
    match l.projModels[0]? with
    | some (pm, pi) =>
      match env.modelRecords[pm]?, env.modelRecords[pi]? with
      | some pmC, some piC =>
        match retypeCodToDom pmC with
        | some pmC' =>
          let pm' := addrOfConst pmC'
          let piC' := replaceRef piC pm pm'
          let pi' := addrOfConst piC'
          row "projModels[0] retyped to D → D (value unchanged, iota renamed)" (← verdictOf
            (withPayload env b { l with projModels := l.projModels.set! 0 (pm', pi'),
                                        advice := l.advice ++ #[pm', pi'] } #[(pm', pmC'), (pi', piC')]) claim)
        | none => row "projModels[0] retype" s!"skipped: type is not a syntactic ∀ ({reprStr pmC.info |>.take 80})"
      | _, _ => row "projModels[0] retype" "skipped: record not in modelRecords"
    | none => pure ()
    for (otherS, ob) in blocks do
      if ob == b then continue
      if let some lo := layoutOf ob then
        row s!"recBlock := {otherS}'s recBlock" (← verdictOf (honest := h) (withPayload env b { l with recBlock := lo.recBlock }) claim)
        break
    row "payload truncated to recBlock only" (← verdictOf (honest := h) { env with models := env.models.insert b (l.ser.extract 0 32) } claim)
  -- channel-7 advice for a block the native route handles
  let ptB ← blockOf env (← lk "Pt")
  let ptClaim := Ix.Claim.check ctx (← lk "Pt.sum") none
  let hPt := honestEnvOf env ptClaim
  say s!"| Pt | Pt.sum | honest (Pt has payload: {env.models.contains ptB}) | {← verdictOf env ptClaim (honest := hPt)} |"
  say s!"| Pt | Pt.sum | drop Pt's payload | {← verdictOf { env with models := env.models.erase ptB } ptClaim (honest := hPt)} |"
  let sB ← blockOf env (← lk "S")
  if let some sPayload := env.models[sB]? then
    say s!"| Pt | Pt.sum | S's payload under Pt's block | {← verdictOf { env with models := env.models.insert ptB sPayload } ptClaim (honest := hPt)} |"
  if let some l := layoutOf sB then
    let lPt := { l with typeModels := #[ptB] }
    say s!"| Pt | Pt.sum | S's layout with typeModels := [Pt block] under Pt | {← verdictOf (withPayload env ptB lPt) ptClaim (honest := hPt)} |"
  -- omitted assumed records on the shard claim
  let named ← (subjects.map subjectName).mapM (_root_.IxVM.ClaimHarness.lookupAddr env)
  let blockAddrs ← named.filterMapM fun a => do
    match env.getConst? a with
    | some c => match c.info with
      | .iPrj p | .cPrj p => pure (some p.block)
      | _ => pure none
    | none => pure none
  let owned := named ++ blockAddrs.foldl (fun acc b => if acc.contains b then acc else acc.push b) #[]
  match _root_.IxVM.ClaimHarness.shardCheckEnvClaimTrees env owned assumed with
  | .error e => say s!"shard: producer error {e}"
  | .ok (claim, trees) =>
    let hShard := match _root_.IxVM.ClaimHarness.buildClaimWitness env claim trees with
      | .ok w => let (p, d) := paramsOfWitness w; finalEnvOf p d
      | .error _ => none
    say s!"| shard | CheckEnv | honest | {← verdictOf env claim trees (honest := hShard)} |"
    let asmLeaves : Array Address := match claim with
      | .checkEnv _ _ (some r) => (trees[r]?.map (·.leaves)).getD #[]
      | _ => #[]
    say s!"    assumption leaves: {asmLeaves.size}"
    let witness? := (_root_.IxVM.ClaimHarness.buildClaimWitness env claim trees).toOption
    let order : List DigestWords := match witness? with
      | some w =>
        let (p, d) := paramsOfWitness w
        match p.index.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
            d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ with
        | some cb =>
          let hdr := parseClaimHeader cb
          match checkEnvStoreFrontier p.index hdr.validator hdr.rest with
          | some (_, st) => st.order
          | none => []
        | none => []
      | none => []
    for a in asmLeaves do
      let w := digestWordsOfByteList (byteListOfByteArray a.hash)
      let edit (p : VerifyParams) : VerifyParams :=
        { p with consts := p.consts.filter fun (k, _) => k != w }
      let kind := match env.getConst? a with
        | some c => match c.info with
          | .defn _ => "defn" | .recr _ => "recr" | .axio _ => "axio" | .quot _ => "quot"
          | .cPrj _ => "cPrj" | .rPrj _ => "rPrj" | .iPrj _ => "iPrj" | .dPrj _ => "dPrj"
          | .muts _ => "muts"
        | none => "not in env.consts"
      let users := (owned.filter fun o => match env.getConst? o with
        | some c => c.refs.contains a
        | none => false).size
      say s!"| shard | CheckEnv | omit assumed record {nameOfWords env w} ({kind}, in order {order.contains w}, referenced by {users} owned) | {← verdictOf env claim trees edit (honest := hShard)} |"

/-- The projection-model swap on `S.n`, `S.getN` and `PTree.root`: the derived projection constants
of the honest and the swapped final environment, and their difference. -/
def runProj (env0 : Ixon.Env) : IO Unit := do
  let bare := { env0 with models := {}, modelRecords := {}, modelHints := {}, modelBlobs := {},
                          modelDeps := {}, modelsAttached := false }
  let (env, rep) ← IO.ofExcept (_root_.IxVM.Model.generateReport bare)
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env false)
  let lk (s : String) := _root_.IxVM.ClaimHarness.lookupAddr env (subjectName s)
  for (blkS, claimS) in [("S", "S.n"), ("S", "S.getN"), ("PTree", "PTree.root")] do
    let b ← blockOf env (← lk blkS)
    let claim := Ix.Claim.check ctx (← lk claimS) none
    let some l := (rep.advice.find? (·.1 == b)).map (·.2.layout) | say s!"{blkS}: no layout"; continue
    let some ps := swapAt l.projModels 0 1 | say s!"{blkS}: fewer than 2 projModels"; continue
    let h := honestEnvOf env claim
    let m := honestEnvOf (withPayload env b { l with projModels := ps }) claim
    say s!"{claimS} honest: {(h.map auxSummary).getD ["no env"]}"
    say s!"{claimS} swapped: {(m.map auxSummary).getD ["no env"]}"
    match h, m with
    | some h, some m => say s!"{claimS} diff: {envDiff h m}"
    | _, _ => pure ()

/-! ## Binder annotations on a prepared kernel input -/

/-- Binder counts by `PropWhen` value: `.never`, `.always`, and level-parameter-dependent. -/
structure BinderCounts where
  never : Nat := 0
  always : Nat := 0
  params : Nat := 0
  deriving Inhabited

def BinderCounts.add (a b : BinderCounts) : BinderCounts :=
  ⟨a.never + b.never, a.always + b.always, a.params + b.params⟩

def BinderCounts.ofPw (pw : Ix.Kernel.PropWhen) : BinderCounts :=
  if pw.isNever then ⟨1, 0, 0⟩ else if pw.hasParams then ⟨0, 0, 1⟩ else ⟨0, 1, 0⟩

/-- Binder counts of `e` as a tree (every occurrence of a shared subterm counted), memoized on
subterms, and the set of distinct subterms seen. -/
partial def binderCounts (e : Ix.Kernel.Expr .anon) :
    StateM (Std.HashMap (Ix.Kernel.Expr .anon) BinderCounts) BinderCounts := do
  if let some c := (← get)[e]? then return c
  let c : BinderCounts ← match e with
    | .lam t b m | .forallE t b m =>
      let ct ← binderCounts t
      let cb ← binderCounts b
      pure ((BinderCounts.ofPw m.pw).add (ct.add cb))
    | .app f a =>
      let cf ← binderCounts f
      let ca ← binderCounts a
      pure (cf.add ca)
    | .letE t v b _ =>
      let ct ← binderCounts t
      let cv ← binderCounts v
      let cb ← binderCounts b
      pure ((ct.add cv).add cb)
    | .proj _ _ x => binderCounts x
    | .fvar _ t => binderCounts t
    | _ => pure {}
  modify (·.insert e c)
  return c

def declExprs : Ix.Kernel.Declaration .anon → List (Ix.Kernel.Expr .anon)
  | .axiomDecl v => [v.type]
  | .defnDecl v x _ => [v.type, x]
  | .thmDecl v x => [v.type, x]
  | .opaqueDecl v x => [v.type, x]
  | .quotDecl _ v => [v.type]
  | .basisDecl _ => []
  | .indDecl b _ => b.flatMap fun
    | .recInfo v _ _ rules => v.type :: rules.map (·.rhs)
    | ci => [ci.type]

/-- The binder split on the kernel input of the all-subjects `CheckEnv` claim. -/
def runBinders (env : Ixon.Env) : IO Unit := do
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env false)
  let owned ← (subjects.map subjectName).mapM (_root_.IxVM.ClaimHarness.lookupAddr env)
  let some ownedTree := Ix.AssumptionTree.canonical owned | say "binders: empty owned tree"
  let trees : Std.HashMap Address Ix.AssumptionTree := ({} : Std.HashMap _ _).insert ownedTree.root ownedTree
  let trees := match Ix.ClaimContext.userAxiomTree env with
    | some t => trees.insert t.root t
    | none => trees
  let w ← IO.ofExcept (_root_.IxVM.ClaimHarness.buildClaimWitness env (.checkEnv ctx ownedTree.root none) trees)
  let (p, d) := paramsOfWitness w
  let s := p.index
  let some cb := s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | say "binders: claim unreadable"
  let hdr := parseClaimHeader cb
  match prepareCheckEnvStore s hdr.validator hdr.rest with
  | some (.selfContained _ _ _ ds _ preOk) =>
    let es := ds.flatMap declExprs
    let (tot, memo) := (es.foldlM (fun (acc : BinderCounts) (e : Ix.Kernel.Expr .anon) => do
      return acc.add (← binderCounts e)) ({} : BinderCounts)).run {}
    let uniq := memo.fold (init := ({} : BinderCounts)) fun acc (e : Ix.Kernel.Expr .anon) _ => match e with
      | .lam _ _ m | .forallE _ _ m => acc.add (BinderCounts.ofPw m.pw)
      | _ => acc
    say s!"binders on the all-subjects CheckEnv input ({ds.length} decls, preOk {preOk}, {es.length} exprs):"
    say s!"| count | never | always | level-dependent |"
    say s!"| --- | --- | --- | --- |"
    say s!"| occurrences (tree) | {tot.never} | {tot.always} | {tot.params} |"
    say s!"| distinct subterms | {uniq.never} | {uniq.always} | {uniq.params} |"
  | _ => say "binders: not a self-contained claim"

/-! ## Native primitives on a compositional leaf

`runInterleavedWith` takes the flag `allowNativePrims` (`validatorAllowsNativePrims validator`,
true for validators 4 and 11). On the shard claim over the literal-reduction subjects, at
validator 4, this mode prepares the kernel input with the shipped `checkEnvStoreFrontier` and
times `runInterleavedWith` with the flag set both ways. -/

def timingSubjects : Array String := #["strLit", "intLit", "bvLit"]

def runTiming (env : Ixon.Env) : IO Unit := do
  let owned ← (timingSubjects.map subjectName).mapM (_root_.IxVM.ClaimHarness.lookupAddr env)
  let (claim, trees) ← IO.ofExcept (_root_.IxVM.ClaimHarness.shardCheckEnvClaimTrees env owned true)
  let w ← IO.ofExcept (_root_.IxVM.ClaimHarness.buildClaimWitness env claim trees)
  let (p, d) := paramsOfWitness w
  let s := p.index
  let some claimBytes := s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | say "timing: claim unreadable"
  let hdr := parseClaimHeader claimBytes
  say s!"timing: validator {hdr.validator}, consts {p.consts.length}"
  let t0 ← IO.monoMsNow
  let v ← IO.lazyPure fun _ => runVerify p d
  let t1 ← IO.monoMsNow
  say s!"| verify (shipped, flag {validatorAllowsNativePrims hdr.validator}) | {v} | {t1 - t0} |"
  match checkEnvStoreFrontier s hdr.validator hdr.rest with
  | none => say "timing: checkEnvStoreFrontier none"
  | some (rt, st) =>
    for flag in [true, false] do
      let a ← IO.monoMsNow
      let r ← IO.lazyPure fun _ => runInterleavedWith flag rt blake3PureWords st
      let b ← IO.monoMsNow
      say s!"| runInterleavedWith allowNativePrims={flag} | {r.isSome} | {b - a} |"

def run (leanEnv : Lean.Environment) : IO Unit := do
  let assumed := (← IO.getEnv "E1_VALIDATOR") == some "assumed"
  let only := (← IO.getEnv "E1_SUBJECTS").map (·.splitOn ",")
  let timing := (← IO.getEnv "E1_TIMING") == some "1"
  let names := if timing then timingSubjects.map subjectName else subjects.map subjectName
  let t0 ← IO.monoMsNow
  let env ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv names leanEnv
  if timing then
    runTiming env
    return
  let t1 ← IO.monoMsNow
  say s!"producer: loadSharedIxonEnv {t1 - t0} ms, consts={env.consts.size}, \
    model payloads={env.models.size}, model records={env.modelRecords.size}, assumed binding={assumed}"
  if (← IO.getEnv "E1_BINDERS") == some "1" then
    runBinders env
    return
  if (← IO.getEnv "E1_PROJ") == some "1" then
    runProj env
    return
  if (← IO.getEnv "E1_MUTATIONS") == some "1" then
    runMutations env assumed
    return
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env assumed)
  say "| claim | verdict | verify ms | sizes |"
  say "| --- | --- | --- | --- |"
  for s in subjects do
    if let some o := only then
      unless o.contains s do continue
    let a ← _root_.IxVM.ClaimHarness.lookupAddr env (subjectName s)
    let _ ← runClaim s!"Check {s}" env (.check ctx a none)
  if (← IO.getEnv "E1_SKIP_ENV") != some "1" then
    let owned ← names.mapM (_root_.IxVM.ClaimHarness.lookupAddr env)
    -- self-contained: every subject owned, no assumption tree
    match Ix.AssumptionTree.canonical owned with
    | none => say "CheckEnv(all): empty owned tree"
    | some ownedTree =>
      let trees : Std.HashMap Address Ix.AssumptionTree := ({} : Std.HashMap _ _).insert ownedTree.root ownedTree
      let trees := match Ix.ClaimContext.userAxiomTree env with
        | some t => trees.insert t.root t
        | none => trees
      let _ ← runClaim "CheckEnv all subjects, no assumptions" env
        (.checkEnv ctx ownedTree.root none) trees
    -- the shard form `ix` builds: owned = subjects, assumptions = their frontier
    -- the same with the blocks of the owned inductive members also owned
    let blocks ← owned.filterMapM fun a => do
      match env.getConst? a with
      | some c => match c.info with
        | .iPrj p | .cPrj p => pure (some p.block)
        | _ => pure none
      | none => pure none
    let ownedWithBlocks := owned ++ (blocks.foldl (fun acc b => if acc.contains b then acc else acc.push b) #[])
    let shardForms : List (String × Array Address) :=
      [("CheckEnv shard (frontier assumed)", owned),
       ("CheckEnv shard, blocks owned (frontier assumed)", ownedWithBlocks)]
    for (label, ownedSet) in shardForms do
      match _root_.IxVM.ClaimHarness.shardCheckEnvClaimTrees env ownedSet assumed with
      | .error e => say s!"CheckEnv shard: producer error {e}"
      | .ok (claim, trees) =>
        let (_, v, _) ← runClaim label env claim trees
        if v != 1 then
          let w ← IO.ofExcept (_root_.IxVM.ClaimHarness.buildClaimWitness env claim trees)
          let (p, d) := paramsOfWitness w
          let s := p.index
          let some claimBytes := s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
              d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | return
          let hdr := parseClaimHeader claimBytes
          match checkEnvStoreFrontier s hdr.validator hdr.rest with
          | none => say "    diag: checkEnvStoreFrontier none"
          | some (rt, st) =>
            say s!"    diag: assumed {(st.order.filter fun a => addrSetContains st.assumedSet a).length} of order {st.order.length}"
            say s!"    diag: {diagInterleaved env (validatorAllowsNativePrims hdr.validator) rt st}"

end E1ParamsOfEnv

open Lean Elab Command in
#eval show CommandElabM Unit from do
  if (← IO.getEnv "E1_DRY") != some "1" then
    E1ParamsOfEnv.run (← getEnv)
